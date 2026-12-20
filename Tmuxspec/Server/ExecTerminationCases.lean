import Tmuxspec.Server.ExecTermination
import Tmuxspec.Server.WitnessThm
import Tmuxspec.Server.BaseExample

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def params : Params := Witness.witnessParams

private def hookName : Bytes := bytes "@mix"

private def withHook (full : Full) (name text : Bytes) : Full :=
  let options := Options.options_replace full.state.options .globalSession
    ⟨name, .array [(.index 0, .command text)]⟩
  { full with state := { full.state with options } }

private def emptyFull : Full :=
  let st : State :=
    { sessions := []
      windows := []
      clients := []
      marked := none
      nextSession := 0
      nextWindow := 0
      nextPane := 0
      nextActivePoint := 0
      clock := 0
      options := ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩ }
  { state := st, keys := params.keyDefaults }

private def startFull : Full :=
  withHook emptyFull hookName (bytes "set-environment -g MIX_HOOK yes")

private def observations : QueueInputs :=
  { build := Witness.fastBuilder 24
    files := [(bytes "/outer", bytes "source-file /inner"),
      (bytes "/inner", bytes "set-environment -g MIX_NESTED yes")] }

private def base : Queue.Params := queueParams params observations startFull

private def shellCmd : Queue.Command :=
  { argv := [bytes "run-shell", bytes "echo job"], group := 0, line := 1, args := [.text (bytes "echo job")] }

private def waiting : Queue.Item := ⟨1, .command shellCmd, 0, none, .waiting⟩

private def source : Queue.Item := ⟨3, .command (Queue.selfSourceCmd (bytes "/outer")), 0, none, .fresh⟩

private def ordinary : Queue.Item :=
  let raw := [Parse.Value.text (bytes "set-environment"), .text (bytes "-g"),
    .text (bytes "MIX_COMMAND"), .text (bytes "yes")]
  let cmd := (Parse.parseCmd Parse.table 1 0 raw).toOption.getD default
  ⟨4, .command (Queue.commandOf none false cmd), 0, none, .fresh⟩

private def mixed : QueueState :=
  let seeded := queued startFull
  { seeded with queue := { seeded.queue with
    cfgFinished := false
    nextId := 7
    contexts := [(0, {})]
    queues := [(none, [waiting, ⟨2, .command (Queue.setHookRCmd hookName), 0, none, .fresh⟩,
      source, ordinary, ⟨5, .callback .commandDone, 0, none, .fresh⟩])]
    jobs := [⟨6, ⟨none, none, {}, waiting, shellCmd⟩, false,
      .shell (bytes "echo job") (.exited 0 [bytes "job"])⟩] } }

private def rank : Queue.Context → Nat := Queue.ctxRankOf [hookName] (fun _ => 0)

private def mixedStep (check : Bool) (q : QueueState) (scan : Queue.Scan) :
    Except QueueResult (QueueState × Queue.Scan) :=
  advanceQueueWithCheck check params observations base q (Queue.action base q.queue scan) scan

private def equalServer (a b : State) : Prop :=
  a.sessions.isEmpty = true ∧ b.sessions.isEmpty = true ∧
  a.windows.isEmpty = true ∧ b.windows.isEmpty = true ∧
  a.clients.isEmpty = true ∧ b.clients.isEmpty = true ∧
  a.marked = b.marked ∧ a.nextSession = b.nextSession ∧ a.nextWindow = b.nextWindow ∧
  a.nextPane = b.nextPane ∧ a.nextActivePoint = b.nextActivePoint ∧ a.clock = b.clock ∧
  a.options = b.options ∧ a.serverUid = b.serverUid ∧ a.accessList = b.accessList ∧
  a.floatOverZoom = b.floatOverZoom ∧ a.displacedMark = b.displacedMark ∧ a.renamePending = b.renamePending ∧
  a.renameActive = b.renameActive ∧ a.scrollbarStyles = b.scrollbarStyles ∧ a.keptRects = b.keptRects ∧ a.paneHistory = b.paneHistory ∧
  a.promptHistory = b.promptHistory

private instance (a b : State) : Decidable (equalServer a b) := by
  unfold equalServer
  infer_instance

private theorem equalServer_eq {a b : State} (eq : equalServer a b) : a = b := by
  obtain ⟨asess, bsess, awin, bwin, acl, bcl, fields⟩ := eq
  have sessions := (List.isEmpty_iff.mp asess).trans (List.isEmpty_iff.mp bsess).symm
  have windows := (List.isEmpty_iff.mp awin).trans (List.isEmpty_iff.mp bwin).symm
  have clients := (List.isEmpty_iff.mp acl).trans (List.isEmpty_iff.mp bcl).symm
  cases a
  cases b
  simp_all

private def waitingRef (q : Queue.QueueData) (id : Nat) : Bool :=
  (Queue.itemAt q id).any (·.phase == .waiting)

private def validItem (q : Queue.QueueData) (it : Queue.Item) : Bool :=
  decide (it.id < q.nextId) && match it.body with
  | .command _ => (Queue.get q.contexts it.context).isSome
  | .callback (.sourceComplete _) => false
  | .callback _ => it.phase == .fresh

private def validJob (q : Queue.QueueData) (job : Queue.Job) : Bool :=
  decide (job.id < q.nextId) &&
    (job.background || (waitingRef q job.prepared.parent.id &&
      (Queue.get q.contexts job.prepared.parent.context).isSome)) &&
    match job.work with
    | .source batch =>
      !job.background && job.prepared.client.isNone &&
        q.queues.any (fun entry => entry.2.any (·.id == job.prepared.parent.id) &&
          entry.2.any (·.id == batch.tail))
    | _ => true

private def validQueue (q : Queue.QueueData) : Prop :=
  q.cfgFinished = false ∧ q.channels.isEmpty = true ∧ q.eventWaiters.isEmpty = true ∧
  (q.allItems.map Queue.Item.id).Nodup ∧ (q.queues.map Prod.fst).Nodup ∧ (q.jobs.map Queue.Job.id).Nodup ∧
  q.waitRefs.Nodup ∧ q.allItems.all (validItem q) = true ∧ q.jobs.all (validJob q) = true ∧
  q.queues.all (fun entry => (entry.2.drop 1).all (·.phase == .fresh)) = true ∧
  q.openSources none ≤ (Queue.get q.sourceDepth none).getD 0

private instance (q : Queue.QueueData) : Decidable (validQueue q) := by
  unfold validQueue
  infer_instance

private theorem validQueue_post {q : Queue.QueueData} (ok : validQueue q) :
    q.cfgFinished = false ∧ q.StartupWellFormed := by
  obtain ⟨cfg, channels, events, unique, keys, jobIds, waits, allItems, allJobs, tails, depth⟩ := ok
  have hChannels := List.isEmpty_iff.mp channels
  have hEvents := List.isEmpty_iff.mp events
  have itemFact it (member : it ∈ q.allItems) := List.all_eq_true.mp allItems it member
  have jobFact job (member : job ∈ q.jobs) := List.all_eq_true.mp allJobs job member
  refine ⟨cfg, ⟨unique, ?_, ?_, ?_, ?_, ?_, keys, by simp [hChannels], ?_,
    jobIds, ?_, ?_, ?_, ?_, waits, ?_⟩⟩
  · intro item member cmd body
    have valid := itemFact item member
    simp [validItem, body] at valid
    exact valid.2
  · intro _ _ lookup
    simp [hChannels, Queue.get] at lookup
  · intro job member front
    have valid := jobFact job member
    simp only [validJob, Bool.and_eq_true_iff, front, Bool.false_or] at valid
    have found : waitingRef q job.prepared.parent.id = true := valid.1.2.1
    cases h : Queue.itemAt q job.prepared.parent.id with
    | none => simp [waitingRef, h] at found
    | some item =>
      exact ⟨item, rfl, by simpa [waitingRef, h] using found⟩
  · intro key
    have noCbs : q.allItems.countP (Queue.sourceCallbackFor key) = 0 := by
      apply List.countP_eq_zero.mpr
      intro item member
      cases body : item.body with
      | command _ => simp [Queue.sourceCallbackFor, body]
      | callback cb =>
        have valid := itemFact item member
        cases cb <;> simp [validItem, body, Queue.sourceCallbackFor] at valid ⊢
    have covers : q.openSources key ≤ (Queue.get q.sourceDepth key).getD 0 := by
      cases key with
      | none => exact depth
      | some cid =>
        have noJobs : q.jobs.countP (Queue.sourceJobFor (some cid)) = 0 := by
          apply List.countP_eq_zero.mpr
          intro job member
          cases work : job.work <;> simp [Queue.sourceJobFor, work]
          have data := jobFact job member
          simp only [validJob, work, Bool.and_eq_true_iff] at data
          have noClient : job.prepared.client = none := by simpa using data.2.1.2
          simp [noClient]
        simp [Queue.QueueData.openSources, noJobs, noCbs]
    unfold Queue.QueueData.sourceDepthSurplus
    omega
  · intro _ member
    cases hEvents ▸ member
  · intro item member
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (itemFact item member)).1
  · intro job member
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (jobFact job member)).1).1
  · intro job member front
    have data := jobFact job member
    simp only [validJob, Bool.and_eq_true_iff, front, Bool.false_or] at data
    exact data.1.2.2
  · intro entry en item im
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp tails entry en) item im)
  · intro item member fresh
    have valid := itemFact item member
    cases body : item.body with
    | command cmd => exact ⟨cmd, rfl⟩
    | callback cb =>
      cases cb <;> simp [validItem, body, fresh] at valid
  · intro job member batch work
    have s := jobFact job member
    simp only [validJob, work, Bool.and_eq_true_iff, Bool.not_eq_true'] at s
    obtain ⟨entry, member, h⟩ := List.any_eq_true.mp s.2.2
    obtain ⟨parent, parentMember, par⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).1
    obtain ⟨last, lastMember, tail⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    exact ⟨s.2.1.1, entry, member, ⟨parent, parentMember, beq_iff_eq.mp par⟩,
      last, lastMember, beq_iff_eq.mp tail⟩

private def tupleLt : (n : Nat) → (a b : Queue.Tuple n) → Decidable (Queue.TupleLt n a b)
  | 0, _, _ => instDecidableFalse
  | n + 1, (a, as), (b, bs) =>
    letI := tupleLt n as bs
    inferInstanceAs (Decidable (a < b ∨ (a = b ∧ Queue.TupleLt n as bs)))

deriving instance DecidableEq for Queue.ElemKey

private instance (a b : Queue.ElemKey) : Decidable (Queue.ElemLt a b) :=
  tupleLt 7 (Queue.elemTuple a) (Queue.elemTuple b)

private def oneDrop (after before : List Queue.ElemKey) : Bool :=
  before.any fun removed =>
    let rest := before.erase removed
    let added := rest.foldl (fun pool old => pool.erase old) after
    before.isPerm (removed :: rest) && after.isPerm (added ++ rest) &&
      added.all (fun e => decide (Queue.ElemLt e removed))

private theorem oneDrop_lt {after before : List Queue.ElemKey} (h : oneDrop after before = true) :
    Queue.MSetLt Queue.ElemLt after before := by
  obtain ⟨item, _, checked⟩ := List.any_eq_true.mp h
  have parts := Bool.and_eq_true_iff.mp checked
  obtain ⟨old, next⟩ := Bool.and_eq_true_iff.mp parts.1
  have smaller := parts.2
  exact .single ⟨item, _, _, List.isPerm_iff.mp old, List.isPerm_iff.mp next,
    fun e mem => of_decide_eq_true (List.all_eq_true.mp smaller e mem)⟩

private abbrev Rank := Nat × Nat × (List Queue.ElemKey × Nat)

private def rankOk (a b : Rank) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧
    (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧
      (oneDrop a.2.2.1 b.2.2.1 = true ∨ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2))

private instance (a b : Rank) : Decidable (rankOk a b) := by
  unfold rankOk
  infer_instance

private theorem rankOk_lt {a b : Rank} (ok : rankOk a b) : LiveDrainLt a b := by
  obtain ⟨aa, ab, ar⟩ := a
  obtain ⟨ba, bb, br⟩ := b
  rcases ok with smaller | ⟨same, smaller | ⟨same', queue⟩⟩
  · exact Prod.Lex.left _ _ smaller
  · change aa = ba at same
    subst aa
    exact Prod.Lex.right _ (Prod.Lex.left _ _ smaller)
  · change aa = ba at same
    change ab = bb at same'
    subst aa ab
    exact Prod.Lex.right _ (Prod.Lex.right _ (queue.imp oneDrop_lt id))

private def rankOf (q : QueueState) (scan : Queue.Scan) : Rank :=
  liveDrainRank false 0 rank q scan

private def validScan (q : QueueState) (scan : Queue.Scan) : Prop :=
  scan.progressed = false →
    scan.keys = [none] ∨ scan.keys = [] ∧ (Queue.items q.queue none).head?.all (·.phase == .waiting) = true

private instance (q : QueueState) (scan : Queue.Scan) : Decidable (validScan q scan) := by
  unfold validScan
  infer_instance

private def verified (check : Bool) : Nat → QueueState → Queue.Scan → Bool
  | 0, _, _ => false
  | fuel + 1, q, scan =>
    decide (equalServer q.state startFull.state ∧ validQueue q.queue ∧ validScan q scan) &&
      match mixedStep check q scan with
      | .error _ => true
      | .ok (next, scan') =>
        decide (rankOk (rankOf next scan') (rankOf q scan)) && verified check fuel next scan'

private def domain (check : Bool) (q : QueueState) (scan : Queue.Scan) : Prop :=
  ∃ n, verified check n q scan = true

private theorem verified_domain (check : Bool) :
    LiveDrainDomain check false params observations base false 0 rank (domain check) := by
  have shape (q : QueueState) (scan : Queue.Scan) (atQ : domain check q scan) :
      equalServer q.state startFull.state ∧ validQueue q.queue ∧ validScan q scan := by
    obtain ⟨fuel, verifiedRun⟩ := atQ
    cases fuel with
    | zero => cases verifiedRun
    | succ fuel => exact of_decide_eq_true (Bool.and_eq_true_iff.mp verifiedRun).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q scan atQ
    rw [equalServer_eq (shape q scan atQ).1]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      simp [startFull, withHook, emptyFull, Options.options_replace, Options.modifyTree, paneOwners]
  · intro q scan atQ
    exact validQueue_post (shape q scan atQ).2.1
  · intro q scan atQ initial
    have start : (Queue.startScan q.state).keys = [none] := by
      rw [equalServer_eq (shape q scan atQ).1]
      rfl
    rcases (shape q scan atQ).2.2 initial with keys | ⟨keys, idle⟩
    · exact ⟨[], by simp [start, keys], by simp⟩
    · refine ⟨[none], by simp [start, keys], ?_⟩
      intro k mem
      cases List.mem_singleton.mp mem
      exact idle
  · intro q scan next scan' atQ ran
    obtain ⟨fuel, checked⟩ := atQ
    cases fuel with
    | zero => cases checked
    | succ fuel =>
      have tail := (Bool.and_eq_true_iff.mp checked).2
      change (match mixedStep check q scan with | .error _ => true | .ok (s, sc) => _) = true at tail
      change mixedStep check q scan = _ at ran
      rw [ran] at tail
      obtain ⟨smaller, later⟩ := Bool.and_eq_true_iff.mp tail
      exact ⟨⟨fuel, later⟩, rankOk_lt (of_decide_eq_true smaller)⟩

private theorem mixed_domain (check : Bool) : domain check mixed (Queue.startScan mixed.state) := by
  refine ⟨24, ?_⟩
  cases check <;> decide +kernel

theorem case_executable_mixed_startup_terminates :
    (∀ check, ∃ fuel, (drainCommandsWithCheck check params observations base fuel mixed
        (Queue.startScan mixed.state)).Terminal
      (fun q => Server.WellFormed q.state ∧ Queue.TermQueuePost false q)) ∧
    (∃ fuel, (drainCommands params observations base fuel mixed (Queue.startScan mixed.state)).Terminal
      (fun q => Server.WellFormed q.state ∧ Queue.TermQueuePost false q)) :=
  ⟨fun check => drainCommandsWithCheck_terminates check false params observations base false 0 rank (domain check)
      (verified_domain check) mixed _ (mixed_domain check),
    drainCommands_terminates_with_outside false params observations base false 0 rank (domain true)
      (verified_domain true) mixed _ (mixed_domain true)⟩

private def envHas (q : Queue.QueueData) (name : String) : Bool :=
  (Env.environ_find q.environment.global (Env.CStringBytes.ofBytes (bytes name))).isSome

private def observedMix (result : QueueResult) : Bool :=
  match result with
  | .done q => !q.queue.cfgFinished && q.queue.jobs.isEmpty &&
      (Queue.get q.queue.sourceDepth none).getD 0 == 2 &&
      envHas q.queue "MIX_COMMAND" && envHas q.queue "MIX_HOOK" && envHas q.queue "MIX_NESTED"
  | _ => false

theorem case_executable_mixed_startup_effects :
    observedMix (drainCommandsWithCheck false params observations base 24 mixed (Queue.startScan mixed.state)) = true ∧
    observedMix (drainCommands params observations base 24 mixed (Queue.startScan mixed.state)) = true := by
  decide +kernel

private def missing : Queue.Params := queueParams params {} emptyFull

private def unsupportedCmd : Queue.Command :=
  { argv := [bytes "capture-pane"], group := 0, line := 1 }

private def unsupportedItem : Queue.Item := ⟨0, .command unsupportedCmd, 0, none, .fresh⟩

private def unsupportedPrep : Queue.Prepared := ⟨none, none, {}, unsupportedItem, unsupportedCmd⟩

private def declined (result : Option (Step × Queue.QueueData)) : Bool :=
  result.any (fun (step, _) => match step.status with | .outside _ => true | _ => false)

theorem case_executable_delegate_declines :
    declined (queueDelegate params {} emptyFull.keys emptyFull.state {} unsupportedPrep {}) = true ∧
    declined (queueDelegateWithCheck false params {} emptyFull.keys emptyFull.state {} unsupportedPrep {}) = true := by
  decide +kernel

private def ambiguousJobs : QueueState :=
  let start := queued emptyFull
  { start with queue := { start.queue with
    cfgFinished := false, nextId := 3
    jobs := [⟨1, unsupportedPrep, true, .shell (bytes "one") (.exited 0 [])⟩,
      ⟨2, unsupportedPrep, true, .shell (bytes "two") (.exited 0 [])⟩] } }

theorem case_executable_chooser_declines :
    (match drainCommands params {} missing 1 ambiguousJobs (Queue.startScan ambiguousJobs.state) with
      | .outside reason => reason == bytes "asynchronous completion order unavailable"
      | _ => false) = true := by
  decide +kernel

theorem case_executable_observations_partial :
    missing.cwd emptyFull.state none = none ∧
    missing.shell (bytes "echo unobserved") = none ∧
    missing.shellSignal (bytes "echo unobserved") = none ∧
    missing.expand missing.given emptyFull.state {} {} {}
      [(bytes "hook_event", bytes "@mix")] (bytes "#{hook_client}") = none ∧
    queueEventFilter params emptyFull.keys emptyFull.state {} none
      [(bytes "event", bytes "@mix")] (bytes "#{client}") = none ∧
    Queue.readSource missing emptyFull.state none (bytes "-") = none := by
  decide +kernel

private def nonAsciiInputs : QueueInputs := { files := [(bytes "/é", bytes "")] }

theorem case_executable_glob_totality_ascii_domain :
    let tree := (queueParams params nonAsciiInputs emptyFull).sourceTree.getD {}
    tree.classify.isSome = false ∧
      tree.files.all (fun f => f.1.all (· < 128)) = false := by
  decide +kernel

private def malformedTarget : State :=
  { workedState with windows := [{ workedWindow with panes := [], tiledZOrder := none, tiledOrderValid := by simp }] }

theorem case_executable_resolution_can_be_fatal :
    resolveTarget missing.given malformedTarget { client := some 0 } none .pane {} = .fatal := by
  decide +kernel

private def brokenText : Bytes := bytes "no-such-queue-command"

private def brokenHook : Bytes := bytes "after-new-window"

private def brokenFull : Full := withHook emptyFull brokenHook brokenText

theorem case_executable_hook_typing_requires_input :
    ¬ Queue.HooksWellTyped (· = brokenFull.state)
      (queueParams params { build := Witness.fastBuilder 24 } brokenFull) [] := by
  intro typed
  let entry : Options.Entry := ⟨brokenHook, .array [(.index 0, .command brokenText)]⟩
  have found : Queue.hookOption brokenFull.state {} brokenHook = some (.globalSession, entry) := by
    dsimp only [entry]
    decide +kernel
  have member : (Options.Key.index 0, Options.Scalar.command brokenText) ∈ Options.options_array_items entry :=
    List.mem_cons_self ..
  obtain ⟨idx, text, pair, known | known⟩ := (typed _ rfl {} brokenHook .globalSession entry found).1 _ member
  · change false = true at known
    cases known
  · have eq : text = brokenText := (Options.Scalar.command.inj (Prod.mk.inj pair).2).symm
    subst text
    have outcome := known {} {} {}
    have failed :
        (Queue.parseInto (queueParams params { build := Witness.fastBuilder 24 } brokenFull)
          { (queueParams params { build := Witness.fastBuilder 24 } brokenFull).parseContext brokenFull.state {} {} with
            flags := { oneGroup := true, noAlias := true, parseOnly := true } } {} false brokenText).2.1.isOk = false := by
      decide +kernel
    rw [failed] at outcome
    cases outcome

private def cycleFull : Full :=
  withHook emptyFull (bytes "@loop") (bytes "set-hook -R @loop")

private def cycleStart : QueueState :=
  let q := queued cycleFull
  { q with queue := { q.queue with
    cfgFinished := false
    queues := [(none, [⟨0, .command (Queue.setHookRCmd (bytes "@loop")), 0, none, .fresh⟩])]
    contexts := [(0, {})], nextId := 1 } }

theorem case_executable_loop_exhausts_fuel :
    cycleStart.queue.StartupWellFormed ∧
    let inputs : QueueInputs := { build := Witness.fastBuilder 24 }
    let p := queueParams params inputs cycleFull
    (match drainCommands params inputs p 12 cycleStart (Queue.startScan cycleStart.state) with
      | .exhausted => true
      | _ => false) = true := by
  exact ⟨(validQueue_post (show validQueue cycleStart.queue by decide +kernel)).2, by decide +kernel⟩

private def sourceOnly : Queue.QState :=
  ⟨emptyFull.state, { cfgFinished := false, queues := [(none, [source])], contexts := [(0, {})], nextId := 4 }⟩

theorem case_executable_source_only_termination :
    ∃ fuel, Queue.StartupSourceTerminal sourceOnly.state
      (Queue.drain missing fuel sourceOnly (Queue.startScan sourceOnly.state)) := by
  apply Queue.drain_startup_sources_terminate_with_outside (p := missing) sourceOnly
  · refine ⟨rfl, rfl, ?_, fun _ h => by cases h⟩
    intro item member
    simp [sourceOnly, Queue.QueueData.allItems] at member
    subst item
    exact Queue.selfSourceCmd_nameStr _
  · intro cmd named
    have h : String.fromUTF8! ⟨cmd.name.toArray⟩ = "source-file" := named
    change (queueMetadata cmd.name).afterHook = false
    unfold queueMetadata
    split <;> simp [Queue.pinnedMetadata, h]
  · intro target
    rcases target with ⟨session, link, window, pane, idx⟩
    cases session <;> cases window <;> cases pane <;>
      simp [Queue.hookOption, sourceOnly, emptyFull, Options.get, Options.chain, Options.parent, Options.paneRecord,
        Options.options_get_only, Options.options_entries, Options.nodeTree, Options.lookupEntries]
  · intro data scan job selected batch path rest work files text allowed read
    change Queue.readSource missing emptyFull.state job.prepared.client path = _ at read
    by_cases dash : (path == bytes "-") = true <;>
      simp [Queue.readSource, missing, queueParams, sourceTreeOf, Queue.get, Queue.SourceTree.read, dash,
        Except.mapError] at read

private def sourceWithoutCwdItem : Queue.Item :=
  ⟨0, .command (Queue.selfSourceCmd (bytes "relative")), 0, none, .fresh⟩

private def sourceWithoutCwd : QueueState :=
  let start := queued emptyFull
  { start with queue := { start.queue with
    cfgFinished := false
    queues := [(none, [sourceWithoutCwdItem])]
    contexts := [(0, {})]
    nextId := 1 } }

theorem case_live_source_only_termination :
    ∀ check, let p := queueParams params {} (noteState sourceWithoutCwd)
    ∃ fuel, (drainCommandsWithCheck check params {} p fuel sourceWithoutCwd
      (Queue.startScan sourceWithoutCwd.state)).StartupSourceTerminal sourceWithoutCwd.state := by
  intro check
  apply drainCommands_startup_sources_terminate_with_outside
  · refine ⟨rfl, rfl, ?_, fun _ h => by cases h⟩
    intro item member
    simp [sourceWithoutCwd, Queue.QueueData.allItems] at member
    subst item
    exact Queue.selfSourceCmd_nameStr _
  · intro target
    rcases target with ⟨session, link, window, pane, idx⟩
    cases session <;> cases window <;> cases pane <;>
      simp [Queue.hookOption, sourceWithoutCwd, queued, emptyFull, Options.get, Options.chain,
        Options.parent, Options.paneRecord, Options.options_get_only, Options.options_entries,
        Options.nodeTree, Options.lookupEntries]
  · let p := queueParams params {} (noteState sourceWithoutCwd)
    let scan := Queue.startScan sourceWithoutCwd.state
    have stops : (match advanceQueueWithCheck check params {} p sourceWithoutCwd
        (Queue.action p sourceWithoutCwd.queue scan) scan with
        | .error (.outside _) => true
        | _ => false) = true := by
      cases check <;> decide +kernel
    change ∀ (q : QueueState) (current : Queue.Scan),
      LiveSourceReach check params {} p sourceWithoutCwd q current →
      Queue.SourceReadBodies (liveQueueParamsWithCheck check params {} p q)
        q.state q.queue current Queue.StartupSourceBody
    intro q current reach
    have onlyStart (q : QueueState) (current : Queue.Scan)
        (reach : LiveSourceReach check params {} p sourceWithoutCwd q current) :
        q = sourceWithoutCwd ∧ current = scan := by
      induction reach with
      | start => exact ⟨rfl, rfl⟩
      | next _ ran ih =>
        obtain ⟨rfl, rfl⟩ := ih
        rw [ran] at stops
        cases stops
    obtain ⟨rfl, _⟩ := onlyStart q current reach
    intro job selected batch path rest work files value allowed read
    change Queue.readSource missing emptyFull.state job.prepared.client path = _ at read
    by_cases dash : (path == bytes "-") = true <;>
      simp [Queue.readSource, missing, queueParams, sourceTreeOf, Queue.get, Queue.SourceTree.read, dash,
        Except.mapError] at read

private def startupReadPath : Bytes := bytes "/outer"

private def startupReadText : Bytes := bytes "source-file /inner"

private def startupReadInputs : QueueInputs :=
  { build := observations.build
    files := [(startupReadPath, startupReadText), (bytes "/inner", []),
      (bytes "/unused.conf", bytes "set-option -g status off\n")] }

private def startupReadStart : QueueState :=
  let item := { sourceWithoutCwdItem with body := .command (Queue.selfSourceCmd startupReadPath) }
  { sourceWithoutCwd with queue := { sourceWithoutCwd.queue with queues := [(none, [item])] } }

private def startupReadObserved (check : Bool) : Bool := Id.run do
  let q := startupReadStart
  let p := queueParams params startupReadInputs (noteState q)
  let scan := Queue.startScan q.state
  let .ok (waiting, nextScan) := advanceQueueWithCheck check params startupReadInputs p q
    (Queue.action p q.queue scan) scan | return false
  let .complete job := Queue.action p waiting.queue nextScan | return false
  let .source batch := job.work | return false
  let [path] := batch.files | return false
  let live := liveQueueParamsWithCheck check params startupReadInputs p waiting
  let some (.ok contents) := Queue.readSource live waiting.state job.prepared.client path
    | return false
  let .ok (loaded, _) := advanceQueueWithCheck check params startupReadInputs p waiting
    (.complete job) nextScan | return false
  return path == startupReadPath && contents == startupReadText && loaded.queue.jobs.isEmpty &&
    loaded.queue.allItems.any (fun item =>
      match item.body with
      | .command cmd => cmd.argv == [bytes "source-file", bytes "/inner"]
      | _ => false)

theorem case_live_startup_source_reads_and_finishes (check : Bool) :
    let p := queueParams params startupReadInputs (noteState startupReadStart)
    startupReadObserved check = true ∧
      (match drainCommandsWithCheck check params startupReadInputs p 12 startupReadStart
        (Queue.startScan startupReadStart.state) with
      | .done final => final.queue.jobs.isEmpty && final.queue.allItems.isEmpty &&
          Queue.get final.queue.sourceDepth none == some 2 && final.queue.causes.isEmpty
      | _ => false) = true := by
  cases check <;> constructor <;> decide +kernel

end Tmuxspec.Server.Exec
