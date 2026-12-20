import Tmuxspec.Server.QueueWaitThm

namespace Tmuxspec.Server.Queue

open Parse (bytes)

set_option maxHeartbeats 8000000

structure Firing where
  key : Option Nat
  item : Item
  before : QState
  output : List Output

def Firing.identity (firing : Firing) : Option Nat × Nat :=
  (firing.key, firing.item.id)

def observeFiring (key : Option Nat) (item : Item) (before after : QState) : Firing :=
  ⟨key, item, before, after.queue.output.drop before.queue.output.length⟩

def fireTrace (p : Params) : Nat → QState → Scan → List Firing
  | 0, _, _ => []
  | fuel + 1, q, scan =>
    let act := action p q.queue scan
    match advance p q act scan with
    | .error _ => []
    | .ok (next, nextScan) =>
      let trace := fireTrace p fuel next nextScan
      match act with
      | .fire key item _ => observeFiring key item q next :: trace
      | _ => trace

def followupOutput (p : Params) (s : QState) (key : Option Nat) (item : Item)
    (lines : List Bytes) : List Output :=
  let guards := sigGuardOutput p s.state s.queue key item
  let destination := (clientAt s.state key).bind (printStream s.state)
  guards.take 1 ++ destination.toList.flatMap (fun stream => lines.map (Output.mk key stream)) ++ guards.drop 1

def LocalFollowup (p : Params) (clients : List Client) (key : Option Nat) (item : Item)
    (lines : List Bytes) : Prop :=
  (∃ cmd, item.body = .command cmd) ∧ item.phase = .fresh ∧
    ∀ (s : QState) (tail : List Item), s.state.clients = clients →
      items s.queue key = item :: tail →
      ∃ next, fireItem p s.state s.queue key item = .ok next ∧
        next.state.clients = clients ∧ next.queue.jobs = s.queue.jobs ∧
        (∀ k, items next.queue k = if k = key then tail else items s.queue k) ∧
        next.queue.output = s.queue.output ++ followupOutput p s key item lines

structure FollowupDelegate (p : Params) (s : QState) (client : Nat)
    (item : Item) (cmd : Command) (prep : Prepared) (line : Bytes) : Prop where
  ready : ReadyCommand p s (some client) item cmd prep
  chosen : plan p s.state (begun p s item) prep = .ok .delegate
  ran : delegated p s.state (begun p s item) prep
    (invocationFor p s.state (begun p s item) item) =
    some ({ state := s.state, lines := [line] }, begun p s item)

theorem FollowupDelegate.fires {p : Params} {s : QState} {client : Nat}
    {item : Item} {cmd : Command} {prep : Prepared} {line : Bytes}
    (literal : p.literalCaller = false) (run : FollowupDelegate p s client item cmd prep line) :
    fireItem p s.state s.queue (some client) item =
      (finish p s.state
        (recordStep (begun p s item) s.state prep { state := s.state, lines := [line] })
        (some client) prep (p.metadata cmd.name) .normal).map (QState.mk s.state) := by
  rw [run.ready.fires run.chosen]
  have took : takeCommandDone p (begun p s item) (some client) = (begun p s item, none) := by
    simp [takeCommandDone]
  unfold enact runDelegated
  rw [took]
  simp only [run.ran, Option.elim_none]
  unfold finishDelegated
  simp [literal, delegatedEvents, splitWaitPane, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]
  all_goals split <;> rfl

theorem localFollowup_of_delegate (p : Params) (clients : List Client) (client : Nat)
    (item : Item) (cmd : Command) (line : Bytes) (receiver : Client)
    (literal : p.literalCaller = false) (noHook : (p.metadata cmd.name).afterHook = false)
    (body : item.body = .command cmd) (fresh : item.phase = .fresh)
    (owner : item.client = some client) (nonControl : receiver.control = false)
    (live : clients[client]? = some receiver)
    (delegate : ∀ (s : QState), s.state.clients = clients →
      ∃ prep, prep.client = some client ∧ FollowupDelegate p s client item cmd prep line) :
    LocalFollowup p clients (some client) item [line] := by
  refine ⟨⟨cmd, body⟩, fresh, ?_⟩
  intro s tail sameClients head
  obtain ⟨prep, toClient, delegated⟩ := delegate s sameClients
  have atClient : clientAt s.state (some client) = some receiver := by
    simpa [clientAt, sameClients] using live
  have noGuard (data : QueueData) (kind : String) (marked : Bool) :
      guard p s.state data (some client) kind marked = data := by
    simp [guard, atClient, nonControl]
  have start : begun p s item = numbered s.queue := by
    simp only [begun, owner, noGuard]
  let printed := print s.state (numbered s.queue) (some client) line
  have printedFields : printed.queues = s.queue.queues ∧ printed.jobs = s.queue.jobs ∧
      printed.output = s.queue.output ++ followupOutput p s (some client) item [line] := by
    unfold printed print
    simp only [atClient, Option.bind_some]
    by_cases caller : s.queue.caller = some client <;>
      cases capture : s.queue.capture <;> cases stream : printStream s.state receiver <;>
      simp [numbered, reply, caller, eq_comm (a := some client), capture, stream, emit,
        followupOutput, sigGuardOutput, waitGuardOutput, atClient, nonControl]
  obtain ⟨queues, jobs, output⟩ := printedFields
  have printedHead : items printed (some client) = item :: tail := by
    simpa only [items, queues] using head
  let next : QState := ⟨s.state, setItems printed (some client) tail⟩
  refine ⟨next, ?_, sameClients, jobs, ?_, output⟩
  · rw [delegated.fires literal]
    have recorded : recordStep (begun p s item) s.state prep
        { state := s.state, lines := [line] } = printed := by
      change print s.state (begun p s item) prep.client line = printed
      rw [start, toClient]
    rw [recorded]
    have finished : finish p s.state printed (some client) prep (p.metadata cmd.name) .normal =
        .ok next.queue := by
      have clientEq : prep.parent.client = some client := by rw [delegated.ready.parent, owner]
      simp [finish, applyHooks, noHook, clientEq, noGuard, printedHead, next,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [finished]
    rfl
  · intro k
    by_cases same : k = some client
    · subst k
      simp [next, items, setItems, get_put_same]
    · simp [next, items, setItems, get_put_diff _ _ _ _ (Ne.symm same), same, queues]

def wokenQueue (q : QueueData) (ch : Channel) (sigKey key : Option Nat) : List Item :=
  if key = sigKey then []
  else
    match items q key with
    | [] => []
    | w :: tail => if ch.waiters.contains w.id then { w with phase := .continued } :: tail else []

def WokenFollowups (p : Params) (q : QState) (ch : Channel) (sigKey : Option Nat)
    (lines : Item → List Bytes) : Prop :=
  ∀ key w tail, key ≠ sigKey → items q.queue key = w :: tail →
    ch.waiters.contains w.id = true → ∀ item ∈ tail,
      ch.waiters.contains item.id = false ∧ LocalFollowup p q.state.clients key item (lines item)

def Firing.FollowupOutput (p : Params) (lines : Item → List Bytes) (firing : Firing) : Prop :=
  firing.output = if firing.item.phase = .continued then []
    else followupOutput p firing.before firing.key firing.item (lines firing.item)

structure SignalDrainInputs (p : Params) (q : QState) (sigKey : Option Nat)
    (sig : Item) (sigCmd : Command) (sigPrep : Prepared)
    (name : Bytes) (ch : Channel) (lines : Item → List Bytes) : Prop where
  head : SignalHead p q sigKey sig sigCmd sigPrep name ch
  noUnscannedQueue : ∀ k, k ∉ (startScan q.state).keys → items q.queue k = []
  followups : WokenFollowups p q ch sigKey lines
  fuel : let split := scanSplitAfter q.state.clients.length sigKey
    3 + ((split.2 ++ split.1).flatMap (wokenQueue q.queue ch sigKey)).length ≤ p.fuel

theorem wait_for_signal_order_from_heads (p : Params) (q : QState) (sigKey : Option Nat)
    (sig : Item) (sigCmd : Command) (sigPrep : Prepared)
    (name : Bytes) (ch : Channel) (lines : Item → List Bytes)
    (heads : SignalDrainInputs p q sigKey sig sigCmd sigPrep name ch lines) :
    let split := scanSplitAfter q.state.clients.length sigKey
    let work := wokenQueue q.queue ch sigKey
    ∃ final trace,
      action p q.queue (startScan q.state) = .fire sigKey sig (sigKey :: split.2) ∧
      run p q = stopped final ∧
      fireTrace p p.fuel q (startScan q.state) =
        observeFiring sigKey sig q (signalAfter p q sigKey sig sigPrep name ch) :: trace ∧
      trace.map Firing.identity = (split.2 ++ split.1).flatMap (fun k => (work k).map (fun it => (k, it.id))) ∧
      (∀ f ∈ trace, f.FollowupOutput p lines) ∧
      final.queue.output = q.queue.output ++ sigGuardOutput p q.state q.queue sigKey sig ++
        trace.flatMap Firing.output ∧
      (∀ k, (items final.queue k).head?.all (·.phase == .waiting) = true) := by
  dsimp only
  have hSigKey := heads.head.validKey
  have hIdleOthers := heads.head.idleOthers
  have hOutOfScan := heads.noUnscannedQueue
  have sigReady := heads.head.ready
  have followups := heads.followups
  have fuel := heads.fuel
  let split := scanSplitAfter q.state.clients.length sigKey
  let qAfterSig := signalAfter p q sigKey sig sigPrep name ch
  have hStartEq : (startScan q.state).keys = split.1 ++ sigKey :: split.2 :=
    (startScan_keys_eq_range q.state).trans (scanSplitAfter_eq q.state.clients.length sigKey hSigKey)
  have hStartNd : (split.1 ++ sigKey :: split.2).Nodup := hStartEq ▸ startScan_keys_nodup_range q.state
  have hSplitNd := List.nodup_append.mp hStartNd
  have hBeforeNd : split.1.Nodup := hSplitNd.1
  have hSigAfterNd := List.nodup_cons.mp hSplitNd.2.1
  have hSigNotAfter : sigKey ∉ split.2 := hSigAfterNd.1
  have hAfterNd : split.2.Nodup := hSigAfterNd.2
  have hDisjBeforeAfter : ∀ k ∈ split.1, k ∉ split.2 :=
    fun k hk hIn => hSplitNd.2.2 k hk k (List.mem_cons_of_mem sigKey hIn) rfl
  obtain ⟨hActSig, hFireSig, hAfterSigItemsSig, hAfterSigItemsOther, hNoSig, hQAfterSigJobs,
    hQAfterSigOut⟩ := signal_step_from_heads p q sigKey sig sigCmd sigPrep name ch heads.head
  change action p q.queue (startScan q.state) = .fire sigKey sig (sigKey :: split.2) at hActSig
  change fireItem p q.state q.queue sigKey sig = .ok qAfterSig at hFireSig
  change items qAfterSig.queue sigKey = [] at hAfterSigItemsSig
  change itemAt qAfterSig.queue sig.id = none at hNoSig
  change qAfterSig.queue.output = q.queue.output ++ sigGuardOutput p q.state q.queue sigKey sig at hQAfterSigOut
  let work := wokenQueue q.queue ch sigKey
  have setAt (s : QueueData) (key : Option Nat) (tail : List Item) (k : Option Nat) :
      items (setItems s key tail) k = if k = key then tail else items s k := by
    by_cases same : k = key
    · subst k
      simp [items, setItems, get_put_same]
    · simp [items, setItems, get_put_diff _ _ _ _ (Ne.symm same), same]
  have skip (s : QState) (fuel : Nat) (k : Option Nat) (ks : List (Option Nat)) (prog : Bool)
      (idle : (items s.queue k).head?.all (·.phase == .waiting) = true) :
      fireTrace p fuel s ⟨k :: ks, prog⟩ = fireTrace p fuel s ⟨ks, prog⟩ := by
    have act : action p s.queue ⟨k :: ks, prog⟩ = action p s.queue ⟨ks, prog⟩ := by
      unfold action
      simp only [List.dropWhile_cons, not_ready_of_idle idle, ↓reduceIte]
    have adv (a : Action) : advance p s a ⟨k :: ks, prog⟩ = advance p s a ⟨ks, prog⟩ := by
      cases a <;> rfl
    cases fuel <;> simp only [fireTrace, act, adv]
  have consume (key : Option Nat) (pending : List Item) :
      (∀ it ∈ pending, it.phase = .continued ∨ LocalFollowup p q.state.clients key it (lines it)) →
      ∀ (s : QState) (prog : Bool), s.state.clients = q.state.clients → items s.queue key = pending →
      ∃ next nextProg trace,
        (∀ n ks, drain p (n + pending.length) s ⟨key :: ks, prog⟩ =
          drain p n next ⟨ks, nextProg⟩ ∧
          fireTrace p (n + pending.length) s ⟨key :: ks, prog⟩ =
            trace ++ fireTrace p n next ⟨ks, nextProg⟩) ∧
        next.state.clients = q.state.clients ∧ next.queue.jobs = s.queue.jobs ∧
        (∀ k, items next.queue k = if k = key then [] else items s.queue k) ∧
        trace.map Firing.identity = pending.map (fun item => (key, item.id)) ∧
        (∀ f ∈ trace, f.FollowupOutput p lines) ∧
        next.queue.output = s.queue.output ++ trace.flatMap Firing.output ∧
        (prog = true → nextProg = true) := by
    induction pending with
    | nil =>
      intro _ s prog clients empty
      have idle : (items s.queue key).head?.all (·.phase == .waiting) = true := by simp [empty]
      refine ⟨s, prog, [], ?_, clients, rfl, ?_, rfl, by simp, by simp, id⟩
      · intro n ks
        simpa using And.intro (drain_skip_head p n s key ks prog idle) (skip s n key ks prog idle)
      · intro k
        by_cases same : k = key <;> simp [same, empty]
    | cons item tail ih =>
      intro all s prog clients atKey
      have step : ∃ next, fireItem p s.state s.queue key item = .ok next ∧
          next.state.clients = q.state.clients ∧ next.queue.jobs = s.queue.jobs ∧
          (∀ k, items next.queue k = if k = key then tail else items s.queue k) ∧
          next.queue.output = s.queue.output ++
            (if item.phase = .continued then [] else followupOutput p s key item (lines item)) ∧
          item.phase ≠ .waiting := by
        rcases all item (List.mem_cons_self ..) with continued | ordinary
        · refine ⟨⟨s.state, setItems s.queue key tail⟩, by simp [fireItem, continued, atKey],
            clients, rfl, setAt _ _ _, by simp [continued, setItems], by simp [continued]⟩
        · obtain ⟨next, fired, cs, js, ks, out⟩ := ordinary.2.2 s tail clients atKey
          exact ⟨next, fired, cs, js, ks, by simpa [ordinary.2.1] using out, by simp [ordinary.2.1]⟩
      obtain ⟨mid, fired, midClients, midJobs, midQueues, midOutput, runnable⟩ := step
      let midProg := prog || (item.phase == .fresh && !((itemAt mid.queue item.id).any (·.phase == .waiting)))
      let event := observeFiring key item s mid
      have eventOutput : event.FollowupOutput p lines := by
        simp [Firing.FollowupOutput, event, observeFiring, midOutput]
      obtain ⟨next, nextProg, trace, runTail, cs, js, ks, ran, output, out, progress⟩ :=
        ih (fun it member => all it (List.mem_cons_of_mem item member)) mid midProg midClients
          (by simp [midQueues key])
      refine ⟨next, nextProg, event :: trace, ?_, cs, js.trans midJobs, ?_, ?_, ?_, ?_, ?_⟩
      · intro n rest
        have act : action p s.queue ⟨key :: rest, prog⟩ = .fire key item (key :: rest) := by
          unfold action
          simp [atKey, runnable]
        have adv : advance p s (action p s.queue ⟨key :: rest, prog⟩) ⟨key :: rest, prog⟩ =
            .ok (mid, ⟨key :: rest, midProg⟩) := by rw [act]; simp [advance, fired, midProg]
        refine ⟨?_, ?_⟩
        · simpa only [List.length_cons, ← Nat.add_assoc, drain, adv] using (runTail n rest).1
        · simp only [List.length_cons, ← Nat.add_assoc, fireTrace, adv]
          rw [act]
          exact congrArg (event :: ·) (runTail n rest).2
      · intro k
        rw [ks k]
        by_cases same : k = key <;> simp [midQueues k, same]
      · simp [event, observeFiring, Firing.identity, ran]
      · intro f member
        rcases List.mem_cons.mp member with rfl | member
        · exact eventOutput
        · exact output f member
      · rw [out, midOutput, List.flatMap_cons, List.append_assoc, eventOutput]
        rfl
      · intro start
        exact progress (by simp [midProg, start])
  have scanKeys (ks : List (Option Nat)) :
      ks.Nodup →
      ∀ s prog, s.state.clients = q.state.clients →
      (∀ k ∈ ks, if work k = [] then (items s.queue k).head?.all (·.phase == .waiting) = true
        else items s.queue k = work k) →
      ∃ next nextProg trace,
        (∀ n rem, drain p (n + (ks.flatMap work).length) s ⟨ks ++ rem, prog⟩ =
          drain p n next ⟨rem, nextProg⟩ ∧
          fireTrace p (n + (ks.flatMap work).length) s ⟨ks ++ rem, prog⟩ =
            trace ++ fireTrace p n next ⟨rem, nextProg⟩) ∧
        next.state.clients = q.state.clients ∧ next.queue.jobs = s.queue.jobs ∧
        (∀ k ∈ ks, (items next.queue k).head?.all (·.phase == .waiting) = true) ∧
        (∀ k ∉ ks, items next.queue k = items s.queue k) ∧
        trace.map Firing.identity = ks.flatMap (fun k => (work k).map (fun it => (k, it.id))) ∧
        (∀ f ∈ trace, f.FollowupOutput p lines) ∧
        next.queue.output = s.queue.output ++ trace.flatMap Firing.output ∧
        (prog = true → nextProg = true) := by
    induction ks with
    | nil =>
      intro _ s prog clients _
      exact ⟨s, prog, [], by simp, clients, rfl, by simp, by simp, rfl, by simp, by simp, id⟩
    | cons key keys ih =>
      intro nodup s prog clients all
      obtain ⟨distinct, restNodup⟩ := List.nodup_cons.mp nodup
      have allTail k (member : k ∈ keys) := all k (List.mem_cons_of_mem key member)
      have head := all key (List.mem_cons_self ..)
      by_cases empty : work key = []
      · have idle : (items s.queue key).head?.all (·.phase == .waiting) = true := by simpa [empty] using head
        obtain ⟨next, nextProg, trace, runs, cs, js, done, other, ran, output, out, progress⟩ :=
          ih restNodup s prog clients allTail
        refine ⟨next, nextProg, trace, ?_, cs, js, ?_, ?_, by simpa [empty] using ran, output, out, progress⟩
        · intro n rem
          simp only [List.flatMap_cons, empty, List.nil_append, List.cons_append]
          rw [drain_skip_head p _ _ _ _ _ idle, skip s _ key _ prog idle]
          exact runs n rem
        · intro k member
          rcases List.mem_cons.mp member with rfl | member
          · rw [other _ distinct]; exact idle
          · exact done k member
        · intro k notMem
          exact other k (fun member => notMem (List.mem_cons_of_mem key member))
      · have valid : ∀ it ∈ work key, it.phase = .continued ∨ LocalFollowup p q.state.clients key it (lines it) := by
          intro it member
          have diff : key ≠ sigKey := by intro eq; simp [work, wokenQueue, eq] at empty
          cases atStart : items q.queue key with
          | nil => simp [work, wokenQueue, diff, atStart] at empty
          | cons w tail =>
            cases wakes : ch.waiters.contains w.id with
            | false =>
              have notMem : w.id ∉ ch.waiters := by simpa using wakes
              simp [work, wokenQueue, diff, atStart, notMem] at empty
            | true =>
              have mem : w.id ∈ ch.waiters := by simpa using wakes
              have inQueue : it ∈ { w with phase := .continued } :: tail := by
                simpa [work, wokenQueue, diff, atStart, mem] using member
              rcases List.mem_cons.mp inQueue with rfl | inTail
              · exact Or.inl rfl
              · exact Or.inr (followups key w tail diff atStart wakes it inTail).2
        have atKey : items s.queue key = work key := by simpa [empty] using head
        obtain ⟨mid, midProg, first, firstRuns, midCs, midJs, midKs, firstRan, firstOutput, midOut, midProgress⟩ :=
          consume key (work key) valid s prog clients atKey
        have thenTail k (member : k ∈ keys) :
            if work k = [] then (items mid.queue k).head?.all (·.phase == .waiting) = true
            else items mid.queue k = work k := by
          have diff : k ≠ key := fun eq => distinct (eq ▸ member)
          simpa [midKs k, diff] using allTail k member
        obtain ⟨next, nextProg, trace, runs, cs, js, done, other, ran, output, out, progress⟩ :=
          ih restNodup mid midProg midCs thenTail
        refine ⟨next, nextProg, first ++ trace, ?_, cs, js.trans midJs, ?_, ?_, ?_, ?_, ?_,
          fun h => progress (midProgress h)⟩
        · intro n rem
          simp only [List.flatMap_cons, List.length_append, List.cons_append]
          have lengths : n + ((work key).length + (keys.flatMap work).length) =
              (n + (keys.flatMap work).length) + (work key).length := by omega
          rw [lengths, (firstRuns _ _).1, (firstRuns _ _).2, (runs n rem).1, (runs n rem).2, List.append_assoc]
          exact ⟨rfl, rfl⟩
        · intro k member
          rcases List.mem_cons.mp member with rfl | member
          · simp [other _ distinct, midKs]
          · exact done k member
        · intro k notMem
          have diff : k ≠ key := fun eq => notMem (eq ▸ List.mem_cons_self ..)
          rw [other k (fun member => notMem (List.mem_cons_of_mem key member))]
          simp [midKs k, diff]
        · simp [firstRan, ran]
        · intro f member
          exact (List.mem_append.mp member).elim (firstOutput f) (output f)
        · simp [out, midOut, List.append_assoc]
  have sigQueues k :
      if work k = [] then (items qAfterSig.queue k).head?.all (·.phase == .waiting) = true
      else items qAfterSig.queue k = work k := by
    by_cases same : k = sigKey
    · subst k
      simp [work, wokenQueue, hAfterSigItemsSig]
    · have idle := hIdleOthers k same
      rw [hAfterSigItemsOther k same]
      cases h : items q.queue k with
      | nil => simp [work, wokenQueue, same, h]
      | cons w tail =>
        cases wakes : ch.waiters.contains w.id with
        | false =>
          have notMem : w.id ∉ ch.waiters := by simpa using wakes
          simpa [work, wokenQueue, same, h, notMem] using idle
        | true =>
          have mem : w.id ∈ ch.waiters := by simpa using wakes
          have unchanged : (tail.map (fun it =>
              if ch.waiters.contains it.id then { it with phase := .continued } else it)) = tail := by
            calc
              _ = tail.map id := by
                apply List.map_congr_left
                intro it member
                simp only [(followups k w tail same h wakes it member).1, Bool.false_eq_true, ↓reduceIte, id_eq]
              _ = tail := List.map_id _
          simp only [work, wokenQueue, same, ↓reduceIte, h, List.map_cons, wakes,
            unchanged, List.cons_ne_nil]
  obtain ⟨mid, midProg, after, firstRuns, midCs, midJs, midIdle, midOther, afterRan, afterPrints, midOut,
    midProgress⟩ := scanKeys split.2 hAfterNd qAfterSig true rfl (fun k _ => sigQueues k)
  have midTrue : midProg = true := midProgress rfl
  subst midProg
  have stillBefore k (member : k ∈ split.1) :
      if work k = [] then (items mid.queue k).head?.all (·.phase == .waiting) = true
      else items mid.queue k = work k := by
    rw [midOther k (hDisjBeforeAfter k member)]
    exact sigQueues k
  obtain ⟨final, finalProg, before, secondRuns, finalCs, finalJs, finalIdleBefore, finalOther, beforeRan,
    beforePrints, finalOut, _⟩ := scanKeys split.1 hBeforeNd mid false midCs stillBefore
  have startEq (s : State) (cs : s.clients = q.state.clients) :
      startScan s = ⟨split.1 ++ sigKey :: split.2, false⟩ := by
    have keys : (startScan s).keys = split.1 ++ sigKey :: split.2 := by
      rw [startScan_keys_eq_range, cs, scanSplitAfter_eq _ _ hSigKey]
    have progress : (startScan s).progressed = false := rfl
    cases scan : startScan s with
    | mk ks prog =>
      rw [scan] at keys progress
      simp only at keys progress
      rw [keys, progress]
  have finalIdle : ∀ k ∈ (startScan final.state).keys,
      (items final.queue k).head?.all (·.phase == .waiting) = true := by
    intro k member
    rw [startEq final.state finalCs] at member
    rcases List.mem_append.mp member with left | right
    · exact finalIdleBefore k left
    · have diff : k ∉ split.1 := fun mem => hSplitNd.2.2 k mem k right rfl
      rw [finalOther k diff]
      rcases List.mem_cons.mp right with rfl | right
      · rw [midOther _ hSigNotAfter, hAfterSigItemsSig]
        rfl
      · exact midIdle k right
  have finalRightIdle : ∀ k ∈ sigKey :: split.2,
      (items final.queue k).head?.all (·.phase == .waiting) = true := by
    intro k member
    apply finalIdle k
    rw [startEq final.state finalCs]
    exact List.mem_append_right _ member
  have finalJobs : final.queue.jobs = [] := finalJs.trans (midJs.trans hQAfterSigJobs)
  have fuelEq : ∃ extra : Nat, p.fuel =
      (extra + 1 + (split.1.flatMap work).length + 1 + (split.2.flatMap work).length) + 1 := by
    refine ⟨p.fuel - (3 + ((split.2 ++ split.1).flatMap work).length), ?_⟩
    change 3 + ((split.2 ++ split.1).flatMap work).length ≤ p.fuel at fuel
    simp only [List.flatMap_append, List.length_append] at fuel ⊢
    omega
  obtain ⟨extra, enough⟩ := fuelEq
  let prefixFuel := extra + 1 + (split.1.flatMap work).length
  let suffixFuel := prefixFuel + 1 + (split.2.flatMap work).length
  have offset : p.fuel = suffixFuel + 1 := enough
  have adv : advance p q (action p q.queue (startScan q.state)) (startScan q.state) =
      .ok (qAfterSig, ⟨sigKey :: split.2, true⟩) := by
    rw [hActSig]
    simp [advance, hFireSig, hNoSig, sigReady.fresh]
  have rescan : advance p mid (action p mid.queue ⟨[], true⟩) ⟨[], true⟩ =
      .ok (mid, ⟨split.1 ++ sigKey :: split.2, false⟩) := by
    simp [action, advance, startEq mid.state midCs]
  have finalTrace : fireTrace p (extra + 1) final ⟨sigKey :: split.2, finalProg⟩ = [] := by
    have stop : action p final.queue (startScan final.state) = .stop := by
      rw [action_quiescent p final.queue (startScan final.state) finalIdle finalJobs]
      rfl
    have last : action p final.queue ⟨sigKey :: split.2, finalProg⟩ =
        if finalProg then .rescan else .stop := action_quiescent p _ _ finalRightIdle finalJobs
    cases finalProg <;> simp [fireTrace, last, advance]
    cases extra <;> simp [fireTrace, stop, advance]
  have suffixIdle : (items qAfterSig.queue sigKey).head?.all (·.phase == .waiting) = true := by
    simp [hAfterSigItemsSig]
  refine ⟨final, after ++ before, hActSig, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold run
    rw [offset, drain, adv]
    simp only
    rw [drain_skip_head p _ _ _ _ _ suffixIdle]
    have first := (firstRuns (prefixFuel + 1) []).1
    simp only [List.append_nil] at first
    rw [first, drain, rescan]
    simp only
    rw [(secondRuns (extra + 1) (sigKey :: split.2)).1]
    exact drain_quiescent p extra final _ finalRightIdle finalIdle finalJobs
  · rw [offset, fireTrace, adv, hActSig]
    simp only
    apply congrArg (observeFiring sigKey sig q qAfterSig :: ·)
    rw [skip _ _ _ _ _ suffixIdle]
    have first := (firstRuns (prefixFuel + 1) []).2
    simp only [List.append_nil] at first
    rw [first, fireTrace, rescan]
    change after ++ fireTrace p (extra + 1 + (split.1.flatMap work).length)
      mid ⟨split.1 ++ sigKey :: split.2, false⟩ = _
    rw [(secondRuns (extra + 1) (sigKey :: split.2)).2, finalTrace, List.append_nil]
  · simp [afterRan, beforeRan, split, work]
  · intro firing member
    exact (List.mem_append.mp member).elim (afterPrints firing) (beforePrints firing)
  · simp [finalOut, midOut, hQAfterSigOut, List.append_assoc]
  · intro k
    by_cases scanned : k ∈ (startScan final.state).keys
    · exact finalIdle k scanned
    · have original : k ∉ (startScan q.state).keys := by rwa [startEq q.state rfl, ← startEq final.state finalCs]
      have notBefore : k ∉ split.1 := fun h => original (hStartEq ▸ List.mem_append_left _ h)
      have notAfter : k ∉ split.2 := fun h =>
        original (hStartEq ▸ List.mem_append_right _ (List.mem_cons_of_mem sigKey h))
      have notSignal : k ≠ sigKey := by
        intro eq
        apply original
        rw [hStartEq, eq]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      rw [finalOther k notBefore, midOther k notAfter, hAfterSigItemsOther k notSignal, hOutOfScan k original]
      rfl

theorem wait_for_scan_order_from_heads (p : Params) (q : QState)
    (sig w0 w1 : Item) (sigCmd : Command) (sigPrep : Prepared)
    (name : Bytes) (ch : Channel) (lines : Item → List Bytes) (tail0 tail1 : List Item)
    (heads : SignalDrainInputs p q (some 2) sig sigCmd sigPrep name ch lines)
    (count : q.state.clients.length = 3)
    (server : items q.queue none = [])
    (left : items q.queue (some 0) = w0 :: tail0)
    (right : items q.queue (some 1) = w1 :: tail1)
    (arrivals : ch.waiters = [w1.id, w0.id]) :
    ∃ final trace,
      run p q = stopped final ∧
      (fireTrace p p.fuel q (startScan q.state)).drop 1 = trace ∧
      trace.map Firing.identity =
        (w0 :: tail0).map (fun it => (some 0, it.id)) ++ (w1 :: tail1).map (fun it => (some 1, it.id)) ∧
      (∀ f ∈ trace, f.FollowupOutput p lines) ∧
      final.queue.output = q.queue.output ++ sigGuardOutput p q.state q.queue (some 2) sig ++
        trace.flatMap Firing.output := by
  obtain ⟨final, trace, _, ran, actual, order, outputs, out, _⟩ :=
    wait_for_signal_order_from_heads p q (some 2) sig sigCmd sigPrep name ch lines heads
  refine ⟨final, trace, ran, by rw [actual]; rfl, ?_, outputs, out⟩
  have split : scanSplitAfter 3 (some 2) = ([none, some 0, some 1], []) := by decide +kernel
  rw [order, count, split]
  simp [wokenQueue, server, left, right, arrivals]

private def scheduleState : State :=
  { Cases.state with clients := [Cases.client "A" (some 0), Cases.client "B", Cases.client "C"] }

private def scheduleParams : Params :=
  { Cases.params with
    metadata := fun _ => {}
    exec := fun st _ argv => some { state := st, lines := [argv.getLast?.getD []] }
    fuel := 16 }

private def scheduleName : Bytes := bytes "channel"

private def scheduleSignaler (between : Bool) : Nat := if between then 1 else 2

private def scheduleSignalCmd : Command := mkWaitCmd ['S'] scheduleName

private def scheduleSignal (between : Bool) : Item :=
  ⟨3, .command scheduleSignalCmd, 0, some (scheduleSignaler between), .fresh⟩

private def scheduleWait (client : Nat) : Item :=
  ⟨client, .command (mkWaitCmd [] scheduleName), 0, some client, .waiting⟩

private def scheduleMessage (id : Nat) : Bytes := bytes s!"line {id}"

private def scheduleDisplay (id : Nat) : Command :=
  { argv := [bytes "display-message", bytes "-p", scheduleMessage id], group := 0, line := 1
    flags := [(Parse.Args.ascii 'p', { count := 1, values := [], missingFirst := false })]
    args := [.text (scheduleMessage id)] }

private def scheduleFollowup (client id : Nat) : Item :=
  ⟨id, .command (scheduleDisplay id), 0, some client, .fresh⟩

private def scheduleTail (client : Nat) : List Item :=
  if client = 0 then [scheduleFollowup 0 4, scheduleFollowup 0 7]
  else [scheduleFollowup client (client + 4)]

private def scheduleChannel (between : Bool) : Channel :=
  { waiters := if between then [0, 2] else [1, 0] }

private def scheduleStart (between : Bool) : QState :=
  let pending := fun cid => if cid = scheduleSignaler between then [scheduleSignal between]
    else scheduleWait cid :: scheduleTail cid
  ⟨scheduleState, { queues := [(some 0, pending 0), (some 1, pending 1), (some 2, pending 2)]
                    channels := [(scheduleName, scheduleChannel between)], nextId := 8 }⟩

private def schedulePrep (between : Bool) : Prepared :=
  let q := scheduleStart between
  let item := scheduleSignal between
  let inv := invocationFor scheduleParams q.state (begun scheduleParams q item) item
  let srv := toFind scheduleParams.given q.state
  let targetClient := Find.findClient srv ⟨inv.client, inv.current⟩ none
  ⟨inv.client, targetClient, (Find.fromClient srv targetClient {}).getD {}, item, scheduleSignalCmd⟩

private def scheduleLines (item : Item) : List Bytes := [scheduleMessage item.id]

private theorem scheduleHeads (between : Bool) :
    SignalDrainInputs scheduleParams (scheduleStart between) (some (scheduleSignaler between))
      (scheduleSignal between) scheduleSignalCmd (schedulePrep between) scheduleName
      (scheduleChannel between) scheduleLines := by
  have keyItems (k : Option Nat) :
      items (scheduleStart between).queue k =
        if k = some 0 ∨ k = some 1 ∨ k = some 2 then
          if k = some (scheduleSignaler between) then [scheduleSignal between]
          else scheduleWait (k.getD 0) :: scheduleTail (k.getD 0)
        else [] := by
    by_cases zero : k = some 0
    · subst k
      cases between <;> rfl
    by_cases one : k = some 1
    · subst k
      cases between <;> rfl
    by_cases two : k = some 2
    · subst k
      cases between <;> rfl
    simp [scheduleStart, items, get, zero, one, two, Ne.symm zero, Ne.symm one, Ne.symm two]
  have clients (cid : Nat) (inRange : cid = 0 ∨ cid = 1 ∨ cid = 2) :
      ∃ c, clientAt scheduleState (some cid) = some c ∧ c.control = false := by
    rcases inRange with rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have display (cid id : Nat) (inRange : cid = 0 ∨ cid = 1 ∨ cid = 2) :
      LocalFollowup scheduleParams scheduleState.clients (some cid) (scheduleFollowup cid id)
        (scheduleLines (scheduleFollowup cid id)) := by
    obtain ⟨receiver, live, nonControl⟩ := clients cid inRange
    apply localFollowup_of_delegate scheduleParams scheduleState.clients cid
      (scheduleFollowup cid id) (scheduleDisplay id) (scheduleMessage id) receiver
      rfl rfl rfl rfl rfl nonControl
    · simpa only [clientAt, Option.bind_some] using live
    · intro s same
      have atClient : clientAt s.state (some cid) = some receiver := by
        simpa only [clientAt, Option.bind_some, same] using live
      let item := scheduleFollowup cid id
      let cmd := scheduleDisplay id
      let start := begun scheduleParams s item
      let inv := invocationFor scheduleParams s.state start item
      let srv := toFind scheduleParams.given s.state
      let targetClient := Find.findClient srv ⟨inv.client, inv.current⟩ none
      let prep : Prepared := ⟨inv.client, targetClient, (Find.fromClient srv targetClient {}).getD {}, item, cmd⟩
      have name : String.fromUTF8! ⟨cmd.name.toArray⟩ = "display-message" := by
        have known : String.fromUTF8! ⟨(bytes "display-message").toArray⟩ = "display-message" := by decide +kernel
        exact known
      refine ⟨prep, rfl, ⟨rfl, rfl, by simp [item, scheduleFollowup, atClient], rfl, rfl, rfl⟩, ?_, rfl⟩
      simp only [plan, prep, name]
      rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_, rfl⟩, ?_, ?_, ?_⟩
  · cases between
    · exact Or.inr ⟨2, by decide, rfl⟩
    · exact Or.inr ⟨1, by decide, rfl⟩
  · cases between <;> rfl
  · cases between <;> decide +kernel
  · intro entry member different item inEntry
    cases between <;>
      simp [scheduleStart, scheduleSignaler] at member
    all_goals
      rcases member with rfl | rfl | rfl <;>
        simp [scheduleSignaler, scheduleSignal, scheduleWait, scheduleTail, scheduleFollowup] at different inEntry ⊢
    all_goals
      rcases inEntry with rfl | rfl | rfl <;> decide
  · intro k different
    rw [keyItems]
    by_cases present : k = some 0 ∨ k = some 1 ∨ k = some 2 <;>
      simp [present, different, scheduleWait]
  · cases between <;> simp [scheduleStart, get]
  · cases between <;> decide +kernel
  · exact ⟨rfl, rfl, by cases between <;> rfl, rfl, rfl, by cases between <;> rfl⟩
  · exact ⟨mkWaitCmd_nameStr _ _, rfl, by cases between <;> decide +kernel,
      by cases between <;> decide +kernel, mkWaitCmd_flag_none _ _ _⟩
  · cases between <;> decide +kernel
  · intro k outside
    rw [keyItems]
    have absent : ¬(k = some 0 ∨ k = some 1 ∨ k = some 2) := by
      intro present
      rcases present with rfl | rfl | rfl <;> exact outside (by cases between <;> decide)
    simp [absent]
  · intro k w tail different atKey _ item inTail
    rw [keyItems] at atKey
    by_cases present : k = some 0 ∨ k = some 1 ∨ k = some 2
    · simp only [present, different, ↓reduceIte, List.cons.injEq] at atKey
      obtain ⟨_, rfl⟩ := atKey
      rcases present with rfl | rfl | rfl
      · simp only [Option.getD_some, scheduleTail, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at inTail
        rcases inTail with rfl | rfl
        · exact ⟨by cases between <;> decide +kernel, display 0 4 (Or.inl rfl)⟩
        · exact ⟨by cases between <;> decide +kernel, display 0 7 (Or.inl rfl)⟩
      · have eq : item = scheduleFollowup 1 5 := by simpa [scheduleTail] using inTail
        subst item
        exact ⟨by cases between <;> decide +kernel, display 1 5 (Or.inr (Or.inl rfl))⟩
      · have eq : item = scheduleFollowup 2 6 := by simpa [scheduleTail] using inTail
        subst item
        exact ⟨by cases between <;> decide +kernel, display 2 6 (Or.inr (Or.inr rfl))⟩
    · simp [present] at atKey
  · cases between <;> decide +kernel

theorem case_wait_for_signal_first_step :
    let q := scheduleStart true
    let sig := scheduleSignal true
    let next := signalAfter scheduleParams q (some 1) sig (schedulePrep true) scheduleName (scheduleChannel true)
    action scheduleParams q.queue (startScan q.state) = .fire (some 1) sig [some 1, some 2] ∧
    fireItem scheduleParams q.state q.queue (some 1) sig = .ok next ∧
    ((items next.queue (some 0)).head?.map Item.phase) = some .continued ∧
    ((items next.queue (some 2)).head?.map Item.phase) = some .continued := by
  obtain ⟨first, fired, _, _, _, _, _⟩ :=
    signal_step_from_heads scheduleParams (scheduleStart true) (some 1)
      (scheduleSignal true) scheduleSignalCmd (schedulePrep true) scheduleName
      (scheduleChannel true) (scheduleHeads true).head
  exact ⟨first, fired, by decide +kernel, by decide +kernel⟩

theorem case_wait_for_signal_between_waiters :
    let q := scheduleStart true
    let trace := fireTrace scheduleParams scheduleParams.fuel q (startScan q.state)
    trace.map Firing.identity =
      [(some 1, 3), (some 2, 2), (some 2, 6), (some 0, 0), (some 0, 4), (some 0, 7)] ∧
    trace.flatMap Firing.output =
      [⟨some 2, .stdout, scheduleMessage 6⟩, ⟨some 0, .pane 0, scheduleMessage 4⟩,
        ⟨some 0, .pane 0, scheduleMessage 7⟩] := by
  obtain ⟨_, _, _, _, actual, order, _, _, _⟩ :=
    wait_for_signal_order_from_heads scheduleParams (scheduleStart true) (some 1)
      (scheduleSignal true) scheduleSignalCmd (schedulePrep true) scheduleName (scheduleChannel true)
      scheduleLines (scheduleHeads true)
  constructor
  · rw [actual, List.map_cons, order]
    rfl
  · decide +kernel

theorem case_wait_for_scan_order_from_heads :
    let q := scheduleStart false
    let trace := fireTrace scheduleParams scheduleParams.fuel q (startScan q.state)
    (trace.drop 1).map Firing.identity = [(some 0, 0), (some 0, 4), (some 0, 7), (some 1, 1), (some 1, 5)] ∧
    trace.flatMap Firing.output =
      [⟨some 0, .pane 0, scheduleMessage 4⟩, ⟨some 0, .pane 0, scheduleMessage 7⟩,
        ⟨some 1, .stdout, scheduleMessage 5⟩] := by
  obtain ⟨_, _, _, actual, order, _, _⟩ :=
    wait_for_scan_order_from_heads scheduleParams (scheduleStart false) (scheduleSignal false)
      (scheduleWait 0) (scheduleWait 1) scheduleSignalCmd (schedulePrep false)
      scheduleName (scheduleChannel false) scheduleLines (scheduleTail 0) (scheduleTail 1)
      (scheduleHeads false) rfl rfl rfl rfl rfl
  constructor
  · rw [actual, order]
    rfl
  · decide +kernel

private def scheduleHookParams : Params :=
  { scheduleParams with
    metadata := fun name => { afterHook := name == bytes "display-message" }
    hookCommands := fun _ _ name _ _ =>
      if name == bytes "after-display-message" then some [scheduleDisplay 8] else none }

private def scheduleHookStart : QState :=
  let q := scheduleStart false
  let options := Options.options_replace q.state.options .globalSession
    ⟨bytes "after-display-message", .array [(.index 0, .command (bytes "display-message -p hook"))]⟩
  { q with state := { q.state with options } }

theorem case_wait_for_followup_after_hook :
    let q := scheduleHookStart
    let trace := fireTrace scheduleHookParams 8 q (startScan q.state)
    (trace.take 4).map Firing.identity = [(some 2, 3), (some 0, 0), (some 0, 4), (some 0, 9)] ∧
    ((trace.drop 3).head?.map Firing.output) =
      some [⟨some 0, .pane 0, scheduleMessage 8⟩] := by
  decide +kernel

private theorem localCommands_firePrefix (p : Params) (clients : List Client) (key : Option Nat)
    (lines : Item → List Bytes) (pending tail : List Item)
    (localRun : ∀ it ∈ pending, LocalFollowup p clients key it (lines it))
    (q : QState) (progressed : Bool) (sameClients : q.state.clients = clients)
    (queued : items q.queue key = pending ++ tail) (fuel : Nat) :
    ∃ final scan trace,
      drain p (fuel + pending.length) q ⟨[key], progressed⟩ = drain p fuel final scan ∧
      fireTrace p (fuel + pending.length) q ⟨[key], progressed⟩ =
        trace ++ fireTrace p fuel final scan ∧
      trace.map (fun fire => fire.item.id) = pending.map Item.id ∧
      (∀ k, items final.queue k = if k = key then tail else items q.queue k) ∧
      final.queue.jobs = q.queue.jobs := by
  induction pending generalizing q progressed with
  | nil =>
    refine ⟨q, ⟨[key], progressed⟩, [], by simp, by simp, rfl, ?_, rfl⟩
    intro k
    by_cases eq : k = key <;> simp [eq, queued]
  | cons it rest ih =>
    have localItem := localRun it List.mem_cons_self
    obtain ⟨next, fired, cs, jobs, qs, _⟩ := localItem.2.2 q (rest ++ tail) sameClients queued
    let nextProg := progressed || (it.phase == .fresh && !((itemAt next.queue it.id).any (·.phase == .waiting)))
    obtain ⟨final, scan, trace, drained, traced, ids, remain, finalJobs⟩ :=
      ih (fun item mem => localRun item (List.mem_cons_of_mem it mem)) next nextProg cs (by simp [qs key])
    have picked : action p q.queue ⟨[key], progressed⟩ = .fire key it [key] := by
      unfold action
      simp [queued, localItem.2.1]
    have advanceOne : advance p q (action p q.queue ⟨[key], progressed⟩) ⟨[key], progressed⟩ =
        .ok (next, ⟨[key], nextProg⟩) := by
      rw [picked]
      simp only [advance, fired, nextProg]
    refine ⟨final, scan, observeFiring key it q next :: trace, ?_, ?_, ?_, ?_, finalJobs.trans jobs⟩
    · simpa only [List.length_cons, ← Nat.add_assoc, drain, advanceOne] using drained
    · simp only [List.length_cons, ← Nat.add_assoc, fireTrace, advanceOne]
      rw [picked]
      exact congrArg (observeFiring key it q next :: ·) traced
    · simp [observeFiring, ids]
    · intro k
      rw [remain k, qs k]
      by_cases eq : k = key <;> simp [eq]

private theorem fireTrace_empty_without_work (p : Params) (q : QState)
    (empty : ∀ key, items q.queue key = []) (noJobs : q.queue.jobs = []) (fuel : Nat) (scan : Scan) :
    fireTrace p fuel q scan = [] := by
  have first (scan : Scan) : action p q.queue scan = if scan.progressed then .rescan else .stop := by
    unfold action
    dsimp only
    have skip : (fun key => !((items q.queue key).head?.any (·.phase != .waiting))) =
        fun _ => true := by funext key; simp [empty key]
    have skipped (keys : List (Option Nat)) : keys.dropWhile (fun _ => true) = [] := by
      induction keys with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [skip, skipped]
    cases scan.progressed <;> simp [noJobs]
  induction fuel generalizing scan with
  | zero => rfl
  | succ fuel ih =>
    cases progressed : scan.progressed <;>
      simp [fireTrace, first, progressed, advance, ih]

theorem runText_insertedHook_fires_before_tail (p : Params) (q next : QState) (text : Bytes)
    (scan : Scan) (fuel : Nat) (added tail : List Item) (lines : Item → List Bytes)
    (inserted : runText p q (some 0) text = drain p (fuel + added.length) next scan)
    (scans : scan.keys = [some 0]) (queues : next.queue.queues = [(some 0, added ++ tail)])
    (complete : ∀ item ∈ added, LocalFollowup p next.state.clients (some 0) item (lines item)) :
    ∃ final resume,
      runText p q (some 0) text = drain p fuel final resume ∧
      items final.queue (some 0) = tail ∧
      ((fireTrace p (fuel + added.length) next scan).take added.length).map (fun fire => fire.item.id) =
        added.map Item.id := by
  obtain ⟨keys, progressed⟩ := scan
  change keys = [some 0] at scans
  subst keys
  have pending : items next.queue (some 0) = added ++ tail := by
    simp [items, queues, get]
  obtain ⟨final, resume, trace, drained, ran, ids, remain, _⟩ :=
    localCommands_firePrefix p next.state.clients (some 0) lines added tail complete
      next progressed rfl pending fuel
  have count : trace.length = added.length := by
    simpa only [List.length_map] using congrArg List.length ids
  refine ⟨final, resume, inserted.trans drained, by simpa using remain (some 0), ?_⟩
  rw [ran, ← count, List.take_left, ids]

theorem runText_insertedHook_fires_once (p : Params) (q next : QState) (text : Bytes)
    (scan : Scan) (fuel : Nat) (added tail : List Item) (lines : Item → List Bytes)
    (inserted : runText p q (some 0) text = drain p (fuel + (added ++ tail).length) next scan)
    (scans : scan.keys = [some 0]) (queues : next.queue.queues = [(some 0, added ++ tail)])
    (jobs : next.queue.jobs = [])
    (complete : ∀ item ∈ added ++ tail, LocalFollowup p next.state.clients (some 0) item (lines item))
    (distinct : ((added ++ tail).map Item.id).Nodup) :
    ∃ final resume,
      runText p q (some 0) text = drain p fuel final resume ∧
      (fireTrace p (fuel + (added ++ tail).length) next scan).map (fun fire => fire.item.id) =
        added.map Item.id ++ tail.map Item.id ∧
      ((fireTrace p (fuel + (added ++ tail).length) next scan).map (fun fire => fire.item.id)).Nodup := by
  obtain ⟨keys, progressed⟩ := scan
  change keys = [some 0] at scans
  subst keys
  have pending : items next.queue (some 0) = (added ++ tail) ++ [] := by
    simp [items, queues, get]
  obtain ⟨final, resume, trace, drained, ran, ids, empty, noJobs⟩ :=
    localCommands_firePrefix p next.state.clients (some 0) lines (added ++ tail) [] complete
      next progressed rfl pending fuel
  have idle : ∀ k, items final.queue k = [] := by
    intro k
    rw [empty]
    by_cases eq : k = some 0
    · simp [eq]
    · have neq : some 0 ≠ k := Ne.symm eq
      simp [eq, items, queues, get, neq]
  rw [fireTrace_empty_without_work p final idle (noJobs.trans jobs), List.append_nil] at ran
  refine ⟨final, resume, inserted.trans drained, ?_, ?_⟩
  · rw [ran, ids, List.map_append]
  · rwa [ran, ids]

def executionIds (trace : List Firing) : List Nat :=
  (trace.filter (fun firing => firing.item.phase == .fresh)).map (fun firing => firing.item.id)

private theorem action_queued_head (p : Params) (q : QState) (key : Option Nat)
    (item : Item) (tail : List Item) (progressed : Bool)
    (queued : items q.queue key = item :: tail) (ready : item.phase ≠ .waiting) :
    action p q.queue ⟨[key], progressed⟩ = .fire key item [key] := by
  simp [action, queued, ready]

private theorem singleton_changePhase (q : QueueData) (key : Option Nat)
    (head : Item) (tail : List Item) (phase : Phase)
    (queued : q.queues = [(key, head :: tail)]) (distinct : head.id ∉ tail.map Item.id) :
    (changePhase q head.id phase).queues = [(key, { head with phase } :: tail)] := by
  have unchanged : tail.map (fun item => if item.id == head.id then { item with phase } else item) =
      tail := by
    conv => rhs; rw [← List.map_id tail]
    apply List.map_congr_left
    intro item member
    have different : item.id ≠ head.id :=
      fun eq => distinct (List.mem_map.mpr ⟨item, member, eq⟩)
    simp [different]
  simp only [changePhase, queued, List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte, unchanged]

theorem waitingHead_not_selected (p : Params) (q : QueueData) (scan : Scan)
    (key selected : Option Nat) (head item : Item) (tail : List Item) (rest : List (Option Nat))
    (queued : items q key = head :: tail) (waiting : head.phase = .waiting)
    (fired : action p q scan = .fire selected item rest) : selected ≠ key := by
  intro same
  subst selected
  obtain ⟨first, ready⟩ := action_fire_spec p q scan key item rest fired
  have eq : head = item := by simpa [queued] using first
  exact ready (eq ▸ waiting)

theorem waitingHead_action (p : Params) (q : QueueData) (key : Option Nat)
    (head : Item) (tail : List Item) (queued : q.queues = [(key, head :: tail)])
    (waiting : head.phase = .waiting) (scan : Scan) :
    action p q scan = action p { q with queues := [] } scan := by
  have skip (k : Option Nat) : (items q k).head?.any (·.phase != .waiting) = false := by
    by_cases same : key = k <;> simp [items_of_only queued, same, waiting]
  have skipped (keys : List (Option Nat)) : keys.dropWhile (fun _ => true) = [] := by
    induction keys <;> simp_all [List.dropWhile]
  have dropped : scan.keys.dropWhile (fun k => !((items q k).head?.any (·.phase != .waiting))) = [] := by
    simpa only [skip, Bool.not_false] using skipped scan.keys
  simp only [action, dropped]
  simp [items, get, skipped]

theorem waitingHead_blocks (p : Params) (q : QState) (key : Option Nat)
    (head : Item) (tail : List Item) (queued : q.queue.queues = [(key, head :: tail)])
    (waiting : head.phase = .waiting) (jobs : q.queue.jobs = []) (scan : Scan) (fuel : Nat) :
    drain p (fuel + 1) q scan = .blocked q ∧ fireTrace p (fuel + 1) q scan = [] := by
  have stoppedHere : stopped q = .blocked q := by simp [stopped, queued]
  have idle (s : Scan) : action p q.queue s = if s.progressed then .rescan else .stop := by
    rw [waitingHead_action p q.queue key head tail queued waiting s]
    have dropped : s.keys.dropWhile (fun _ => true) = [] := by
      induction s.keys <;> simp_all [List.dropWhile]
    simp [action, items, get, dropped, jobs]
  have restart : action p q.queue (startScan q.state) = .stop := by
    simp [idle, startScan]
  have afterRestart : drain p fuel q (startScan q.state) = .blocked q ∧
      fireTrace p fuel q (startScan q.state) = [] := by
    cases fuel <;> simp [drain, fireTrace, restart, advance, stoppedHere]
  cases scans : scan.progressed <;>
    simp [drain, fireTrace, idle, scans, advance, stoppedHere, afterRestart.1, afterRestart.2]

theorem waitingHead_completes_job (p : Params) (q : QState) (key : Option Nat)
    (head : Item) (tail : List Item) (queued : q.queue.queues = [(key, head :: tail)])
    (waiting : head.phase = .waiting) (job : Job) (data : QueueData)
    (jobs : q.queue.jobs = [job]) (choice : p.chooseJob [job.id] = some job.id)
    (completed : completeJob p q.state q.queue job = .ok data) (keys : List (Option Nat))
    (fuel : Nat) :
    drain p (fuel + 1) q ⟨keys, false⟩ = drain p fuel ⟨q.state, data⟩ (startScan q.state) ∧
    fireTrace p (fuel + 1) q ⟨keys, false⟩ = fireTrace p fuel ⟨q.state, data⟩ (startScan q.state) := by
  have dropped : keys.dropWhile (fun _ => true) = [] := by
    induction keys <;> simp_all [List.dropWhile]
  have selected : action p q.queue ⟨keys, false⟩ = .complete job := by
    rw [waitingHead_action p q.queue key head tail queued waiting]
    simp [action, items, get, dropped, jobs, choice]
  simp [drain, fireTrace, selected, advance, completed]

theorem waitingHook_fires_then_blocks (p : Params) (q : QState) (key : Option Nat)
    (head : Item) (cmd : Command) (prep : Prepared) (tail : List Item) (fuel : Nat)
    (scan : Scan) (remaining : List (Option Nat)) (planned hooked : QueueData)
    (ready : ReadyCommand p q key head cmd prep)
    (selected : action p q.queue scan = .fire key head remaining)
    (planWait : plan p q.state (begun p q head) prep = .ok (.complete planned .wait))
    (hooks : applyHooks p q.state planned prep (p.metadata cmd.name) .wait = .ok hooked)
    (queued : hooked.queues = [(key, head :: tail)]) (distinct : head.id ∉ tail.map Item.id)
    (jobs : hooked.jobs = []) :
    ∃ blocked, blocked.queue.queues = [(key, { head with phase := .waiting } :: tail)] ∧
      drain p (fuel + 2) q scan = .blocked blocked ∧
      executionIds (fireTrace p (fuel + 2) q scan) = [head.id] := by
  let data := guard p q.state hooked prep.parent.client "end" (contextAt planned prep.parent.context).control
  have dataQueues : data.queues = [(key, head :: tail)] := by
    have same := (guard_work p q.state hooked prep.parent.client "end"
      (contextAt planned prep.parent.context).control).queues
    exact same.trans queued
  have dataJobs : data.jobs = [] :=
    (guard_work p q.state hooked prep.parent.client "end"
      (contextAt planned prep.parent.context).control).jobs.trans jobs
  let blocked : QState := ⟨q.state, changePhase data head.id .waiting⟩
  have blockedQueue : blocked.queue.queues = [(key, { head with phase := .waiting } :: tail)] :=
    singleton_changePhase data key head tail .waiting dataQueues distinct
  have fired : fireItem p q.state q.queue key head = .ok blocked := by
    rw [ready.fires planWait]
    have ne : (Disposition.wait == .error) = false := rfl
    simp [enact, finish, hooks, ne, data, blocked, ready.parent, Except.map, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  let nextScan : Scan := ⟨remaining, scan.progressed ||
    (head.phase == .fresh && !((itemAt blocked.queue head.id).any (·.phase == .waiting)))⟩
  have blockedJobs : blocked.queue.jobs = [] := dataJobs
  obtain ⟨stops, traces⟩ :=
    waitingHead_blocks p blocked key { head with phase := .waiting } tail blockedQueue
      rfl blockedJobs nextScan fuel
  refine ⟨blocked, blockedQueue, (drain_fires p (fuel + 1) q blocked scan key head remaining
    selected fired).trans stops, ?_⟩
  have step : advance p q (action p q.queue scan) scan = .ok (blocked, nextScan) := by
    simp [selected, advance, fired, nextScan]
  rw [fireTrace, step, selected]
  change executionIds (observeFiring key head q blocked :: fireTrace p (fuel + 1) blocked nextScan) = _
  rw [traces]
  simp [executionIds, observeFiring, ready.fresh]

theorem continueItems_hook_head (q : QueueData) (key : Option Nat)
    (head : Item) (tail : List Item) (queued : q.queues = [(key, head :: tail)])
    (distinct : head.id ∉ tail.map Item.id) :
    (continueItems q [head.id]).queues = [(key, { head with phase := .continued } :: tail)] :=
  singleton_changePhase q key head tail .continued queued distinct

theorem finish_splicedHook_items (p : Params) (st : State) (q hooked : QueueData)
    (key : Option Nat) (prep : Prepared) (metadata : Metadata) (added tail : List Item)
    (hooks : applyHooks p st q prep metadata .normal = .ok hooked)
    (spliced : hooked.queues = [(key, prep.parent :: added ++ tail)]) :
    ∃ next, finish p st q key prep metadata .normal = .ok next ∧
      next.queues = [(key, added ++ tail)] ∧ next.nextId = hooked.nextId := by
  let guarded := guard p st hooked prep.parent.client "end" (contextAt q prep.parent.context).control
  have guards := guard_work p st hooked prep.parent.client "end"
    (contextAt q prep.parent.context).control
  have queues : guarded.queues = [(key, prep.parent :: added ++ tail)] :=
    guards.queues.trans spliced
  refine ⟨setItems guarded key (added ++ tail), ?_, ?_, guard_nextId p st hooked _ _ _⟩
  · have different : (Disposition.normal == .error) = false := rfl
    have pending : items guarded key = prep.parent :: added ++ tail := by simp [items_of_only queues]
    simp only [finish, hooks, different, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Bool.false_eq_true, ↓reduceIte]
    change Except.ok (setItems guarded key ((items guarded key).drop 1)) = _
    simp [pending]
  · simp [setItems, queues, put]

theorem appendHook_items (q : QueueData) (key : Option Nat) (ctx : Nat) (bodies : List Body) :
    items (append q key ctx bodies) key = items q key ++ (mkItems q key ctx bodies).2 := by
  unfold append
  rw [items_set]
  rfl

private theorem mkItems_ids (q : QueueData) (client : Option Nat) (ctx : Nat)
    (bodies : List Body) :
    ((mkItems q client ctx bodies).2.map Item.id) = List.range' q.nextId bodies.length := by
  simpa only [mkItems, List.map_map, Function.comp_def] using List.zipIdx_map_snd q.nextId bodies

theorem insertAfter_hook_head (q : QueueData) (key client : Option Nat)
    (ctx : Nat) (head : Item) (tail : List Item) (bodies : List Body)
    (queue : q.queues = [(key, head :: tail)]) :
    let next := (insertAfter q head.id client ctx bodies).1
    let added := (mkItems q client ctx bodies).2
    next.queues = [(key, head :: added ++ tail)] ∧
      next.nextId = q.nextId + bodies.length ∧
      (added.map Item.id).Nodup ∧
      (∀ id ∈ added.map Item.id, q.nextId ≤ id ∧ id < next.nextId) := by
  have split := splice_after_anchor q key client ctx [] head tail bodies queue (by simp)
  dsimp only at split ⊢
  rw [split]
  have ids := mkItems_ids q client ctx bodies
  simp only [ids]
  refine ⟨?_, rfl, List.nodup_range', ?_⟩
  · simp [setItems, mkItems, queue, put]
  · intro id member
    exact List.mem_range'_1.mp member

theorem completeJob_commands_hook_items (p : Params) (st : State) (q : QueueData)
    (job : Job) (key : Option Nat) (tail : List Item) (value : Parse.Value)
    (parsed : QueueData) (commands : List Command)
    (work : job.work = .commands (some value)) (foreground : job.background = false)
    (parses : parseBranch p st { q with jobs := q.jobs.filter (·.id != job.id) }
      job.prepared value (some job.prepared.parent) = (parsed, .ok commands))
    (queued : parsed.queues = [(key, { job.prepared.parent with phase := .waiting } :: tail)])
    (distinct : job.prepared.parent.id ∉ tail.map Item.id)
    (bound : job.prepared.parent.id < parsed.nextId) :
    let added := (mkItems parsed job.prepared.parent.client job.prepared.parent.context
      (commandBodies commands)).2
    ∃ next, completeJob p st q job = .ok next ∧
      next.queues = [(key, { job.prepared.parent with phase := .continued } :: added ++ tail)] := by
  let head := { job.prepared.parent with phase := .waiting }
  let bodies := commandBodies commands
  let spliced := (insertAfter parsed head.id head.client head.context bodies).1
  let added := (mkItems parsed head.client head.context bodies).2
  obtain ⟨position, _, _, bounds⟩ :=
    insertAfter_hook_head parsed key head.client head.context head tail bodies queued
  have unchanged : head.id ∉ (added ++ tail).map Item.id := by
    rw [List.map_append, List.mem_append]
    exact fun member => member.elim (fun first => (Nat.not_lt_of_ge (bounds head.id first).1) bound) distinct
  refine ⟨changePhase spliced head.id .continued, ?_,
    singleton_changePhase spliced key head (added ++ tail) .continued position unchanged⟩
  simp [completeJob, work, foreground, insertBranch, parses, spliced, head, bodies, Pure.pure, Except.pure]

inductive SplicedRun (p : Params) (key : Option Nat) (tail : List Item) :
    QState → List Item → QState → List Nat → Prop where
  | nil {q : QState} (queue : q.queue.queues = [(key, tail)]) : SplicedRun p key tail q [] q []
  | cons {q next final : QState} {head : Item} {rest added : List Item} {ids : List Nat}
      (queue : q.queue.queues = [(key, head :: rest ++ tail)])
      (fresh : head.phase = .fresh)
      (fired : fireItem p q.state q.queue key head = .ok next)
      (allocated : (added.map Item.id).Nodup)
      (bounds : ∀ id ∈ added.map Item.id, q.queue.nextId ≤ id ∧ id < next.queue.nextId)
      (counter : q.queue.nextId ≤ next.queue.nextId)
      (remaining : SplicedRun p key tail next (added ++ rest) final ids) :
      SplicedRun p key tail q (head :: rest) final (head.id :: ids)

theorem SplicedRun.trace {p : Params} {key : Option Nat} {tail : List Item} {q final : QState}
    {pending : List Item} {ids : List Nat} (runs : SplicedRun p key tail q pending final ids)
    (fuel : Nat) (progressed : Bool) :
    ∃ progress trace,
      drain p (fuel + ids.length) q ⟨[key], progressed⟩ =
        drain p fuel final ⟨[key], progress⟩ ∧
      fireTrace p (fuel + ids.length) q ⟨[key], progressed⟩ =
        trace ++ fireTrace p fuel final ⟨[key], progress⟩ ∧
      executionIds trace = ids ∧ final.queue.queues = [(key, tail)] := by
  induction runs generalizing progressed with
  | nil queued => exact ⟨progressed, [], by simp, by simp, rfl, queued⟩
  | @cons q next final head rest added ids queued fresh fired _ _ _ _ ih =>
    let progress := progressed ||
      (head.phase == .fresh && !((itemAt next.queue head.id).any (·.phase == .waiting)))
    obtain ⟨atEnd, trace, drained, traced, executed, queue⟩ := ih progress
    have picked : action p q.queue ⟨[key], progressed⟩ = .fire key head [key] :=
      action_queued_head p q key head (rest ++ tail) progressed (by simp [items_of_only queued])
        (by simp [fresh])
    have step : advance p q (action p q.queue ⟨[key], progressed⟩) ⟨[key], progressed⟩ =
        .ok (next, ⟨[key], progress⟩) := by
      simp [picked, advance, fired, progress]
    refine ⟨atEnd, observeFiring key head q next :: trace, ?_, ?_, ?_, queue⟩
    · simpa only [List.length_cons, ← Nat.add_assoc, drain, step] using drained
    · simp only [List.length_cons, ← Nat.add_assoc, List.cons_append]
      rw [fireTrace, step, picked]
      exact congrArg (observeFiring key head q next :: ·) traced
    · have first : executionIds (observeFiring key head q next :: trace) = head.id :: executionIds trace := by
        simp [executionIds, observeFiring, fresh]
      rw [first, executed]

theorem SplicedRun.pending_sublist {p : Params} {key : Option Nat} {tail : List Item}
    {q final : QState} {pending : List Item} {ids : List Nat}
    (runs : SplicedRun p key tail q pending final ids) : (pending.map Item.id).Sublist ids := by
  induction runs with
  | nil => exact List.Sublist.slnil
  | @cons _ _ _ head rest added _ _ _ _ _ _ _ _ ih =>
    simp only [List.map_append] at ih
    exact List.Sublist.cons_cons head.id ((List.sublist_append_right _ _).trans ih)

theorem SplicedRun.distinct_ids {p : Params} {key : Option Nat} {tail : List Item}
    {q final : QState} {pending : List Item} {ids : List Nat}
    (runs : SplicedRun p key tail q pending final ids) (seen : List Nat)
    (distinct : (pending.map Item.id).Nodup)
    (bounded : ∀ id ∈ pending.map Item.id, id < q.queue.nextId)
    (previous : ∀ id ∈ seen, id < q.queue.nextId)
    (separate : ∀ id ∈ pending.map Item.id, id ∉ seen) :
    ids.Nodup ∧ ∀ id ∈ ids, id ∉ seen := by
  induction runs generalizing seen with
  | nil => simp
  | @cons q next final head rest added ids _ _ _ allocated bounds counter _ ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    have headBound := bounded head.id (by simp)
    have restBound (id : Nat) (member : id ∈ rest.map Item.id) : id < q.queue.nextId :=
      bounded id (List.mem_cons_of_mem head.id member)
    have nextDistinct : ((added ++ rest).map Item.id).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨allocated, distinct.2, ?_⟩
      intro a ha b hb same
      exact (Nat.not_lt_of_ge (bounds a ha).1) (by simpa [same] using restBound b hb)
    have nextBound (id : Nat) (member : id ∈ (added ++ rest).map Item.id) : id < next.queue.nextId := by
      rw [List.map_append, List.mem_append] at member
      exact member.elim (fun h => (bounds id h).2) (fun h => Nat.lt_of_lt_of_le (restBound id h) counter)
    have nextPrevious (id : Nat) (member : id ∈ head.id :: seen) : id < next.queue.nextId := by
      apply Nat.lt_of_lt_of_le _ counter
      rcases List.mem_cons.mp member with same | earlier
      · simpa [same] using headBound
      · exact previous id earlier
    have nextSeparate (id : Nat) (member : id ∈ (added ++ rest).map Item.id) :
        id ∉ head.id :: seen := by
      intro already
      rw [List.map_append, List.mem_append] at member
      rcases member with inserted | older
      · exact (Nat.not_lt_of_ge (bounds id inserted).1) (by
          rcases List.mem_cons.mp already with same | earlier
          · simpa [same] using headBound
          · exact previous id earlier)
      · rcases List.mem_cons.mp already with same | earlier
        · exact distinct.1 (by simpa [same] using older)
        · exact separate id (List.mem_cons_of_mem head.id older) earlier
    obtain ⟨unique, avoids⟩ := ih (head.id :: seen) nextDistinct nextBound nextPrevious nextSeparate
    refine ⟨List.nodup_cons.mpr ⟨fun mem => avoids head.id mem (by simp), unique⟩, ?_⟩
    intro id member already
    rcases List.mem_cons.mp member with same | later
    · exact separate id (List.mem_cons.mpr (Or.inl same)) already
    · exact avoids id later (List.mem_cons_of_mem head.id already)

private theorem SplicedRun.done {p : Params} {key : Option Nat} {q final : QState}
    {pending : List Item} {ids : List Nat} (runs : SplicedRun p key [] q pending final ids)
    (jobs : final.queue.jobs = []) (fuel : Nat) (progressed : Bool) :
    drain p ((fuel + 1) + ids.length) q ⟨[key], progressed⟩ = .done final ∧
      executionIds (fireTrace p ((fuel + 1) + ids.length) q ⟨[key], progressed⟩) = ids := by
  obtain ⟨progress, trace, drained, traced, executed, idle⟩ := runs.trace (fuel + 1) progressed
  have empty (k : Option Nat) : items final.queue k = [] := by simp [items_of_only idle]
  rw [fireTrace_empty_without_work p final empty jobs, List.append_nil] at traced
  exact ⟨drained.trans (drain_idle p fuel final _ key idle jobs), by rw [traced, executed]⟩

theorem runText_insertedHook_splices_once (p : Params) (q start final : QState) (text : Bytes)
    (scan : Scan) (fuel : Nat) (hook tail : List Item) (ids : List Nat)
    (inserted : runText p q (some 0) text = drain p ((fuel + 1) + ids.length) start scan)
    (scans : scan.keys = [some 0])
    (runs : SplicedRun p (some 0) [] start (hook ++ tail) final ids)
    (jobs : final.queue.jobs = []) (distinct : ((hook ++ tail).map Item.id).Nodup)
    (bounded : ∀ id ∈ (hook ++ tail).map Item.id, id < start.queue.nextId) :
    runText p q (some 0) text = .done final ∧
      executionIds (fireTrace p ((fuel + 1) + ids.length) start scan) = ids ∧
      ((hook ++ tail).map Item.id).Sublist ids ∧ ids.Nodup := by
  obtain ⟨keys, progressed⟩ := scan
  change keys = [some 0] at scans
  subst keys
  obtain ⟨drained, executed⟩ := runs.done jobs fuel progressed
  exact ⟨inserted.trans drained, executed, runs.pending_sublist,
    (runs.distinct_ids [] distinct bounded (by simp) (by simp)).1⟩

theorem resumedHook_fires_once (p : Params) (q final : QState) (key : Option Nat)
    (head : Item) (hook tail : List Item) (progressed : Bool) (fuel : Nat) (ids : List Nat)
    (resumed : head.phase = .continued)
    (queued : items q.queue key = head :: hook ++ tail)
    (runs : SplicedRun p key [] ⟨q.state, setItems q.queue key (hook ++ tail)⟩ (hook ++ tail) final ids)
    (jobs : final.queue.jobs = []) (distinct : (head.id :: (hook ++ tail).map Item.id).Nodup)
    (bounded : ∀ id ∈ head.id :: (hook ++ tail).map Item.id, id < q.queue.nextId) :
    drain p (((fuel + 1) + ids.length) + 1) q ⟨[key], progressed⟩ = .done final ∧
      executionIds (fireTrace p (((fuel + 1) + ids.length) + 1) q ⟨[key], progressed⟩) = ids ∧
      ((hook ++ tail).map Item.id).Sublist ids ∧ (head.id :: ids).Nodup := by
  let next : QState := ⟨q.state, setItems q.queue key (hook ++ tail)⟩
  have fired : fireItem p q.state q.queue key head = .ok next := by
    simp [fireItem, next, resumed, queued]
  have picked := action_queued_head p q key head (hook ++ tail) progressed queued (by simp [resumed])
  have step : advance p q (action p q.queue ⟨[key], progressed⟩) ⟨[key], progressed⟩ =
      .ok (next, ⟨[key], progressed⟩) := by
    simp [picked, advance, fired, resumed]
  obtain ⟨drained, traced⟩ := runs.done jobs fuel progressed
  obtain ⟨notIn, unique⟩ := List.nodup_cons.mp distinct
  obtain ⟨orderedUnique, avoids⟩ := runs.distinct_ids [head.id] unique
    (fun id member => bounded id (List.mem_cons_of_mem _ member))
    (fun id member => bounded id (List.mem_cons.mpr (Or.inl (by simpa using member))))
    (fun id member seen => notIn (by simpa [List.mem_singleton.mp seen] using member))
  refine ⟨by simpa only [drain, step] using drained, ?_, runs.pending_sublist,
    List.nodup_cons.mpr ⟨fun member => avoids head.id member (by simp), orderedUnique⟩⟩
  rw [fireTrace, step, picked]
  simpa [executionIds, observeFiring, resumed] using traced

private def waitingHookStart (event : Bool) : QState :=
  let wait := if event then "wait-for -E @release" else "wait-for channel"
  let outer : Options.Entry := ⟨bytes "@outer", .scalar (.string
    (bytes (wait ++ "; set-hook -R @inner; display-message -p hook")))⟩
  let inner : Options.Entry := ⟨bytes "@inner", .scalar (.string
    (bytes "run-shell -C { display-message -p job }; display-message -p inner"))⟩
  let options := Options.options_replace
    (Options.options_replace scheduleState.options .globalSession outer) .globalSession inner
  ⟨{ scheduleState with options }, {}⟩

set_option maxRecDepth 8192 in
theorem case_waitingHook_and_nested_job (event : Bool) :
    let q := waitingHookStart event
    let text := bytes "set-hook -R @outer; display-message -p tail"
    let initial := textInput scheduleParams q (some 0) text
    executionIds (fireTrace scheduleParams 16 initial (startScan initial.state)) = [2, 5] ∧
    (match runText scheduleParams q (some 0) text with
     | .blocked waiting =>
       let signal := if event then bytes "set-hook -E @release" else bytes "wait-for -S channel"
       let resumed := textInput scheduleParams waiting (some 1) signal
       let trace := fireTrace scheduleParams 16 resumed (startScan resumed.state)
       (trace.map (fun firing => firing.item.id) == [9, 5, 6, 11, 11, 14, 12, 7, 3]) &&
       (executionIds trace == [9, 6, 11, 14, 12, 7, 3]) &&
       (match runText scheduleParams waiting (some 1) signal with
        | .done final => final.queue.output.map Output.line == ["job", "inner", "hook", "tail"].map bytes
        | _ => false)
     | _ => false) = true := by
  cases event <;> decide +kernel

end Tmuxspec.Server.Queue
