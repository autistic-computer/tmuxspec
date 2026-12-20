import Tmuxspec.Server.QueueInterleaveThm

namespace Tmuxspec.Server.Queue

def queuedLength (q : QState) : Nat := (q.queue.queues.map (fun e => e.2.length)).sum

structure WakePredecessors (p : Params) (key : Option Nat) (head : Item)
    (admitted : QState → Prop) : Prop where
  live : ∀ q, admitted q → (items q.queue key).head? = some head → key ∈ (startScan q.state).keys
  consume : ∀ q scan other item remaining, admitted q →
    (items q.queue key).head? = some head →
    action p q.queue scan = .fire other item remaining → other ≠ key →
    ∃ next, fireItem p q.state q.queue other item = .ok next ∧
      admitted next ∧ (items next.queue key).head? = some head ∧ queuedLength next < queuedLength q

private theorem mem_dropWhile_of_ready {q : QueueData} {key : Option Nat}
    (ready : (items q key).head?.any (·.phase != .waiting) = true)
    (keys : List (Option Nat)) (member : key ∈ keys) :
    key ∈ keys.dropWhile (fun k => !((items q k).head?.any (·.phase != .waiting))) := by
  induction keys with
  | nil => simp at member
  | cons k rest ih =>
    simp only [List.dropWhile_cons]
    cases other : (items q k).head?.any (·.phase != .waiting) with
    | true => simpa [other] using member
    | false =>
      have unequal : key ≠ k := by
        intro eq
        subst k
        rw [ready] at other
        cases other
      simpa [other] using ih ((List.mem_cons.mp member).resolve_left unequal)

private theorem action_before_continued (p : Params) (q : QState) (scan : Scan)
    (key : Option Nat) (head : Item) (queued : (items q.queue key).head? = some head)
    (continued : head.phase = .continued)
    (scanReady : key ∈ scan.keys ∨ scan.progressed = true) :
    (action p q.queue scan = .rescan ∧ key ∉ scan.keys) ∨
    ∃ other item remaining, action p q.queue scan = .fire other item remaining ∧
      (key ∈ scan.keys → key ∈ remaining) := by
  let skip := fun k => !((items q.queue k).head?.any (·.phase != .waiting))
  have inRest : key ∈ scan.keys → key ∈ scan.keys.dropWhile skip :=
    mem_dropWhile_of_ready (by simp [queued, continued]) scan.keys
  have act : action p q.queue scan =
    (match scan.keys.dropWhile skip with
     | other :: rest =>
       match (items q.queue other).head? with
       | some item => .fire other item (other :: rest)
       | none => .stop
     | [] => if scan.progressed then .rescan
       else if q.queue.jobs.isEmpty then .stop
       else match (p.chooseJob (q.queue.jobs.map (·.id))).bind
            (fun id => q.queue.jobs.find? (·.id == id)) with
         | some job => .complete job
         | none => .outside (Parse.bytes "asynchronous completion order unavailable")) := rfl
  cases dropped : scan.keys.dropWhile skip with
  | nil =>
    have absent : key ∉ scan.keys := by
      intro present
      simpa [dropped] using inRest present
    exact Or.inl ⟨by simp [act, dropped, scanReady.resolve_left absent], absent⟩
  | cons other rem =>
    have first := List.head?_dropWhile_not skip scan.keys
    rw [dropped] at first
    cases item : (items q.queue other).head? with
    | none => simp [skip, item] at first
    | some head =>
      exact Or.inr ⟨other, head, other :: rem, by simp [act, dropped, item],
        fun present => by simpa [dropped] using inRest present⟩

theorem continued_head_within (p : Params) (key : Option Nat) (head : Item)
    (admitted : QState → Prop) (predecessors : WakePredecessors p key head admitted)
    (continued : head.phase = .continued) (q : QState) (scan : Scan) (fuel : Nat)
    (allowed : admitted q) (queued : (items q.queue key).head? = some head)
    (scanReady : key ∈ scan.keys ∨ scan.progressed = true)
    (enough : queuedLength q + 1 + (if key ∈ scan.keys then 0 else 1) ≤ fuel) :
    ∃ f ∈ fireTrace p fuel q scan, f.identity = (key, head.id) ∧ f.item = head := by
  induction fuel generalizing q scan with
  | zero => omega
  | succ fuel ih =>
    rcases action_before_continued p q scan key head queued continued scanReady with
      ⟨rescan, absent⟩ | ⟨other, item, remaining, picked, retained⟩
    · have live := predecessors.live q allowed queued
      have bound : queuedLength q + 1 ≤ fuel := by simp [absent] at enough; omega
      obtain ⟨f, present, id⟩ :=
        ih q (startScan q.state) allowed queued (Or.inl live) (by simpa [live] using bound)
      have ran : advance p q (action p q.queue scan) scan = .ok (q, startScan q.state) := by
        simp [rescan, advance]
      rw [fireTrace_advance p fuel q q scan (startScan q.state) ran, rescan]
      exact ⟨f, present, id⟩
    · by_cases same : other = key
      · subst other
        have eq : item = head := by
          have first := (action_fire_spec p q.queue scan key item remaining picked).1
          rw [queued] at first
          exact (Option.some.inj first).symm
        subst item
        let next : QState := ⟨q.state, setItems q.queue key ((items q.queue key).drop 1)⟩
        have fired : fireItem p q.state q.queue key head = .ok next := by
          simp [fireItem, continued, next]
        let resume : Scan := ⟨remaining, scan.progressed ||
          (head.phase == .fresh && !((itemAt next.queue head.id).any (·.phase == .waiting)))⟩
        have ran : advance p q (action p q.queue scan) scan = .ok (next, resume) := by
          simp only [picked, advance, fired, resume]
        rw [fireTrace_advance p fuel q next scan resume ran, picked]
        exact ⟨observeFiring key head q next, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨next, fired, valid, still, decreases⟩ :=
          predecessors.consume q scan other item remaining allowed queued picked same
        let resume : Scan := ⟨remaining, scan.progressed ||
          (item.phase == .fresh && !((itemAt next.queue item.id).any (·.phase == .waiting)))⟩
        have ran : advance p q (action p q.queue scan) scan = .ok (next, resume) := by
          simp only [picked, advance, fired, resume]
        have keepsScan : key ∈ resume.keys ∨ resume.progressed = true :=
          scanReady.imp retained (fun progress => by simp [resume, progress])
        have bound : queuedLength next + 1 + (if key ∈ resume.keys then 0 else 1) ≤ fuel := by
          by_cases here : key ∈ scan.keys
          · have stays : key ∈ resume.keys := retained here
            simp [here] at enough
            simp [stays]
            omega
          · simp [here] at enough
            by_cases stays : key ∈ resume.keys <;> simp [stays] <;> omega
        obtain ⟨f, present, id⟩ := ih next resume valid still keepsScan bound
        rw [fireTrace_advance p fuel q next scan resume ran, picked]
        exact ⟨f, List.mem_cons_of_mem _ present, id⟩

theorem signal_woken_head_within (p : Params) (q : QState) (scan : Scan)
    (signalKey key : Option Nat) (sig head : Item) (prep : Prepared) (cmd : Command)
    (name : Bytes) (ch : Channel) (tail : List Item) (remaining : List (Option Nat))
    (admitted : QState → Prop)
    (picked : action p q.queue scan = .fire signalKey sig remaining)
    (ready : ReadyCommand p q signalKey sig cmd prep)
    (channel : ChannelCommand prep.command name) (flag : prep.command.has 'S' = true)
    (lookup : get q.queue.channels name = some ch) (member : ch.waiters.contains head.id = true)
    (different : signalKey ≠ key)
    (headQueue : items q.queue key = { head with phase := .waiting } :: tail)
    (quiet : (p.metadata cmd.name).afterHook = false)
    (allowed : admitted (signalAfter p q signalKey sig prep name ch))
    (signalRemoved : itemAt (signalAfter p q signalKey sig prep name ch).queue sig.id = none)
    (predecessors : WakePredecessors p key { head with phase := .continued } admitted) :
    let next := signalAfter p q signalKey sig prep name ch
    ∃ f ∈ (fireTrace p (queuedLength next + 3) q scan).drop 1,
      f.identity = (key, head.id) ∧ f.item.phase = .continued := by
  let result : ChannelResult :=
    ⟨removeWoken { ch with waiters := [] }, ch.waiters, .normal, none⟩
  let data := waitData (begun p q sig) name result
  let next := signalAfter p q signalKey sig prep name ch
  let resumed := { head with phase := .continued }
  have oldChannels : get (begun p q sig).channels name = some ch := by
    rw [(begun_work p q sig).channels]
    exact lookup
  have nonempty : ch.waiters ≠ [] := by
    intro empty
    simp [empty] at member
  have signal := step_wait_signal q.state (begun p q sig) prep name channel flag ch oldChannels nonempty
  have planned : plan p q.state (begun p q sig) prep = .ok (.complete data .normal) := by
    have ran := waitFor_commandLine_of_nonerror signal (by decide)
      (contextAt (begun p q sig) prep.parent.context).commandLine
    simp [plan, channel.command, channel.ordinary, ran, Except.map, data, result]
  have fired : fireItem p q.state q.queue signalKey sig = .ok next := ready.completes planned quiet
  have woke : (items next.queue key).head? = some resumed := by
    change (items (queueAfter p q.state data signalKey prep .normal) key).head? = _
    let guarded := guard p q.state data prep.parent.client "end" (contextAt data prep.parent.context).control
    change (items (setItems guarded signalKey ((items guarded signalKey).drop 1)) key).head? = _
    rw [items_set_other _ _ _ _ different]
    have same : items guarded key = items data key := by
      simp [items, (guard_work p q.state data prep.parent.client "end"
        (contextAt data prep.parent.context).control).queues, guarded]
    rw [same]
    unfold data waitData
    rw [items_continueItems]
    have before : items (setChannel (begun p q sig) name result.channel) key = items q.queue key := by
      simp [items, setChannel, (begun_work p q sig).queues]
    rw [before, headQueue]
    have registered : head.id ∈ ch.waiters := by simpa using member
    simp [registered, resumed, result]
  let scan' : Scan := ⟨remaining, true⟩
  have ran : advance p q (action p q.queue scan) scan = .ok (next, scan') := by
    simp [picked, advance, fired, ready.fresh, show itemAt next.queue sig.id = none from signalRemoved, scan']
  obtain ⟨f, present, id, item⟩ := continued_head_within p key resumed admitted predecessors rfl next scan'
    (queuedLength next + 2) allowed woke (Or.inr rfl) (by split <;> omega)
  change ∃ f ∈ (fireTrace p ((queuedLength next + 2) + 1) q scan).drop 1,
    f.identity = (key, head.id) ∧ f.item.phase = .continued
  rw [fireTrace_advance p _ q next scan scan' ran, picked]
  refine ⟨f, present, id, ?_⟩
  rw [item]

private def wakeFixture : QState :=
  let name := Parse.bytes "release"
  let waiter : Item := ⟨1, .command (mkWaitCmd [] name), 0, some 0, .waiting⟩
  let signal : Item := ⟨2, .command (mkWaitCmd ['S'] name), 0, some 1, .fresh⟩
  let queues := [(none, [queueFixtureNoop 3 none, queueFixtureNoop 4 none]),
    (some 0, [waiter]), (some 1, [signal])]
  let data : QueueData := {
    queues := queues
    channels := [(name, { waiters := [waiter.id] })]
    nextId := 5 }
  ⟨queueFixtureState, data⟩

theorem case_signal_wakeup_after_rescan :
    let scan : Scan := ⟨[some 1], false⟩
    let reached := fireTrace Cases.params 5 wakeFixture scan
    (fireTrace Cases.params 4 wakeFixture scan).map Firing.identity =
      [(some 1, 2), (none, 3), (none, 4)] ∧
    reached.map Firing.identity = [(some 1, 2), (none, 3), (none, 4), (some 0, 1)] ∧
    reached.getLast?.map (·.item.phase) = some .continued := by
  decide +kernel

end Tmuxspec.Server.Queue
