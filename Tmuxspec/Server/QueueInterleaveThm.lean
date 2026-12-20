import Tmuxspec.Server.QueueScheduleThm

namespace Tmuxspec.Server.Queue

def queueFirings (key : Option Nat) (trace : List Firing) : List Item :=
  (trace.filter (fun f => f.key == key)).map Firing.item

def queueAlone (q : QState) (key : Option Nat) : QState :=
  { q with queue := { q.queue with queues := [(key, items q.queue key)], jobs := [] } }

theorem items_set_other (q : QueueData) (key other : Option Nat) (xs : List Item)
    (different : key ≠ other) : items (setItems q key xs) other = items q other := by
  simp only [items, setItems, get_put_diff _ _ _ _ different]

theorem fireTrace_advance (p : Params) (fuel : Nat) (q next : QState) (scan resume : Scan)
    (ran : advance p q (action p q.queue scan) scan = .ok (next, resume)) :
    fireTrace p (fuel + 1) q scan =
      match action p q.queue scan with
      | .fire key head _ => observeFiring key head q next :: fireTrace p fuel next resume
      | _ => fireTrace p fuel next resume := by
  rw [fireTrace, ran]
  rfl

def QueueEffect (key : Option Nat) (update : Item → List Item → List Item)
    (before after : QState) (a : Action) : Prop :=
  items after.queue key =
    match a with
    | .fire selected head _ =>
      if selected = key then update head (items before.queue key).tail else items before.queue key
    | _ => items before.queue key

inductive QueueExecution (p : Params) (key : Option Nat) (update : Item → List Item → List Item) :
    Nat → QState → Scan → QState → Prop where
  | nil (q : QState) (scan : Scan) : QueueExecution p key update 0 q scan q
  | step {q next final : QState} {scan resume : Scan} {fuel : Nat}
      (ran : advance p q (action p q.queue scan) scan = .ok (next, resume))
      (effect : QueueEffect key update q next (action p q.queue scan))
      (rest : QueueExecution p key update fuel next resume final) :
      QueueExecution p key update (fuel + 1) q scan final

inductive QueueOrder (update : Item → List Item → List Item) :
    List Item → List Item → List Item → Prop where
  | nil (remaining : List Item) : QueueOrder update remaining [] remaining
  | cons {head : Item} {rest trace remaining : List Item} (ready : head.phase ≠ .waiting)
      (later : QueueOrder update (update head rest) trace remaining) :
      QueueOrder update (head :: rest) (head :: trace) remaining

theorem QueueExecution.projects {p : Params} {key : Option Nat}
    {update : Item → List Item → List Item} {fuel : Nat} {q final : QState} {scan : Scan}
    (runs : QueueExecution p key update fuel q scan final) :
    QueueOrder update (items q.queue key) (queueFirings key (fireTrace p fuel q scan))
      (items final.queue key) := by
  induction runs with
  | nil => exact .nil _
  | @step q next final scan resume fuel ran effect rest ih =>
    rw [fireTrace_advance p fuel q next scan resume ran]
    unfold QueueEffect at effect
    cases act : action p q.queue scan with
    | fire selected head rem =>
      rw [act] at effect
      by_cases same : selected = key
      · subst selected
        have ⟨first, ready⟩ := action_fire_spec p q.queue scan key head rem act
        cases xs : items q.queue key with
        | nil => simp [xs] at first
        | cons item tail =>
          have eq : item = head := by simpa [xs] using first
          subst item
          simp only [↓reduceIte, xs, List.tail_cons] at effect
          rw [effect] at ih
          simpa [queueFirings, observeFiring] using QueueOrder.cons ready ih
      · simp [same] at effect
        rw [effect] at ih
        simpa [queueFirings, observeFiring, same] using ih
    | rescan | complete | stop | outside =>
      rw [act] at effect
      simpa only [effect] using ih

theorem QueueOrder.eq_of_idle {update : Item → List Item → List Item}
    {start left right leftEnd rightEnd : List Item}
    (a : QueueOrder update start left leftEnd) (b : QueueOrder update start right rightEnd)
    (idleA : leftEnd.head?.all (·.phase == .waiting) = true)
    (idleB : rightEnd.head?.all (·.phase == .waiting) = true) : left = right := by
  induction a generalizing right rightEnd with
  | nil remaining =>
    cases b with
    | nil => rfl
    | cons ready _ => simp [ready] at idleA
  | cons ready _ ih =>
    cases b with
    | nil => simp [ready] at idleB
    | cons _ later => exact congrArg (List.cons _) (ih later idleA idleB)

theorem QueueOrder.pops {start trace remaining : List Item}
    (order : QueueOrder (fun _ tail => tail) start trace remaining) :
    trace ++ remaining = start := by
  induction order with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

theorem trace_projection_eq {p : Params} {key : Option Nat}
    {update : Item → List Item → List Item} {fuel soloFuel : Nat} {q final soloFinal : QState}
    {scan : Scan} (combined : QueueExecution p key update fuel q scan final)
    (solo : QueueExecution p key update soloFuel (queueAlone q key) ⟨[key], false⟩ soloFinal)
    (idle : (items final.queue key).head?.all (·.phase == .waiting) = true)
    (soloIdle : (items soloFinal.queue key).head?.all (·.phase == .waiting) = true) :
    queueFirings key (fireTrace p fuel q scan) =
      queueFirings key (fireTrace p soloFuel (queueAlone q key) ⟨[key], false⟩) := by
  have projected := solo.projects
  have start : items (queueAlone q key).queue key = items q.queue key := by
    simp [queueAlone, items, get]
  rw [start] at projected
  exact combined.projects.eq_of_idle projected idle soloIdle

theorem fireItem_continued_or_noop_queues (p : Params) (q : QState) (key : Option Nat)
    (head : Item) (kind : head.phase = .continued ∨
      head.phase = .fresh ∧ head.body = .callback .noop) :
    ∃ next, fireItem p q.state q.queue key head = .ok next ∧
      ∀ k, items next.queue k = if k = key then (items q.queue key).tail else items q.queue k := by
  have effects (data : QueueData) (same : data.queues = q.queue.queues) :
      ∀ k, items (setItems data key (items data key).tail) k =
        if k = key then (items q.queue key).tail else items q.queue k := by
    intro k
    have old (k) : items data k = items q.queue k := by simp [items, same]
    by_cases eq : k = key
    · subst k
      simp [items_set, old]
    · simp [eq, items_set_other _ _ _ _ (Ne.symm eq), old]
  rcases kind with continued | ⟨fresh, body⟩
  · refine ⟨⟨q.state, setItems q.queue key (items q.queue key).tail⟩, ?_, effects q.queue rfl⟩
    simp [fireItem, continued, List.drop_one]
  · let data := { q.queue with number := q.queue.number + 1 }
    refine ⟨⟨q.state, setItems data key (items data key).tail⟩, ?_, effects data rfl⟩
    simp [fireItem, fresh, body, runCallback, List.drop_one, data, Except.map]

theorem OrdinaryStep.firing_queues {p : Params} {q : QState} {key : Option Nat}
    {head : Item} {cmd : Command} {prep : Prepared} {step : Step} {data : QueueData}
    (ordinary : OrdinaryStep p q key head cmd prep step data) (tail : List Item)
    (queued : items q.queue key = head :: tail) :
    let next := ordinaryNext p q key prep step data
    fireItem p q.state q.queue key head = .ok next ∧
    ∀ k, items next.queue k = if k = key then remainingAfter step prep.command tail else items q.queue k := by
  have same : DelegateSame (begun p q prep.parent) data := by simpa [ordinary.parent] using ordinary.same
  have queues := (ordinaryNext_queues_gen p q key prep step data head tail same queued).1
  refine ⟨ordinary.fires, ?_⟩
  intro k
  by_cases eq : k = key
  · subst k
    simp [items, queues, get_put_same]
  · simp [items, queues, eq, get_put_diff _ _ _ _ (Ne.symm eq)]

def queueFixtureState : State :=
  { Cases.state with clients := [Cases.client "one" (some 0), Cases.client "two" (some 0)] }

def queueFixtureNoop (id : Nat) (key : Option Nat) : Item := ⟨id, .callback .noop, 0, key, .fresh⟩

private def projectionFixture : QState :=
  ⟨queueFixtureState, { queues := [(none, [queueFixtureNoop 1 none]),
    (some 0, [queueFixtureNoop 2 (some 0), queueFixtureNoop 3 (some 0)]),
    (some 1, [queueFixtureNoop 4 (some 1)])], nextId := 5 }⟩

theorem case_trace_projection :
    let q := projectionFixture
    let p := Cases.params
    let trace := fireTrace p 6 q (startScan q.state)
    let keys := (startScan q.state).keys
    trace.map Firing.identity = [(none, 1), (some 0, 2), (some 0, 3), (some 1, 4)] ∧
      keys.map (fun k => (queueFirings k trace).map Item.id) =
        keys.map (fun k => (queueFirings k (fireTrace p 3 (queueAlone q k) ⟨[k], false⟩)).map Item.id) := by
  decide +kernel

end Tmuxspec.Server.Queue
