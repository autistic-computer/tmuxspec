import Tmuxspec.Server.ClientsDispositionThm

namespace Tmuxspec.Server.Clients

theorem indexedSurvivors_clients (before after : State) :
    (indexedSurvivors before after).map Prod.snd = after.clients := by
  simp [indexedSurvivors, List.map_map, Function.comp_def, List.zipIdx_map_fst]

private theorem indexedDisposition_disposer (g : Given) (st : State) (sid : Nat)
    (rows : List (Nat × Client)) :
    rows.filterMap (fun (i, c) => (sessionDisposer g st sid c).map (i, ·)) =
      indexedDisposition g st sid rows := by
  unfold indexedDisposition
  apply congrArg (fun f => rows.filterMap f)
  funext row
  obtain ⟨i, c⟩ := row
  have edit := (dispositionEdit g st sid false c).1
  change (sessionDisposer g st sid c).orElse (fun _ => none) = _ at edit
  have exactClient : sessionDisposer g st sid c =
      afterDisposition sid false c (dispositionAction g st sid c) := by
    cases h : sessionDisposer g st sid c <;> simpa [h, Option.orElse] using edit
  exact congrArg (Option.map (i, ·)) exactClient

private theorem updateSession_ids (g : Given) (st : State) (id : Nat) (client : Client) :
    (updateSession g st id client none false true).state.sessions.map Session.id =
      st.sessions.map Session.id := by
  change (st.sessions.map (fun s => if s.id == id then { s with activity := st.clock + 1 } else s)).map
    Session.id = _
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply]
  split <;> rfl

private theorem killSelected_single_state {g : Given} {st : State} {sid : Nat} {session : Session}
    {rows : List (Nat × Client)} {change : Change st} {events : List Bytes} {exits : List (Nat × Bytes)}
    (aligned : rows.map Prod.snd = st.clients)
    (found : sessionById st sid = some session)
    (ran : killSelected g st none [sid] rows = .ok (change, events, exits)) :
    change.state = sessionRemovalState g st sid := by
  simp only [killSelected, killSelected.go, found, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.ok.injEq] at ran
  cases ran
  simp only [sessionRemovalState, ← aligned, List.filterMap_map, Function.comp_def] <;> rfl

private theorem sessionRemovalState_ids (g : Given) (st : State) (sid : Nat) :
    (sessionRemovalState g st sid).sessions.map Session.id =
      (st.sessions.map Session.id).filter (· != sid) := by
  have foldIds (moves : List (Client × Nat)) (acc : Change st) :
      (moves.foldl (fun (cur : Change st) (move : Client × Nat) =>
        cur.next (updateSession g cur.state move.2 move.1 none false true)) acc).state.sessions.map Session.id =
        acc.state.sessions.map Session.id := by
    induction moves generalizing acc with
    | nil => rfl
    | cons move rest ih =>
      rw [List.foldl_cons, ih]
      exact updateSession_ids _ _ _ _
  unfold sessionRemovalState
  change (List.foldl (fun (cur : Change st) (move : Client × Nat) =>
    cur.next (updateSession g cur.state move.2 move.1 none false true)) _ _).state.sessions.map Session.id = _
  rw [foldIds]
  simp [killOne, prune, pruneState, keepSessions, recount, List.map_map,
    List.filter_map, Function.comp_def]

def unattachedCandidate (g : Given) (st : State) (sid : Nat) : Option Session :=
  (sessionById st sid).filter (destroysUnattached g st)

def unattachedTurns (g : Given) : List Nat → State → List (State × Nat)
  | [], _ => []
  | sid :: rest, st =>
    let next := if (unattachedCandidate g st sid).isSome then sessionRemovalState g st sid else st
    (st, sid) :: unattachedTurns g rest next

def unattachedTurnVisit (g : Given) (turn : State × Nat) : Option (State × Session) :=
  (unattachedCandidate g turn.1 turn.2).map (turn.1, ·)

theorem unattachedTurns_ids (g : Given) (st : State) (ids : List Nat) :
    (unattachedTurns g ids st).map Prod.snd = ids := by
  induction ids generalizing st with
  | nil => rfl
  | cons sid rest ih => simp [unattachedTurns, ih]

theorem sweepUnattached_succeeds (g : Given) (st : State) (rows : List (Nat × Client))
    (ids : List Nat) :
    ∃ change events exits visits, sweepUnattached g st rows ids = .ok (change, events, exits, visits) := by
  induction ids generalizing st rows with
  | nil => exact ⟨_, [], [], [], rfl⟩
  | cons sid rest ih =>
    cases found : sessionById st sid with
    | none => simpa only [sweepUnattached, found] using ih st rows
    | some session =>
      cases eligible : destroysUnattached g st session with
      | false =>
        simpa [sweepUnattached, found, eligible, Bind.bind, Except.bind, Pure.pure, Except.pure]
          using ih st rows
      | true =>
        have selected : ∃ change notices exits, killSelected g st none [sid] rows = .ok (change, notices, exits) := by
          simp only [killSelected, killSelected.go, found, Bind.bind, Except.bind, Pure.pure, Except.pure]
          exact ⟨_, _, _, rfl⟩
        obtain ⟨removed, notices, exits, first⟩ := selected
        let kept := rows.filterMap fun (i, c) => (sessionDisposer g st sid c).map (i, ·)
        obtain ⟨tail, later, laterExits, visits, finished⟩ := ih removed.state kept
        refine ⟨removed.next tail, notices ++ later, exits ++ laterExits, (st, session) :: visits, ?_⟩
        simp [sweepUnattached, found, eligible, first, ← show kept = rows.filterMap
          (fun (i, c) => (sessionDisposer g st sid c).map (i, ·)) from rfl,
          finished, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem sweepUnattached_disposition {g : Given} {st : State} {ids : List Nat}
    {rows : List (Nat × Client)} {change : Change st} {events : List Bytes}
    {exits : List (Nat × Bytes)} {visits : List (State × Session)}
    (aligned : rows.map Prod.snd = st.clients)
    (ran : sweepUnattached g st rows ids = .ok (change, events, exits, visits)) :
    visits = (unattachedTurns g ids st).filterMap (unattachedTurnVisit g) ∧
    (visits.map fun (_, s) => s.id).Sublist ids ∧
    (∀ v ∈ visits, sessionById v.1 v.2.id = some v.2 ∧ destroysUnattached g v.1 v.2 = true) ∧
    change.state.sessions.map Session.id =
      (st.sessions.map Session.id).filter (fun id => !(visits.map (·.2.id)).contains id) ∧
    let replay := replayDispositionVisits g visits rows
    replay.1.map Prod.snd = change.state.clients ∧ replay.2.1 = events ∧ replay.2.2 = exits := by
  induction ids generalizing st rows events exits visits with
  | nil =>
    cases ran
    refine ⟨rfl, .slnil, by simp, ?_, aligned, rfl, rfl⟩
    exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons sid rest ih =>
    have skip (ineligible : unattachedCandidate g st sid = none)
        (tail : sweepUnattached g st rows rest = .ok (change, events, exits, visits)) := by
      obtain ⟨trace, order, snapshots, replay⟩ := ih aligned tail
      have exactTrace : visits = (unattachedTurns g (sid :: rest) st).filterMap (unattachedTurnVisit g) := by
        simpa [unattachedTurns, unattachedTurnVisit, ineligible] using trace
      exact And.intro exactTrace (And.intro (List.Sublist.cons sid order) (And.intro snapshots replay))
    rw [sweepUnattached] at ran
    cases found : sessionById st sid with
    | none =>
      exact skip (by simp [unattachedCandidate, found]) (by simpa only [found] using ran)
    | some session =>
      have key := (Sessions.session_lookup found).2
      subst sid
      cases eligible : destroysUnattached g st session with
      | false =>
        exact skip (by simp [unattachedCandidate, found, eligible])
          (by simpa [found, eligible, Bind.bind, Except.bind, Pure.pure, Except.pure] using ran)
      | true =>
        cases first : killSelected g st none [session.id] rows with
        | error cause => simp [found, eligible, first, Bind.bind, Except.bind] at ran
        | ok removal =>
          obtain ⟨removed, notices, output⟩ := removal
          have removedState := killSelected_single_state aligned found first
          have candidate : unattachedCandidate g st session.id = some session :=
            Option.filter_eq_some_iff.mpr ⟨found, eligible⟩
          obtain ⟨firstVisits, exactVisits, _, _, firstReplay⟩ := killSelected_disposition aligned first
          have one : firstVisits = [(st, session)] := by
            simpa [killSelectedVisits, found] using exactVisits
          rw [one] at firstReplay
          obtain ⟨firstRows, firstNotices, firstOutput⟩ := firstReplay
          have firstEvents : visitKillEvents g st session rows = notices := by
            simpa only [replayDispositionVisits, List.append_nil] using firstNotices
          have firstExits : visitExitLines g st session.id rows = output := by
            simpa only [replayDispositionVisits, List.append_nil] using firstOutput
          let kept := rows.filterMap fun (i, c) => (sessionDisposer g st session.id c).map (i, ·)
          have keptDef : kept = rows.filterMap
              (fun (i, c) => (sessionDisposer g st session.id c).map (i, ·)) := rfl
          have roster : kept.map Prod.snd = removed.state.clients := by
            rw [show kept = indexedDisposition g st session.id rows from indexedDisposition_disposer _ _ _ _]
            exact firstRows
          cases later : sweepUnattached g removed.state kept rest with
          | error cause => simp [found, eligible, first, ← keptDef, later,
              Bind.bind, Except.bind] at ran
          | ok result =>
            obtain ⟨tail, tailEvents, tailExits, restVisits⟩ := result
            obtain ⟨trace, order, snapshots, tailIds, tailRows, restEvents, restExits⟩ := ih roster later
            simp only [found, eligible, first, ← keptDef, later, Bool.not_true,
              Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure,
              Except.ok.injEq] at ran
            cases ran
            refine ⟨?_, .cons_cons _ order, ?_, ?_, ?_⟩
            · simp [unattachedTurns, unattachedTurnVisit, candidate, ← removedState, trace]
            · intro visit mem
              rcases List.mem_cons.mp mem with rfl | mem
              · exact ⟨found, eligible⟩
              · exact snapshots visit mem
            · change tail.state.sessions.map Session.id = _
              rw [tailIds, removedState, sessionRemovalState_ids, List.filter_filter]
              apply List.filter_congr
              intro id _
              simp [bne, Bool.not_or, Bool.and_comm]
            · simp only [replayDispositionVisits]
              rw [← indexedDisposition_disposer g st session.id rows, ← keptDef]
              exact ⟨tailRows, by rw [firstEvents, restEvents], by rw [firstExits, restExits]⟩

theorem sweepUnattached_visits {g : Given} {st : State} {rows : List (Nat × Client)} {ids : List Nat}
    (aligned : rows.map Prod.snd = st.clients) :
    (sweepUnattached g st rows ids).map (·.2.2.2) =
      .ok ((unattachedTurns g ids st).filterMap (unattachedTurnVisit g)) := by
  obtain ⟨change, events, exits, visits, ran⟩ := sweepUnattached_succeeds g st rows ids
  rw [ran]
  exact congrArg Except.ok (sweepUnattached_disposition aligned ran).1

theorem sweepUnattached_visit_iff {g : Given} {st : State} {ids : List Nat} {rows : List (Nat × Client)}
    {change : Change st} {events : List Bytes} {exits : List (Nat × Bytes)}
    {visits : List (State × Session)} (aligned : rows.map Prod.snd = st.clients)
    (ran : sweepUnattached g st rows ids = .ok (change, events, exits, visits))
    (atTurn : State) (session : Session) :
    (atTurn, session) ∈ visits ↔
      (atTurn, session.id) ∈ unattachedTurns g ids st ∧
        sessionById atTurn session.id = some session ∧ destroysUnattached g atTurn session = true := by
  rw [(sweepUnattached_disposition aligned ran).1, List.mem_filterMap]
  constructor
  · rintro ⟨⟨before, id⟩, turn, taken⟩
    cases candidate : unattachedCandidate g before id with
    | none => simp [unattachedTurnVisit, candidate] at taken
    | some found =>
      have pair : (before, found) = (atTurn, session) := by
        simpa [unattachedTurnVisit, candidate] using taken
      cases pair
      obtain ⟨lookup, eligible⟩ := Option.filter_eq_some_iff.mp candidate
      have key := (Sessions.session_lookup lookup).2
      subst id
      exact ⟨turn, lookup, eligible⟩
  · rintro ⟨turn, lookup, eligible⟩
    have candidate : unattachedCandidate g atTurn session.id = some session :=
      Option.filter_eq_some_iff.mpr ⟨lookup, eligible⟩
    exact ⟨(atTurn, session.id), turn, by simp [unattachedTurnVisit, candidate]⟩

theorem sweepUnattached_visit_id_iff {g : Given} {st : State} {ids : List Nat} {rows : List (Nat × Client)}
    {change : Change st} {events : List Bytes} {exits : List (Nat × Bytes)}
    {visits : List (State × Session)} (aligned : rows.map Prod.snd = st.clients)
    (ran : sweepUnattached g st rows ids = .ok (change, events, exits, visits))
    (atTurn : State) (sid : Nat) :
    (atTurn, sid) ∈ visits.map (fun (before, session) => (before, session.id)) ↔
      (atTurn, sid) ∈ unattachedTurns g ids st ∧ (unattachedCandidate g atTurn sid).isSome = true := by
  constructor
  · intro present
    obtain ⟨⟨before, session⟩, visit, key⟩ := List.mem_map.mp present
    obtain ⟨sameState, sameId⟩ := Prod.mk.inj key
    subst before
    subst sid
    obtain ⟨turn, lookup, eligible⟩ := (sweepUnattached_visit_iff aligned ran atTurn session).mp visit
    have candidate : unattachedCandidate g atTurn session.id = some session :=
      Option.filter_eq_some_iff.mpr ⟨lookup, eligible⟩
    exact ⟨turn, by simp [candidate]⟩
  · rintro ⟨turn, eligible⟩
    cases candidate : unattachedCandidate g atTurn sid with
    | none => simp [candidate] at eligible
    | some session =>
      obtain ⟨lookup, allowed⟩ := Option.filter_eq_some_iff.mp candidate
      have key := (Sessions.session_lookup lookup).2
      subst sid
      exact List.mem_map.mpr ⟨(atTurn, session),
        (sweepUnattached_visit_iff aligned ran atTurn session).mpr ⟨turn, lookup, allowed⟩, rfl⟩

theorem sweepUnattached_keeps_invariants {g : Given} {st : State} {ids : List Nat}
    {rows : List (Nat × Client)} (wf : WellFormed st) (clients : ClientsWF st) :
    match sweepUnattached g st rows ids with
    | .error _ => False
    | .ok (change, _, _, _) => WellFormed change.state ∧ ClientsWF change.state := by
  obtain ⟨change, events, exits, visits, ran⟩ := sweepUnattached_succeeds g st rows ids
  rw [ran]
  exact ⟨change.wellFormed wf, change.clientsWF wf clients⟩

end Tmuxspec.Server.Clients
