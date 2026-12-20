import Tmuxspec.Server.SessionsWfNewSession

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

def chooseNewSlot (st : State) (s : Session) (target : Find.FindState) (cmd : Parse.Cmd)
    (scanned : Bool) : State × Session × Option Nat :=
  let idx := targetIndex target
  let anchor := if scanned then none else target.link.bind (fun l => linkAt s l.index)
  if has cmd 'a' || has cmd 'b' then
    match shuffle st s anchor (has cmd 'b') with
    | some (state, shifted, i, _) => (state, shifted, some i)
    | none => (st, s, idx)
  else (st, s, idx)

theorem chooseNewSlot_spec {st : State} {s : Session} (target : Find.FindState) (cmd : Parse.Cmd)
    (scanned : Bool) (wf : WellFormed st) (member : s ∈ st.sessions) :
    let (state, t, index) := chooseNewSlot st s target cmd scanned
    WellFormed state ∧ t ∈ state.sessions ∧ state.nextPane = st.nextPane ∧
      (state = st ∨ ∃ i, index = some i ∧ linkAt t i = none) := by
  unfold chooseNewSlot
  by_cases shifts : (has cmd 'a' || has cmd 'b') = true
  · simp only [shifts, ite_true]
    cases shifted : shuffle st s
      (if scanned then none else target.link.bind (fun l => linkAt s l.index)) (has cmd 'b') with
    | none => exact ⟨wf, member, rfl, Or.inl rfl⟩
    | some result =>
      rcases result with ⟨state, t, index, key⟩
      have sh := shuffle_spec wf member shifted
      exact ⟨sh.wellFormed, sh.member, by rw [sh.state]; rfl, Or.inr ⟨index, rfl, sh.free⟩⟩
  · simp only [shifts]
    exact ⟨wf, member, rfl, Or.inl rfl⟩

def currentReplacementFork (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Bool :=
  let path : CommandM Bool := do
    let target ← resolve g st inv (flag cmd 't') .window { windowIndex := true }
    let argv := positionals cmd
    if has cmd 'E' || argv == [[]] || !has cmd 'k' || g.panePid st.nextPane != 0 then return false
    let s ← resolvedSession st target
    if s.group.isSome then return false
    let name ← useName g st inv (sessionScope s) (flag cmd 'n') "window"
    let (existing, scanned) ← existingWindow g st inv cmd s (targetIndex target) name
    if existing.isSome then return false
    let (_, t, idx) := chooseNewSlot st s target cmd scanned
    return idx == some t.current && (linkAt t t.current).isSome
  path.toOption.getD false

def occupiedCurrentSlot (s : Session) (target : Find.FindState) (cmd : Parse.Cmd)
    (scanned : Bool) : Bool :=
  let anchor := if scanned then none else target.link.bind (fun l => linkAt s l.index)
  if (has cmd 'a' || has cmd 'b') && (shuffleRange s anchor (has cmd 'b')).isSome then false
  else targetIndex target == some s.current && (linkAt s s.current).isSome

theorem chooseNewSlot_occupiedCurrentSlot (st : State) (s : Session) (target : Find.FindState)
    (cmd : Parse.Cmd) (scanned : Bool) :
    (let (_, t, idx) := chooseNewSlot st s target cmd scanned
     idx == some t.current && (linkAt t t.current).isSome) =
      occupiedCurrentSlot s target cmd scanned := by
  unfold chooseNewSlot occupiedCurrentSlot
  by_cases shift : (has cmd 'a' || has cmd 'b') = true
  · simp only [shift, ite_true, Bool.true_and, shuffle_eq_range]
    cases found : shuffleRange s (if scanned then none else target.link.bind (fun l => linkAt s l.index))
      (has cmd 'b') with
    | none => rfl
    | some range =>
      obtain ⟨start, free⟩ := range
      simp only [Option.map_some, Option.isSome_some, ite_true]
      by_cases current : start = (shiftedSession s (shiftIndex start free)).current
      · rw [← current, shuffleRange_vacant found]
        simp
      · simp [current]
  · simp [shift]

def currentReplacementForkInput (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Bool :=
  let path : CommandM Bool := do
    let target ← resolve g st inv (flag cmd 't') .window { windowIndex := true }
    let argv := positionals cmd
    if has cmd 'E' || argv == [[]] || !has cmd 'k' || g.panePid st.nextPane != 0 then return false
    let s ← resolvedSession st target
    if s.group.isSome then return false
    let name ← useName g st inv (sessionScope s) (flag cmd 'n') "window"
    let (existing, scanned) ← existingWindow g st inv cmd s (targetIndex target) name
    if existing.isSome then return false
    return occupiedCurrentSlot s target cmd scanned
  path.toOption.getD false

theorem currentReplacementFork_eq_input (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    currentReplacementFork g st inv cmd = currentReplacementForkInput g st inv cmd := by
  have slot (s : Session) (target : Find.FindState) (scanned : Bool) :
      ((chooseNewSlot st s target cmd scanned).2.2 ==
        some (chooseNewSlot st s target cmd scanned).2.1.current &&
        (linkAt (chooseNewSlot st s target cmd scanned).2.1
          (chooseNewSlot st s target cmd scanned).2.1.current).isSome) =
        occupiedCurrentSlot s target cmd scanned :=
    chooseNewSlot_occupiedCurrentSlot st s target cmd scanned
  simp only [currentReplacementFork, currentReplacementForkInput, slot]

theorem currentReplacementFork_required {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (collision : currentReplacementFork g st inv cmd = true) :
    has cmd 'k' = true ∧ g.panePid st.nextPane = 0 := by
  unfold currentReplacementFork at collision
  cases result : resolve g st inv (flag cmd 't') .window { windowIndex := true } with
  | error e => simp [result, bind, Except.bind, Except.toOption] at collision
  | ok target =>
    by_cases k : has cmd 'k' = true
    · by_cases pid : g.panePid st.nextPane = 0
      · exact ⟨k, pid⟩
      · simp [result, k, pid, bind, Except.bind, pure, Except.pure, Except.toOption] at collision
    · simp [result, k, bind, Except.bind, pure, Except.pure, Except.toOption] at collision

theorem existingWindow_outcomes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (index : Option Nat) (name : Option Bytes) :
    Outcomes (existingWindow g st inv cmd s index name)
      (fun result => ∀ l, result.1 = some l → l ∈ s.links) (OrdinaryFailure st) := by
  unfold existingWindow
  by_cases reuse : (!has cmd 'S') = true
  · simp [reuse, Outcomes, pure, Except.pure]
  · simp only [reuse]
    cases index with
    | some idx => exact fun l eq => (link_lookup eq).1
    | none =>
      cases name with
      | none => simp [Outcomes, pure, Except.pure]
      | some name =>
        refine (expand_outcomes ..).bind fun text _ => ?_
        let matching := s.links.filter fun l => (windowById st l.window).any (·.name == text)
        by_cases many : matching.length > 1
        · simp only [matching] at many
          simp only [many, ite_true]
          exact Or.inl ⟨_, _, rfl⟩
        · simp only [matching] at many
          simp only [many]
          intro l eq
          exact (List.mem_filter.mp (List.mem_of_head? eq)).1

theorem spawnLinked_outcomes (g : Given) (original st : State) (s : Session) (cmd : Parse.Cmd)
    (rq : SpawnRequest) (wf : WellFormed st) (member : s ∈ st.sessions)
    (changed : st = original ∨ ∃ i, rq.index = some i ∧ linkAt s i = none)
    (safe : ∀ i, spawnIndex g st s rq = some i → spawnForkFails g st rq = true →
      ((linkAt s i).isSome && !rq.overwrite) = false →
      ((linkAt s i).isSome && s.current == i) = false) :
    Outcomes (spawnWindow g st s rq) (fun out => WellFormed out.1)
      (fun e => Preserved original cmd (atomicOutside original e)) := by
  cases ei : spawnIndex g st s rq with
  | none =>
    have same : st = original := changed.resolve_right (by
      rintro ⟨i, idx, _⟩
      simp [spawnIndex, idx] at ei)
    unfold spawnWindow
    change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = none at ei
    simp only [ei]
    subst st
    exact ordinary_atomic wf (Or.inl ⟨_, _, rfl⟩)
  | some i =>
    cases overwrite : ((linkAt s i).isSome && !rq.overwrite) with
    | true =>
      have same : st = original := changed.resolve_right (by
        rintro ⟨j, idx, vacant⟩
        have eq : j = i := by simpa [spawnIndex, idx] using ei
        subst j
        simp [vacant] at overwrite)
      unfold spawnWindow
      change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = some i at ei
      simp only [ei, overwrite, ite_true]
      subst st
      exact ordinary_atomic wf (Or.inl ⟨_, _, rfl⟩)
    | false =>
      rw [spawnWindow_at ei overwrite]
      have opened := StagedWF.of_open (OpenWF.of_wellFormed wf []) s.id
      have p := prepareSlot_spec (idx := i) opened member
      have valid := wf.sessionsValid s member
      have counters : spawnForkFails g (prepareSlot st s i).1 rq = spawnForkFails g st rq := by
        simp only [spawnForkFails, p.paneCounter]
      cases fork : spawnForkFails g st rq with
      | false =>
        exact (spawnAtSlot_success p (counters.trans fork) (fun direct =>
          preparedCurrent p valid (Bool.or_eq_false_iff.mp direct).2)).mono
            (fun _ h => h) (fun _ impossible => impossible.elim)
      | true =>
        rw [spawnAtSlot_failure_eq (counters.trans fork)]
        exact preserved_atomic (spawnFailure_preserved original cmd _ _
          (spawnReserved_wf (prepared_close p (preparedCurrent p valid (safe i ei fork overwrite)))))

theorem forkSlot_false {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {t target s name scanned state i index}
    (safe : currentReplacementFork g st inv cmd = false)
    (resolved : resolve g st inv (flag cmd 't') .window { windowIndex := true } = .ok target)
    (session : resolvedSession st target = .ok s)
    (named : useName g st inv (sessionScope s) (flag cmd 'n') "window" = .ok name)
    (existing : existingWindow g st inv cmd s (targetIndex target) name = .ok (none, scanned))
    (nogroup : s.group.isSome = false)
    (choice : chooseNewSlot st s target cmd scanned = (state, t, index))
    (counter : state.nextPane = st.nextPane)
    (rq : SpawnRequest) (rqIndex : rq.index = index)
    (rqEmpty : rq.empty = (has cmd 'E' || positionals cmd == [[]]))
    (rqKill : rq.overwrite = has cmd 'k')
    (chosen : spawnIndex g state t rq = some i) (fork : spawnForkFails g state rq = true)
    (overwrite : ((linkAt t i).isSome && !rq.overwrite) = false) :
    ((linkAt t i).isSome && t.current == i) = false := by
  cases victim : linkAt t i with
  | none => rfl
  | some victim =>
    have kill : has cmd 'k' = true := by simpa [victim, rqKill] using overwrite
    have empty := Bool.and_eq_true_iff.mp fork
    have flags : (has cmd 'E' || positionals cmd == [[]]) = false := by
      simpa [rqEmpty] using empty.1
    have pid : g.panePid st.nextPane = 0 := by
      simpa [counter] using empty.2
    have indexEq : index = some i := by
      cases eq : index with
      | none =>
        have vac : vacancy t (baseIndex g state t) true = some i := by simpa [spawnIndex, rqIndex, eq] using chosen
        have h := vacancy_sound vac
        simp [victim] at h
      | some j =>
        have eq2 : j = i := by simpa [spawnIndex, rqIndex, eq] using chosen
        simp [eq2]
    have detector : (index == some t.current && (linkAt t t.current).isSome) = false := by
      simpa [currentReplacementFork, resolved, session, named, existing, nogroup, choice,
        flags, kill, pid, bind, Except.bind, pure, Except.pure, Except.toOption] using safe
    by_cases eq : t.current = i
    · simp [indexEq, eq, victim] at detector
    · simp [eq]

theorem newWindow_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (safe : currentReplacementFork g st inv cmd = false) :
    Preserved st cmd (newWindow g st inv cmd) := by
  unfold newWindow
  apply finish_preserved_atomic
  refine ((resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true }).mono
    (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind_eq fun target resolved _ => ?_
  by_cases invalid : (has cmd 'E' && !(positionals cmd).isEmpty && positionals cmd != [[]]) = true
  · simp only [invalid, ite_true]
    exact ordinary_atomic wf (Or.inl ⟨_, _, rfl⟩)
  · simp only [invalid]
    refine ((resolvedSession_outcomes ..).mono (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind_eq
      fun s session member => ?_
    refine ((useName_outcomes ..).mono (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind_eq
      fun name named _ => ?_
    refine ((existingWindow_outcomes ..).mono (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind_eq
      fun ⟨existing, scanned⟩ got found => ?_
    cases existing with
    | some l =>
      have present := found l rfl
      cases det : has cmd 'd'
      · simp only [Bool.false_eq_true, ite_false]
        generalize e : select st s l.index = selected
        have a := select_wellFormed wf member ⟨l, present, rfl⟩
        rw [e] at a
        cases selected with
        | mk a' ret =>
          cases ret
          exact recalculateSizes_effect g (ok _ _) a
      · simp only [ite_true]
        exact ⟨rfl, wf⟩
    | none =>
      by_cases grouped : s.group.isSome = true
      · simp only [grouped]
        exact ordinary_atomic wf (Or.inr ⟨_, rfl⟩)
      · simp only [grouped]
        refine ((expandDirectory_outcomes g st inv (sessionScope s) (flag cmd 'c')).mono
          (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind fun path _ => ?_
        change Outcomes (match chooseNewSlot st s target cmd scanned with
          | (state, t, idx) => do
            let (state, t, link, events) ← spawnWindow g state t
              (newWindowRequest g st state inv cmd t idx name path)
            let atLink := fromLink state t link
            let step := ok state (events ++ ["after-new-window"])
            let current := if !has cmd 'd' || t.current == link.index then some atLink else none
            printResult g (withTargetClient g st inv) cmd atLink { step with current }
              "#{session_name}:#{window_index}.#{pane_index}") _ _
        have plan := chooseNewSlot_spec target cmd scanned wf member
        cases choice : chooseNewSlot st s target cmd scanned with
        | mk state rest =>
          rcases rest with ⟨t, idx⟩
          rw [choice] at plan
          refine (spawnLinked_outcomes g st state t cmd _ plan.1 plan.2.1 plan.2.2.2
            (fun i chosen fork replace => forkSlot_false safe resolved session named got
              (Bool.eq_false_iff.mpr grouped)
              choice plan.2.2.1 _ rfl rfl rfl chosen fork replace)).bind
            fun ⟨state, t, link, events⟩ valid => ?_
          exact (printResult_outcomes ..).mono (fun _ h => ⟨h.2, h.1.symm ▸ valid⟩)
            (fun _ h => atomicDeferred_preserved wf h)

end Tmuxspec.Server.Sessions
