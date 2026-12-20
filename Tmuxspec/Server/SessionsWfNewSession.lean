import Tmuxspec.Server.SessionsWfSpawn

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

theorem allocateSession_stage {st : State} {id : Nat} {name : Bytes}
    (wf : WellFormed st) (fresh : st.nextSession ≤ id) (unused : sessionByName st name = none)
    (size : Option Bytes) (cwd : Bytes := bytes "/")
    (environment : List (Bytes × Option Bytes × Bool) := []) :
    StagedWF (allocateSession st id name size cwd environment).1 id [] := by
  have emptyCase : StagedWF (allocateSession st id name none cwd environment).1 id [] := by
    let s : Session := {
      id, name, links := [], current := 0
      created := st.clock + 1, activity := st.clock + 1, cwd, environment, winlinkTree := some .empty }
    let timed : State := { st with nextSession := id + 1, clock := st.clock + 1 }
    let base := insertSession timed s
    let state := {base with options := Options.addSession base.options id}
    have old := (StagedWF.of_open (OpenWF.of_wellFormed wf []) id).with_counters
      (id + 1) st.nextWindow st.nextPane st.nextActivePoint (st.clock + 1)
      (by omega) (Nat.le_refl _) (Nat.le_refl _)
    change StagedWF timed id [] at old
    have perm : state.sessions.Perm (s :: st.sessions) :=
      insertOrdered_perm (fun a b : Session => List.Lex (· < ·) a.name b.name) s st.sessions
    have keep (a : Session) (ha : a ∈ st.sessions) : a ∈ state.sessions :=
      perm.mem_iff.mpr (List.mem_cons_of_mem _ ha)
    have noId : id ∉ st.sessions.map Session.id := by
      intro h
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp h
      have bound := wf.sessionBound a ha
      omega
    have noOptionId : id ∉ st.options.sessions.map Prod.fst :=
      fun h => noId (wf.optionsMatch.sessions.mem_iff.mp h)
    have noTree : Options.nodeTree st.options (.session id) = none := by
      simp [Options.nodeTree, optionId_absent noOptionId]
    have opts : OptionsMatch state := by
      have options : state.options = { st.options with sessions := (id, ⟨[]⟩) :: st.options.sessions } := by
        simp [state, base, timed, insertSession, Options.addSession, noTree]
      constructor
      · rw [options]
        exact (wf.optionsMatch.sessions.cons id).trans (perm.map Session.id).symm
      · rw [options]
        exact wf.optionsMatch.windows
      · rw [options]
        exact wf.optionsMatch.panes
    change StagedWF state id []
    refine ⟨⟨(perm.map Session.id).symm.nodup
        (List.nodup_cons.mpr ⟨noId, wf.sessionIds⟩), ?_, ?_, { old.registry.windows with }⟩,
      ?_, opts, ?_, ?_, ?_, ?_⟩
    · let lt := fun a b : Session => List.Lex (· < ·) a.name b.name
      change (insertOrdered lt s st.sessions).Pairwise lt
      apply insertOrdered_pairwise lt (fun a b => List.lt_trans a b) wf.sessionOrder
      intro old hm
      have no := find_none_key (key := Session.name) unused old hm
      rcases List.le_total name old.name with forward | backward
      · exact Or.inl ((List.le_iff_lt_or_eq.mp forward).resolve_right (Ne.symm no))
      · exact Or.inr ((List.le_iff_lt_or_eq.mp backward).resolve_right no)
    · intro a ha
      rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | ha
      · exact Nat.lt_succ_self _
      · exact old.registry.sessionBound a ha
    · intro a ha
      rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | ha
      · exact ⟨by simp [s], ⟨by simp [s], by simp [s]⟩, fun impossible => (impossible rfl).elim⟩
      · exact old.sessions a ha
    · intro a ha l hl
      rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | ha
      · simp [s] at hl
      · exact wf.linkWindows a ha l hl
    · intro w hw
      obtain ⟨a, ha, l, hl, eq⟩ := wf.windowLinks w hw
      exact Or.inl ⟨a, keep a ha, l, hl, eq⟩
    · intro c hc sid eq
      obtain ⟨a, ha, aid⟩ := wf.clientSessions c hc sid eq
      exact ⟨a, keep a ha, aid⟩
    · intro m hm
      obtain ⟨a, ha, l, hl, w, hw, h1, h2, h3, pane⟩ := wf.markedPane m hm
      exact ⟨a, keep a ha, l, hl, w, hw, h1, h2, h3, pane⟩
  cases size with
  | none => exact emptyCase
  | some dims =>
    change StagedWF (putOption (allocateSession st id name none cwd environment).1 (.session id) "default-size"
      (.string dims)) id []
    exact ⟨{ emptyCase.registry with windows := { emptyCase.registry.windows with } },
      emptyCase.sessions, putOption_match emptyCase.options _ _ _, emptyCase.linked,
      emptyCase.hosted, emptyCase.clients, emptyCase.mark⟩

theorem allocateSession_member (st : State) (id : Nat) (name : Bytes) (size : Option Bytes)
    (cwd : Bytes := bytes "/") (environment : List (Bytes × Option Bytes × Bool) := []) :
    (allocateSession st id name size cwd environment).2 ∈ (allocateSession st id name size cwd environment).1.sessions := by
  cases size <;> unfold allocateSession <;> dsimp [tick, putOption] <;>
    exact (insertOrdered_perm (fun a b : Session => List.Lex (· < ·) a.name b.name) _ _).mem_iff.mpr
      (by simp)

theorem discardEmpty_wf {st : State} {s : Session}
    (wf : StagedWF st s.id []) (member : s ∈ st.sessions)
    (empty : s.links = []) (noClients : ∀ c ∈ st.clients, c.session ≠ some s.id) :
    WellFormed (discardSessionTree st s.id) := by
  let after := discardSessionTree st s.id
  have stay (a : Session) : a ∈ after.sessions ↔ a ∈ st.sessions ∧ a.id ≠ s.id := by
    simp [after, discardSessionTree, removeSession]
  have sub : after.sessions.Sublist st.sessions := List.filter_sublist
  have idAbsent (a : Session) (ha : a ∈ st.sessions) (hl : ∃ l, l ∈ a.links) : a.id ≠ s.id := by
    intro eq
    have eqS := registryId_inj Session.id wf.registry.sessionIds ha member eq
    subst a
    simp [empty] at hl
  have reg : RegistryWF after :=
    { wf.registry.windows with
      sessionIds := (sub.map _).nodup wf.registry.sessionIds
      sessionOrder := wf.registry.sessionOrder.sublist sub
      sessionBound := fun a ha => wf.registry.sessionBound a (sub.mem ha)
      sessionsValid := fun a ha =>
        let v := wf.sessions a (sub.mem ha)
        ⟨v.order, v.current ((stay a).mp ha).2, v.history⟩ }
  refine ⟨reg, ?_, ?_⟩
  · constructor
    · exact fun a ha l hl => wf.linked a (sub.mem ha) l hl
    · intro w hw
      obtain ⟨a, ha, l, hl, eq⟩ := (wf.hosted w hw).resolve_right (by simp)
      exact ⟨a, (stay a).mpr ⟨ha, idAbsent a ha ⟨l, hl⟩⟩, l, hl, eq⟩
    · intro c hc id eq
      obtain ⟨a, ha, aid⟩ := wf.clients c hc id eq
      have distinct : a.id ≠ s.id := fun same =>
        noClients c hc (eq.trans (congrArg some (aid.symm.trans same)))
      exact ⟨a, (stay a).mpr ⟨ha, distinct⟩, aid⟩
    · intro m hm
      obtain ⟨a, ha, l, hl, w, hw, aid, idx, wid, pane⟩ := wf.mark m hm
      exact ⟨a, (stay a).mpr ⟨ha, idAbsent a ha ⟨l, hl⟩⟩, l, hl, w, hw, aid, idx, wid, pane⟩
  · refine ⟨?_, wf.options.windows, wf.options.panes⟩
    change ((st.options.sessions.filter (·.1 != s.id)).map Prod.fst).Perm
      ((st.sessions.filter (·.id != s.id)).map Session.id)
    rw [map_filter_key Prod.fst (· != s.id), map_filter_key Session.id (· != s.id)]
    exact wf.options.sessions.filter (· != s.id)

theorem allocatedSpawn_outcomes (g : Given) (st : State) (id : Nat) (name : Bytes) (size winName : Option Bytes)
    (argv : List Bytes) (wf : WellFormed st) (fresh : st.nextSession ≤ id)
    (unused : sessionByName st name = none) (cmd : Parse.Cmd) (cwd : Bytes := bytes "/")
    (environment : List (Bytes × Option Bytes × Bool) := []) (inv : Invocation := {})
    (panePath : Option Bytes := none) :
    let (state, s) := allocateSession st id name size cwd environment
    Outcomes ((spawnWindow g state s (newSessionWindowRequest g st inv cmd panePath winName argv)).mapError fun e =>
      { e with state := discardSessionTree e.state id })
      (fun result => WellFormed result.1) (Preserved st cmd) := by
  dsimp only
  let state := (allocateSession st id name size cwd environment).1
  let s := (allocateSession st id name size cwd environment).2
  let rq := newSessionWindowRequest g st inv cmd panePath winName argv
  let index := baseIndex g state s
  have sId : s.id = id := by cases size <;> rfl
  have empty : s.links = [] := by cases size <;> rfl
  have staged : StagedWF state s.id [] := sId.symm ▸ allocateSession_stage wf fresh unused size cwd environment
  have mem := allocateSession_member st id name size cwd environment
  have slot : spawnIndex g state s rq = some index := vacancy_empty s index empty (Nat.min_le_left _ _)
  have available : linkAt s index = none := by simp [linkAt, empty]
  have early : ((linkAt s index).isSome && !rq.overwrite) = false := by simp [available]
  have prepared := prepareSlot_spec (idx := index) staged mem
  have stateEq : (prepareSlot state s index).1 = state := by simp [prepareSlot, available]
  have direct : spawnDirect s index = true := by simp [spawnDirect, empty]
  rw [spawnWindow_at slot early]
  cases failed : spawnForkFails g (prepareSlot state s index).1 rq with
  | false =>
    have success := spawnAtSlot_success prepared failed (by simp [direct])
    cases eq : spawnAtSlot g state s rq index <;> rw [eq] at success
    · exact success.elim
    · exact success
  | true =>
    rw [spawnAtSlot_failure_eq failed]
    have old := spawnReserved_staged staged
    have free : ∀ c ∈ (spawnReserved state).clients, c.session ≠ some s.id := by
      intro c hc eq
      have hc' : c ∈ st.clients := by cases size <;> exact hc
      obtain ⟨a, ha, aid⟩ := wf.clientSessions c hc' id (eq.trans (congrArg some sId))
      have bound := wf.sessionBound a ha
      omega
    have cleared := discardEmpty_wf old mem empty free
    have finalWf : WellFormed (discardSessionTree (spawnReserved (prepareSlot state s index).1) id) := by
      simpa only [stateEq, sId] using cleared
    exact spawnFailure_preserved st cmd _ _ finalWf


theorem finish_preserved_atomic {x : CommandM Step} {st : State} {cmd : Parse.Cmd}
    (h : Outcomes x (fun s => s.status = .ok ∧ WellFormed s.state)
      (fun e => Preserved st cmd (atomicOutside st e))) :
    Preserved st cmd (atomicOutside st (finish x)) := by
  cases x with
  | ok s =>
    have hs : s.status = .ok ∧ WellFormed s.state := h
    simpa [finish, atomicOutside, hs.1] using ok_preserved st cmd hs.2 hs.1
  | error e => exact h

theorem ordinary_atomic {st : State} {cmd : Parse.Cmd} {e : Step}
    (wf : WellFormed st) (h : OrdinaryFailure st e) : Preserved st cmd (atomicOutside st e) := by
  rcases h with ⟨msg, events, rfl⟩ | ⟨reason, rfl⟩
  · exact ordinary_preserved wf (Or.inl ⟨_, _, rfl⟩)
  · exact ⟨wf, rfl⟩

theorem preserved_atomic {st : State} {cmd : Parse.Cmd} {e : Step}
    (h : Preserved st cmd e) : Preserved st cmd (atomicOutside st e) := by
  have eq : atomicOutside st e = e := by
    cases code : e.status <;> simp [atomicOutside, code]
    simpa [commandBoundary, code, atomicOutside] using h.2
  rwa [eq]

theorem useName_outcomes (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (arg : Option Bytes) (kind : String) :
    Outcomes (useName g st inv target arg kind) (fun _ => True) (OrdinaryFailure st) := by
  cases arg with
  | none => trivial
  | some text =>
    exact (nameArgument_outcomes g st inv target text kind).map (fun _ _ => True.intro)

theorem printResult_outcomes (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (step : Step) (template : String) :
    Outcomes (printResult g inv cmd target step template)
      (fun result => result.state = step.state ∧ result.status = step.status) DeferredOutside := by
  unfold printResult
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨_, _, rfl⟩

theorem printNewSessionResult_outcomes (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (step : Step) :
    Outcomes (printNewSessionResult g original inv cmd target step)
      (fun result => result.state = step.state ∧ result.status = step.status) DeferredOutside := by
  unfold printNewSessionResult
  split
  · exact ⟨_, _, rfl⟩
  · exact printResult_outcomes ..

theorem dimension_outcomes (st : State) (arg : Option Bytes) (fallback : Nat) (axis : String) :
    Outcomes (dimension st arg fallback axis) (fun _ => True) (OrdinaryFailure st) := by
  unfold dimension
  split
  · trivial
  · split
    · trivial
    · split
      · trivial
      · exact Or.inl ⟨_, _, rfl⟩

theorem sessionDimensions_outcomes (g : Given) (st : State) (cmd : Parse.Cmd)
    (inv : Invocation := {}) :
    Outcomes (sessionDimensions g st cmd inv) (fun _ => True) (OrdinaryFailure st) := by
  unfold sessionDimensions
  dsimp only
  refine (dimension_outcomes ..).bind fun _ _ => ?_
  refine (dimension_outcomes ..).bind fun _ _ => ?_
  by_cases neither : ((flag cmd 'x').isNone && (flag cmd 'y').isNone) = true
  · simp only [neither, ite_true]
    trivial
  · simp only [neither]
    trivial

theorem expandDirectory_outcomes (g : Given) (st : State) (inv : Invocation)
    (target : Find.FindState) (arg : Option Bytes) :
    Outcomes (expandDirectory g st inv target arg) (fun _ => True) (OrdinaryFailure st) := by
  cases arg with
  | none => trivial
  | some path => exact (expand_outcomes g st inv target path).map (fun _ _ => True.intro)

theorem sessionDirectories_outcomes (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (target : Option Session := none) :
    Outcomes (sessionDirectories g st inv cmd target) (fun _ => True) (OrdinaryFailure st) := by
  unfold sessionDirectories
  exact (expandDirectory_outcomes ..).bind fun _ _ =>
    (expandDirectory_outcomes ..).bind fun _ _ => trivial

theorem createSession_outcomes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Option Session) (name winName : Option Bytes) (wf : WellFormed st)
    (available : ∀ n, name = some n → sessionByName st n = none) :
    Outcomes (createSession g st inv cmd target name winName)
      (fun s => s.status = .ok ∧ WellFormed s.state)
      (fun e => Preserved st cmd (atomicOutside st e)) := by
  unfold createSession
  refine ((sessionDirectories_outcomes g st inv cmd target).mono (fun _ h => h)
    (fun _ h => ordinary_atomic wf h)).bind fun ⟨sessionPath, panePath⟩ _ => ?_
  refine ((sessionDimensions_outcomes g st cmd inv).mono (fun _ h => h)
    (fun _ h => ordinary_atomic wf h)).bind fun size _ => ?_
  let environment := newSessionEnvironment g st inv cmd
  have success (id : Nat) (n : Bytes) (fresh : st.nextSession ≤ id) (unused : sessionByName st n = none) :
      let (grown, s) := allocateSession st id n size sessionPath environment
      Outcomes (do
        let (grown, s, l, events) ←
          (spawnWindow g grown s (newSessionWindowRequest g st inv cmd panePath winName (positionals cmd))).mapError
            fun failed => { failed with state := discardSessionTree failed.state id }
        let (change, attached) := Clients.attachNewSession g grown inv cmd s.id
        let grown := change.state
        let atLink := fromLink grown s l
        let step := ok grown (events ++ ["session-created"] ++ attached ++ ["after-new-session"])
        printNewSessionResult g st inv cmd (windowScope grown s l)
          { step with current := if has cmd 'd' then none else some atLink })
        (fun s => s.status = .ok ∧ WellFormed s.state)
        (fun e => Preserved st cmd (atomicOutside st e)) := by
    dsimp only
    refine ((allocatedSpawn_outcomes g st id n size winName (positionals cmd) wf fresh unused cmd
      sessionPath environment inv panePath).mono (fun _ h => h) (fun _ h => preserved_atomic h)).bind
      fun ⟨grown, s, l, events⟩ grownWf => ?_
    exact (printNewSessionResult_outcomes ..).mono
      (fun _ h => ⟨h.2, h.1.symm ▸ (Clients.attachNewSession g grown inv cmd s.id).1.wellFormed grownWf⟩)
      (fun _ h => atomicDeferred_preserved wf h)
  cases name with
  | none => exact success _ _ (freshName_spec st).1 (freshName_spec st).2
  | some n => exact success _ n (Nat.le_refl _) (available n rfl)

theorem createSessionIfFresh_outcomes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (name winName : Option Bytes) (wf : WellFormed st) :
    Outcomes (createSessionIfFresh g st inv cmd target name winName)
      (fun s => s.status = .ok ∧ WellFormed s.state)
      (fun e => Preserved st cmd (atomicOutside st e)) := by
  have ready : ∀ name, (∀ n, name = some n → sessionByName st n = none) →
      Outcomes (do
        if has cmd 't' then throw (outside st "new-session -t session group")
        let client := inv.client.bind (st.clients[·]?)
        if !has cmd 'd' && client.any (!·.control) then throw (outside st "attach terminal")
        createSession g st inv cmd (target.session.bind (sessionById st)) name winName)
        (fun s => s.status = .ok ∧ WellFormed s.state)
        (fun e => Preserved st cmd (atomicOutside st e)) := by
    intro name available
    let client := inv.client.bind (st.clients[·]?)
    by_cases targetFlag : has cmd 't' = true
    · simp only [targetFlag, ite_true]
      exact ordinary_atomic wf (Or.inr ⟨_, rfl⟩)
    · simp only [targetFlag]
      by_cases attached : (!has cmd 'd' && client.any (!·.control)) = true
      · simp only [client] at attached
        simp only [attached, ite_true]
        exact ordinary_atomic wf (Or.inr ⟨_, rfl⟩)
      · simp only [client] at attached
        simp only [attached]
        exact createSession_outcomes g st inv cmd _ name winName wf available
  cases name with
  | none =>
    unfold createSessionIfFresh
    by_cases attach : (has cmd 'A' && (target.session.bind (sessionById st)).isSome) = true
    · simp only [attach, ite_true]
      exact ordinary_atomic wf (Or.inr ⟨_, rfl⟩)
    · simp only [attach]
      exact ready none (by simp)
  | some n =>
    unfold createSessionIfFresh
    by_cases attach : (has cmd 'A' && (sessionByName st n).isSome) = true
    · simp only [attach, ite_true]
      exact ordinary_atomic wf (Or.inr ⟨_, rfl⟩)
    · simp only [attach]
      cases found : sessionByName st n with
      | none =>
        simp only [Option.isSome_none]
        exact ready (some n) (by intro other eq; cases eq; exact found)
      | some existing =>
        simp only [Option.isSome_some]
        exact ordinary_atomic wf (Or.inl ⟨_, _, rfl⟩)

theorem newSession_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (newSession g st inv cmd) := by
  unfold newSession
  apply finish_preserved_atomic
  refine ((resolve_outcomes g st inv (flag cmd 't') .session { canFail := true }).mono
    (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind fun target _ => ?_
  by_cases incompatible : (has cmd 't' && (!(positionals cmd).isEmpty || has cmd 'n')) = true
  · simp only [incompatible, ite_true]
    exact ordinary_atomic wf (Or.inl ⟨_, _, rfl⟩)
  · simp only [incompatible]
    refine ((useName_outcomes ..).mono (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind fun winName _ => ?_
    refine ((useName_outcomes ..).mono (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind fun name _ => ?_
    exact createSessionIfFresh_outcomes g st inv cmd target name winName wf

end Tmuxspec.Server.Sessions
