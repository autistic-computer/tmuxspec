import Tmuxspec.Server.GroupsDistinctThm

namespace Tmuxspec.Server.Groups

open Sessions

theorem outcomes_and {x : CommandM α} {P Q : α → Prop} {E : Step → Prop}
    (hp : Outcomes x P E) (hq : Outcomes x Q E) : Outcomes x (fun a => P a ∧ Q a) E := by
  cases x with
  | error _ => exact hp
  | ok _ => exact ⟨hp, hq⟩

theorem killHosted_open (wid sid : Nat) (pin : Option Nat) (fuel : Nat) (st : State)
    (orphans : List Nat) (before : Live st orphans) (pinned : ∀ w, pin = some w → w ∈ orphans) :
    Outcomes (killHosted wid sid pin none fuel st)
      (fun a => Live a.1 orphans ∧ (DistinctSessionWindows st → DistinctSessionWindows a.1)) DeferredOutside := by
  induction fuel generalizing st with
  | zero => exact ⟨before, id⟩
  | succ fuel ih =>
    rw [killHosted]
    cases current : sessionById st sid with
    | none => exact ⟨before, id⟩
    | some s =>
      dsimp only
      cases candidate : s.links.find? (·.window == wid) with
      | none => exact ⟨before, id⟩
      | some l =>
        have mem := (session_lookup current).1
        have link := List.mem_of_find?_eq_some candidate
        have frame : Outcomes (detachLink st s l pin)
            (fun a => DistinctSessionWindows st → DistinctSessionWindows a.1) DeferredOutside := by
          cases eq : detachLink st s l pin with
          | ok a =>
            intro distinct
            have kept := detachLink_distinct before distinct mem link pinned
            rwa [eq] at kept
          | error e =>
            have failure := detachLink_outcomes before mem link pinned
            rwa [eq] at failure
        refine (outcomes_and (detachLink_outcomes before mem link pinned) frame).bind
          fun ⟨state, events⟩ preserved => ?_
        exact (ih state preserved.1).map fun ⟨_, _⟩ safe =>
          ⟨safe.1, fun initial => safe.2 (preserved.2 initial)⟩

theorem releasePinned_live {st : State} {wid : Nat} (before : Live st [wid]) :
    Live (releaseWindow st wid).1 := by
  have released := releaseWindow_open (wid := wid) (pin := none) before.1
  refine ⟨?_, before.2.of_roster_subset ?_⟩
  · simpa using released
  · intro row present
    unfold roster at present
    rwa [releaseWindow_sessions] at present

def SafeRemovalRekeys (g : Given) (wid : Nat) : List Session → State × List Event → Prop
  | [], _ => True
  | candidate :: rest, acc =>
    match killWindowVisit wid acc candidate with
    | .error _ => True
    | .ok stage =>
      (∀ sid, stage.2.2 = some sid → ¬ GroupRenumberRisk g stage.1 sid) ∧
        SafeRemovalRekeys g wid rest (rekeyVisited g true stage)

theorem killWindowVisit_open {wid : Nat} {acc : State × List Event} (candidate : Session)
    (before : Live acc.1 [wid]) :
    Outcomes (killWindowVisit wid acc candidate)
      (fun stage => Live stage.1 [wid] ∧
        (DistinctSessionWindows acc.1 → DistinctSessionWindows stage.1)) DeferredOutside := by
  rcases acc with ⟨state, events⟩
  unfold killWindowVisit
  dsimp only
  cases lookup : sessionById state candidate.id with
  | none => exact ⟨before, id⟩
  | some member =>
    dsimp only
    by_cases absent : (!(member.links.any (·.window == wid))) = true
    · simp only [absent, ite_true]
      exact ⟨before, id⟩
    · simp only [absent]
      exact (killHosted_open wid member.id (some wid) member.links.length state [wid] before
        (by simp)).bind fun ⟨_, _⟩ proof => proof

theorem killWindowId_outcomes (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (before : Live st) (safe : rekey = true → SafeRemovalRekeys g wid st.sessions (st, [])) :
    Outcomes (killWindowId g st wid rekey)
      (fun a => Live a.1 ∧ (DistinctSessionWindows st → DistinctSessionWindows a.1)) DeferredOutside := by
  unfold killWindowId
  let kept := fun state => DistinctSessionWindows st → DistinctSessionWindows state
  let valid := fun state => Live state [wid] ∧ kept state
  have loop (candidates : List Session) (acc : State × List Event) (ready : valid acc.1)
      (safe : rekey = true → SafeRemovalRekeys g wid candidates acc) :
      Outcomes (candidates.foldlM
        (fun acc s => (killWindowVisit wid acc s).map (rekeyVisited g rekey)) acc)
        (fun a => valid a.1) DeferredOutside := by
    induction candidates generalizing acc with
    | nil => exact ready
    | cons s rest ih =>
      rw [List.foldlM_cons]
      have visit := killWindowVisit_open s ready.1
      cases visited : killWindowVisit wid acc s with
      | error e =>
        simpa [visited, Except.map, bind, Except.bind, Outcomes] using (show DeferredOutside e from
          (by simpa only [visited, Outcomes] using visit))
      | ok stage =>
        simp only [visited, Outcomes] at visit
        change Outcomes (rest.foldlM _ (rekeyVisited g rekey stage)) _ _
        have out : kept stage.1 := fun h => visit.2 (ready.2 h)
        cases rekey with
        | false => exact ih _ ⟨visit.1, out⟩ (by simp)
        | true =>
          have passed := safe rfl
          simp only [SafeRemovalRekeys, visited] at passed
          apply ih _ _ (fun _ => passed.2)
          unfold rekeyVisited
          cases chosen : stage.2.2 with
          | none => exact ⟨visit.1, out⟩
          | some sid =>
            exact ⟨renumberGroup_open_if_safe visit.1 sid (passed.1 sid chosen),
              fun h => renumberGroup_distinct visit.1.1 (out h) sid⟩
  refine (loop st.sessions (st, []) ⟨⟨before.1.mono (by simp), before.2⟩, id⟩ safe).bind fun ⟨after, _⟩ h => ?_
  refine ⟨releasePinned_live h.1, ?_⟩
  intro distinct a mem
  change a ∈ (releaseWindow after wid).1.sessions at mem
  rw [releaseWindow_sessions] at mem
  exact h.2 distinct a mem

theorem killWindowId_no_renumber (g : Given) (st : State) (wid : Nat)
    (wf : WellFormed st) (groups : GroupsOK st) :
    Outcomes (killWindowId g st wid false) (fun a => WellFormed a.1 ∧ GroupsOK a.1)
      DeferredOutside :=
  (killWindowId_outcomes g st wid false (live_nil wf groups) (by simp)).mono
    (fun _ h => ⟨h.1.1.close, h.1.2⟩) (fun _ h => h)

theorem findSomeM_outcomes {E : Step → Prop} (items : List α)
    (f : α → CommandM (Option β)) (safe : ∀ item, Outcomes (f item) (fun _ => True) E) :
    Outcomes (items.findSomeM? f) (fun _ => True) E := by
  induction items with
  | nil => trivial
  | cons item rest ih =>
    rw [List.findSomeM?_cons]
    refine (safe item).bind fun result _ => ?_
    cases result
    · exact ih
    · trivial

theorem killGroupedOthers_outcomes (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid fuel : Nat) (st : State) (events : List Event) (before : Live st) :
    Outcomes (killGroupedOthers g inv cmd sid wid none fuel st events)
      (fun a => Live a.1 ∧ (DistinctSessionWindows st → DistinctSessionWindows a.1)) DeferredOutside := by
  induction fuel generalizing st events with
  | zero => exact ⟨before, id⟩
  | succ fuel ih =>
    rw [killGroupedOthers]
    cases looked : sessionById st sid with
    | none => exact ⟨before, id⟩
    | some s =>
      dsimp only
      refine (findSomeM_outcomes _ _ (fun _ =>
        (matchesFilter_deferred ..).map fun _ _ => trivial)).bind fun result _ => ?_
      cases result with
      | none => exact ⟨before, id⟩
      | some link =>
        refine (killWindowId_outcomes g st link.window false before (by simp)).bind
          fun ⟨next, emitted⟩ safe => ?_
        exact (ih next (events ++ emitted) safe.1).mono
          (fun _ out => ⟨out.1, fun d => out.2 (safe.2 d)⟩) (fun _ h => h)

theorem mapM_outcomes {E : Step → Prop} (items : List α)
    (f : α → CommandM β) (safe : ∀ item, Outcomes (f item) (fun _ => True) E) :
    Outcomes (items.mapM f) (fun _ => True) E := by
  induction items with
  | nil => trivial
  | cons item rest ih =>
    rw [List.mapM_cons]
    exact (safe item).bind fun _ _ => ih.map fun _ _ => trivial

theorem killProtectedAliases_outcomes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (events : List Event) (before : Live st) :
    Outcomes (killProtectedAliases g st inv cmd sid wid events)
      (fun a => Live a.1 ∧ (DistinctSessionWindows st → DistinctSessionWindows a.1)) DeferredOutside := by
  unfold killProtectedAliases
  cases found : sessionById st sid with
  | none => exact ⟨before, id⟩
  | some s =>
    dsimp only
    refine (mapM_outcomes _ _ (fun _ => matchesFilter_deferred ..)).bind fun matching _ => ?_
    by_cases erase : ((s.links.filter (·.window == wid)).length > 1 && matching.contains true) = true
    · simp only [erase, ite_true]
      exact (killWindowId_outcomes g st wid false before (by simp)).map fun ⟨_, _⟩ h => h
    · simp only [erase]
      exact ⟨before, id⟩

def SafeGlobalGroupRekeys (g : Given) : List Session → State → Prop
  | [], _ => True
  | s :: rest, st =>
    ¬ GroupRenumberRisk g st s.id ∧ SafeGlobalGroupRekeys g rest (renumberGroup g st s.id)

theorem renumberAll_live (g : Given) (candidates : List Session) (st : State)
    (before : Live st) (safe : SafeGlobalGroupRekeys g candidates st) :
    Live (candidates.foldl (fun state s => renumberGroup g state s.id) st) := by
  induction candidates generalizing st with
  | nil => exact before
  | cons s rest ih =>
    rw [List.foldl_cons]
    exact ih _ (renumberGroup_open_if_safe before s.id safe.1) safe.2

theorem killGroupedAllPlan_outcomes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat) (before : Live st) :
    Outcomes (killGroupedAllPlan g st inv cmd s wid) (fun stage => Live stage.1) DeferredOutside := by
  unfold killGroupedAllPlan
  exact (killGroupedOthers_outcomes g inv cmd s.id wid s.links.length st [] before).bind
    fun ⟨state, emitted⟩ first =>
      (killProtectedAliases_outcomes g state inv cmd s.id wid emitted first.1).mono
        (fun _ h => h.1) (fun _ h => h)

theorem killGroupedAll_outcomes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat) (before : Live st)
    (safe : s.links.length ≠ 1 → ∀ stage, killGroupedAllPlan g st inv cmd s wid = .ok stage →
      SafeGlobalGroupRekeys g stage.1.sessions stage.1) :
    Outcomes (killGroupedAll g st inv cmd s wid)
      (fun e => Live e.state) DeferredOutside := by
  unfold killGroupedAll
  by_cases only : (s.links.length == 1) = true
  · simp only [only, ite_true]
    exact before
  · simp only [only]
    exact (killGroupedAllPlan_outcomes g st inv cmd s wid before).bind_eq
      (fun stage ran live => renumberAll_live g stage.1.sessions stage.1 live
        (safe (fun one => only (beq_iff_eq.mpr one)) stage ran))

def SafeGroupedRemoval (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Prop :=
  ∀ target wid, resolve g st inv (flag cmd 't') .window = .ok target →
    target.window = some wid → (has cmd 'f' && !has cmd 'a') = false →
    if !has cmd 'a' then SafeRemovalRekeys g wid st.sessions (st, [])
    else ∀ s, resolvedSession st target = .ok s → s.links.length ≠ 1 →
      ∀ stage, killGroupedAllPlan g st inv cmd s wid = .ok stage →
        SafeGlobalGroupRekeys g stage.1.sessions stage.1

theorem killGroupedWindow_preserves (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (groups : GroupsOK st) :
    (WellFormed (killGroupedWindow g st inv cmd).state ∧ GroupsOK (killGroupedWindow g st inv cmd).state) ∨
      ¬ SafeGroupedRemoval g st inv cmd := by
  by_cases safe : SafeGroupedRemoval g st inv cmd
  · apply Or.inl
    let before := live_nil wf groups
    have out : Live (killGroupedWindow g st inv cmd).state := by
      unfold killGroupedWindow
      apply recalculateSizes_live
      apply finishAtomic_live before
      refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind_eq fun t target _ => ?_
      by_cases bad : (has cmd 'f' && !has cmd 'a') = true
      · simp only [bad, ite_true]
        exact Or.inl (Or.inl ⟨_, _, rfl⟩)
      · simp only [bad]
        refine ((require_outcomes st t.window).mono (fun _ h => h) (fun _ h => Or.inl h)).bind_eq
          fun wid found _ => ?_
        have window : t.window = some wid := by
          cases present : t.window <;> simp [require, present] at found ⊢
          exact found
        have opts := safe t wid target window (Bool.eq_false_iff.mpr bad)
        cases all : has cmd 'a'
        · simp only [all, Bool.not_false, ite_true] at opts ⊢
          exact ((killWindowId_outcomes g st wid true before (fun _ => opts)).mono
            (fun _ h => h.1) (fun _ h => Or.inr h)).bind fun ⟨_, _⟩ h => h
        · simp only [all, Bool.not_true, Bool.false_eq_true, ite_false] at opts ⊢
          refine ((resolvedSession_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind_eq
            fun s resolved _ => ?_
          exact (killGroupedAll_outcomes g st inv cmd s wid before (opts s resolved)).mono
            (fun _ h => h) (fun _ h => Or.inr h)
    exact ⟨out.1.close, out.2⟩
  · exact Or.inr safe

def SafeGroupedKill (g : Given) (st : State) : Prop :=
  AutomaticRenumberOff g st ∨ (DistinctSessionWindows st ∧ SameGroupBaseIndex g st) ∨
    g.guardGroupRenumber = true

instance (g : Given) (st : State) : Decidable (SafeGroupedKill g st) :=
  inferInstanceAs (Decidable (AutomaticRenumberOff g st ∨ (DistinctSessionWindows st ∧
    SameGroupBaseIndex g st) ∨ g.guardGroupRenumber = true))

theorem detachLink_safe {g : Given} {st : State} {s : Session} {l : Winlink}
    {pin : Option Nat} {orphans : List Nat} (wf : Live st orphans) (sync : Synchronized st)
    (safe : SafeGroupedKill g st) (mem : s ∈ st.sessions) (hl : l ∈ s.links)
    (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (detachLink st s l pin dispose)
      (fun a => Live a.1 orphans ∧ Synchronized a.1 ∧ SafeGroupedKill g a.1) DeferredOutside := by
  by_cases only : s.links.length = 1
  · unfold detachLink
    have isOne : (s.links.length == 1) = true := beq_iff_eq.mpr only
    simp only [isOne, ite_true]
    have dSpec := destroyGroup_spec wf sync mem pinned dispose contract
    have dDist : Outcomes (destroyGroup st s pin dispose)
        (fun a => DistinctSessionWindows st → DistinctSessionWindows a.1) DeferredOutside := by
      cases eq : destroyGroup st s pin dispose with
      | ok a =>
        intro d
        have hd := destroyGroup_distinct (s := s) (pin := pin) d (dispose := dispose) (contract := contract)
        rwa [eq] at hd
      | error e =>
        have hf := destroyGroup_outcomes (s := s) (pin := pin) wf pinned (dispose := dispose) (contract := contract)
        rwa [eq] at hf
    refine (outcomes_and dSpec dDist).mono (fun a ⟨h, hDist⟩ => ?_) (fun _ e => e)
    refine ⟨h.1, h.2.1, ?_⟩
    rcases safe with off | ⟨dist, sameBase⟩ | guarded
    · exact Or.inl (off.retained h.2.2.1)
    · refine Or.inr (Or.inl ⟨hDist dist, SameGroupBaseIndex.of_retained sameBase h.2.2.1 h.1.1.options ?_⟩)
      intro x hx
      obtain ⟨q, hq, _, idEq, gEq, _⟩ := h.2.2.2.2.2.2.1 x hx
      exact ⟨q, hq, idEq.symm, gEq.symm⟩
    · exact Or.inr (Or.inr guarded)
  · have dSpec := detachLink_spec wf sync mem hl pinned (dispose := dispose) (contract := contract)
    have dDist : Outcomes (detachLink st s l pin dispose)
        (fun a => DistinctSessionWindows st → DistinctSessionWindows a.1) DeferredOutside := by
      cases eq : detachLink st s l pin dispose with
      | ok a =>
        intro d
        have hd := detachLink_distinct wf d mem hl pinned (dispose := dispose) (contract := contract)
        rwa [eq] at hd
      | error e =>
        have hf := detachLink_outcomes wf mem hl pinned (dispose := dispose) (contract := contract)
        rwa [eq] at hf
    refine (outcomes_and dSpec dDist).mono (fun a ⟨h, hDist⟩ => ?_) (fun _ e => e)
    refine ⟨h.1, h.2.1, ?_⟩
    rcases safe with off | ⟨dist, sameBase⟩ | guarded
    · exact Or.inl (off.retained h.2.2.1)
    · refine Or.inr (Or.inl ⟨hDist dist, SameGroupBaseIndex.of_retained sameBase h.2.2.1 h.1.1.options ?_⟩)
      intro x hx
      obtain ⟨x0, hx0, _, idEq, gEq, _⟩ := session_of_roster wf.1.registry (h.2.2.2.2 only).1 hx
      exact ⟨x0, hx0, idEq, gEq⟩
    · exact Or.inr (Or.inr guarded)

theorem killHosted_safe (g : Given) (wid sid : Nat) (pin : Option Nat) (fuel : Nat) (st : State)
    (orphans : List Nat) (before : Live st orphans) (sync : Synchronized st)
    (safe : SafeGroupedKill g st) (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (killHosted wid sid pin dispose fuel st)
      (fun a => Live a.1 orphans ∧ Synchronized a.1 ∧ SafeGroupedKill g a.1) DeferredOutside := by
  induction fuel generalizing st with
  | zero => exact ⟨before, sync, safe⟩
  | succ fuel ih =>
    rw [killHosted]
    cases current : sessionById st sid with
    | none => exact ⟨before, sync, safe⟩
    | some s =>
      dsimp only
      cases candidate : s.links.find? (·.window == wid) with
      | none => exact ⟨before, sync, safe⟩
      | some l =>
        have mem := (session_lookup current).1
        have link := List.mem_of_find?_eq_some candidate
        refine (detachLink_safe before sync safe mem link pinned (dispose := dispose) (contract := contract)).bind fun ⟨state, _⟩ h => ?_
        exact (ih state h.1 h.2.1 h.2.2).bind fun ⟨_, _⟩ h2 => h2

theorem killWindowVisit_safe (g : Given) {wid : Nat} {acc : State × List Event} (candidate : Session)
    (before : Live acc.1 [wid]) (sync : Synchronized acc.1) (safe : SafeGroupedKill g acc.1)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (killWindowVisit wid acc candidate dispose)
      (fun stage => Live stage.1 [wid] ∧ Synchronized stage.1 ∧ SafeGroupedKill g stage.1) DeferredOutside := by
  rcases acc with ⟨state, events⟩
  unfold killWindowVisit
  dsimp only
  cases lookup : sessionById state candidate.id with
  | none => exact ⟨before, sync, safe⟩
  | some member =>
    dsimp only
    by_cases absent : (!(member.links.any (·.window == wid))) = true
    · simp only [absent, ite_true]
      exact ⟨before, sync, safe⟩
    · simp only [absent, Bool.false_eq_true, ite_false]
      exact (killHosted_safe g wid member.id (some wid) member.links.length state [wid] before sync safe
        (by simp) (dispose := dispose) (contract := contract)).bind fun ⟨_, _⟩ proof => proof

theorem renumberGroup_safe (g : Given) {st : State} {orphans : List Nat}
    (before : Live st orphans) (sync : Synchronized st) (safe : SafeGroupedKill g st) (sid : Nat) :
    Live (renumberGroup g st sid) orphans ∧ Synchronized (renumberGroup g st sid) ∧
      SafeGroupedKill g (renumberGroup g st sid) := by
  rcases safe with off | ⟨dist, sameBase⟩ | guarded
  · have eq := renumberGroup_off before.1.options off sid
    rw [eq]
    exact ⟨before, sync, Or.inl off⟩
  · have liveAfter := renumberGroup_open (g := g) before sid (distinct_renumberSafe before.1 dist)
    have distAfter := renumberGroup_distinct (g := g) before.1 dist sid
    have syncInfo := renumberGroup_roster_and_sync g before sync sameBase sid
    exact ⟨liveAfter, syncInfo.2.1, Or.inr (Or.inl ⟨distAfter, syncInfo.2.2⟩)⟩
  · have syncInfo := renumberGroup_roster_sync_local g before sync sid (by
      intro s _ proceed p peer
      have clean := (Bool.and_eq_false_iff.mp (Bool.or_eq_false_iff.mp proceed).2).resolve_left
        (by simp [guarded])
      have safe := Bool.eq_false_iff.mpr (List.any_eq_false.mp clean p peer)
      exact beq_iff_eq.mp (by simpa using (Bool.or_eq_false_iff.mp safe).2))
    exact ⟨renumberGroup_open_guarded before sid (Or.inr guarded), syncInfo.2.1,
      Or.inr (Or.inr guarded)⟩

theorem releasePinned_safe {g : Given} {st : State} {wid : Nat}
    (before : Live st [wid]) (sync : Synchronized st) (safe : SafeGroupedKill g st) :
    Live (releaseWindow st wid).1 ∧ Synchronized (releaseWindow st wid).1 ∧
      SafeGroupedKill g (releaseWindow st wid).1 := by
  have liveAfter := releasePinned_live before
  have syncAfter := synchronized_of_sessions (releaseWindow_sessions st wid none) sync
  refine ⟨liveAfter, syncAfter, ?_⟩
  rcases safe with off | ⟨dist, sameBase⟩ | guarded
  · exact Or.inl (off.retained (releaseWindow_retains st wid none))
  · refine Or.inr (Or.inl ⟨fun a ha => dist a ((releaseWindow_sessions st wid none) ▸ ha),
      SameGroupBaseIndex.of_retained sameBase (releaseWindow_retains st wid none) liveAfter.1.options ?_⟩)
    intro x hx
    rw [releaseWindow_sessions] at hx
    exact ⟨x, hx, rfl, rfl⟩
  · exact Or.inr (Or.inr guarded)

theorem killWindowId_safe (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (before : Live st) (sync : Synchronized st) (safe : SafeGroupedKill g st)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (killWindowId g st wid rekey dispose)
      (fun a => Live a.1 ∧ Synchronized a.1 ∧ SafeGroupedKill g a.1) DeferredOutside := by
  unfold killWindowId
  have loop (candidates : List Session) (acc : State × List Event)
      (ready : Live acc.1 [wid] ∧ Synchronized acc.1 ∧ SafeGroupedKill g acc.1) :
      Outcomes (candidates.foldlM
        (fun acc s => (killWindowVisit wid acc s dispose).map (rekeyVisited g rekey)) acc)
        (fun a => Live a.1 [wid] ∧ Synchronized a.1 ∧ SafeGroupedKill g a.1) DeferredOutside := by
    induction candidates generalizing acc with
    | nil => exact ready
    | cons s rest ih =>
      rw [List.foldlM_cons]
      have visit := killWindowVisit_safe g s ready.1 ready.2.1 ready.2.2 (dispose := dispose) (contract := contract)
      cases visited : killWindowVisit wid acc s dispose with
      | error e =>
        have de : DeferredOutside e := by simpa [visited, Outcomes] using visit
        simpa [visited, Except.map, bind, Except.bind, Outcomes] using de
      | ok stage =>
        simp only [visited, Outcomes] at visit
        change Outcomes (rest.foldlM _ (rekeyVisited g rekey stage)) _ _
        apply ih
        unfold rekeyVisited
        cases rekey with
        | false => exact visit
        | true =>
          cases stage.2.2 with
          | none => exact visit
          | some sid => exact renumberGroup_safe g visit.1 visit.2.1 visit.2.2 sid
  refine (loop st.sessions (st, []) ⟨⟨before.1.mono (by simp), before.2⟩, sync, safe⟩).bind fun ⟨after, _⟩ h => ?_
  exact releasePinned_safe h.1 h.2.1 h.2.2

theorem killGroupedOthers_safe (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid fuel : Nat) (st : State) (events : List Event)
    (before : Live st) (sync : Synchronized st) (safe : SafeGroupedKill g st)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (killGroupedOthers g inv cmd sid wid dispose fuel st events)
      (fun a => Live a.1 ∧ Synchronized a.1 ∧ SafeGroupedKill g a.1) DeferredOutside := by
  induction fuel generalizing st events with
  | zero => exact ⟨before, sync, safe⟩
  | succ fuel ih =>
    rw [killGroupedOthers]
    cases looked : sessionById st sid with
    | none => exact ⟨before, sync, safe⟩
    | some s =>
      dsimp only
      refine (findSomeM_outcomes _ _ (fun _ =>
        (matchesFilter_deferred ..).map fun _ _ => trivial)).bind fun result _ => ?_
      cases result with
      | none => exact ⟨before, sync, safe⟩
      | some link =>
        refine (killWindowId_safe g st link.window false before sync safe (dispose := dispose) (contract := contract)).bind fun ⟨next, emitted⟩ h => ?_
        exact ih next (events ++ emitted) h.1 h.2.1 h.2.2

theorem killProtectedAliases_safe (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (events : List Event)
    (before : Live st) (sync : Synchronized st) (safe : SafeGroupedKill g st)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (killProtectedAliases g st inv cmd sid wid events dispose)
      (fun a => Live a.1 ∧ Synchronized a.1 ∧ SafeGroupedKill g a.1) DeferredOutside := by
  unfold killProtectedAliases
  cases found : sessionById st sid with
  | none => exact ⟨before, sync, safe⟩
  | some s =>
    dsimp only
    refine (mapM_outcomes _ _ (fun _ => matchesFilter_deferred ..)).bind fun matching _ => ?_
    by_cases erase : ((s.links.filter (·.window == wid)).length > 1 && matching.contains true) = true
    · simp only [erase, ite_true]
      exact (killWindowId_safe g st wid false before sync safe (dispose := dispose) (contract := contract)).map fun ⟨_, _⟩ h => h
    · simp only [erase, Bool.false_eq_true, ite_false]
      exact ⟨before, sync, safe⟩

theorem killGroupedAllPlan_safe (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat)
    (before : Live st) (sync : Synchronized st) (safe : SafeGroupedKill g st)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (killGroupedAllPlan g st inv cmd s wid dispose)
      (fun a => Live a.1 ∧ Synchronized a.1 ∧ SafeGroupedKill g a.1) DeferredOutside := by
  unfold killGroupedAllPlan
  refine (killGroupedOthers_safe g inv cmd s.id wid s.links.length st [] before sync safe (dispose := dispose) (contract := contract)).bind
    fun ⟨st1, ev1⟩ h1 => ?_
  exact killProtectedAliases_safe g st1 inv cmd s.id wid ev1 h1.1 h1.2.1 h1.2.2 dispose contract

theorem killGroupedAll_safe (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat)
    (before : Live st) (sync : Synchronized st) (safe : SafeGroupedKill g st)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (killGroupedAll g st inv cmd s wid (dispose := dispose))
      (fun e => Live e.state ∧ Synchronized e.state) DeferredOutside := by
  unfold killGroupedAll
  by_cases only : (s.links.length == 1) = true
  · simp only [only, ite_true]
    exact ⟨before, sync⟩
  · simp only [only, Bool.false_eq_true, ite_false]
    refine (killGroupedAllPlan_safe g st inv cmd s wid before sync safe dispose contract).bind fun ⟨st2, _⟩ h2 => ?_
    have loop (cs : List Session) (state : State)
        (h : Live state ∧ Synchronized state ∧ SafeGroupedKill g state) :
        Live (cs.foldl (fun state s => renumberGroup g state s.id) state) ∧
          Synchronized (cs.foldl (fun state s => renumberGroup g state s.id) state) := by
      induction cs generalizing state with
      | nil => exact ⟨h.1, h.2.1⟩
      | cons c rest ih =>
        rw [List.foldl_cons]
        exact ih _ (renumberGroup_safe g h.1 h.2.1 h.2.2 c.id)
    exact loop st2.sessions st2 h2

theorem killGroupedWindow_preserves_sync (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    (WellFormed (killGroupedWindow g st inv cmd (dispose := dispose)).state ∧
      GroupsOK (killGroupedWindow g st inv cmd (dispose := dispose)).state ∧
      Synchronized (killGroupedWindow g st inv cmd (dispose := dispose)).state) ∨
      ¬ SafeGroupedKill g st := by
  by_cases safe : SafeGroupedKill g st
  · apply Or.inl
    let before := live_nil wf groups
    have out : Live (killGroupedWindow g st inv cmd (dispose := dispose)).state ∧
        Synchronized (killGroupedWindow g st inv cmd (dispose := dispose)).state := by
      unfold killGroupedWindow
      have recalc : ∀ step : Step, Live step.state ∧ Synchronized step.state →
          Live (recalculateSizes g step).state ∧ Synchronized (recalculateSizes g step).state :=
        fun _ h => ⟨recalculateSizes_live h.1, recalculateSizes_synchronized h.2⟩
      apply recalc
      have fin : ∀ x : CommandM Step,
          Outcomes x (fun step => Live step.state ∧ Synchronized step.state)
            (fun e => OrdinaryFailure st e ∨ DeferredOutside e) →
          Live (atomicOutside st (finish x)).state ∧ Synchronized (atomicOutside st (finish x)).state :=
        fun x hx => ⟨finishAtomic_live before (hx.mono (fun _ h => h.1) (fun _ h => h)),
          finishAtomic_sync sync (hx.mono (fun _ h => h.2) (fun _ h => h))⟩
      apply fin
      refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun t _ => ?_
      by_cases bad : (has cmd 'f' && !has cmd 'a') = true
      · simp only [bad, ite_true]
        exact Or.inl (Or.inl ⟨_, _, rfl⟩)
      · simp only [bad, Bool.false_eq_true, ite_false]
        refine ((require_outcomes st t.window).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun wid _ => ?_
        cases all : has cmd 'a' with
        | false =>
          simp only [Bool.not_false, ite_true]
          exact ((killWindowId_safe g st wid true before sync safe (dispose := dispose) (contract := contract)).mono
            (fun _ h => h) (fun _ h => Or.inr h)).bind fun ⟨_, _⟩ h => ⟨h.1, h.2.1⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          refine ((resolvedSession_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun s _ => ?_
          exact (killGroupedAll_safe g st inv cmd s wid before sync safe dispose contract).mono
            (fun _ h => h) (fun _ h => Or.inr h)
    exact ⟨out.1.1.close, out.1.2, out.2⟩
  · exact Or.inr safe

end Tmuxspec.Server.Groups
