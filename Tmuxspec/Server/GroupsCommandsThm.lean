import Tmuxspec.Server.GroupsLifetimeThm
import Tmuxspec.Server.SessionsGroups

namespace Tmuxspec.Server.Groups

open Sessions

theorem live_nil {st : State} (wf : WellFormed st) (groups : GroupsOK st) : Live st :=
  ⟨OpenWF.of_wellFormed wf [], groups⟩

theorem finishAtomic_live {x : CommandM Step} {st : State} (old : Live st)
    (h : Outcomes x (fun step => Live step.state)
      (fun e => OrdinaryFailure st e ∨ DeferredOutside e)) :
    Live (atomicOutside st (finish x)).state := by
  cases x with
  | ok s =>
    change Live s.state at h
    cases eq : s.status <;> solve
    | simpa [finish, atomicOutside, eq] using old
    | simpa [finish, atomicOutside, eq] using h
  | error e =>
    rcases h with (⟨msg, events, rfl⟩ | ⟨reason, rfl⟩) | ⟨state, reason, rfl⟩ <;> exact old

theorem recalculateSizes_sessions (g : Given) (step : Step) :
    (recalculateSizes g step).state.sessions = step.state.sessions := by
  have windowKeeps (current : Step) (wid : Nat) :
      (recalculateWindow g current wid).state.sessions = current.state.sessions := by
    unfold recalculateWindow
    split
    · rfl
    · split
      · rfl
      · dsimp only
        split <;> rfl
  have loop (ids : List Nat) (current : Step) :
      (ids.foldl (recalculateWindow g) current).state.sessions = current.state.sessions := by
    induction ids generalizing current with
    | nil => rfl
    | cons wid rest ih => rw [List.foldl_cons, ih, windowKeeps]
  unfold recalculateSizes
  split
  · exact loop _ _
  · rfl

theorem recalculateSizes_live {g : Given} {step : Step} (h : Live step.state) :
    Live (recalculateSizes g step).state :=
  live_nil (recalculateSizes_effect g step h.1.close).2 (by
    unfold GroupsOK
    rw [recalculateSizes_sessions]
    exact h.2)

theorem clearSessionAlerts_live {st : State} {s : Session} (h : Live st)
    (mem : s ∈ st.sessions) : Live (clearSessionAlerts st s) := by
  unfold clearSessionAlerts
  refine ⟨?_, h.2.of_roster_subset (fun {_} present => ?_)⟩
  · apply OpenWF.of_wellFormed
    have valid := h.1.registry.sessionsValid s mem
    apply replaceSession_sameLinks h.1.close
    · intro old member eq
      have same := registryId_inj Session.id h.1.registry.sessionIds member mem eq
      exact same ▸ ⟨rfl, rfl⟩
    · exact ⟨valid.linkOrder, valid.currentLink, valid.lastWindows⟩
  · rw [roster_replace (new := {s with linkAlerts := []}) h.1.registry mem rfl] at present
    exact present

theorem killGroupedSession_fold (g : Given) (cmd : Parse.Cmd) (candidates : List Session)
    (acc : State × List Event) (h : Live acc.1) :
    Outcomes (candidates.foldlM (fun (state, events) victim => do
      let matching ← matchesFilter g state {} (sessionScope victim) (flag cmd 'f')
      if !matching then return (state, events)
      let (state, emitted) ← destroyCandidate none state victim.id
      return (state, events ++ emitted)) acc) (fun a => Live a.1) DeferredOutside := by
  induction candidates generalizing acc with
  | nil => exact h
  | cons s rest ih =>
    rw [List.foldlM_cons]
    rcases acc with ⟨state, events⟩
    refine Outcomes.bind (P := fun a => Live a.1) ?_ (fun next safe => ih next safe)
    refine (matchesFilter_deferred ..).bind fun matching _ => ?_
    split
    · exact h
    · exact (destroyCandidate_outcomes h s.id (by simp)).bind fun _ safe => safe

theorem killGroupedSession_preserves (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : WellFormed st) (groups : GroupsOK st) :
    WellFormed (killGroupedSession g st inv cmd).state ∧
      GroupsOK (killGroupedSession g st inv cmd).state := by
  let initial := live_nil wf groups
  have preserved : Live (killGroupedSession g st inv cmd).state := by
    unfold killGroupedSession
    apply finishAtomic_live initial
    refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun t _ => ?_
    by_cases bad : (has cmd 'f' && (!has cmd 'a' || has cmd 'C')) = true
    · simp only [bad, ite_true]
      exact Or.inl (Or.inl ⟨_, _, rfl⟩)
    · simp only [bad]
      refine ((resolvedSession_outcomes st t).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun s mem => ?_
      by_cases clear : has cmd 'C' = true
      · simp only [clear, ite_true]
        exact clearSessionAlerts_live initial mem
      · simp only [clear]
        by_cases whole : (!has cmd 'a' && has cmd 'g') = true
        · simp only [whole, ite_true]
          exact ((destroyGroup_outcomes (s := s) (pin := none) initial (by simp)).mono
            (fun _ h => h) (fun _ h => Or.inr h)).bind fun ⟨_, _⟩ safe => safe
        · simp only [whole]
          exact ((killGroupedSession_fold g cmd _ (st, []) initial).mono
            (fun _ h => h) (fun _ h => Or.inr h)).bind fun ⟨_, _⟩ safe => safe
  exact ⟨preserved.1.close, preserved.2⟩

theorem unlinkGroupedWindow_preserves (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : WellFormed st) (groups : GroupsOK st)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    WellFormed (unlinkGroupedWindow g st inv cmd (dispose := dispose)).state ∧
      GroupsOK (unlinkGroupedWindow g st inv cmd (dispose := dispose)).state := by
  let initial := live_nil wf groups
  have preserved : Live (unlinkGroupedWindow g st inv cmd (dispose := dispose)).state := by
    unfold unlinkGroupedWindow
    apply recalculateSizes_live
    apply finishAtomic_live initial
    refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun t _ => ?_
    refine ((resolvedSession_outcomes st t).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun s mem => ?_
    refine ((resolvedLink_outcomes st s t).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun l hl => ?_
    split
    · exact Or.inl (Or.inl ⟨_, _, rfl⟩)
    · exact ((detachLink_outcomes initial mem hl (pin := none) (by simp) (dispose := dispose) (contract := contract)).mono
        (fun _ h => h) (fun _ h => Or.inr h)).bind fun ⟨_, _⟩ safe => safe
  exact ⟨preserved.1.close, preserved.2⟩

theorem finishAtomic_sync {x : CommandM Step} {st : State} (old : Synchronized st)
    (h : Outcomes x (fun step => Synchronized step.state)
      (fun e => OrdinaryFailure st e ∨ DeferredOutside e)) :
    Synchronized (atomicOutside st (finish x)).state := by
  cases x with
  | ok s =>
    change Synchronized s.state at h
    cases eq : s.status <;> solve
    | simpa [finish, atomicOutside, eq] using old
    | simpa [finish, atomicOutside, eq] using h
  | error e =>
    rcases h with (⟨msg, events, rfl⟩ | ⟨reason, rfl⟩) | ⟨state, reason, rfl⟩ <;> exact old

theorem recalculateSizes_synchronized {g : Given} {step : Step} (sync : Synchronized step.state) :
    Synchronized (recalculateSizes g step).state :=
  synchronized_of_sessions (recalculateSizes_sessions g step) sync

theorem clearSessionAlerts_synchronized {st : State} {s : Session} (sync : Synchronized st)
    (mem : s ∈ st.sessions) : Synchronized (clearSessionAlerts st s) :=
  synchronized_replace_sameLinks sync mem rfl rfl

theorem killGroupedSession_fold_sync (g : Given) (cmd : Parse.Cmd) (candidates : List Session)
    (acc : State × List Event) (h : Live acc.1) (sync : Synchronized acc.1) :
    Outcomes (candidates.foldlM (fun (state, events) victim => do
      let matching ← matchesFilter g state {} (sessionScope victim) (flag cmd 'f')
      if !matching then return (state, events)
      let (state, emitted) ← destroyCandidate none state victim.id
      return (state, events ++ emitted)) acc) (fun a => Live a.1 ∧ Synchronized a.1) DeferredOutside := by
  induction candidates generalizing acc with
  | nil => exact ⟨h, sync⟩
  | cons s rest ih =>
    rw [List.foldlM_cons]
    rcases acc with ⟨state, events⟩
    refine Outcomes.bind (P := fun a => Live a.1 ∧ Synchronized a.1) ?_ (fun next safe => ih next safe.1 safe.2)
    refine (matchesFilter_deferred ..).bind fun matching _ => ?_
    cases matching with
    | false =>
      simp only [Bool.not_false, ite_true]
      exact ⟨h, sync⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      exact (destroyCandidate_spec h sync s.id (by simp)).bind fun _ safe => ⟨safe.1, safe.2.1⟩

theorem killGroupedSession_synchronizes (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st) :
    Synchronized (killGroupedSession g st inv cmd).state := by
  let initial := live_nil wf groups
  unfold killGroupedSession
  apply finishAtomic_sync sync
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun t _ => ?_
  by_cases bad : (has cmd 'f' && (!has cmd 'a' || has cmd 'C')) = true
  · simp only [bad, ite_true]
    exact Or.inl (Or.inl ⟨_, _, rfl⟩)
  · simp only [bad, Bool.false_eq_true, ite_false]
    refine ((resolvedSession_outcomes st t).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun s mem => ?_
    by_cases clear : has cmd 'C' = true
    · simp only [clear, ite_true]
      exact clearSessionAlerts_synchronized sync mem
    · simp only [clear, Bool.false_eq_true, ite_false]
      by_cases whole : (!has cmd 'a' && has cmd 'g') = true
      · simp only [whole, ite_true]
        exact ((destroyGroup_spec (s := s) (pin := none) initial sync mem (by simp)).mono
          (fun _ h => h.2.1) (fun _ h => Or.inr h)).bind fun ⟨_, _⟩ safe => safe
      · simp only [whole, Bool.false_eq_true, ite_false]
        exact ((killGroupedSession_fold_sync g cmd _ (st, []) initial sync).mono
          (fun _ h => h.2) (fun _ h => Or.inr h)).bind fun ⟨_, _⟩ safe => safe

theorem unlinkGroupedWindow_synchronizes (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Synchronized (unlinkGroupedWindow g st inv cmd (dispose := dispose)).state := by
  let initial := live_nil wf groups
  unfold unlinkGroupedWindow
  apply recalculateSizes_synchronized
  apply finishAtomic_sync sync
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun t _ => ?_
  refine ((resolvedSession_outcomes st t).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun s mem => ?_
  refine ((resolvedLink_outcomes st s t).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun l hl => ?_
  by_cases keep : (!has cmd 'k' && linkCount st l.window == (peers st s).length) = true
  · simp only [keep, ite_true]
    exact Or.inl (Or.inl ⟨_, _, rfl⟩)
  · simp only [keep, Bool.false_eq_true, ite_false]
    exact ((detachLink_spec initial sync mem hl (pin := none) (by simp) (dispose := dispose) (contract := contract)).mono
      (fun _ h => h.2.1) (fun _ h => Or.inr h)).bind fun ⟨_, _⟩ safe => safe

end Tmuxspec.Server.Groups
