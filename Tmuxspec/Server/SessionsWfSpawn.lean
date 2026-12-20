import Tmuxspec.Server.SessionsWfOverwrite

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

def spawnIndex (g : Given) (st : State) (s : Session) (rq : SpawnRequest) : Option Nat :=
  rq.index.orElse (fun () => vacancy s (baseIndex g st s) true)

def spawnDirect (s : Session) (i : Nat) : Bool :=
  s.links.isEmpty || ((linkAt s i).isSome && s.current == i)

def spawnForkFails (g : Given) (st : State) (rq : SpawnRequest) : Bool :=
  !rq.empty && g.panePid st.nextPane == 0

def spawnReserved (st : State) : State :=
  { st with
    nextWindow := st.nextWindow + 1
    nextPane := st.nextPane + 1
    clock := st.clock + 1 + 1 }

theorem spawnReserved_staged {st : State} {id : Nat} (wf : StagedWF st id []) :
    StagedWF (spawnReserved st) id [] :=
  wf.with_counters _ _ _ _ _ (Nat.le_refl _) (Nat.le_succ _) (Nat.le_succ _)

def spawnAtSlot (g : Given) (st : State) (s : Session) (rq : SpawnRequest) (i : Nat) :
    CommandM (State × Session × Winlink × List String) :=
  let slot := prepareSlot st s i
  let ready := spawnReserved slot.1
  if spawnForkFails g slot.1 rq then
    .error (createFailure ready (bytes "fork failed: Resource temporarily unavailable")
      (slot.2.2 ++ ["window-layout-changed", "window-closed"]))
  else
    let active := (freshActivePoint ready).2
    let w := makeWindow g active slot.2.1 rq slot.1.nextWindow slot.1.nextPane ready.nextActivePoint
    let l : Winlink := ⟨i, slot.1.nextWindow⟩
    let t := if spawnDirect s i then { insertLink slot.2.1 l with current := i } else insertLink slot.2.1 l
    let state := publishWindow active t w slot.1.nextPane rq.name.isSome
    let (state, s, selected) := if rq.detached then (state, t, []) else select state t i
    .ok (state, s, l, slot.2.2 ++ ["pane-created"] ++ selected ++ ["window-created", "window-linked"])

theorem spawnWindow_at {g : Given} {st : State} {s : Session} {rq : SpawnRequest} {i : Nat}
    (index : spawnIndex g st s rq = some i)
    (overwrite : ((linkAt s i).isSome && !rq.overwrite) = false) :
    spawnWindow g st s rq = spawnAtSlot g st s rq i := by
  unfold spawnWindow
  change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = some i at index
  simp only [index, overwrite, Bool.false_eq_true, ite_false, spawnAtSlot]
  have slot : prepareSlot st s i = (linkAt s i).elim (st, s, []) (dropLink st s) := rfl
  rw [← slot]
  cases eq : prepareSlot st s i with
  | mk state rest =>
    rcases rest with ⟨session, removed⟩
    rfl

theorem spawnAtSlot_success {g : Given} {st : State} {s : Session} {rq : SpawnRequest} {i : Nat}
    (p : PreparedSlot st s i) (process : spawnForkFails g (prepareSlot st s i).1 rq = false)
    (current : spawnDirect s i = false →
      ∃ l ∈ (prepareSlot st s i).2.1.links, l.index = (prepareSlot st s i).2.1.current) :
    Outcomes (spawnAtSlot g st s rq i) (fun out => WellFormed out.1) (fun _ => False) := by
  let slot := prepareSlot st s i
  let ready := spawnReserved slot.1
  let active := (freshActivePoint ready).2
  let w := makeWindow g active slot.2.1 rq slot.1.nextWindow slot.1.nextPane ready.nextActivePoint
  let l : Winlink := ⟨i, slot.1.nextWindow⟩
  let t := if spawnDirect s i then { insertLink slot.2.1 l with current := i } else insertLink slot.2.1 l
  have staged : StagedWF active slot.2.1.id [] := by
    have safe := spawnReserved_staged p.staged
    have advanced : StagedWF active s.id [] :=
      safe.with_counters _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    exact p.id.symm ▸ advanced
  have winFresh : w.id ∉ active.windows.map Window.id := by
    rintro hm
    obtain ⟨old, ho, eq⟩ := List.mem_map.mp hm
    have bound : old.id < slot.1.nextWindow := p.staged.registry.windows.windowBound old ho
    change old.id = slot.1.nextWindow at eq
    omega
  have paneFresh : slot.1.nextPane ∉ (paneOwners active.windows).map Prod.fst :=
    fun hm => Nat.lt_irrefl _ (p.staged.registry.windows.paneBound _ hm)
  have pub := publishWindow_wf (st := active) (s := slot.2.1) (w := w) (pid := slot.1.nextPane) (idx := i)
    staged p.member (spawnDirect s i) rq.name.isSome p.available current winFresh (Nat.lt_succ_self _)
    (makeWindow_valid ..) (makeWindow_ids g active slot.2.1 rq _ _ _).2 paneFresh (Nat.lt_succ_self _)
  have newLink : l ∈ t.links := by
    have mem : l ∈ (insertLink slot.2.1 l).links := insertedLink_members.mpr (Or.inl rfl)
    dsimp only [t]
    split <;> exact mem
  simp only [spawnAtSlot, process, Bool.false_eq_true, ite_false]
  change Outcomes (match (if rq.detached then (publishWindow active t w slot.1.nextPane rq.name.isSome, t, [])
      else select (publishWindow active t w slot.1.nextPane rq.name.isSome) t i) with
    | (state, s, selected) => Except.ok (state, s, l,
        slot.2.2 ++ ["pane-created"] ++ selected ++ ["window-created", "window-linked"])) _ _
  by_cases detached : rq.detached = true
  · simp only [detached, ite_true]
    exact pub.1
  · simp only [detached, Bool.false_eq_true, ite_false]
    exact select_wellFormed pub.1 pub.2 ⟨l, newLink, rfl⟩

theorem spawnAtSlot_failure_eq {g : Given} {st : State} {s : Session} {rq : SpawnRequest} {i : Nat}
    (process : spawnForkFails g (prepareSlot st s i).1 rq = true) :
    spawnAtSlot g st s rq i = .error
      (createFailure (spawnReserved (prepareSlot st s i).1)
        (bytes "fork failed: Resource temporarily unavailable")
        ((prepareSlot st s i).2.2 ++ ["window-layout-changed", "window-closed"])) := by
  simp only [spawnAtSlot, process, ite_true]

theorem spawnReserved_wf {st : State} (wf : WellFormed st) : WellFormed (spawnReserved st) :=
  freshPane_wellFormed (tick_wellFormed (tick_wellFormed (freshWindow_wellFormed wf)))

theorem spawnFailure_preserved (original : State) (cmd : Parse.Cmd) (after : State) (events : List String)
    (wf : WellFormed after) :
    Preserved original cmd (createFailure after (bytes "fork failed: Resource temporarily unavailable") events) := by
  have same : bytes "create window failed: " ++ bytes "fork failed: Resource temporarily unavailable" =
      bytes "create window failed: fork failed: Resource temporarily unavailable" := by
    decide +kernel
  exact ⟨wf, by simp [commandBoundary, createFailure, failure, errorChangesState, isForkError, same]⟩

end Tmuxspec.Server.Sessions
