import Tmuxspec.Server.SessionsWfPlainState

namespace Tmuxspec.Server.Sessions

structure CollisionLinks where
  links : List Winlink
  current : Nat
  history : List Nat

def collisionLinks (s : Session) : CollisionLinks :=
  ⟨s.links, s.current, s.lastWindows⟩

def CollisionLinks.atIndex (s : CollisionLinks) (i : Nat) : Option Winlink :=
  s.links.find? (·.index == i)

def CollisionLinks.windows (s : CollisionLinks) : List Nat :=
  s.history.filterMap fun i => (s.atIndex i).map Winlink.window

def CollisionLinks.collision (s : CollisionLinks) (base : Nat) : Bool :=
  s.links.length ≤ maxIndex - base + 1 && !decide s.windows.Nodup

def CollisionLinks.select (s : CollisionLinks) (i : Nat) : CollisionLinks :=
  if i == s.current then s
  else { s with current := i, history := s.current :: eraseHistory (eraseHistory s.history i) s.current }

def CollisionLinks.erase (s : CollisionLinks) (i : Nat) : CollisionLinks :=
  { s with links := s.links.filter (·.index != i), history := eraseHistory s.history i }

def CollisionLinks.fallback (s : CollisionLinks) (i : Nat) : Option Nat :=
  let last := s.history.head?.filter (· != s.current)
  let links := s.links.reverse
  let previous := ((links.find? (·.index < s.current)).orElse fun () => links.head?).map (·.index)
  (last.orElse fun () => previous).filter (· != i)

def CollisionLinks.detach (s : CollisionLinks) (i : Nat) : CollisionLinks :=
  let selected := if s.current == i then (s.fallback i).elim s s.select else s
  selected.erase i

theorem collisionLinks_select (s : Session) (i : Nat) (stamp : Option (Nat × Nat)) :
    collisionLinks (selectIndex s i stamp) = (collisionLinks s).select i := by
  simp only [selectIndex, CollisionLinks.select, collisionLinks]
  by_cases same : (i == s.current) = true <;> simp only [same, ite_true, Bool.false_eq_true, ite_false]

theorem collisionLinks_select_state (st : State) (s : Session) (i : Nat) :
    collisionLinks (select st s i).2.1 = (collisionLinks s).select i := by
  by_cases same : (i == s.current) = true
  · simp [select, CollisionLinks.select, collisionLinks, same]
  · simpa [select, same] using collisionLinks_select s i (some (st.nextWindow, st.clock + 1))

theorem collisionLinks_erase (s : Session) (i : Nat) :
    collisionLinks (eraseLink s i) = (collisionLinks s).erase i := rfl

theorem map_replaceSession (st : State) (s : Session) (project : Session → α) :
    (replaceSession st s).sessions.map project =
      st.sessions.map fun old => if old.id == s.id then project s else project old := by
  simp only [replaceSession, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro old _
  split <;> rfl

theorem dropLink_sessions (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    (dropLink st s l pin).1.sessions = (replaceSession st (eraseLink s l.index)).sessions :=
  releaseWindow_sessions _ _ _

theorem detach_sessions_of_multiple (st : State) (s : Session) (l : Winlink)
    (pin : Option Nat) (multiple : s.links.length ≠ 1) :
    let chosen := if s.current == l.index then
        match (collisionLinks s).fallback l.index with
        | some i => selectIndex s i (some (st.nextWindow, st.clock + 1))
        | none => s
      else s
    (detach st s l pin).1.sessions = (replaceSession st (eraseLink chosen l.index)).sessions := by
  unfold detach
  have different : (s.links.length == 1) = false := beq_eq_false_iff_ne.mpr multiple
  simp only [different, Bool.false_eq_true, ite_false]
  have fallback : ((lastIndex s).orElse fun () => nextIndex s true).filter (· != l.index) =
      (collisionLinks s).fallback l.index := rfl
  rw [fallback]
  by_cases current : (s.current == l.index) = true
  · simp only [current, ite_true]
    cases hit : (collisionLinks s).fallback l.index with
    | none => exact dropLink_sessions _ _ _ _
    | some i =>
      by_cases chosen : (i == s.current) = true
      · simp only [select, selectIndex, chosen, ite_true]
        exact dropLink_sessions _ _ _ _
      · simp only [select, chosen, Bool.false_eq_true, ite_false, dropLink_sessions]
        change (replaceSession (replaceSession st _) _).sessions = _
        rw [replaceSession_twice (s := selectIndex s i (some (st.nextWindow, st.clock + 1)))
          (t := eraseLink (selectIndex s i (some (st.nextWindow, st.clock + 1))) l.index) rfl]
  · simp only [current]
    exact dropLink_sessions _ _ _ _

theorem collisionLinks_detach_sessions (st : State) (s : Session) (l : Winlink)
    (pin : Option Nat) (project : Session → α) (view : Nat → Option Bytes → CollisionLinks → α)
    (eq : ∀ s, project s = view s.id s.group (collisionLinks s)) :
    (detach st s l pin).1.sessions.map project =
      if s.links.length = 1 then (st.sessions.filter (·.id != s.id)).map project
      else st.sessions.map fun old =>
        if old.id == s.id then view s.id s.group ((collisionLinks s).detach l.index) else project old := by
  by_cases only : s.links.length = 1
  · simp [detach, only, destroySession_sessions, removeSession]
  · simp only [only, ite_false]
    rw [detach_sessions_of_multiple st s l pin only, map_replaceSession]
    let chosen := if s.current == l.index then
        match (collisionLinks s).fallback l.index with
        | some i => selectIndex s i (some (st.nextWindow, st.clock + 1))
        | none => s
      else s
    change (st.sessions.map fun old => if old.id == chosen.id then
      project (eraseLink chosen l.index) else project old) = _
    have h : chosen.id = s.id ∧ chosen.group = s.group ∧
        collisionLinks (eraseLink chosen l.index) = (collisionLinks s).detach l.index := by
      rw [collisionLinks_erase]
      unfold chosen CollisionLinks.detach
      change _ ∧ _ ∧ _ = ((if (s.current == l.index) = true then
        ((collisionLinks s).fallback l.index).elim (collisionLinks s) (collisionLinks s).select
        else collisionLinks s).erase l.index)
      split
      · cases (collisionLinks s).fallback l.index with
        | none => exact ⟨rfl, rfl, rfl⟩
        | some i =>
          dsimp only [Option.elim]
          rw [collisionLinks_select]
          unfold selectIndex
          split <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    rw [h.1, eq (eraseLink chosen l.index)]
    exact congrArg (fun next => st.sessions.map (fun old => if old.id == s.id then next else project old))
      (show view chosen.id chosen.group (collisionLinks (eraseLink chosen l.index)) =
        view s.id s.group ((collisionLinks s).detach l.index) by rw [h.1, h.2.1, h.2.2])

theorem sessionById_replaceSession (st : State) (s : Session) (id : Nat) :
    sessionById (replaceSession st s) id =
      (sessionById st id).map (fun old => if id == s.id then s else old) := by
  unfold sessionById replaceSession
  rw [List.find?_map]
  have key : (fun x : Session => (if x.id == s.id then s else x).id == id) =
      fun x => x.id == id := by
    funext x
    by_cases h : x.id = s.id <;> simp [h]
  rw [Function.comp_def, key]
  cases found : st.sessions.find? (·.id == id) with
  | none => rfl
  | some old => simp only [Option.map_some, (find_some_key found).2]

def sessionOptions (st : State) :=
  (st.options.globalSession, st.options.sessions)

theorem releaseWindow_sessionOptions (st : State) (wid : Nat) (pin : Option Nat) :
    sessionOptions (releaseWindow st wid pin).1 = sessionOptions st := by
  unfold releaseWindow
  split
  · rfl
  · have keep (panes : List Pane) (w : Options.World) :
        let after := panes.foldl (fun opts p => Options.options_free opts (.pane p.id)) w
        (after.globalSession, after.sessions) = (w.globalSession, w.sessions) := by
      induction panes generalizing w with
      | nil => rfl
      | cons p ps ih => exact ih (Options.options_free w (.pane p.id))
    unfold dropWindow
    cases hit : windowById st wid with
    | none => rfl
    | some w => exact keep w.panes _

theorem optionNumber_sessionOptions {g : Given} {a b : State} (h : sessionOptions a = sessionOptions b)
    (id : Nat) (name : String) :
    optionNumber g a (.session id) name = optionNumber g b (.session id) name := by
  apply optionNumber_session
  · exact congrArg Prod.fst h
  · have same : a.options.sessions = b.options.sessions := congrArg Prod.snd h
    simp only [Options.nodeTree, same]

theorem detach_sessionOptions_of_multiple (st : State) (s : Session) (l : Winlink)
    (pin : Option Nat) (multiple : s.links.length ≠ 1) :
    sessionOptions (detach st s l pin).1 = sessionOptions st := by
  have drop (st : State) (s : Session) : sessionOptions (dropLink st s l pin).1 = sessionOptions st :=
    releaseWindow_sessionOptions _ _ _
  unfold detach
  simp only [beq_iff_eq, multiple, ite_false]
  split
  · split
    · rw [drop]
      unfold select
      split <;> rfl
    · exact drop _ _
  · exact drop _ _

theorem collisionLinks_base (g : Given) (st : State) (s : Session) :
    (collisionLinks s).collision (baseIndex g st s) = renumberCollision g st s := rfl

theorem resolvedSession_byId {st : State} {target : Find.FindState} {s : Session}
    (h : resolvedSession st target = .ok s) : sessionById st s.id = some s := by
  unfold resolvedSession require at h
  cases targetId : target.session with
  | none => simp [targetId] at h
  | some id =>
    cases lookup : sessionById st id with
    | none => simp [targetId, lookup] at h
    | some t =>
      have same : t = s := by simpa [targetId, lookup] using h
      subst t
      simpa [(session_lookup lookup).2] using lookup

end Tmuxspec.Server.Sessions
