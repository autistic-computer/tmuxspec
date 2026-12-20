import Tmuxspec.Server.Sessions
import Tmuxspec.Server.SessionsExamples
import Tmuxspec.Layout.MinWidthSizeThm
import Tmuxspec.Server.UpdateThm
import Tmuxspec.Layout.IdsFacts

namespace Tmuxspec.Server.Sessions

theorem checkedStep_wellFormed {st : State} {cmd : Parse.Cmd} {raw : Step}
    (wf : WellFormed st) (safe : boundaryFault (checkedStep st cmd raw) = false) :
    WellFormed (checkedStep st cmd raw).state := by
  let result := commandBoundary st cmd raw
  by_cases good : (boundaryFault result || @decide (WellFormed result.state)
      (decideState result.state)) = true
  · simp only [checkedStep_eq, ← show result = commandBoundary st cmd raw from rfl, good, ite_true]
      at safe ⊢
    exact @of_decide_eq_true _ (decideState result.state) (by simpa [safe] using good)
  · simpa [checkedStep_eq, ← show result = commandBoundary st cmd raw from rfl, good, outside] using wf

theorem run_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd} {step : Step}
    (wf : WellFormed st) (ran : run g st inv cmd = some step)
    (safe : boundaryFault step = false) : WellFormed step.state := by
  unfold run at ran
  cases h : command (entryName cmd) with
  | none => simp [h] at ran
  | some exec =>
    simp only [h, Option.map_some, Option.some.injEq] at ran
    subst step
    exact checkedStep_wellFormed wf safe

theorem checkedStep_error_state {st : State} {cmd : Parse.Cmd} {raw : Step}
    (status : (checkedStep st cmd raw).status = .error)
    (ordinary : errorChangesState cmd (checkedStep st cmd raw) = false) :
    (checkedStep st cmd raw).state = st := by
  let result := commandBoundary st cmd raw
  by_cases good : (boundaryFault result || @decide (WellFormed result.state)
      (decideState result.state)) = true
  · simp only [checkedStep_eq, ← show result = commandBoundary st cmd raw from rfl, good, ite_true]
      at status ordinary ⊢
    cases rawStatus : raw.status with
    | ok => simp [result, commandBoundary, rawStatus] at status
    | outside reason => simp [result, commandBoundary, rawStatus] at status
    | error =>
      by_cases kept : errorChangesState cmd raw = true
      · simp [result, commandBoundary, rawStatus, kept] at ordinary
      · simp [result, commandBoundary, rawStatus, kept]
  · simp [checkedStep_eq, ← show result = commandBoundary st cmd raw from rfl, good, outside] at status

theorem error_state_eq {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd} {step : Step}
    (ran : run g st inv cmd = some step) (status : step.status = .error)
    (ordinary : errorChangesState cmd step = false) : step.state = st := by
  unfold run at ran
  cases h : command (entryName cmd) with
  | none => simp [h] at ran
  | some exec =>
    simp only [h, Option.map_some, Option.some.injEq] at ran
    subst step
    exact checkedStep_error_state status ordinary

theorem selectWindow_pushes_old_current (s : Session) (idx : Nat) (different : idx ≠ s.current) :
    (selectIndex s idx).current = idx ∧
    (selectIndex s idx).lastWindows =
      s.current :: eraseHistory (eraseHistory s.lastWindows idx) s.current ∧
    (selectIndex s idx).links = s.links := by
  simp [selectIndex, different]

theorem selectIndex_valid {s : Session} {idx : Nat} {stamp : Option (Nat × Nat)}
    (valid : s.Valid) (existsLink : ∃ l ∈ s.links, l.index = idx) : (selectIndex s idx stamp).Valid := by
  by_cases eq : idx = s.current
  · simpa [selectIndex, eq] using valid
  · rw [selectIndex]
    simp only [beq_iff_eq, eq, ite_false]
    refine ⟨valid.linkOrder, existsLink, ⟨?_, ?_⟩⟩
    · apply List.nodup_cons.mpr
      exact ⟨by simp [eraseHistory], (valid.lastWindows.1.filter _).filter _⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact valid.currentLink
      · exact valid.lastWindows.2 i (List.mem_filter.mp (List.mem_filter.mp hi).1).1

theorem registryId_inj {xs : List α} (key : α → Nat) (unique : (xs.map key).Nodup)
    {a b : α} (left : a ∈ xs) (right : b ∈ xs) (same : key a = key b) : a = b := by
  induction xs with
  | nil => simp at left
  | cons x xs ih =>
    obtain ⟨noDuplicate, uniqueTail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp left with rfl | leftTail
    · rcases List.mem_cons.mp right with rfl | rightTail
      · rfl
      · exact (noDuplicate (same.symm ▸ List.mem_map_of_mem (f := key) rightTail)).elim
    · rcases List.mem_cons.mp right with rfl | rightTail
      · exact (noDuplicate (same ▸ List.mem_map_of_mem (f := key) leftTail)).elim
      · exact ih uniqueTail leftTail rightTail

theorem replaceSession_sameLinks {st : State} {s : Session} (wf : WellFormed st)
    (same : ∀ old ∈ st.sessions, old.id = s.id → old.name = s.name ∧ old.links = s.links)
    (valid : s.Valid) : WellFormed (replaceSession st s) := by
  let updated := fun old : Session => if old.id == s.id then s else old
  have id (old : Session) : (updated old).id = old.id := by
    by_cases eq : old.id = s.id <;> simp [updated, eq]
  have links (old : Session) (hm : old ∈ st.sessions) : (updated old).links = old.links := by
    by_cases eq : old.id = s.id
    · simp [updated, eq, (same old hm eq).2]
    · simp [updated, eq]
  have mem (old : Session) (hm : old ∈ st.sessions) : updated old ∈ (replaceSession st s).sessions :=
    List.mem_map_of_mem hm
  apply replaceSession_wellFormed wf (fun old hm eq => (same old hm eq).1) valid
  constructor
  · intro a ha link hl
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp ha
    exact wf.linkWindows old ho link (links old ho ▸ hl)
  · intro w hw
    obtain ⟨old, ho, l, hl, eq⟩ := wf.windowLinks w hw
    exact ⟨updated old, mem old ho, l, (links old ho).symm ▸ hl, eq⟩
  · intro c hc sid hs
    obtain ⟨old, ho, eq⟩ := wf.clientSessions c hc sid hs
    exact ⟨updated old, mem old ho, (id old).trans eq⟩
  · intro m hm
    obtain ⟨old, ho, l, hl, w, hw, sid, idx, wid, pane⟩ := wf.markedPane m hm
    exact ⟨updated old, mem old ho, l, (links old ho).symm ▸ hl, w, hw, (id old).trans sid, idx, wid, pane⟩

theorem select_wellFormed {st : State} {s : Session} {idx : Nat} (wf : WellFormed st)
    (member : s ∈ st.sessions) (destination : ∃ l ∈ s.links, l.index = idx) :
    WellFormed (select st s idx).1 := by
  by_cases current : idx = s.current
  · simpa [select, current] using wf
  · simp only [select, beq_iff_eq, current, ite_false]
    apply tick_wellFormed
    apply replaceSession_sameLinks wf _
      (selectIndex_valid (stamp := some (st.nextWindow, st.clock + 1))
        (wf.sessionsValid s member) destination)
    intro old hm eq
    have sameId : old.id = s.id := by simpa [selectIndex, current] using eq
    have same := registryId_inj Session.id wf.sessionIds hm member sameId
    simp [same, selectIndex, current]

theorem resizeWindowTo_valid {w : Window} (valid : w.Valid) (size : Nat × Nat) (extra : Nat := 0) :
    (resizeWindowTo w size extra).Valid := by
  have bounds : Layout.WindowSizeInBounds (boundSize size).1 (boundSize size).2 := by
    change 1 ≤ min 10000 (max 1 size.1) ∧ min 10000 (max 1 size.1) ≤ 10000 ∧
      1 ≤ min 10000 (max 1 size.2) ∧ min 10000 (max 1 size.2) ≤ 10000
    omega
  have root : (resizeWindowTo w size extra).layout.root.paneIds = w.layout.root.paneIds := by
    simp only [resizeWindowTo, step_window_of_bounds _ _ bounds]
    exact LayoutIds.ids_of_shape (Cell.resizeWindow_shape ..)
  have ids : (resizeWindowTo w size extra).layout.paneIds = w.layout.paneIds := by
    change (resizeWindowTo w size extra).layout.paneOrder.getD (resizeWindowTo w size extra).layout.root.paneIds =
      w.layout.paneOrder.getD w.layout.root.paneIds
    rw [root]
    simp only [resizeWindowTo, step_window_of_bounds _ _ bounds]
  exact ⟨root.symm ▸ valid.layoutHasPane, ids.symm ▸ valid.paneOrder,
    ids.symm ▸ root.symm ▸ valid.paneCells, valid.activePane, valid.lastPanes⟩

theorem recalculateWindow_wellFormed (g : Given) (step : Step) (id : Nat)
    (wf : WellFormed step.state) : WellFormed (recalculateWindow g step id).state := by
  cases found : windowById step.state id with
  | none => simpa only [recalculateWindow, found] using wf
  | some w =>
    cases sized : linkedWindowSize g step.state w with
    | none => simpa only [recalculateWindow, found, sized] using wf
    | some size =>
      simp only [recalculateWindow, found, sized]
      split
      · exact wf
      · have member := List.mem_of_find?_eq_some found
        apply replaceWindow_samePanes_wellFormed wf (resizeWindowTo_valid (wf.windowsValid w member) size _)
        intro old ho eq
        have same : old = w := registryId_inj Window.id wf.windowIds ho member eq
        subst old
        exact .refl _

theorem recalculateWindow_status (g : Given) (step : Step) (id : Nat) :
    (recalculateWindow g step id).status = step.status := by
  unfold recalculateWindow
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split <;> rfl

theorem renameWindow_only_window_name (st : State) (w : Window) (name : Bytes) :
    renameWindowState st w name =
      { st with
        windows := st.windows.map (fun old => if old.id == w.id then { w with name } else old),
        options := Options.options_replace st.options (.window w.id)
          ⟨Parse.bytes "automatic-rename", .scalar (.number 0)⟩ } := rfl

theorem renameWindowState_wellFormed {st : State} {w : Window} (wf : WellFormed st)
    (member : w ∈ st.windows) (name : Bytes) : WellFormed (renameWindowState st w name) := by
  let renamed := { w with name }
  have valid : renamed.Valid := { wf.windowsValid w member with }
  have samePanes : ∀ old ∈ st.windows, old.id = renamed.id →
      (renamed.panes.map Pane.id).Perm (old.panes.map Pane.id) := by
    intro old hm same
    have eq := registryId_inj Window.id wf.windowIds hm member same
    subst old
    exact List.Perm.refl _
  have replaced := replaceWindow_samePanes_wellFormed wf valid samePanes
  unfold renameWindowState putOption
  apply registry_with_options replaced.toRegistryWF replaced.toReferencesMatch
  constructor
  · exact replaced.optionsMatch.sessions
  · have keys (world : Options.World) (f : Options.Tree → Options.Tree) :
        (Options.modifyTree world (.window w.id) f).windows.map Prod.fst = world.windows.map Prod.fst := by
      simp only [Options.modifyTree, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro pair _
      split <;> rfl
    change ((Options.options_replace (replaceWindow st renamed).options (.window w.id)
      ⟨Parse.bytes "automatic-rename", .scalar (.number 0)⟩).windows.map Prod.fst).Perm _
    rw [Options.options_replace, keys]
    exact replaced.optionsMatch.windows
  · exact replaced.optionsMatch.panes

theorem newSession_inserts_one {st : State} {s : Session} :
    (insertSession st s).sessions.Perm (s :: st.sessions) :=
  insertOrdered_perm (fun a b : Session => List.Lex (· < ·) a.name b.name) s st.sessions

theorem killWindow_only_link_removes_session (st : State) (s : Session) (l : Winlink)
    (only : s.links.length = 1) :
    (detach st s l).1.sessions = (removeSession st s.id).sessions := by
  obtain ⟨link, links⟩ := List.length_eq_one_iff.mp only
  have order : sessionLinkOrder s = [link] := (links ▸ sessionLinkOrder_perm s).eq_singleton
  simp [detach, links, destroySession, order, releaseWindow, dropWindow, removeWindow]
  split <;> rfl

theorem erase_insertOrdered_link (l : Winlink) (ls : List Winlink)
    (fresh : ∀ x ∈ ls, x.index ≠ l.index) :
    (insertOrdered (fun a b : Winlink => a.index < b.index) l ls).filter
      (·.index != l.index) = ls := by
  induction ls with
  | nil => simp [insertOrdered]
  | cons x xs ih =>
    have different := fresh x (by simp)
    have keep := ih (fun a ha => fresh a (List.mem_cons_of_mem _ ha))
    rw [insertOrdered]
    split
    · have all : (x :: xs).filter (·.index != l.index) = x :: xs := by
        apply List.filter_eq_self.mpr
        intro a ha
        simpa using fresh a ha
      rw [List.filter_cons]
      simpa using all
    · simp [different, keep]

def afterTemporaryLink (s : Session) (l : Winlink) : Session :=
  { s with
    winlinkTree := some ((liveWinlinkTree (insertLink s l)).erase l.index)
    linkBirths := s.linkBirths.filter (·.1 != l.index)
    nextLinkBirth := s.nextLinkBirth + 1 }

theorem linkWindow_then_unlink_link (s : Session) (l : Winlink)
    (fresh : ∀ x ∈ s.links, x.index ≠ l.index)
    (history : l.index ∉ s.lastWindows) :
    eraseLink (insertLink s l) l.index = afterTemporaryLink s l := by
  have links := erase_insertOrdered_link l s.links fresh
  have last : eraseHistory s.lastWindows l.index = s.lastWindows := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using fun eq : x = l.index => history (eq ▸ hx)
  unfold afterTemporaryLink
  simp only [eraseLink]
  change { s with
    links := (insertLink s l).links.filter (·.index != l.index)
    lastWindows := eraseHistory s.lastWindows l.index
    winlinkTree := some ((liveWinlinkTree (insertLink s l)).erase l.index)
    linkBirths := (insertLink s l).linkBirths.filter (·.1 != l.index)
    nextLinkBirth := s.nextLinkBirth + 1 } = _
  change (insertLink s l).links.filter (·.index != l.index) = s.links at links
  rw [links, last]
  simp [insertLink, List.filter_filter]

theorem swapLink_twice (sid source : Nat) (l : Winlink) (destination : Nat) (r link : Winlink)
    (left : sid = source → link.index = l.index → link.window = l.window)
    (right : sid = destination → link.index = r.index → link.window = r.window) :
    swapLink sid source { l with window := r.window } destination { r with window := l.window }
      (swapLink sid source l destination r link) = link := by
  by_cases first : (sid == source && link.index == l.index) = true
  · obtain ⟨sidEq, indexEq⟩ := Bool.and_eq_true_iff.mp first
    have windowEq := left (beq_iff_eq.mp sidEq) (beq_iff_eq.mp indexEq)
    simp only [swapLink, first, ite_true]
    cases link
    simp_all
  · by_cases second : (sid == destination && link.index == r.index) = true
    · obtain ⟨sidEq, indexEq⟩ := Bool.and_eq_true_iff.mp second
      have windowEq := right (beq_iff_eq.mp sidEq) (beq_iff_eq.mp indexEq)
      simp only [swapLink, first, second, Bool.false_eq_true, ite_false, ite_true]
      cases link
      simp_all
    · simp only [swapLink, first, second, Bool.false_eq_true, ite_false]

theorem swapWindow_twice (st : State) (src dst : Session) (l r : Winlink)
    (left : ∀ s ∈ st.sessions, ∀ link ∈ s.links,
      s.id = src.id → link.index = l.index → link.window = l.window)
    (right : ∀ s ∈ st.sessions, ∀ link ∈ s.links,
      s.id = dst.id → link.index = r.index → link.window = r.window) :
    swapBindings (swapBindings st src l dst r) src { l with window := r.window }
      dst { r with window := l.window } = st := by
  have sessions : (swapBindings (swapBindings st src l dst r) src { l with window := r.window }
      dst { r with window := l.window }).sessions = st.sessions := by
    simp only [swapBindings, List.map_map]
    conv => rhs; rw [← List.map_id st.sessions]
    apply List.map_congr_left
    intro s hs
    have links : ((swapSessionLinks src.id { l with window := r.window } dst.id
        { r with window := l.window } (swapSessionLinks src.id l dst.id r s)).links) = s.links := by
      simp only [swapSessionLinks, List.map_map]
      conv => rhs; rw [← List.map_id s.links]
      apply List.map_congr_left
      intro link hl
      exact swapLink_twice _ _ _ _ _ _ (left s hs link hl) (right s hs link hl)
    cases s
    simp_all [swapSessionLinks]
  cases st
  simp_all [swapBindings]

theorem makeWindow_ids (g : Given) (st : State) (s : Session) (rq : SpawnRequest)
    (wid pid point : Nat) :
    (makeWindow g st s rq wid pid point).id = wid ∧
      (makeWindow g st s rq wid pid point).panes.map Pane.id = [pid] := by
  simp [makeWindow]
  split <;> rfl

theorem allocateSession_exact (st : State) (name : Bytes) :
    let (after, allocated) := allocateSession st st.nextSession name none
    allocated.id = st.nextSession ∧ allocated.name = name ∧
      after.sessions.Perm (allocated :: st.sessions) ∧
      after = { insertSession st allocated with
        nextSession := st.nextSession + 1
        clock := st.clock + 1
        options := Options.addSession st.options st.nextSession } := by
  exact ⟨rfl, rfl, newSession_inserts_one, rfl⟩

theorem publishWindow_exact (st : State) (s : Session) (w : Window) (pid : Nat) (named : Bool) :
    (publishWindow st s w pid named).windows.Perm (w :: st.windows) ∧
      (publishWindow st s w pid named).sessions = (replaceSession st s).sessions := by
  unfold publishWindow
  split <;> exact ⟨insertOrdered_perm (fun a b : Window => a.id < b.id) _ _, rfl⟩

theorem replaceSession_roundTrip (st : State) (s t : Session)
    (same : s.id = t.id) (unique : ∀ old ∈ st.sessions, old.id = s.id → old = s) :
    replaceSession (replaceSession st t) s = st := by
  have sessions : (replaceSession (replaceSession st t) s).sessions = st.sessions := by
    simp only [replaceSession, List.map_map]
    conv => rhs; rw [← List.map_id st.sessions]
    apply List.map_congr_left
    intro old hm
    by_cases sameId : old.id = s.id
    · rw [unique old hm sameId]
      simp [same]
    · have otherId : old.id ≠ t.id := same ▸ sameId
      simp [sameId, otherId]
  cases st
  simp_all [replaceSession]

theorem linkWindow_then_unlink (st : State) (s : Session) (l : Winlink)
    (unique : ∀ old ∈ st.sessions, old.id = s.id → old = s)
    (fresh : ∀ x ∈ s.links, x.index ≠ l.index)
    (history : l.index ∉ s.lastWindows) (unmarked : st.marked = none)
    (hosted : (sessionsLinking st l.window).isEmpty = false) :
    (dropLink (attachLink st s l true false).1 (attachLink st s l true false).2.1 l).1 =
      replaceSession st (afterTemporaryLink s l) := by
  let restored := afterTemporaryLink s l
  have double : replaceSession (replaceSession st (insertLink s l)) restored =
      replaceSession st restored := by
    unfold replaceSession
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro old _
    by_cases same : old.id = s.id <;>
      simp [same, restored, afterTemporaryLink, insertLink]
  have remains : (sessionsLinking (replaceSession st restored) l.window).isEmpty = false := by
    simp only [sessionsLinking, replaceSession, List.filter_map, List.isEmpty_map] at hosted ⊢
    have keep : st.sessions.filter
        ((fun a : Session => a.links.any (·.window == l.window)) ∘
          (fun a : Session => if a.id == restored.id then restored else a)) =
          st.sessions.filter (fun a : Session => a.links.any (·.window == l.window)) := by
      apply List.filter_congr
      intro old member
      by_cases same : old.id = s.id
      · have eq := unique old member same
        subst old
        simp [restored, afterTemporaryLink]
      · simp [same, restored, afterTemporaryLink]
    rwa [keep]
  simp only [attachLink, Bool.false_eq_true, ite_false, ite_true, dropLink]
  rw [linkWindow_then_unlink_link s l fresh history, double]
  have mark : clearLinkMark (replaceSession st restored) s.id l.index = replaceSession st restored := by
    cases st
    simp_all [clearLinkMark, replaceSession]
  change (releaseWindow (clearLinkMark (replaceSession st restored) s.id l.index) l.window).1 =
    replaceSession st restored
  rw [mark]
  simp [releaseWindow, remains]

theorem linkWindow_then_unlink_detached (st : State) (s : Session) (l : Winlink)
    (valid : s.Valid) (unique : ∀ old ∈ st.sessions, old.id = s.id → old = s)
    (fresh : ∀ x ∈ s.links, x.index ≠ l.index)
    (unmarked : st.marked = none) (hosted : (sessionsLinking st l.window).isEmpty = false) :
    (detach (attachLink st s l true false).1 (attachLink st s l true false).2.1 l).1 =
      replaceSession st (afterTemporaryLink s l) := by
  obtain ⟨current, mem, eq⟩ := valid.currentLink
  have different : s.current ≠ l.index := eq ▸ fresh current mem
  have history : l.index ∉ s.lastWindows := by
    intro marked
    obtain ⟨old, hm, atIndex⟩ := valid.lastWindows.2 l.index marked
    exact fresh old hm atIndex
  have len : (insertLink s l).links.length ≠ 1 := by
    have lengths := (insertOrdered_perm (fun a b : Winlink => a.index < b.index) l s.links).length_eq
    have positive : 0 < s.links.length := List.length_pos_of_mem mem
    change (insertLink s l).links.length = s.links.length + 1 at lengths
    omega
  have detached :
      (detach (attachLink st s l true false).1 (attachLink st s l true false).2.1 l).1 =
      (dropLink (attachLink st s l true false).1 (attachLink st s l true false).2.1 l).1 := by
    simp [detach, attachLink, len, different, show (insertLink s l).current = s.current from rfl]
  rw [detached]
  exact linkWindow_then_unlink st s l unique fresh history unmarked hosted

theorem vacancy_empty (s : Session) (start : Nat) (empty : s.links = [])
    (bound : start ≤ maxIndex) : vacancy s start true = some start := by
  have nowrap : start % (maxIndex + 1) = start := Nat.mod_eq_of_lt (by omega)
  simp [vacancy, empty, nowrap, linkAt, Nat.not_lt.mpr bound]

theorem spawnWindow_first_exact (g : Given) (st : State) (s : Session)
    (name : Option Bytes) (argv : List Bytes) (empty : s.links = [])
    (process : g.panePid st.nextPane ≠ 0) (original : State := st) (inv : Invocation := {})
    (cwd : Option Bytes := none) :
    let idx := baseIndex g st s
    let link : Winlink := ⟨idx, st.nextWindow⟩
    let session := { insertLink s link with current := idx }
    let allocated := {
      st with
      nextWindow := st.nextWindow + 1
      nextPane := st.nextPane + 1
      nextActivePoint := st.nextActivePoint + 1
      clock := st.clock + 1 + 1 }
    let request := initialWindowRequest original inv cwd name argv
    let w := makeWindow g allocated s request st.nextWindow st.nextPane st.nextActivePoint
    spawnWindow g st s request = .ok
      (publishWindow allocated session w st.nextPane name.isSome,
        session, link, ["pane-created", "window-created", "window-linked"]) := by
  have free := vacancy_empty s (baseIndex g st s) empty (Nat.min_le_left _ _)
  simp [spawnWindow, free, linkAt, empty, freshWindow, freshPane, tick, freshActivePoint,
    process, pure, Except.pure, insertLink, insertOrdered, select, initialWindowRequest]

theorem printable_cString {text : Bytes} (h : printable text = true) :
    Parse.Lex.cString text = text := by
  induction text with
  | nil => rfl
  | cons a rest ih =>
    simp only [printable, List.all_cons, Bool.and_eq_true] at h
    have nonzero : a ≠ 0 := by
      intro eq
      subst a
      simp at h
    have tail : Parse.Lex.cString rest = rest := ih h.2
    simpa [Parse.Lex.cString, nonzero] using congrArg (a :: ·) tail

theorem newSession_namedDetached_exact (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (raw expanded : Bytes) (target : Find.FindState)
    (resolved : resolve g st inv (flag cmd 't') .session { canFail := true } = .ok target)
    (sessionName : flag cmd 's' = some raw) (expandedName : g.expand st inv {} raw = some expanded)
    (validName : printable expanded = true) (uniqueName : sessionByName st (clean expanded) = none)
    (detached : has cmd 'd' = true) (noWindowName : flag cmd 'n' = none)
    (noGroup : has cmd 't' = false) (noAttach : has cmd 'A' = false)
    (noDirectory : has cmd 'c' = false) (_noEnv : has cmd 'e' = false)
    (noWidth : flag cmd 'x' = none) (noHeight : flag cmd 'y' = none)
    (noPrint : has cmd 'P' = false) (noArgv : positionals cmd = [])
    (process : g.panePid st.nextPane ≠ 0) :
    let environment := newSessionEnvironment g st inv cmd
    let (prepared, s) := allocateSession st st.nextSession (clean expanded) none
      (callerDirectory st inv none) environment
    let idx := baseIndex g prepared s
    let session := { insertLink s ⟨idx, st.nextWindow⟩ with current := idx }
    let allocated := { prepared with
      nextWindow := st.nextWindow + 1
      nextPane := st.nextPane + 1
      nextActivePoint := st.nextActivePoint + 1
      clock := st.clock + 1 + 1 + 1 }
    let w := makeWindow g allocated s (initialWindowRequest st inv none)
      st.nextWindow st.nextPane st.nextActivePoint
    newSession g st inv cmd =
      ok (publishWindow allocated session w st.nextPane false)
        ["pane-created", "window-created", "window-linked", "session-created", "after-new-session"] := by
  dsimp only
  let prepared := allocateSession st st.nextSession (clean expanded) none
    (callerDirectory st inv none) (newSessionEnvironment g st inv cmd)
  have spawn := spawnWindow_first_exact g prepared.1 prepared.2 none [] rfl process st inv none
  dsimp only at spawn
  have requestEq : newSessionWindowRequest g st inv cmd none = initialWindowRequest st inv none := by
    simp [newSessionWindowRequest, detached, initialWindowRequest]
  simp [newSession, createSessionIfFresh, createSession, resolved, sessionName, expandedName,
    Sessions.validName, validName, printable_cString validName, uniqueName, detached,
    noWindowName, noGroup, noAttach, noDirectory, noWidth, noHeight, noPrint, noArgv,
    spawn, prepared, finish, atomicOutside, useName, nameArgument, expand, sessionDirectories,
    requestEq,
    expandDirectory, sessionDimensions, dimension,
    printNewSessionResult, printResult, Clients.freshAttachmentSweepsPrevious,
    Clients.attachNewSession, Clients.unchanged, bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
    Except.mapError, freshSession, ok]
  rfl

theorem fresh_ids_unused {st : State} (wf : WellFormed st) :
    st.nextSession ∉ st.sessions.map Session.id ∧
      st.nextWindow ∉ st.windows.map Window.id ∧
      st.nextPane ∉ (paneOwners st.windows).map Prod.fst := by
  refine ⟨?_, ?_, ?_⟩
  · rintro h
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp h
    exact (Nat.lt_irrefl _) (eq ▸ wf.sessionBound s hs)
  · rintro h
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp h
    exact (Nat.lt_irrefl _) (eq ▸ wf.windowBound w hw)
  · exact fun h => (Nat.lt_irrefl _) (wf.paneBound _ h)

end Tmuxspec.Server.Sessions
