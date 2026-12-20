import Tmuxspec.Server.PanesExample
import Tmuxspec.Layout.Theorems

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

theorem run_finish {g : Given} {st : State} {inv : Invocation} {cmd : Command} {step : Step}
    (h : runPlain g st inv cmd = some step) :
    ∃ execute, executor (textOf (entryName cmd)) = some execute ∧
      finish st (textOf (entryName cmd)) (execute g st inv cmd) = step := by
  unfold runPlain at h
  cases hexec : executor (textOf (entryName cmd)) with
  | none => simp [hexec] at h
  | some execute =>
    exact ⟨execute, rfl, by simpa [hexec] using h⟩

theorem run_outside_unchanged {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} {reason : Bytes} (h : runPlain g st inv cmd = some step)
    (status : step.status = .outside reason) : step.state = st := by
  obtain ⟨execute, _, rfl⟩ := run_finish h
  generalize hx : execute g st inv cmd = result at *
  cases hs : result.status with
  | ok => simp [finish, hs] at status
  | outside _ => simp [finish, hs]
  | error => simp [finish, hs] at status

theorem run_error_unchanged {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} (h : runPlain g st inv cmd = some step) (status : step.status = .error)
    (beforeMutation : errorMayChangeState (textOf (entryName cmd)) = false) : step.state = st := by
  obtain ⟨execute, _, rfl⟩ := run_finish h
  generalize hx : execute g st inv cmd = result at *
  cases hs : result.status with
  | ok => simp [finish, hs] at status
  | outside _ => simp [finish, hs] at status
  | error => simp [finish, hs, beforeMutation]

theorem run_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Command} {step : Step}
    (wf : WellFormed st) (_ : runPlain g st inv cmd = some step)
    (effect : step.state = st ∨ ∃ w, step.state = replaceWindow st w ∧ w.Valid ∧
      ∀ old ∈ st.windows, old.id = w.id → (w.panes.map Pane.id).Perm (old.panes.map Pane.id)) :
    WellFormed step.state := by
  rcases effect with h | ⟨w, h, valid, panes⟩
  · simpa [h] using wf
  · rw [h]
    exact replaceWindow_samePanes_wellFormed wf valid panes

theorem outside_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} {reason : Bytes} (wf : WellFormed st) (h : runPlain g st inv cmd = some step)
    (status : step.status = .outside reason) : WellFormed step.state := by
  rw [run_outside_unchanged h status]
  exact wf

theorem clean_error_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} (wf : WellFormed st) (h : runPlain g st inv cmd = some step) (status : step.status = .error)
    (beforeMutation : errorMayChangeState (textOf (entryName cmd)) = false) :
    WellFormed step.state := by
  rw [run_error_unchanged h status beforeMutation]
  exact wf

theorem run_tiles {g : Given} {st : State} {inv : Invocation} {cmd : Command} {step : Step}
    (_ : runPlain g st inv cmd = some step) {w : Window} (_ : w ∈ step.state.windows)
    (covered : ∃ sx sy : Nat, ∃ commands : List Cmd, 1 ≤ sx ∧ 1 ≤ sy ∧
      (∀ c ∈ commands, c.mayBreakTiling = false) ∧
      w.layout.root = ((Layout.init sx sy).run commands).root) : Tiles w.layout.root := by
  obtain ⟨sx, sy, commands, hx, hy, safe, root⟩ := covered
  rw [root]
  exact panes_tile_window sx sy hx hy commands safe

theorem geometry_step_tiles {before : Layout} {command : Cmd}
    (safe : command.mayBreakTiling = false) (wf : WF before.root) :
    Tiles (before.step command).root :=
  tiles_of_wf (Layout.step_wf before command safe wf)

theorem same_of_mem_nodup_map {α β : Type} {xs : List α} {f : α → β}
    {a b : α} (unique : (xs.map f).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) :
    a = b := by
  induction xs with
  | nil => simp at ha
  | cons head tail ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp ha with he | htail
    · subst a
      rcases List.mem_cons.mp hb with he | htail
      · exact he.symm
      · exact False.elim (fresh (eq.symm ▸ List.mem_map_of_mem htail))
    · rcases List.mem_cons.mp hb with he | hbtail
      · subst b
        exact False.elim (fresh (eq ▸ List.mem_map_of_mem htail))
      · exact ih rest htail hbtail

theorem replaceWindow_other {st : State} {w : Window} {id : Nat} (h : id ≠ w.id) :
    windowById (replaceWindow st w) id = windowById st id := by
  have query (xs : List Window) :
      (xs.map fun old => if old.id == w.id then w else old).find? (·.id == id) =
      xs.find? (·.id == id) := by
    induction xs with
    | nil => rfl
    | cons old rest ih =>
      by_cases equal : old.id = w.id
      · have replaced : (old.id == w.id) = true := by simp [equal]
        have miss : (w.id == id) = false := by simpa using Ne.symm h
        have missOld : (old.id == id) = false := by simpa [equal] using miss
        simp only [List.map_cons, replaced, ite_true, List.find?_cons, miss, missOld]
        exact ih
      · have replaced : (old.id == w.id) = false := by simpa using equal
        simp only [List.map_cons, replaced, Bool.false_eq_true, ite_false, List.find?_cons]
        cases (old.id == id)
        · exact ih
        · rfl
  exact query st.windows

theorem replaceWindow_selected {st : State} {w : Window}
    (present : ∃ old ∈ st.windows, old.id = w.id) :
    windowById (replaceWindow st w) w.id = some w := by
  unfold windowById replaceWindow
  have selected (xs : List Window) (present : ∃ old ∈ xs, old.id = w.id) :
      (xs.map fun old => if old.id == w.id then w else old).find? (·.id == w.id) = some w := by
    induction xs with
    | nil => simp at present
    | cons old rest ih =>
      by_cases h : old.id = w.id
      · have equal : (old.id == w.id) = true := by simp [h]
        have self : (w.id == w.id) = true := by simp
        simp only [List.map_cons, equal, ite_true, List.find?_cons, self]
      · have miss : (old.id == w.id) = false := by simpa using h
        simp only [List.map_cons, miss, Bool.false_eq_true, ite_false, List.find?_cons]
        rcases present with ⟨other, mem, key⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · contradiction
        · exact ih ⟨other, mem, key⟩
  exact selected _ present

theorem orderedPanes_ids {layout : Layout} {panes : List Pane}
    (available : ∀ i ∈ layout.paneIds, i ∈ panes.map Pane.id) :
    (orderedPanes layout panes).map Pane.id = layout.paneIds := by
  have ordered (ids : List Nat) (available : ∀ i ∈ ids, i ∈ panes.map Pane.id) :
      (ids.filterMap fun id => panes.find? (·.id == id)).map Pane.id = ids := by
    induction ids with
    | nil => rfl
    | cons id ids ih =>
      obtain ⟨pane, member, key⟩ := List.mem_map.mp (available id (by simp))
      cases hf : panes.find? (·.id == id) with
      | none =>
        exact False.elim (List.find?_eq_none.mp hf pane member (by simp [key]))
      | some found =>
        have key : found.id = id := by simpa using List.find?_some hf
        rw [List.filterMap_cons, hf, List.map_cons]
        rw [key, ih (fun i hi => available i (by simp [hi]))]
  exact ordered layout.paneIds available

theorem modifyPane_ids (w : Window) (id : Nat) (f : Pane → Pane)
    (preserves : ∀ p, (f p).id = p.id) :
    (modifyPane w id f).panes.map Pane.id = w.panes.map Pane.id := by
  simp only [modifyPane, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro pane _
  split <;> simp [preserves]

theorem selectFocus_valid {w : Window} (valid : w.Valid) {id : Nat}
    (live : id ∈ w.panes.map Pane.id) : ({ w with focus := w.focus.select id } : Window).Valid := by
  by_cases same : id = w.focus.active
  · simpa [Focus.select, same] using valid
  let history := w.focus.last
  refine ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, ?_, ?_⟩
  · simpa [Focus.select, same] using live
  · simp only [Focus.select, same, ite_false]
    refine ⟨List.nodup_cons.mpr ⟨(valid.lastPanes.1.erase id).not_mem_erase,
      (valid.lastPanes.1.erase id).erase w.focus.active⟩, ?_⟩
    intro other hm
    rcases List.mem_cons.mp hm with eq | hm
    · exact eq ▸ valid.activePane
    · have erased : other ∈ history.erase id := List.mem_of_mem_erase hm
      have facts := valid.lastPanes.1.mem_erase_iff.mp erased
      exact valid.lastPanes.2 other facts.2

theorem selectId_wellFormed {st : State} {w : Window} {id : Nat} {t : Find.FindState} {hook : Bool}
    (wf : WellFormed st) (hw : w ∈ st.windows) (live : id ∈ w.panes.map Pane.id) :
    WellFormed (selectId st t w id hook).state := by
  have valid := wf.windowsValid w hw
  by_cases h : id = w.focus.active
  · simpa [selectId, h, success] using wf
  let update := modifyPane w id (fun p => { p with activePoint := st.nextActivePoint })
  let new : Window := { update with focus := w.focus.select id }
  have ids : new.panes.map Pane.id = w.panes.map Pane.id :=
    modifyPane_ids w id (fun p => { p with activePoint := st.nextActivePoint }) (fun _ => rfl)
  have newValid : new.Valid := by
    have focus := selectFocus_valid valid live
    exact ⟨focus.layoutHasPane, ids.trans valid.paneOrder, focus.paneCells,
      ids.symm ▸ focus.activePane, ⟨focus.lastPanes.1, fun i hi =>
        ids.symm ▸ focus.lastPanes.2 i hi⟩⟩
  have effect : (selectId st t w id hook).state = replaceWindow (freshActivePoint st).2 new := by
    have different : ¬(id == w.focus.active) = true := fun eq => h (beq_iff_eq.mp eq)
    have selected : activate st w id = ((freshActivePoint st).2, new) := by
      unfold activate
      rw [ite_eq_right different]
      rfl
    unfold selectId
    rw [ite_eq_right different, selected]
    rfl
  rw [effect]
  refine replaceWindow_samePanes_wellFormed (freshActivePoint_wellFormed wf) newValid ?_
  intro old hold key
  have eq : old = w := same_of_mem_nodup_map wf.windowIds hold hw key
  simp [eq, ids]

theorem selectId_leaves_other_windows {st : State} {w : Window} {target : Find.FindState}
    {pane id : Nat} {hook : Bool} (h : id ≠ w.id) :
    windowById (selectId st target w pane hook).state id = windowById st id := by
  by_cases hs : pane = w.focus.active
  · simp [selectId, hs, success]
  · have hb : (pane == w.focus.active) = false := by simpa using hs
    simp [selectId, activate, hb, success, freshActivePoint]
    exact replaceWindow_other h

theorem selectId_preserves_layout {st : State} {w : Window} {target : Find.FindState}
    {pane : Nat} {hook : Bool} (lookup : windowById st w.id = some w) :
    ∃ selected, windowById (selectId st target w pane hook).state w.id = some selected ∧
      selected.layout = w.layout ∧ selected.panes.map Pane.id = w.panes.map Pane.id := by
  by_cases hs : pane = w.focus.active
  · exact ⟨w, by simpa [selectId, hs, success] using lookup, rfl, rfl⟩
  · have hb : (pane == w.focus.active) = false := by simpa using hs
    let updated := modifyPane w pane (fun p => { p with activePoint := st.nextActivePoint })
    let selected : Window := { updated with focus := updated.focus.select pane }
    refine ⟨selected, ?_, rfl,
      modifyPane_ids w pane (fun p => { p with activePoint := st.nextActivePoint }) (fun _ => rfl)⟩
    have member : w ∈ st.windows := List.mem_of_find?_eq_some lookup
    have different : ¬(pane == w.focus.active) = true := by simp [hb]
    have moved : activate st w pane = ((freshActivePoint st).2, selected) := by
      unfold activate
      rw [ite_eq_right different]
      rfl
    unfold selectId
    rw [ite_eq_right different, moved]
    exact replaceWindow_selected ⟨w, member, rfl⟩

theorem insertPane_ids (target fresh : Nat) (before : Bool) (ids : List Nat) :
    (Layout.insertPane target fresh before ids).Perm (fresh :: ids) := by
  induction ids with
  | nil => exact .refl _
  | cons id ids ih =>
    by_cases eq : id = target
    · subst id
      cases before
      · simpa [Layout.insertPane] using (List.Perm.swap fresh target ids)
      · simp [Layout.insertPane]
    · simp only [Layout.insertPane, eq, ite_false]
      exact (ih.cons id).trans (.swap _ _ _)

theorem split_preserves_addition {extra : Nat} {layout after : Layout} {cmd : Command} {id : Nat}
    {size : Option Size} (h : layout.exec (splitCommand cmd id size) extra = .done after) :
    after.refit.paneIds.Perm (layout.next :: layout.paneIds) := by
  by_cases full : has cmd 'f' = true
  · simp only [splitCommand, full, ite_true, Layout.exec] at h
    split at h <;> rename_i outcome hOut
    · cases h
      have paneOrder : ∀ l : Layout, l.refit.paneOrder = l.paneOrder := by
        intro l
        unfold Layout.refit
        split <;> rfl
      unfold Layout.paneIds
      rw [paneOrder]
      cases hb : has cmd 'b'
      · exact List.perm_append_singleton _ _
      · exact .refl _
    · contradiction
    · contradiction
  · have hf : has cmd 'f' = false := Bool.eq_false_iff.mpr full
    simp only [splitCommand, hf, Bool.false_eq_true, ite_false, Layout.exec, Layout.ofOption] at h
    cases hs : Tmuxspec.split layout.next id (axis cmd) (has cmd 'b') size layout.root <;> simp [hs] at h
    subst after
    have paneOrder : ∀ l : Layout, l.refit.paneOrder = l.paneOrder := by
      intro l
      unfold Layout.refit
      split <;> rfl
    unfold Layout.paneIds
    rw [paneOrder]
    exact insertPane_ids _ _ _ _

theorem split_rebuild_adds {w : Window} {layout after : Layout} {pane : Pane} {cmd : Command}
    {target : Nat} {size : Option Size} {focus : Focus}
    (before : layout.paneIds = w.panes.map Pane.id) (newId : pane.id = layout.next)
    (done : layout.exec (splitCommand cmd target size) = .done after) :
    ((withSplitLayout w after.refit pane focus cmd target).panes.map Pane.id).Perm
      (pane.id :: w.panes.map Pane.id) :=
  splitPaneRecords_perm w pane cmd target

theorem freshPane_not_registered {st : State} (wf : WellFormed st) :
    st.nextPane ∉ (paneOwners st.windows).map Prod.fst :=
  fun h => Nat.lt_irrefl _ (wf.paneBound _ h)

theorem freshWindow_not_registered {st : State} (wf : WellFormed st) :
    st.nextWindow ∉ st.windows.map Window.id := by
  intro member
  obtain ⟨w, live, id⟩ := List.mem_map.mp member
  exact Nat.lt_irrefl _ (id ▸ wf.windowBound w live)

theorem split_install {st : State} {w : Window} {layout after : Layout} {pane : Pane}
    {cmd : Command} {target : Nat} {size : Option Size} {focus : Focus} (wf : WellFormed st)
    (present : w ∈ st.windows) (allocated : pane.id = st.nextPane) (newId : pane.id = layout.next)
    (before : layout.paneIds = w.panes.map Pane.id)
    (done : layout.exec (splitCommand cmd target size) = .done after) :
    let new := withSplitLayout w after.refit pane focus cmd target
    let state := replaceWindow (freshPane st).2 new
    pane.id ∉ (paneOwners st.windows).map Prod.fst ∧
      windowById state w.id = some new ∧
      (new.panes.map Pane.id).Perm (pane.id :: w.panes.map Pane.id) ∧
      ∀ id, id ≠ w.id → windowById state id = windowById st id := by
  exact ⟨allocated.symm ▸ freshPane_not_registered wf,
    replaceWindow_selected ⟨w, present, rfl⟩,
    split_rebuild_adds before newId done, fun _ h => replaceWindow_other h⟩

theorem killed_window_is_absent (g : Given) (st : State) (w : Window) :
    windowById (destroyWindow g st w) w.id = none := by
  unfold windowById destroyWindow reconcileLinks removeWindow
  apply List.find?_eq_none.mpr
  simp

theorem dropListedLinks_id {removed : List Winlink} {s next : Session}
    (eq : dropListedLinks removed s = some next) : next.id = s.id := by
  induction removed generalizing s with
  | nil => cases eq; rfl
  | cons l rest ih =>
    cases step : dropLinksOnce s (· != l) with
    | none => simp [dropListedLinks, step] at eq
    | some mid =>
      have key : mid.id = s.id := by
        unfold dropLinksOnce at step
        cases head : (s.links.filter (· != l)).head? with
        | none => simp [head] at step
        | some first => simp only [head, Option.bind_some, Pure.pure] at step; cases step; rfl
      exact (ih (by simpa [dropListedLinks, step] using eq)).trans key

theorem killed_only_window_removes_session {g : Given} {st : State} {s : Session} {w : Window}
    (unique : (st.sessions.map Session.id).Nodup) (member : s ∈ st.sessions)
    (only : ∃ l : Winlink, s.links = [l] ∧ l.window = w.id) :
    sessionById (destroyWindow g st w) s.id = none := by
  obtain ⟨l, links, window⟩ := only
  unfold sessionById destroyWindow reconcileLinks
  apply List.find?_eq_none.mpr
  intro session hs
  obtain ⟨pair, hp, eq⟩ := List.mem_map.mp hs
  obtain ⟨old, ho, hpair⟩ := List.mem_filterMap.mp hp
  have oldRemoved : old.id = s.id → False := by
    intro hId
    have equal : old = s := same_of_mem_nodup_map unique ho member hId
    subst old
    simp [links, window, dropLinks, dropListedLinks, dropLinksOnce] at hpair
  have same : pair.1.id = old.id := by
    split at hpair
    · rename_i h
      cases hDrop : dropLinks old (·.window != w.id) with
      | none => simp [hDrop] at hpair
      | some surviving =>
        simp only [hDrop, Option.map_some, Option.some.injEq] at hpair
        rw [← hpair]
        have hsId : surviving.id = old.id := dropListedLinks_id hDrop
        have sameKey : (renumberLinks g st surviving).1.id = surviving.id := by
          unfold renumberLinks
          dsimp only
          split <;> rfl
        exact sameKey.trans hsId
    · injection hpair with h
      rw [← h]
  have hne : session.id ≠ s.id := fun h => oldRemoved (same.symm.trans (eq ▸ h))
  simp [hne]

theorem break_layout_removes (w : Window) (id : Nat) (after : Layout)
    (h : w.layout.exec (.kill id) = .done after) :
    after.refit.paneIds = w.layout.paneIds.filter (· != id) := by
  simp only [Layout.exec, Layout.ofOption] at h
  cases hk : Tmuxspec.kill id w.layout.root <;> simp [hk] at h
  subst after
  unfold Layout.refit
  split <;> rfl

theorem removeTiledPane_ids {w after : Window} {id : Nat}
    (before : w.layout.paneIds = w.panes.map Pane.id)
    (removed : removeTiledPane w id = some after) :
    after.panes.map Pane.id = (w.panes.map Pane.id).filter (· != id) := by
  unfold removeTiledPane at removed
  cases done : w.layout.exec (.kill id) <;> simp [done] at removed
  rename_i layout
  subst after
  exact (List.filter_map (f := Pane.id) (p := (· != id)) (l := w.panes)).symm

theorem join_destination_panes {dst : List Nat} {source target : Nat} (before : Bool)
    (fresh : source ∉ dst) :
    (Layout.insertPane target source before (dst.filter (· != source))).Perm (source :: dst) := by
  have h : dst.filter (· != source) = dst := by
    apply List.filter_eq_self.mpr
    intro i hi
    have h : i ≠ source := fun eq => fresh (eq ▸ hi)
    simp [h]
  rw [h]
  exact insertPane_ids _ _ _ _

theorem join_preserves_pane_set {src dst : List Nat} {source target : Nat}
    (live : source ∈ src) (before : Bool) (id : Nat) :
    id ∈ (src.filter (· != source) ++ Layout.insertPane target source before
      (dst.filter (· != source))) ↔ id ∈ src ++ dst := by
  have inserted := (insertPane_ids target source before (dst.filter (· != source))).mem_iff (a := id)
  simp only [List.mem_append, inserted, List.mem_filter, List.mem_cons, bne_iff_ne, ne_eq]
  by_cases h : id = source
  · subst id
    simp [live]
  · simp [h]

theorem replace_preserves_pane_ids {st : State} {w : Window}
    (same : ∀ old ∈ st.windows, old.id = w.id → (w.panes.map Pane.id).Perm (old.panes.map Pane.id)) :
    ((paneOwners (replaceWindow st w).windows).map Prod.fst).Perm
      ((paneOwners st.windows).map Prod.fst) := by
  simp only [paneOwners_ids]
  exact flatMap_replace_perm Window.id (fun w => w.panes.map Pane.id) w st.windows same

def splitIds (step : Step) : List Nat :=
  (paneOwners step.state.windows).map Prod.fst

example :
    let r := sequence (three ++ [["kill-pane", "-a", "-t", "%2"]])
    splitIds (sequence three) = [0, 1, 2] ∧ splitIds r = [2] := by checkPaneSequence

example :
    let r := sequence (horizontalDetached ++ [["select-pane", "-m", "-t", "%1"]])
    r.state.marked = some ⟨0, 0, 1⟩ ∧ focusOf r = some ⟨0, []⟩ := by
  checkPaneSequence

example :
    let r := sequence [["break-pane", "-s", "%0", "-t", "s:4"]]
    r.state.nextWindow = fixtureState.nextWindow ∧ splitIds r = [0] := by
  checkPaneSequence

example :
    let r := sequence (horizontalDetached ++ [["resize-pane", "-t", "%0", "-x", "30", "-y", "bad"]])
    r.status = .error ∧ r.error = some (bytes "height invalid") ∧
      ((windowById r.state 0).map fun w => w.layout.root.dump 0 0) =
        some "81x25,0,0{30x25,0,0,0,50x25,31,0,1}" := by
  checkPaneSequence

def beforeMarkedSwap : State :=
  (sequence (horizontalDetached ++ [["break-pane", "-ds", "%1", "-t", "s:4"],
    ["select-pane", "-m", "-t", "%0"]])).state

def afterMarkedSwap : Step :=
  sequence [["swap-pane", "-s", "%0", "-t", "%1"]] beforeMarkedSwap

example : (findMark beforeMarkedSwap).isSome ∧ afterMarkedSwap.status = .ok ∧
    afterMarkedSwap.state.displacedMark =
      (beforeMarkedSwap.marked.bind (saveDisplacedMark beforeMarkedSwap)) ∧
    (findMark afterMarkedSwap.state).isNone := by
  simp only [beforeMarkedSwap, afterMarkedSwap]
  checkPaneSequence

instance markValidDecidable (sessions : List Session) (windows : List Window) (m : Mark) :
    Decidable (MarkValid sessions windows m) := by
  unfold MarkValid
  infer_instance

instance windowValidDecidable (w : Window) : Decidable w.Valid :=
  decidable_of_iff
    (w.layout.root.paneIds ≠ [] ∧ w.panes.map Pane.id = w.layout.paneIds ∧
      w.layout.paneIds.Perm w.layout.root.paneIds ∧ w.focus.active ∈ w.panes.map Pane.id ∧
      (w.focus.last.Nodup ∧
        ∀ i ∈ w.focus.last, i ∈ w.panes.map Pane.id))
    ⟨fun ⟨nonempty, order, cells, active, last⟩ => ⟨nonempty, order, cells, active, last⟩,
      fun h => ⟨h.layoutHasPane, h.paneOrder, h.paneCells, h.activePane, h.lastPanes⟩⟩

instance sessionValidDecidable (s : Session) : Decidable s.Valid :=
  decidable_of_iff
    (s.links.Pairwise (fun a b => a.index < b.index) ∧
      (∃ l ∈ s.links, l.index = s.current) ∧
      (s.lastWindows.Nodup ∧ ∀ i ∈ s.lastWindows, ∃ l ∈ s.links, l.index = i))
    ⟨fun ⟨order, current, last⟩ => ⟨order, current, last⟩,
      fun h => ⟨h.linkOrder, h.currentLink, h.lastWindows⟩⟩

instance registryDecidable (st : State) : Decidable (RegistryWF st) :=
  decidable_of_iff
    ((st.sessions.map Session.id).Nodup ∧ (st.windows.map Window.id).Nodup ∧
      ((paneOwners st.windows).map Prod.fst).Nodup ∧
      st.sessions.Pairwise (fun a b => List.Lex (· < ·) a.name b.name) ∧
      st.windows.Pairwise (fun a b => a.id < b.id) ∧
      (∀ s ∈ st.sessions, s.id < st.nextSession) ∧
      (∀ w ∈ st.windows, w.id < st.nextWindow) ∧
      (∀ i ∈ (paneOwners st.windows).map Prod.fst, i < st.nextPane) ∧
      (∀ s ∈ st.sessions, s.Valid) ∧ (∀ w ∈ st.windows, w.Valid))
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩,
      fun h => ⟨h.sessionIds, h.windowIds, h.paneIds, h.sessionOrder, h.windowOrder,
        h.sessionBound, h.windowBound, h.paneBound, h.sessionsValid, h.windowsValid⟩⟩

instance linkExistsDecidable (sessions : List Session) (window : Nat) :
    Decidable (LinkExists sessions window) := by
  unfold LinkExists
  infer_instance

def whenSome (o : Option α) (p : α → Prop) : Prop :=
  match o with
  | none => True
  | some a => p a

instance whenSomeDecidable (o : Option α) (p : α → Prop) [DecidablePred p] :
    Decidable (whenSome o p) := by
  cases o <;> unfold whenSome <;> infer_instance

theorem whenSome_iff (o : Option α) (p : α → Prop) :
    whenSome o p ↔ ∀ a, o = some a → p a := by
  cases o <;> simp [whenSome]

instance referencesDecidable (st : State) : Decidable (ReferencesMatch st) :=
  decidable_of_iff
    ((∀ s ∈ st.sessions, ∀ l ∈ s.links, ∃ w ∈ st.windows, w.id = l.window) ∧
      (∀ w ∈ st.windows, LinkExists st.sessions w.id) ∧
      (∀ c ∈ st.clients, whenSome c.session (fun id => ∃ s ∈ st.sessions, s.id = id)) ∧
      whenSome st.marked (MarkValid st.sessions st.windows))
    ⟨fun ⟨links, windows, clients, marked⟩ =>
      ⟨links, windows, fun c hc => (whenSome_iff _ _).mp (clients c hc),
        (whenSome_iff _ _).mp marked⟩,
      fun h => ⟨h.linkWindows, h.windowLinks,
        fun c hc => (whenSome_iff _ _).mpr (h.clientSessions c hc),
        (whenSome_iff _ _).mpr h.markedPane⟩⟩

instance optionsMatchDecidable (st : State) : Decidable (OptionsMatch st) :=
  decidable_of_iff
    ((st.options.sessions.map Prod.fst).Perm (st.sessions.map Session.id) ∧
      (st.options.windows.map Prod.fst).Perm (st.windows.map Window.id) ∧
      (st.options.panes.map fun p => (p.id, p.window)).Perm (paneOwners st.windows))
    ⟨fun ⟨sessions, windows, panes⟩ => ⟨sessions, windows, panes⟩,
      fun h => ⟨h.sessions, h.windows, h.panes⟩⟩

instance wellFormedDecidable (st : State) : Decidable (WellFormed st) :=
  decidable_of_iff (RegistryWF st ∧ ReferencesMatch st ∧ OptionsMatch st)
    ⟨fun ⟨reg, refs, opts⟩ => ⟨reg, refs, opts⟩,
      fun h => ⟨h.toRegistryWF, h.toReferencesMatch, h.optionsMatch⟩⟩

theorem beforeMarkedSwap_wellFormed : WellFormed beforeMarkedSwap := by
  simp only [beforeMarkedSwap]
  checkPaneSequence

theorem afterMarkedSwap_wellFormed_mark_hidden :
    WellFormed afterMarkedSwap.state ∧ (findMark afterMarkedSwap.state).isNone := by
  simp only [afterMarkedSwap, beforeMarkedSwap]
  checkPaneSequence

theorem markedSwap_restores :
    let back := sequence [["swap-pane", "-s", "%0", "-t", "%1"]] afterMarkedSwap.state
    WellFormed back.state ∧ back.status = .ok ∧ (findMark afterMarkedSwap.state).isNone ∧
      (findMark back.state).bind (·.pane) = some 0 ∧
      back.state.displacedMark = afterMarkedSwap.state.displacedMark := by
  simp only [afterMarkedSwap, beforeMarkedSwap]
  checkPaneSequence

example :
    let moved := sequence [["break-pane", "-ds", "%1", "-t", "s:5"]] afterMarkedSwap.state
    let back := sequence [["swap-pane", "-s", "%0", "-t", "%1"]] moved.state
    moved.status = .ok ∧ (findMark moved.state).isNone ∧ back.status = .ok ∧
      (findMark back.state).bind (·.link) = some ⟨0, 5⟩ := by
  simp only [afterMarkedSwap, beforeMarkedSwap]
  checkPaneSequence

end Tmuxspec.Server.Panes
