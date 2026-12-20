import Tmuxspec.Server.PanesWfLifetime
import Tmuxspec.Server.PanesWfSwap

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds

theorem flatMap_unique_owner {xs : List α} (f : α → List β) {a b : α} {value : β}
    (unique : (xs.flatMap f).Nodup) (ha : a ∈ xs) (hb : b ∈ xs)
    (ma : value ∈ f a) (mb : value ∈ f b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨_, tailUnique, disjoint⟩ := List.nodup_append.mp unique
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · exact ea.trans eb.symm
    · subst a
      exact False.elim (disjoint value ma value (List.mem_flatMap.mpr ⟨b, hb, mb⟩) rfl)
    · subst b
      exact False.elim (disjoint value mb value (List.mem_flatMap.mpr ⟨a, ha, ma⟩) rfl)
    · exact ih tailUnique ha hb

theorem flatMap_congr_members (xs : List α) (f h : α → List β)
    (eq : ∀ x ∈ xs, f x = h x) : xs.flatMap f = xs.flatMap h := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.flatMap_cons, eq head (by simp)]
    rw [ih (fun x hm => eq x (by simp [hm]))]

theorem removeTiledPane_key {w after : Window} {pane : Nat}
    (h : removeTiledPane w pane = some after) : after.id = w.id := by
  unfold removeTiledPane at h
  cases e : w.layout.exec (.kill pane) <;> simp [e] at h
  cases h
  rfl

theorem replaceWindow_filters_pane {st : State} {w after : Window} {pane : Nat}
    (wf : WellFormed st) (owner : w ∈ st.windows) (live : pane ∈ w.panes.map Pane.id)
    (same : after.id = w.id) (ids : after.panes.map Pane.id = (w.panes.map Pane.id).filter (· != pane)) :
    paneRegistry (replaceWindow st after) = (paneRegistry st).filter (· != pane) := by
  simp only [paneRegistry, paneOwners_ids, replaceWindow, List.flatMap_map, List.filter_flatMap,
    Function.comp_def]
  apply flatMap_congr_members
  intro old hm
  by_cases h : old.id = after.id
  · have oldEq := same_of_mem_nodup_map wf.windowIds hm owner (h.trans same)
    rw [← oldEq] at ids
    simpa [h] using ids
  · have n : pane ∉ old.panes.map Pane.id := by
      intro m
      have u : (st.windows.flatMap fun w => w.panes.map Pane.id).Nodup :=
        by simpa only [paneOwners_ids] using wf.paneIds
      have oldEq := flatMap_unique_owner (fun w => w.panes.map Pane.id) u hm owner m live
      exact h (congrArg Window.id oldEq |>.trans same.symm)
    have unchanged : (old.panes.map Pane.id).filter (· != pane) = old.panes.map Pane.id := by
      apply List.filter_eq_self.mpr
      intro i hi
      have ne : i ≠ pane := fun eq => n (eq ▸ hi)
      simp [ne]
    simp [h, unchanged]

theorem replaceWindow_filters_owners {st : State} {w after : Window} {pane : Nat}
    (wf : WellFormed st) (owner : w ∈ st.windows) (live : pane ∈ w.panes.map Pane.id)
    (same : after.id = w.id) (ids : after.panes.map Pane.id = (w.panes.map Pane.id).filter (· != pane)) :
    paneOwners (replaceWindow st after).windows = (paneOwners st.windows).filter (·.1 != pane) := by
  simp only [paneOwners, replaceWindow, List.flatMap_map, List.filter_flatMap, Function.comp_def]
  apply flatMap_congr_members
  intro old hm
  by_cases h : old.id = after.id
  · have eq := same_of_mem_nodup_map wf.windowIds hm owner (h.trans same)
    subst old
    simp only [beq_iff_eq.mpr same.symm, ite_true]
    have hp := congrArg (List.map (·, w.id)) ids
    simpa only [List.map_map, Function.comp_def, same, List.filter_map] using hp
  · have no : pane ∉ old.panes.map Pane.id := by
      intro m
      have u : (st.windows.flatMap fun w => w.panes.map Pane.id).Nodup :=
        by simpa only [paneOwners_ids] using wf.paneIds
      have eq := flatMap_unique_owner (fun w => w.panes.map Pane.id) u hm owner m live
      exact h ((congrArg Window.id eq).trans same.symm)
    have unchanged : (old.panes.map (fun p => (p.id, old.id))).filter (·.1 != pane) =
        old.panes.map (fun p => (p.id, old.id)) := by
      apply List.filter_eq_self.mpr
      intro pair hp
      obtain ⟨p, pm, rfl⟩ := List.mem_map.mp hp
      have ne : p.id ≠ pane := fun eq => no (eq ▸ List.mem_map_of_mem pm)
      simp [ne]
    simp [h, unchanged]

theorem killFromWindow_wellFormed {st : State} {w : Window} {pane : Nat} {r : State × List String}
    (wf : WellFormed st) (owner : w ∈ st.windows)
    (remaining : (w.panes.map Pane.id).filter (· != pane) ≠ [])
    (h : killFromWindow st w pane = some r) : WellFormed r.1 := by
  unfold killFromWindow at h
  cases e : removeTiledPane w pane with
  | none => simp [e] at h
  | some after =>
    simp only [e] at h
    cases h
    have old := wf.windowsValid w owner
    obtain ⟨valid, live⟩ := removeTiledPane_valid old (window_pane_ids_nodup wf owner) remaining e
    have key := removeTiledPane_key e
    have paneIds := removeTiledPane_ids old.paneOrder.symm e
    have delta := replaceWindow_filters_pane wf owner live key paneIds
    let mid := clearPaneMark st pane
    let next := replaceWindow mid after
    have ow := replaceWindow_filters_owners wf owner live key paneIds
    have registry : RegistryWF mid :=
      ⟨wf.sessionIds, wf.windowIds, wf.paneIds, wf.sessionOrder, wf.windowOrder,
        wf.sessionBound, wf.windowBound, wf.paneBound, wf.sessionsValid, wf.windowsValid⟩
    refine replaceWindow_wellFormed (st := mid) (w := after) (options := Options.options_free st.options (.pane pane))
      registry valid ?_ ?_ ?_ ?_
    · change (paneRegistry (replaceWindow st after)).Nodup
      rw [delta]
      exact wf.paneIds.filter _
    · intro i hi
      change i ∈ paneRegistry (replaceWindow st after) at hi
      rw [delta] at hi
      exact wf.paneBound i (List.mem_filter.mp hi).1
    · let change := fun w : Window => if w.id == after.id then after else w
      have idKept (w : Window) : (change w).id = w.id := by
        by_cases h : w.id = after.id <;> simp [change, h]
      have mem : ∀ a ∈ st.windows, change a ∈ next.windows :=
        fun _ h => List.mem_map_of_mem h
      refine ⟨?_, ?_, wf.clientSessions, ?_⟩
      · intro s hs l hl
        obtain ⟨old, ho, id⟩ := wf.linkWindows s hs l hl
        exact ⟨change old, mem old ho, (idKept old).trans id⟩
      · intro w hw
        obtain ⟨old, ho, eq⟩ := List.mem_map.mp hw
        have same : old.id = w.id := (idKept old).symm.trans (congrArg Window.id eq)
        exact same ▸ wf.windowLinks old ho
      · intro m hm
        change st.marked.filter (·.pane != pane) = some m at hm
        have kept := Option.filter_eq_some_iff.mp hm
        have mark : st.marked = some m ∧ m.pane ≠ pane := ⟨kept.1, by simpa using kept.2⟩
        obtain ⟨s, hs, l, hl, w, hw, sid, idx, wid, paneLive⟩ := wf.markedPane m mark.1
        refine ⟨s, hs, l, hl, change w, mem w hw, sid, idx, (idKept w).trans wid, ?_⟩
        by_cases eq : w.id = after.id
        · have hw' := same_of_mem_nodup_map wf.windowIds hw owner (eq.trans key)
          subst w
          simpa [change, eq, paneIds, mark.2] using paneLive
        · simpa [change, eq] using paneLive
    · refine ⟨wf.optionsMatch.sessions, ?_, ?_⟩
      · change (st.options.windows.map Prod.fst).Perm (next.windows.map Window.id)
        have keys : next.windows.map Window.id = st.windows.map Window.id :=
          map_replace_key Window.id Window.id after st.windows (fun _ _ h => h)
        rw [keys]
        exact wf.optionsMatch.windows
      · change ((st.options.panes.filter (·.id != pane)).map (fun p => (p.id, p.window))).Perm
          (paneOwners (replaceWindow st after).windows)
        rw [ow]
        have options :=
          List.filter_map (f := fun p : Options.PaneTree => (p.id, p.window))
            (p := fun pair => pair.1 != pane) (l := st.options.panes)
        rw [show (st.options.panes.filter (·.id != pane)).map
          (fun p => (p.id, p.window)) = _ from options.symm]
        exact wf.optionsMatch.panes.filter _

theorem flatMap_filter_source (xs : List α) (f : α → List β) (keep : α → Bool) :
    (xs.filter keep).flatMap f = xs.flatMap (fun x => if keep x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [h, ih]

theorem destroySingleton_registry {g : Given} {st : State} {w : Window} {p : Pane}
    (wf : WellFormed st) (owner : w ∈ st.windows) (only : w.panes = [p]) :
    paneRegistry (destroyWindow g st w) = (paneRegistry st).filter (· != p.id) := by
  unfold paneRegistry
  simp only [paneOwners_ids]
  change ((st.windows.filter (·.id != w.id)).flatMap (fun w => w.panes.map Pane.id)) = _
  rw [flatMap_filter_source, List.filter_flatMap]
  apply flatMap_congr_members
  intro old hm
  by_cases same : old.id = w.id
  · have h := same_of_mem_nodup_map wf.windowIds hm owner same
    subst old
    simp [only]
  · have n : p.id ∉ old.panes.map Pane.id := by
      intro h
      have u : (st.windows.flatMap fun w => w.panes.map Pane.id).Nodup :=
        by simpa only [paneOwners_ids] using wf.paneIds
      have oldEq := flatMap_unique_owner (fun w => w.panes.map Pane.id) u hm owner h (by simp [only])
      exact same (congrArg Window.id oldEq)
    have unchanged : (old.panes.map Pane.id).filter (· != p.id) = old.panes.map Pane.id := by
      apply List.filter_eq_self.mpr
      intro i hi
      have ne : i ≠ p.id := fun eq => n (eq ▸ hi)
      simp [ne]
    simp [same, unchanged]

theorem printResult_property {P : State → Prop} {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {r : Step} (before : P st) (after : P r.state) :
    P (printResult g st inv cmd t r).state := by
  unfold printResult
  repeat' first | exact before | exact after | split

theorem window_replacements_commute (st : State) (a b : Window) (ne : a.id ≠ b.id) :
    (replaceWindow (replaceWindow st a) b).windows =
      (replaceWindow (replaceWindow st b) a).windows := by
  simp only [replaceWindow, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro w _
  by_cases aKey : w.id = a.id <;> by_cases bKey : w.id = b.id
  · exact (ne (aKey.symm.trans bKey)).elim
  · simp [aKey, bKey, ne]
  · simp [aKey, bKey, Ne.symm ne]
  · simp [aKey, bKey]

theorem window_replace_remove_commute (st : State) (a : Window) (id : Nat) :
    (removeWindow (replaceWindow st a) id).windows = (replaceWindow (removeWindow st id) a).windows := by
  simp only [removeWindow, replaceWindow, List.filter_map]
  congr 1
  apply List.filter_congr
  intro w _
  by_cases key : w.id = a.id <;> simp [Function.comp_def, key]

def takePane (g : Given) (st : State) (src : Window) (p : Pane) : Option Window → State
  | none => destroyWindow g st src
  | some old =>
    let updated := replaceWindow (clearPaneMark st p.id) old
    { updated with options := Options.options_free updated.options (.pane p.id) }

theorem takePane_wellFormed {g : Given} {st : State} {src : Window} {p : Pane}
    (wf : WellFormed st) (sm : src ∈ st.windows) (pm : p ∈ src.panes)
    {kept : Option Window} (last : kept = none → src.panes = [p])
    (trim : ∀ old, kept = some old →
      removeTiledPane src p.id = some old ∧ (src.panes.map Pane.id).filter (· != p.id) ≠ []) :
    let taken := takePane g st src p kept
    WellFormed taken ∧ paneRegistry taken = (paneRegistry st).filter (· != p.id) ∧
      taken.nextPane = st.nextPane := by
  cases kept with
  | none =>
    exact ⟨destroySingleton_wellFormed wf sm (last rfl), destroySingleton_registry wf sm (last rfl), rfl⟩
  | some old =>
    obtain ⟨removed, nonempty⟩ := trim old rfl
    let updated := replaceWindow (clearPaneMark st p.id) old
    let taken := { updated with options := Options.options_free updated.options (.pane p.id) }
    have removes : killFromWindow st src p.id = some (taken, ["window-layout-changed"] ++
        (if src.focus.active == p.id then ["window-pane-changed"] else [])) := by
      simp [killFromWindow, removed, taken, updated]
    refine ⟨killFromWindow_wellFormed wf sm nonempty removes, ?_, rfl⟩
    change paneRegistry (replaceWindow st old) = _
    exact replaceWindow_filters_pane wf sm (List.mem_map_of_mem pm) (removeTiledPane_key removed)
      (removeTiledPane_ids (wf.windowsValid src sm).paneOrder.symm removed)

theorem relocatePane_wellFormed {g : Given} {st : State} {src dst new : Window} {p : Pane}
    (wf : WellFormed st) (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (pm : p ∈ src.panes) (different : src.id ≠ dst.id)
    {kept : Option Window} (last : kept = none → src.panes = [p])
    (trim : ∀ old, kept = some old →
      removeTiledPane src p.id = some old ∧ (src.panes.map Pane.id).filter (· != p.id) ≠ [])
    (key : new.id = dst.id) (valid : new.Valid)
    (added : (new.panes.map Pane.id).Perm (p.id :: dst.panes.map Pane.id)) :
    let taken := takePane g st src p kept
    let result := replaceWindow taken new
    WellFormed { result with options := Options.addPane taken.options p.id new.id } := by
  dsimp only
  let taken := takePane g st src p kept
  have takenValid : WellFormed taken ∧ paneRegistry taken = (paneRegistry st).filter (· != p.id) ∧
      taken.nextPane = st.nextPane := takePane_wellFormed (g := g) wf sm pm last trim
  obtain ⟨takeWf, ids, bound⟩ := takenValid
  have live : dst ∈ taken.windows := by
    cases kept with
    | none =>
      change dst ∈ st.windows.filter (·.id != src.id)
      exact List.mem_filter.mpr ⟨dm, by simp [Ne.symm different]⟩
    | some old =>
      have ne : dst.id ≠ old.id :=
        fun eq => different ((removeTiledPane_key (trim old rfl).1).symm.trans eq.symm)
      change dst ∈ st.windows.map (fun w => if w.id == old.id then old else w)
      exact List.mem_map.mpr ⟨dst, dm, by simp [ne]⟩
  have fresh : p.id ∉ paneRegistry taken := by
    rw [ids]
    simp
  have oldLive : p.id ∈ paneRegistry st :=
    List.mem_map_of_mem (f := Prod.fst) (owner_of_pane sm (List.mem_map_of_mem pm))
  have inBound : p.id < taken.nextPane := bound.symm ▸ wf.paneBound _ oldLive
  exact (addPane_window takeWf live key valid fresh inBound added).1

theorem moveDestination_valid {dst : Window} {p : Pane} {layout : Layout}
    {target : Nat} {before : Bool}
    (old : dst.Valid)
    (orders : layout.paneIds.Perm (p.id :: (dst.panes.map Pane.id).filter (· != p.id)))
    (cells : layout.paneIds.Perm layout.root.paneIds) :
    (transferLayoutPane dst layout p target before).Valid := by
  have includes (i : Nat) (hi : i ∈ dst.panes.map Pane.id) : i ∈ layout.paneIds := by
    apply orders.mem_iff.mpr
    by_cases h : i = p.id
    · simp [h]
    · simp [hi, h]
  have listed : ((transferLayoutPane dst layout p target before).panes.map Pane.id).Perm layout.paneIds := by
    rw [transferLayoutPane_ids]
    exact (insertPane_ids _ _ _ _).trans orders.symm
  refine ⟨?_, rfl, listed.trans cells, listed.mem_iff.mpr (includes _ old.activePane), ⟨old.lastPanes.1, ?_⟩⟩
  · intro empty
    have live : p.id ∈ layout.paneIds := orders.mem_iff.mpr (by simp)
    have h := cells.mem_iff.mp live
    change layout.root.paneIds = [] at empty
    rw [empty] at h
    exact List.not_mem_nil h
  · intro id h
    exact listed.mem_iff.mpr (includes _ (old.lastPanes.2 id h))

theorem renameTransferred_ids {next pane : Nat} {old : List Nat} (fresh : next ∉ old) :
    (next :: old).map (fun i => if i == next then pane else i) = pane :: old := by
  simp only [List.map_cons, beq_self_eq_true, ite_true]
  congr 1
  refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
  intro i hi
  have ne : i ≠ next := fun h => fresh (h ▸ hi)
  simp [ne]

theorem moveDestination_cells {st : State} {dst : Window} {cmd : Command}
    {target pane : Nat} {size : Option Size} {after cut : Layout} {extra : Nat}
    (wf : WellFormed st) (dm : dst ∈ st.windows)
    (done : ({ dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds } : Layout).exec
      (splitCommand cmd target size) extra = .done after)
    (source : if pane ∈ dst.panes.map Pane.id then Tmuxspec.kill pane after.root = some cut.root
      else cut.root = after.root) :
    (cut.root.mapPaneIds (fun i => if i == st.nextPane then pane else i)).paneIds.Perm
      (pane :: (dst.panes.map Pane.id).filter (· != pane)) := by
  have old := wf.windowsValid dst dm
  have fresh : st.nextPane ∉ dst.panes.map Pane.id := by
    intro live
    have bound := wf.paneBound _ (List.mem_map_of_mem (f := Prod.fst) (owner_of_pane dm live))
    exact (Nat.lt_irrefl _) bound
  have afterIds : after.root.paneIds.Perm (st.nextPane :: dst.panes.map Pane.id) := by
    have shape := split_root_ids done
    rw [ids_refit] at shape
    exact shape.trans ((old.paneCells.symm.trans (List.Perm.of_eq old.paneOrder.symm)).cons _)
  rw [mapped_cell_ids]
  by_cases live : pane ∈ dst.panes.map Pane.id
  · rw [ite_eq_left live] at source
    have nd := afterIds.symm.nodup (List.nodup_cons.mpr ⟨fresh, window_pane_ids_nodup wf dm⟩)
    have ids := (kill_exact after.root nd source).2
    have ne : st.nextPane ≠ pane := fun eq => fresh (eq.symm ▸ live)
    have filtered := afterIds.filter (· != pane)
    have h : cut.root.paneIds.Perm (st.nextPane :: (dst.panes.map Pane.id).filter (· != pane)) := by
      rw [ids]
      simpa [ne] using filtered
    exact (h.map _).trans (List.Perm.of_eq (renameTransferred_ids (fun h => fresh (List.mem_filter.mp h).1)))
  · rw [ite_eq_right live] at source
    rw [source, filter_keep_other live]
    exact (afterIds.map _).trans (List.Perm.of_eq (renameTransferred_ids fresh))

theorem selectCurrentLink_wellFormed {st : State} {s : Session} {idx : Nat}
    (wf : WellFormed st) (member : s ∈ st.sessions) (present : ∃ l ∈ s.links, l.index = idx) :
    WellFormed (replaceSession st (selectSessionLink s idx)) := by
  let selected := selectSessionLink s idx
  have keys : selected.id = s.id ∧ selected.name = s.name ∧ selected.links = s.links := by
    unfold selected selectSessionLink
    split <;> exact ⟨rfl, rfl, rfl⟩
  have same (old : Session) (ho : old ∈ st.sessions) (key : old.id = selected.id) :
      old = s := same_of_mem_nodup_map wf.sessionIds ho member (key.trans keys.1)
  let next := fun old : Session => if old.id == selected.id then selected else old
  have mapKey (old : Session) : (next old).id = old.id := by
    by_cases key : old.id = selected.id <;> simp [next, key]
  have mapLinks (old : Session) (ho : old ∈ st.sessions) : (next old).links = old.links := by
    by_cases key : old.id = selected.id
    · have eq := same old ho key
      simpa [next, key, ← eq] using (keys.2.2.trans (congrArg Session.links eq).symm)
    · simp [next, key]
  have maps (old : Session) (ho : old ∈ st.sessions) :
      next old ∈ (replaceSession st selected).sessions := List.mem_map_of_mem ho
  apply replaceSession_wellFormed wf (fun a ha key => (congrArg Session.name (same a ha key)).trans keys.2.1.symm)
    (selectSessionLink_valid (wf.sessionsValid s member) present)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha l hl
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp ha
    exact wf.linkWindows old ho l (mapLinks old ho ▸ hl)
  · intro w hw
    obtain ⟨old, ho, l, hl, eq⟩ := wf.windowLinks w hw
    exact ⟨next old, maps old ho, l, (mapLinks old ho).symm ▸ hl, eq⟩
  · intro c hc id live
    obtain ⟨old, ho, eq⟩ := wf.clientSessions c hc id live
    exact ⟨next old, maps old ho, (mapKey old).trans eq⟩
  · intro mark hm
    obtain ⟨old, ho, l, hl, w, hw, sid, idx, wid, pane⟩ := wf.markedPane mark hm
    exact ⟨next old, maps old ho, l, (mapLinks old ho).symm ▸ hl, w, hw,
      (mapKey old).trans sid, idx, wid, pane⟩

theorem transfer_select_wellFormed {st : State} {t : Find.FindState} {dst : Window}
    {detached : Bool} (wf : WellFormed st) :
    WellFormed (if detached then st else
      match t.session >>= sessionById st with
      | none => st
      | some s =>
        match s.links.find? (·.window == dst.id) with
        | none => st
        | some l =>
          let l := ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).getD l
          replaceSession st (selectSessionLink s l.index)) := by
  split
  · exact wf
  · split
    · exact wf
    · rename_i s found
      split
      · exact wf
      · rename_i fallback linkFound
        apply selectCurrentLink_wellFormed wf
        · cases h : t.session with
          | none => simp [h] at found
          | some id => exact List.mem_of_find?_eq_some (by simpa [h, sessionById] using found)
        · let candidate := (t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)
          cases h : candidate with
          | none =>
            exact ⟨fallback, List.mem_of_find?_eq_some linkFound, by
              change fallback.index = (candidate.getD fallback).index
              rw [h]
              rfl⟩
          | some l =>
            have live : l ∈ s.links := by
              have base := (Option.filter_eq_some_iff.mp h).1
              cases key : t.link with
              | none => simp [key] at base
              | some ref =>
                apply List.mem_of_find?_eq_some
                simpa [key, linkAt] using base
            exact ⟨l, live, by change l.index = (candidate.getD fallback).index; simp [h]⟩

theorem reparentSame_options {st : State} {w : Window} {p : Nat} (wf : WellFormed st)
    (wm : w ∈ st.windows) (pm : p ∈ w.panes.map Pane.id) :
    Options.reparentPane st.options p w.id = st.options := by
  unfold Options.reparentPane
  have unchanged : st.options.panes.map (fun pane =>
      if pane.id == p then { pane with window := w.id } else pane) = st.options.panes := by
    refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
    intro record hr
    by_cases key : record.id = p
    · have idMem := wf.optionsMatch.panes.mem_iff.mp (List.mem_map_of_mem
        (f := fun r : Options.PaneTree => (r.id, r.window)) hr)
      have pair := same_of_mem_nodup_map wf.paneIds idMem (owner_of_pane wm pm) key
      have owner : record.window = w.id := congrArg Prod.snd pair
      cases record
      simp_all
    · simp [key]
  rw [unchanged]

theorem reparent_key_perm {o : Options.World} {p owner dst : Nat}
    (unique : (o.panes.map Options.PaneTree.id).Nodup)
    (live : (p, owner) ∈ o.panes.map (fun r => (r.id, r.window))) :
    ((Options.reparentPane o p dst).panes.map fun r => (r.id, r.window)).Perm
      ((p, dst) :: ((Options.options_free o (.pane p)).panes.map fun r => (r.id, r.window))) := by
  let pairs := o.panes.map fun r => (r.id, r.window)
  let change := fun q : Nat × Nat => if q.1 == p then (q.1, dst) else q
  have same (q : Nat × Nat) (hq : q ∈ pairs) :
      (q != (p, owner)) = (q.1 != p) := by
    have nd : (pairs.map Prod.fst).Nodup := by
      simpa only [pairs, List.map_map, Function.comp_def] using unique
    by_cases key : q.1 = p
    · have eq := same_of_mem_nodup_map nd hq live key
      simp [eq]
    · have ne : q ≠ (p, owner) := fun e => key (congrArg Prod.fst e)
      exact (bne_iff_ne.mpr ne).trans (bne_iff_ne.mpr key).symm
  have nd : pairs.Nodup := by
    have h : (pairs.map Prod.fst).Nodup := by
      simpa only [pairs, List.map_map, Function.comp_def] using unique
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h
    exact (List.nodup_iff_pairwise_ne.mpr (h.imp fun ne same => ne (congrArg Prod.fst same)))
  have removed : pairs.erase (p, owner) = pairs.filter (·.1 != p) := by
    rw [nd.erase_eq_filter, List.filter_congr same]
  have filtering : (pairs.filter (·.1 != p)).map change = pairs.filter (·.1 != p) := by
    refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
    intro x hx
    have ne : x.1 ≠ p := by simpa using (List.mem_filter.mp hx).2
    simp [change, ne]
  have keyMap : ((Options.reparentPane o p dst).panes.map fun r => (r.id, r.window)) = pairs.map change := by
    simp only [Options.reparentPane, List.map_map, Function.comp_def, pairs]
    apply List.map_congr_left
    intro x _
    unfold change
    split <;> rfl
  rw [keyMap]
  have perm := (List.perm_cons_erase live).symm.map change
  rw [removed, List.map_cons, filtering] at perm
  simpa only [change, beq_self_eq_true, ite_true, pairs, Options.options_free, List.filter_map,
    Function.comp_def] using perm.symm

theorem replace_current_with_selection_wellFormed {st : State} {dst new : Window}
    {pane : Nat} {cmd : Command} {t : Find.FindState}
    (wf : WellFormed st) (dm : dst ∈ st.windows) (key : new.id = dst.id)
    (valid : new.Valid) (pm : pane ∈ dst.panes.map Pane.id)
    (ids : (new.panes.map Pane.id).Perm (dst.panes.map Pane.id)) :
    let before := replaceWindow st new
    let next := { before with options := Options.reparentPane before.options pane dst.id }
    WellFormed (if has cmd 'd' then next else
      match t.session >>= sessionById next with
      | none => next
      | some s =>
        match s.links.find? (·.window == dst.id) with
        | none => next
        | some l =>
          let l := ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).getD l
          replaceSession next (selectSessionLink s l.index)) := by
  have unchanged := reparentSame_options wf dm pm
  have replaced : WellFormed (replaceWindow st new) := by
    apply replaceWindow_samePanes_wellFormed wf valid
    intro old ho eq
    have same := same_of_mem_nodup_map wf.windowIds ho dm (eq.trans key)
    simpa [same] using ids
  apply transfer_select_wellFormed (dst := dst)
  change WellFormed { replaceWindow st new with options := Options.reparentPane st.options pane dst.id }
  rw [unchanged]
  exact replaced

theorem relocateKept_wellFormed {g : Given} {st : State} {src dst new old : Window} {p : Pane}
    (wf : WellFormed st) (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (pm : p ∈ src.panes) (different : src.id ≠ dst.id)
    (trim : removeTiledPane src p.id = some old)
    (nonempty : (src.panes.map Pane.id).filter (· != p.id) ≠ [])
    (key : new.id = dst.id) (valid : new.Valid)
    (added : (new.panes.map Pane.id).Perm (p.id :: dst.panes.map Pane.id)) :
    let out := replaceWindow (replaceWindow (clearPaneMark st p.id) new) old
    WellFormed { out with options := Options.reparentPane out.options p.id dst.id } := by
  let taken := replaceWindow (clearPaneMark st p.id) old
  let freed := Options.options_free st.options (.pane p.id)
  let base := replaceWindow taken new
  let out := replaceWindow (replaceWindow (clearPaneMark st p.id) new) old
  have differentWindows : new.id ≠ old.id := fun eq =>
    different ((removeTiledPane_key trim).symm.trans (eq.symm.trans key))
  have commute : out = base := by
    unfold out base taken
    unfold replaceWindow
    congr 1
    exact window_replacements_commute (clearPaneMark st p.id) new old differentWindows
  have canonical : WellFormed { base with options := Options.addPane freed p.id new.id } :=
    relocatePane_wellFormed (g := g) (kept := some old) wf sm dm pm different
      (by simp) (by intro w h; cases h; exact ⟨trim, nonempty⟩) key valid added
  have registry := canonical.toRegistryWF
  have refs := canonical.toReferencesMatch
  have pair := owner_of_pane sm (List.mem_map_of_mem pm)
  have present := wf.optionsMatch.panes.mem_iff.mpr pair
  have unique : (st.options.panes.map Options.PaneTree.id).Nodup := by
    simpa only [List.map_map, Function.comp_def] using
      (wf.optionsMatch.panes.map Prod.fst).symm.nodup wf.paneIds
  have missing : Options.paneRecord freed p.id = none := by
    apply List.find?_eq_none.mpr
    intro r hr
    have ne : r.id ≠ p.id := by
      change r ∈ st.options.panes.filter (·.id != p.id) at hr
      simpa using (List.mem_filter.mp hr).2
    simp [ne]
  dsimp only
  change WellFormed { out with options := Options.reparentPane out.options p.id dst.id }
  rw [commute]
  have simpl : Options.addPane freed p.id new.id =
      { freed with panes := ⟨p.id, new.id, ⟨[]⟩⟩ :: freed.panes } := by
    simp [Options.addPane, missing]
  have optionsMatch := canonical.optionsMatch
  change OptionsMatch { base with options := Options.addPane freed p.id new.id } at optionsMatch
  rw [simpl] at optionsMatch
  refine ⟨{ registry with }, { refs with }, ⟨optionsMatch.sessions, optionsMatch.windows, ?_⟩⟩
  change ((Options.reparentPane st.options p.id dst.id).panes.map (fun r => (r.id, r.window))).Perm
    (paneOwners base.windows)
  exact (reparent_key_perm (dst := dst.id) unique present).trans
    (by simpa only [List.map_cons, key] using optionsMatch.panes)

theorem relocateLast_wellFormed {g : Given} {st : State} {src dst new : Window} {p : Pane}
    (wf : WellFormed st) (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (only : src.panes = [p]) (different : src.id ≠ dst.id)
    (key : new.id = dst.id) (valid : new.Valid)
    (added : (new.panes.map Pane.id).Perm (p.id :: dst.panes.map Pane.id)) :
    let out := destroyWindow g (replaceWindow (clearPaneMark st p.id) new) { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
    WellFormed { out with options := Options.reparentPane out.options p.id dst.id } := by
  let cleared := clearPaneMark st p.id
  let taken := destroyWindow g cleared src
  let base := replaceWindow taken new
  let options := Options.addPane taken.options p.id new.id
  let out := destroyWindow g (replaceWindow cleared new) { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
  have wfCleared : WellFormed cleared := (clearPaneMark_preserves st p.id).wf wf
  have pm : p ∈ src.panes := by simp [only]
  have canonical : WellFormed { base with options } :=
    relocatePane_wellFormed (g := g) (kept := none) wfCleared sm dm pm different
      (fun _ => only) (by simp) key valid added
  have commute : out.windows = base.windows :=
    window_replace_remove_commute cleared new src.id
  have core : { out with options } = { base with options, displacedMark := out.displacedMark } := by
    change { base with windows := out.windows, options, displacedMark := out.displacedMark } = _
    rw [commute]
  have keysSession : out.options.sessions = taken.options.sessions := by
    show _ = (((src.panes.map Pane.id).foldl (fun o p => Options.options_free o (.pane p))
      (Options.options_free st.options (.window src.id))).sessions.filter _)
    simp only [only, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Options.options_free]
    rfl
  have keysWindow : out.options.windows = taken.options.windows := by
    show _ = ((src.panes.map Pane.id).foldl (fun o p => Options.options_free o (.pane p))
      (Options.options_free st.options (.window src.id))).windows
    simp only [only, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Options.options_free]
    rfl
  have keysPane : taken.options.panes = (Options.options_free st.options (.pane p.id)).panes := by
    show ((src.panes.map Pane.id).foldl (fun o p => Options.options_free o (.pane p))
      (Options.options_free st.options (.window src.id))).panes = _
    simp only [only, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Options.options_free]
  have missing : Options.paneRecord taken.options p.id = none := by
    apply List.find?_eq_none.mpr
    intro r hr
    rw [keysPane] at hr
    have ne : r.id ≠ p.id := by simpa using (List.mem_filter.mp hr).2
    simp [ne]
  have present := wf.optionsMatch.panes.mem_iff.mpr (owner_of_pane sm (List.mem_map_of_mem pm))
  have unique : (st.options.panes.map Options.PaneTree.id).Nodup := by
    simpa only [List.map_map, Function.comp_def] using
      (wf.optionsMatch.panes.map Prod.fst).symm.nodup wf.paneIds
  have framed : WellFormed { base with options, displacedMark := out.displacedMark } :=
    ⟨{ canonical.toRegistryWF with }, { canonical.toReferencesMatch with }, { canonical.optionsMatch with }⟩
  have canonical' : WellFormed { out with options } := core.symm ▸ framed
  refine ⟨{ canonical'.toRegistryWF with }, { canonical'.toReferencesMatch with }, ⟨?_, ?_, ?_⟩⟩
  · change (out.options.sessions.map Prod.fst).Perm (out.sessions.map Session.id)
    rw [keysSession]
    simpa [options, Options.addPane, missing] using canonical'.optionsMatch.sessions
  · change (out.options.windows.map Prod.fst).Perm (out.windows.map Window.id)
    rw [keysWindow]
    simpa [options, Options.addPane, missing] using canonical'.optionsMatch.windows
  · change ((Options.reparentPane st.options p.id dst.id).panes.map (fun r => (r.id, r.window))).Perm
      (paneOwners out.windows)
    exact (reparent_key_perm (dst := dst.id) unique present).trans
      (by simpa [options, Options.addPane, missing, key, keysPane] using canonical'.optionsMatch.panes)

theorem transferWithin_wellFormed (g : Given) {st : State} (cmd : Command)
    (t : Find.FindState) {dst : Window} {p : Pane} {target : Nat} {size : Option Size}
    {after : Layout} {extra : Nat} (wf : WellFormed st) (dm : dst ∈ st.windows) (pm : p ∈ dst.panes)
    (done : ({ dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds } : Layout).exec
      (splitCommand cmd target size) extra = .done after) :
    WellFormed (transferPane g st cmd t dst dst p target after).state := by
  let order := Layout.insertPane target p.id (has cmd 'b') (dst.layout.paneIds.filter (· != p.id))
  let added : Layout := { after with paneOrder := some order }
  have live : p.id ∈ dst.panes.map Pane.id := List.mem_map_of_mem pm
  have perm : order.Perm (p.id :: (dst.panes.map Pane.id).filter (· != p.id)) := by
    rw [(wf.windowsValid dst dm).paneOrder]
    exact insertPane_ids _ _ _ _
  dsimp only [transferPane, Id.run, Pure.pure]
  simp only [beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ite_true, ite_false]
  generalize removed : added.exec (.kill p.id) = outcome
  cases outcome with
  | done closed =>
      simp only
      let layout := { closed with
        root := closed.root.mapPaneIds (fun i => if i == st.nextPane then p.id else i)
        paneOrder := some order
        next := dst.layout.next }
      let updated := transferLayoutPane dst (manualRefit g st dst layout) p target (has cmd 'b')
      have cells : order.Perm (manualRefit g st dst layout).root.paneIds := by
        rw [manualRefit_ids]
        refine perm.trans (moveDestination_cells wf dm done (cut := closed) (pane := p.id) ?_).symm
        rw [ite_eq_left live]
        simp only [Layout.exec, Layout.ofOption] at removed
        cases h : Tmuxspec.kill p.id added.root with
        | none => simp [h] at removed
        | some r =>
          simp only [h, Option.map_some, Layout.Outcome.done.injEq] at removed
          subst closed
          rfl
      have base : updated.Valid := moveDestination_valid (wf.windowsValid dst dm)
        (by simpa [layout, manualRefit_paneOrder, Layout.paneIds] using perm)
        (by simpa [layout, manualRefit_paneOrder, Layout.paneIds] using cells)
      have listed : (updated.panes.map Pane.id).Perm (dst.panes.map Pane.id) := by
        rw [base.paneOrder]
        have lo : updated.layout.paneIds = order := by
          change updated.panes.map Pane.id = order
          simp only [updated, transferLayoutPane_ids, (wf.windowsValid dst dm).paneOrder, order]
        rw [lo]
        have erase := (window_pane_ids_nodup wf dm).erase_eq_filter (a := p.id)
        exact perm.trans ((List.Perm.of_eq (congrArg (List.cons p.id) erase.symm)).trans
          (List.perm_cons_erase live).symm)
      have included := listed.mem_iff.mpr live
      generalize pairEq : (if transferKeepsFocus cmd dst p.id then (st, updated) else activate st updated p.id) = pair
      rcases pair with ⟨mid, new⟩
      have valid : new.Valid := by
        rw [← show (mid, new).2 = new from rfl, ← pairEq]
        split
        · exact base
        · exact activate_valid base included
      have nid : new.id = dst.id := by
        rw [← show (mid, new).2 = new from rfl, ← pairEq]
        split
        · rfl
        · exact activate_id _ _ _
      have orderKept : new.panes.map Pane.id = updated.panes.map Pane.id := by
        rw [← show (mid, new).2 = new from rfl, ← pairEq]
        split
        · rfl
        · exact activate_ids _ _ _
      have wfMid : WellFormed mid := by
        rw [← show (mid, new).1 = mid from rfl, ← pairEq]
        split
        · exact wf
        · exact activate_wf _ _ wf
      have dmMid : dst ∈ mid.windows := by
        rw [← show (mid, new).1 = mid from rfl, ← pairEq]
        split
        · exact dm
        · simpa only [activate_windows] using dm
      have final := replace_current_with_selection_wellFormed (cmd := cmd) (t := t)
        wfMid dmMid nid valid live (orderKept.symm ▸ listed)
      dsimp only at final
      cases d : has cmd 'd' with
      | true => simpa only [d, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, success] using final
      | false =>
        cases s : (t.session >>= sessionById { replaceWindow mid new with
              options := Options.reparentPane (replaceWindow mid new).options p.id dst.id }) with
        | none => simpa only [d, s, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, success] using final
        | some s' =>
          cases l : s'.links.find? (·.window == dst.id) <;>
            simpa only [d, s, l, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, success] using final
  | noop => exact wf
  | undefined => exact wf

theorem transferAcross_wellFormed (g : Given) {st : State} (cmd : Command)
    (t : Find.FindState) {src dst : Window} {p : Pane} {target : Nat} {size : Option Size}
    {after : Layout} {extra : Nat} (wf : WellFormed st) (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (pm : p ∈ src.panes) (different : src.id ≠ dst.id)
    (done : ({ dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds } : Layout).exec
      (splitCommand cmd target size) extra = .done after) :
    WellFormed (transferPane g st cmd t src dst p target after).state := by
  let order := Layout.insertPane target p.id (has cmd 'b') (dst.layout.paneIds.filter (· != p.id))
  let layout := { after with
    root := after.root.mapPaneIds (fun i => if i == st.nextPane then p.id else i)
    paneOrder := some order
    next := dst.layout.next }
  let updated := transferLayoutPane dst (manualRefit g st dst layout) p target (has cmd 'b')
  have notHere : p.id ∉ dst.panes.map Pane.id := fun hit =>
    different (congrArg Window.id (paneWindow_unique wf sm dm (List.mem_map_of_mem pm) hit))
  have orderPerm : order.Perm (p.id :: (dst.panes.map Pane.id).filter (· != p.id)) := by
    rw [(wf.windowsValid dst dm).paneOrder]
    exact insertPane_ids _ _ _ _
  have cells : order.Perm (manualRefit g st dst layout).root.paneIds := by
    rw [manualRefit_ids]
    exact orderPerm.trans (moveDestination_cells wf dm done
      (cut := after) (pane := p.id) (by simp [notHere])).symm
  have base : updated.Valid := moveDestination_valid (wf.windowsValid dst dm)
    (by simpa [layout, manualRefit_paneOrder, Layout.paneIds] using orderPerm)
    (by simpa [layout, manualRefit_paneOrder, Layout.paneIds] using cells)
  have listed : (updated.panes.map Pane.id).Perm (p.id :: dst.panes.map Pane.id) := by
    rw [base.paneOrder]
    have lo : updated.layout.paneIds = order := by
      change updated.panes.map Pane.id = order
      simp only [updated, transferLayoutPane_ids, (wf.windowsValid dst dm).paneOrder, order]
    rw [lo]
    simpa [filter_keep_other notHere] using orderPerm
  have included := listed.mem_iff.mpr (List.mem_cons_self ..)
  have srcNonempty (h : src.panes.length ≠ 1) :
      (src.panes.map Pane.id).filter (· != p.id) ≠ [] := by
    intro empty
    have elem := List.mem_map_of_mem (f := Pane.id) pm
    have er := (window_pane_ids_nodup wf sm).erase_eq_filter (a := p.id)
    have perm := List.perm_cons_erase elem
    rw [er, empty] at perm
    have lengths := perm.length_eq
    simp at lengths
    exact h lengths
  have sameFalse : (src.id == dst.id) = false := beq_eq_false_iff_ne.mpr different
  dsimp only [transferPane, Id.run, Pure.pure]
  simp only [sameFalse, Bool.false_eq_true, ite_false, Bool.false_or, Bool.not_false,
    Bool.true_and]
  let rest := if src.panes.length == 1 then none else removeTiledPane src p.id
  generalize hrest : (if src.panes.length == 1 then none else removeTiledPane src p.id) = remaining
  by_cases failure : (remaining.isNone && src.panes.length != 1) = true
  · rw [ite_eq_left failure]
    exact wf
  · rw [ite_eq_right failure]
    generalize pairEq : (if transferKeepsFocus cmd dst p.id then (st, updated) else activate st updated p.id) = pair
    rcases pair with ⟨mid, new⟩
    have valid : new.Valid := by
      rw [← show (mid, new).2 = new from rfl, ← pairEq]
      split
      · exact base
      · exact activate_valid base included
    have nid : new.id = dst.id := by
      rw [← show (mid, new).2 = new from rfl, ← pairEq]
      split
      · rfl
      · exact activate_id _ _ _
    have orderKept : new.panes.map Pane.id = updated.panes.map Pane.id := by
      rw [← show (mid, new).2 = new from rfl, ← pairEq]
      split
      · rfl
      · exact activate_ids _ _ _
    have wfMid : WellFormed mid := by
      rw [← show (mid, new).1 = mid from rfl, ← pairEq]
      split
      · exact wf
      · exact activate_wf _ _ wf
    have windows : mid.windows = st.windows := by
      rw [← show (mid, new).1 = mid from rfl, ← pairEq]
      split
      · rfl
      · exact activate_windows _ _ _
    have finishPair (rem : Option Window)
        (hrem : ∀ old', rem = some old' →
          ∃ old, removeTiledPane src p.id = some old ∧
            old' = { old with layout := manualRefit g st old old.layout } ∧
            src.panes.length ≠ 1)
        (hnone : rem = none → src.panes.length = 1) :
        let core := match rem with
          | none => destroyWindow g (replaceWindow (clearPaneMark mid p.id) new)
              { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
          | some old' => replaceWindow (replaceWindow (clearPaneMark mid p.id) new) old'
        WellFormed { core with options := Options.reparentPane core.options p.id dst.id } := by
      cases h : rem with
      | none =>
        have one : src.panes.length = 1 := hnone h
        obtain ⟨pane, only⟩ := List.length_eq_one_iff.mp one
        have eq : p = pane := by simpa [only] using pm
        subst pane
        exact relocateLast_wellFormed (g := g) wfMid (windows.symm ▸ sm) (windows.symm ▸ dm) only
          different nid valid (orderKept.symm ▸ listed)
      | some old' =>
        obtain ⟨old, trim, rfl, notOne⟩ := hrem old' h
        let baseCore := replaceWindow (replaceWindow (clearPaneMark mid p.id) new) old
        let baseNext := { baseCore with options := Options.reparentPane baseCore.options p.id dst.id }
        have baseWf : WellFormed baseNext :=
          relocateKept_wellFormed (g := g) wfMid (windows.symm ▸ sm) (windows.symm ▸ dm) pm
            different trim (srcNonempty notOne) nid valid (orderKept.symm ▸ listed)
        have oldValid : old.Valid :=
          (removeTiledPane_valid (wfMid.windowsValid src (windows.symm ▸ sm))
            (window_pane_ids_nodup wfMid (windows.symm ▸ sm)) (srcNonempty notOne) trim).1
        let refitted : Window := { old with layout := manualRefit g st old old.layout }
        have refitValid : refitted.Valid := by
          have hIds : refitted.layout.root.paneIds = old.layout.root.paneIds := manualRefit_ids ..
          have hOrder : refitted.layout.paneIds = old.layout.paneIds := by
            change refitted.layout.paneOrder.getD refitted.layout.root.paneIds =
              old.layout.paneOrder.getD old.layout.root.paneIds
            rw [show refitted.layout.paneOrder = old.layout.paneOrder from manualRefit_paneOrder .., hIds]
          exact ⟨hIds.symm ▸ oldValid.layoutHasPane, hOrder.symm ▸ oldValid.paneOrder,
            hOrder.symm ▸ hIds.symm ▸ oldValid.paneCells, oldValid.activePane, oldValid.lastPanes⟩
        let refitCore := replaceWindow (replaceWindow (clearPaneMark mid p.id) new) refitted
        let refitNext := { refitCore with options := Options.reparentPane refitCore.options p.id dst.id }
        have eqNext : refitNext = replaceWindow baseNext refitted := by
          simp only [refitNext, refitCore, baseNext, baseCore, replaceWindow, List.map_map, Function.comp_def]
          congr 1
          apply List.map_congr_left
          intro w _
          cases h1 : (if w.id == new.id then new else w).id == old.id <;>
            simp only [refitted, h1, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true]
        change WellFormed refitNext
        rw [eqNext]
        have oldMem : old ∈ baseNext.windows := by
          simp only [baseNext, baseCore, replaceWindow, List.mem_map]
          refine ⟨if src.id == new.id then new else src,
            ⟨src, by simpa [clearPaneMark, windows] using sm, rfl⟩, ?_⟩
          have ne : old.id ≠ new.id := fun eq => different ((removeTiledPane_key trim).symm.trans (eq.trans nid))
          have key : src.id = old.id := (removeTiledPane_key trim).symm
          simp [key, ne]
        apply replaceWindow_samePanes_wellFormed baseWf refitValid
        intro w hw eq
        have same := same_of_mem_nodup_map baseWf.windowIds hw oldMem eq
        subst w
        exact .refl _
    cases h : remaining with
    | none =>
      have one : src.panes.length = 1 := by simpa [h] using failure
      have output := finishPair none (by simp) (fun _ => one)
      have selected := transfer_select_wellFormed (t := t) (dst := dst) (detached := has cmd 'd') output
      dsimp only at selected
      simp only [Option.map_none]
      cases d : has cmd 'd' with
      | true => simpa only [d, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, success] using selected
      | false =>
        cases s : (t.session >>= sessionById
            { destroyWindow g (replaceWindow (clearPaneMark mid p.id) new)
                { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp } with
              options := Options.reparentPane
                (destroyWindow g (replaceWindow (clearPaneMark mid p.id) new)
                  { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }).options
                p.id dst.id }) with
        | none => simpa only [d, s, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, success] using selected
        | some s' =>
          cases l : s'.links.find? (·.window == dst.id) <;>
            simpa only [d, s, l, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, success] using selected
    | some old =>
      have h' : rest = some old := hrest.trans h
      have notOne : src.panes.length ≠ 1 := by intro eq; simp [rest, eq] at h'
      have trim : removeTiledPane src p.id = some old := by simpa [rest, notOne] using h'
      by_cases hsb : (scrollbarExtraOption g st old).isNone = true
      · simp [hsb, outside, wf]
      · have output := finishPair (some { old with layout := manualRefit g st old old.layout })
          (fun _ eq => by cases eq; exact ⟨old, trim, rfl, notOne⟩) (by simp)
        have selected := transfer_select_wellFormed (t := t) (dst := dst) (detached := has cmd 'd') output
        dsimp only at selected
        simp only [hsb, Bool.false_eq_true, ite_false, Option.map_some]
        cases d : has cmd 'd' with
        | true => simpa only [d, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, success] using selected
        | false =>
          cases s : (t.session >>= sessionById
              { replaceWindow (replaceWindow (clearPaneMark mid p.id) new)
                  { old with layout := manualRefit g st old old.layout } with
                options := Options.reparentPane
                  (replaceWindow (replaceWindow (clearPaneMark mid p.id) new)
                    { old with layout := manualRefit g st old old.layout }).options
                  p.id dst.id }) with
          | none => simpa only [d, s, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, success] using selected
          | some s' =>
            cases l : s'.links.find? (·.window == dst.id) <;>
              simpa only [d, s, l, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, success] using selected

theorem attachLink_view (s : Session) (l : Winlink) (d : Bool) :
    let t := attachLink s l d
    t.id = s.id ∧ t.name = s.name ∧
      ∀ q, q ∈ t.links ↔ q = l ∨ q ∈ s.links := by
  simp only [attachLink]
  have members (q : Winlink) :
      q ∈ insertOrdered (fun a b : Winlink => a.index < b.index) l s.links ↔ q = l ∨ q ∈ s.links :=
    (insertOrdered_perm _ _ _).mem_iff.trans List.mem_cons
  cases d
  · simp only [Bool.false_eq_true, ite_false, selectSessionLink]
    split <;> exact ⟨rfl, rfl, members⟩
  · exact ⟨rfl, rfl, members⟩

theorem attachLink_valid {s : Session} {l : Winlink} (d : Bool) (wf : s.Valid)
    (available : linkAt s l.index = none) : (attachLink s l d).Valid := by
  let links := insertOrdered (fun a b : Winlink => a.index < b.index) l s.links
  let next := { s with links, winlinkTree := some ((Sessions.liveWinlinkTree s).insert l.index) }
  have members (q : Winlink) : q ∈ links ↔ q = l ∨ q ∈ s.links :=
    (insertOrdered_perm _ _ _).mem_iff.trans List.mem_cons
  have valid : next.Valid := by
    refine ⟨?_, ?_, ⟨wf.lastWindows.1, ?_⟩⟩
    · apply insertOrdered_pairwise (fun a b : Winlink => a.index < b.index) Nat.lt_trans wf.linkOrder
      intro q hq
      have ne := List.find?_eq_none.mp available q hq
      exact Nat.lt_or_gt_of_ne (Ne.symm (by simpa using ne))
    · obtain ⟨q, hq, eq⟩ := wf.currentLink
      exact ⟨q, (members q).mpr (.inr hq), eq⟩
    · intro i hi
      obtain ⟨q, hq, eq⟩ := wf.lastWindows.2 i hi
      exact ⟨q, (members q).mpr (.inr hq), eq⟩
  have linked : ∃ q ∈ next.links, q.index = l.index :=
    ⟨l, (members l).mpr (.inl rfl), rfl⟩
  unfold attachLink
  split
  · exact valid
  · exact selectSessionLink_valid valid linked

theorem installLinkedWindow_wellFormed {st : State} {w : Window} {s : Session} {l : Winlink}
    {options : Options.World} (wf : WellFormed st) (sm : s ∈ st.sessions)
    (available : linkAt s l.index = none) (key : w.id = l.window) (detached : Bool)
    (fresh : w.id ∉ st.windows.map Window.id) (bound : w.id < st.nextWindow)
    (valid : w.Valid) (unique : (w.panes.map Pane.id).Nodup)
    (paneBound : ∀ p ∈ w.panes.map Pane.id, p < st.nextPane)
    (paneFresh : ∀ p ∈ w.panes.map Pane.id, p ∉ paneRegistry st)
    (trees : OptionsMatch { replaceSession (insertWindow st w) (attachLink s l detached) with options }) :
    WellFormed { replaceSession (insertWindow st w) (attachLink s l detached) with options } := by
  let target := attachLink s l detached
  let pending := insertWindow st w
  let result := replaceSession pending target
  obtain ⟨tid, tname, tlinks⟩ := attachLink_view s l detached
  have members (a : Window) : a ∈ pending.windows ↔ a ∈ w :: st.windows :=
    (insertOrdered_perm (fun a b : Window => a.id < b.id) w st.windows).mem_iff
  have keepWindow (old : Window) (ho : old ∈ st.windows) : old ∈ pending.windows :=
    (members old).mpr (List.mem_cons_of_mem _ ho)
  have hasWindow : w ∈ pending.windows := (members w).mpr (by simp)
  let change := fun a : Session => if a.id == target.id then target else a
  have decideOriginal (a : Session) (ha : a ∈ st.sessions) (h : a.id = target.id) :
      a = s := same_of_mem_nodup_map wf.sessionIds ha sm (h.trans tid)
  have names (a : Session) (ha : a ∈ pending.sessions) (e : a.id = target.id) :
      a.name = target.name := (congrArg Session.name (decideOriginal a ha e)).trans tname.symm
  have keepSession (a : Session) (ha : a ∈ st.sessions) :
      change a ∈ result.sessions ∧ (change a).id = a.id ∧ ∀ q ∈ a.links, q ∈ (change a).links := by
    refine ⟨List.mem_map_of_mem ha, ?_, ?_⟩
    · by_cases h : a.id = target.id <;> simp [change, h]
    · intro q hq
      by_cases h : a.id = target.id
      · have hq' : q ∈ s.links := decideOriginal a ha h ▸ hq
        simpa only [change, beq_iff_eq.mpr h, ite_true] using (tlinks q).mpr (.inr hq')
      · simpa [change, h] using hq
  have targetMem : target ∈ result.sessions := by
    exact List.mem_map.mpr ⟨s, sm, by
      have hit : (s.id == target.id) = true := beq_iff_eq.mpr tid.symm
      simp only [hit, ite_true]⟩
  have reg := replaceSession_registry
    (insertWindow_registry wf.toRegistryWF fresh bound valid unique paneBound paneFresh)
    names (attachLink_valid detached (wf.sessionsValid s sm) available)
  apply registry_with_options reg _ trees
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha q hq
    rcases mem_replace (key := Session.id) ha with eq | ha
    · subst a
      rcases (tlinks q).mp hq with rfl | old
      · exact ⟨w, hasWindow, key⟩
      · obtain ⟨old, ho, ow⟩ := wf.linkWindows s sm q old
        exact ⟨old, keepWindow old ho, ow⟩
    · obtain ⟨old, ho, ow⟩ := wf.linkWindows a ha q hq
      exact ⟨old, keepWindow old ho, ow⟩
  · intro old ho
    rcases List.mem_cons.mp ((members old).mp ho) with rfl | ho
    · exact ⟨target, targetMem, l, (tlinks l).mpr (.inl rfl), key.symm⟩
    · obtain ⟨orig, hr, q, hq, eq⟩ := wf.windowLinks old ho
      obtain ⟨retained, _, links⟩ := keepSession orig hr
      exact ⟨change orig, retained, q, links q hq, eq⟩
  · intro c hc id eq
    obtain ⟨orig, hr, same⟩ := wf.clientSessions c hc id eq
    obtain ⟨retained, sid, _⟩ := keepSession orig hr
    exact ⟨change orig, retained, sid.trans same⟩
  · intro m hm
    obtain ⟨orig, hr, q, hq, old, ho, sid, idx, wid, p⟩ := wf.markedPane m hm
    obtain ⟨retained, key, links⟩ := keepSession orig hr
    exact ⟨change orig, retained, q, links q hq, old, keepWindow old ho, key.trans sid, idx, wid, p⟩

theorem breakNew_wellFormed (g : Given) (original st : State) (inv : Invocation)
    (cmd : Command) {dst : Session} (index : Nat) {w : Window} {p : Pane} (name : Option Bytes)
    (start : WellFormed original) (wf : WellFormed st) (dm : dst ∈ st.sessions)
    (ungrouped : dst.group = none) (wm : w ∈ st.windows) (pm : p ∈ w.panes)
    (more : w.panes.length ≠ 1) :
    WellFormed (breakNew g original st inv cmd dst index w p name).state := by
  unfold breakNew
  simp only [Id.run, Pure.pure]
  cases occupied : linkAt dst index with
  | some q => simpa [occupied, message] using wf
  | none =>
    simp only [occupied, Option.isSome, Bool.false_eq_true, ite_false]
    cases removed : removeTiledPane w p.id with
    | none => exact start
    | some old =>
      simp only [removed]
      apply printResult_property start
      rw [setCurrent_state]
      let allocated := (freshWindow st).2
      let taken := takePane g allocated w p (some old)
      let id := st.nextWindow
      let root := Cell.pane p.id w.layout.root.sx w.layout.root.sy
      let layout := { Layout.init w.layout.root.sx w.layout.root.sy with root, next := st.nextPane }
      let new : Window :=
        { id, name := breakName p name, layout, panes := [p], focus := ⟨p.id, []⟩ }
      let l : Winlink := ⟨index, id⟩
      let opts := Options.reparentPane (Options.addWindow st.options id) p.id id
      let canonical := { replaceSession (insertWindow taken new) (attachLink dst l (has cmd 'd'))
        with options := opts }
      have newValid : new.Valid := by
        refine ⟨?_, ?_, ?_, by simp [new], by simp [new]⟩
        · simp [new, layout, root]
        · simp [new, layout, root, Layout.init, Layout.paneIds, Cell.panes]
        · simp [new, layout, root, Layout.init, Layout.paneIds, Cell.panes]
      have keepsOthers : (w.panes.map Pane.id).filter (· != p.id) ≠ [] := by
        intro all
        have eq := (window_pane_ids_nodup wf wm).erase_eq_filter (a := p.id)
        have perm := List.perm_cons_erase (List.mem_map_of_mem (f := Pane.id) pm)
        rw [eq, all] at perm
        have lengths := perm.length_eq
        simp at lengths
        exact more lengths
      have data : WellFormed taken ∧ paneRegistry taken = (paneRegistry allocated).filter (· != p.id) ∧
          taken.nextPane = allocated.nextPane :=
        takePane_wellFormed (g := g) (freshWindow_wellFormed wf) wm pm (by simp)
          (by intro a eq; cases eq; exact ⟨removed, keepsOthers⟩)
      have noKey : id ∉ st.windows.map Window.id := by
        intro existsId
        obtain ⟨other, hm, equality⟩ := List.mem_map.mp existsId
        have below := wf.windowBound other hm
        rw [equality] at below
        exact (Nat.lt_irrefl id) below
      have otherKeys : taken.windows.map Window.id = st.windows.map Window.id :=
        map_replace_key Window.id Window.id old st.windows (fun _ _ h => h)
      have windowMissing : Options.nodeTree st.options (.window id) = none := by
        have h : st.options.windows.find? (fun q => q.1 == id) = none := by
          apply List.find?_eq_none.mpr
          intro q hq
          have keyMem := wf.optionsMatch.windows.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hq)
          have neq : q.1 ≠ id := fun eq => noKey (eq ▸ keyMem)
          simp [neq]
        simp [Options.nodeTree, h]
      have registryAdd := insertOrdered_perm (fun a b : Window => a.id < b.id) new taken.windows
      have linkedKeys : canonical.sessions.map Session.id = st.sessions.map Session.id :=
        map_replace_key Session.id Session.id (attachLink dst l (has cmd 'd')) st.sessions (fun _ _ e => e)
      have ownersTake : paneOwners taken.windows = (paneOwners st.windows).filter (·.1 != p.id) := by
        change paneOwners (replaceWindow st old).windows = _
        exact replaceWindow_filters_owners wf wm (List.mem_map_of_mem pm) (removeTiledPane_key removed)
          (removeTiledPane_ids (wf.windowsValid w wm).paneOrder.symm removed)
      have ownersAdd : (paneOwners canonical.windows).Perm
          ((p.id, id) :: (paneOwners st.windows).filter (·.1 != p.id)) := by
        change (paneOwners (insertWindow taken new).windows).Perm _
        unfold paneOwners at ownersTake ⊢
        rw [← ownersTake]
        simpa only [insertWindow, List.flatMap_cons, new, List.map_cons, List.map_nil,
          List.singleton_append] using registryAdd.flatMap_right (fun u => u.panes.map fun pane => (pane.id, u.id))
      have pKey := wf.optionsMatch.panes.mem_iff.mpr (owner_of_pane wm (List.mem_map_of_mem pm))
      have unique : (st.options.panes.map Options.PaneTree.id).Nodup := by
        simpa only [List.map_map, Function.comp_def] using
          (wf.optionsMatch.panes.map Prod.fst).symm.nodup wf.paneIds
      have trees : OptionsMatch canonical := by
        refine ⟨?_, ?_, ?_⟩
        · rw [linkedKeys]
          simpa [canonical, opts, Options.reparentPane, Options.addWindow, windowMissing] using wf.optionsMatch.sessions
        · have order := (registryAdd.map Window.id)
          simp only [List.map_cons, new, otherKeys] at order
          exact (by simpa [canonical, new, insertWindow, replaceSession, opts, Options.reparentPane, Options.addWindow,
            windowMissing] using (wf.optionsMatch.windows.cons id).trans order.symm)
        · have moved := reparent_key_perm (dst := id) unique pKey
          have panes : ((Options.reparentPane st.options p.id id).panes.map (fun r => (r.id, r.window))).Perm
              ((p.id, id) :: (paneOwners st.windows).filter (·.1 != p.id)) := by
            refine moved.trans ?_
            simpa only [Options.options_free, List.filter_map, Function.comp_def] using
              ((wf.optionsMatch.panes.filter (fun q => q.1 != p.id)).cons (p.id, id))
          exact (by simpa [canonical, opts, Options.addWindow, windowMissing, Options.reparentPane]
            using panes.trans ownersAdd.symm)
      have closed : WellFormed canonical := by
        apply installLinkedWindow_wellFormed (w := new) (s := dst) (l := l) (detached := has cmd 'd')
          data.1 dm occupied rfl ?_ (Nat.lt_succ_self _) newValid (by simp [new]) ?_ ?_ trees
        · rw [otherKeys]; exact noKey
        · intro i hi
          have isP : i = p.id := by simpa [new] using hi
          subst i
          exact wf.paneBound _ (List.mem_map_of_mem (f := Prod.fst) (owner_of_pane wm (List.mem_map_of_mem pm)))
        · intro i hi
          have isP : i = p.id := by simpa [new] using hi
          subst i
          rw [data.2.1]
          simp
      have group : (attachLink dst l (has cmd 'd')).group = none :=
        (attachLink_group _ _ _).trans ungrouped
      change WellFormed (synchronizeGroup
        (if name.isSome then setNumber { insertWindow taken new with options := opts }
          (.window id) "automatic-rename" 0 else { insertWindow taken new with options := opts })
        (attachLink dst l (has cmd 'd')))
      simp only [synchronizeGroup, group]
      by_cases naming : name.isSome = true
      · rw [ite_eq_left naming]
        exact (setOption_preserves canonical (.window id) (Tmuxspec.Parse.bytes "automatic-rename") (.number 0)).wf closed
      · rw [ite_eq_right naming]
        exact closed

end Tmuxspec.Server.Panes
