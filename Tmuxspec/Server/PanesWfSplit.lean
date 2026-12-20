import Tmuxspec.Server.PanesWfLocal

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)
open Tmuxspec.LayoutIds

theorem flatMap_replace_add (key : α → Nat) (view : α → List β) (xs : List α) (old new : α)
    (extra : β) (unique : (xs.map key).Nodup) (mem : old ∈ xs) (same : key new = key old)
    (added : (view new).Perm (extra :: view old)) :
    ((xs.map fun x => if key x == key new then new else x).flatMap view).Perm
      (extra :: xs.flatMap view) := by
  induction xs with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | hm
    · have tailEq : (tail.map fun x => if key x == key new then new else x) = tail := by
        calc
          _ = tail.map id := by
            apply List.map_congr_left
            intro x hx
            have ne : key x ≠ key new := fun eq => fresh ((eq.trans same) ▸ List.mem_map_of_mem hx)
            simp [ne]
          _ = tail := by simp
      have eq : (key old == key new) = true := by simp [same]
      simp only [List.map_cons, eq, ite_true, tailEq, List.flatMap_cons]
      exact added.append_right _
    · have ne : key head ≠ key new := fun eq => fresh ((eq.trans same).symm ▸ List.mem_map_of_mem hm)
      simp only [List.map_cons, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ite_false,
        List.flatMap_cons]
      exact ((ih rest hm).append_left _).trans List.perm_middle

theorem addPane_window {st : State} {old new : Window} {pid : Nat}
    (wf : WellFormed st) (oldMem : old ∈ st.windows) (key : new.id = old.id)
    (valid : new.Valid) (fresh : pid ∉ paneRegistry st) (bound : pid < st.nextPane)
    (ids : (new.panes.map Pane.id).Perm (pid :: old.panes.map Pane.id)) :
    let updated := replaceWindow st new
    let next := { updated with options := Options.addPane st.options pid new.id }
    WellFormed next ∧ (paneRegistry next).Perm (pid :: paneRegistry st) := by
  let updated := replaceWindow st new
  let next := { updated with options := Options.addPane st.options pid new.id }
  have owners : (paneOwners updated.windows).Perm ((pid, new.id) :: paneOwners st.windows) := by
    apply flatMap_replace_add Window.id (fun w => w.panes.map fun p => (p.id, w.id))
      st.windows old new (pid, new.id) wf.windowIds oldMem key
    simpa [key, List.map_map, Function.comp_def] using ids.map (·, new.id)
  have paneIds : (paneRegistry updated).Perm (pid :: paneRegistry st) := owners.map Prod.fst
  have registry := replaceWindow_registry wf.toRegistryWF valid
    (paneIds.symm.nodup (List.nodup_cons.mpr ⟨fresh, wf.paneIds⟩))
    (fun i hi => by
      rcases List.mem_cons.mp (paneIds.mem_iff.mp hi) with rfl | hi
      · exact bound
      · exact wf.paneBound _ hi)
  have absent : Options.paneRecord st.options pid = none := by
    apply List.find?_eq_none.mpr
    intro p hp key
    have hp' := List.mem_map_of_mem (f := fun p : Options.PaneTree => (p.id, p.window)) hp
    have live := wf.optionsMatch.panes.mem_iff.mp hp'
    exact fresh (by simpa using (beq_iff_eq.mp key) ▸ List.mem_map_of_mem (f := Prod.fst) live)
  have optionKeys : OptionsMatch next :=
    ⟨by simpa [next, updated, replaceWindow, Options.addPane, absent] using wf.optionsMatch.sessions, by
      have keys : updated.windows.map Window.id = st.windows.map Window.id :=
        map_replace_key Window.id Window.id new st.windows (fun _ _ eq => eq)
      simpa only [next, Options.addPane, absent, Option.isSome, Bool.false_eq_true, ite_false, keys] using
        wf.optionsMatch.windows, by
      have p := (wf.optionsMatch.panes.cons (pid, new.id)).trans owners.symm
      simpa only [next, Options.addPane, absent, Option.isSome, Bool.false_eq_true, ite_false,
        List.map_cons] using p⟩
  let replace := fun w : Window => if w.id == new.id then new else w
  have mem : ∀ w ∈ st.windows, replace w ∈ updated.windows :=
    fun _ h => List.mem_map_of_mem h
  have identity (w : Window) : (replace w).id = w.id := by
    by_cases h : w.id = new.id <;> simp [replace, h]
  have refs : ReferencesMatch updated := by
    refine ⟨?_, ?_, wf.clientSessions, ?_⟩
    · intro s hs l hl
      obtain ⟨w, hw, hwId⟩ := wf.linkWindows s hs l hl
      exact ⟨replace w, mem w hw, (identity w).trans hwId⟩
    · intro w hw
      obtain ⟨before, hm, eq⟩ := List.mem_map.mp hw
      have k : before.id = w.id := (identity before).symm.trans (congrArg Window.id eq)
      exact k ▸ wf.windowLinks before hm
    · intro mark hm
      obtain ⟨s, hs, l, hl, w, hw, sid, idx, wid, member⟩ := wf.markedPane mark hm
      refine ⟨s, hs, l, hl, replace w, mem w hw, sid, idx, (identity w).trans wid, ?_⟩
      by_cases h : w.id = new.id
      · have eq := same_of_mem_nodup_map wf.windowIds hw oldMem (h.trans key)
        subst w
        have added := ids.mem_iff.mpr (List.mem_cons_of_mem _ member)
        simpa [replace, h] using added
      · simpa [replace, h] using member
  exact ⟨registry_with_options registry refs optionKeys, paneIds⟩

theorem split_root_ids {extra : Nat} {l after : Layout} {cmd : Command} {target : Nat}
    {size : Option Size} (done : l.exec (splitCommand cmd target size) extra = .done after) :
    after.refit.root.paneIds.Perm (l.next :: l.root.paneIds) := by
  rw [ids_refit]
  unfold splitCommand at done
  split at done
  · simp only [Layout.exec] at done
    split at done
    · rename_i r hr
      cases done
      exact LayoutIds.splitFull_ids l.root hr
    · contradiction
    · contradiction
  · simp only [Layout.exec, Layout.ofOption] at done
    cases h : Tmuxspec.split l.next target (axis cmd) (has cmd 'b') size l.root with
    | none => simp [h] at done
    | some root =>
      simp only [h, Option.map_some, Layout.Outcome.done.injEq] at done
      subst after
      exact split_ids l.root h

theorem splitPaneRecords_layout_ids (w : Window) (pane : Pane) (cmd : Command)
    (target : Nat) (size : Option Size) (after : Layout) (liveSize : Bool) (extra : Nat := 0)
    (ids : w.panes.map Pane.id = w.layout.paneIds)
    (done : ({ w.layout with next := pane.id, paneOrder := some w.layout.paneIds } : Layout).exec
      (splitCommand cmd target size) extra = .done after) :
    (splitPaneRecords w pane cmd target).map Pane.id = (splitGeometry liveSize after extra).paneIds := by
  rw [splitGeometry_paneIds liveSize after extra]
  by_cases full : has cmd 'f' = true
  · simp only [splitCommand, full, ite_true, Layout.exec] at done
    split at done <;> try contradiction
    cases done
    cases before : has cmd 'b' <;>
      simp [splitPaneRecords, full, before, Layout.paneIds, refit_paneOrder, ids]
  · have noFull := Bool.eq_false_iff.mpr full
    simp only [splitCommand, noFull, Bool.false_eq_true, ite_false, Layout.exec, Layout.ofOption] at done
    cases splitResult : Tmuxspec.split pane.id target (axis cmd) (has cmd 'b') size w.layout.root with
    | none => simp [splitResult] at done
    | some root =>
      simp only [splitResult, Option.map_some, Layout.Outcome.done.injEq] at done
      subst after
      simp [splitPaneRecords, noFull, insertPaneRecord_ids, Layout.paneIds, refit_paneOrder, ids]

theorem split_valid {w : Window} {pane : Pane} {cmd : Command} {target : Nat} {size : Option Size}
    {after : Layout} {extra : Nat} (liveSize : Bool) (wf : w.Valid)
    (done : ({ w.layout with next := pane.id, paneOrder := some w.layout.paneIds } : Layout).exec
      (splitCommand cmd target size) extra = .done after) :
    let before := { w.layout with next := pane.id, paneOrder := some w.layout.paneIds }
    let focus := w.focus.step before (splitCommand cmd target size) (has cmd 'd') (splitGeometry liveSize after extra)
    (withSplitLayout w (splitGeometry liveSize after extra) pane focus cmd target).Valid := by
  let before := { w.layout with next := pane.id, paneOrder := some w.layout.paneIds }
  let new := withSplitLayout w (splitGeometry liveSize after extra) pane w.focus cmd target
  have listed : (splitGeometry liveSize after extra).paneIds.Perm (pane.id :: w.panes.map Pane.id) := by
    rw [splitGeometry_paneIds liveSize after extra, wf.paneOrder]
    exact split_preserves_addition done
  have cells : (splitGeometry liveSize after extra).paneIds.Perm (splitGeometry liveSize after extra).root.paneIds := by
    rw [splitGeometry_paneIds liveSize after extra, splitGeometry_rootIds liveSize after extra]
    exact (split_preserves_addition done).trans ((wf.paneCells.cons pane.id).trans (split_root_ids done).symm)
  have ordered := splitPaneRecords_layout_ids w pane cmd target size after liveSize extra wf.paneOrder done
  have includeOld : ∀ i ∈ w.panes.map Pane.id, i ∈ new.panes.map Pane.id := by
    intro i hi
    exact ordered.symm ▸ listed.mem_iff.mpr (List.mem_cons_of_mem _ hi)
  have base : new.Valid := by
    refine ⟨?_, ordered, cells, includeOld _ wf.activePane, ⟨wf.lastPanes.1, ?_⟩⟩
    · have live : pane.id ∈ (splitGeometry liveSize after extra).root.paneIds :=
          (splitGeometry_rootIds liveSize after extra).symm ▸ (split_root_ids done).mem_iff.mpr (by simp)
      intro h
      change (splitGeometry liveSize after extra).root.paneIds = [] at h
      rw [h] at live
      exact List.not_mem_nil live
    · intro i hi
      exact includeOld i (wf.lastPanes.2 i hi)
  have fresh : pane.id ∈ new.panes.map Pane.id := ordered.symm ▸ listed.mem_iff.mpr (by simp)
  simp only [splitCommand]
  split <;> simp only [Focus.step] <;> split <;>
    first | exact base | exact selectFocus_valid base fresh

structure SplitEffect (full : Bool) (st next : State) : Prop where
  valid : WellFormed next
  panes : (paneRegistry next).Perm (paneRegistry st) ∨
    (paneRegistry next).Perm (st.nextPane :: paneRegistry st)
  geometry : full = false → TilingKept st next

theorem SplitEffect.refl {full : Bool} {st : State} (wf : WellFormed st) :
    SplitEffect full st st :=
  ⟨wf, .inl (.refl _), fun _ => (Preserves.refl _).geometry⟩

theorem SplitEffect.trans {full : Bool} {st next result : State}
    (a : SplitEffect full st next) (b : Preserves next result) : SplitEffect full st result :=
  ⟨b.wf a.valid, a.panes.elim (fun p => .inl (b.panes.trans p)) (fun p => .inr (b.panes.trans p)),
    fun h => (a.geometry h).trans b.geometry⟩

theorem installSplit_effect {st : State} {w : Window} {pane : Pane} {cmd : Command} {target : Nat}
    {size : Option Size} {after : Layout} {extra : Nat} (liveSize : Bool) (wf : WellFormed st) (live : w ∈ st.windows)
    (freshId : pane.id = st.nextPane)
    (done : ({ w.layout with next := pane.id, paneOrder := some w.layout.paneIds } : Layout).exec
      (splitCommand cmd target size) extra = .done after) :
    let before := { w.layout with next := pane.id, paneOrder := some w.layout.paneIds }
    let focus := w.focus.step before (splitCommand cmd target size) (has cmd 'd') (splitGeometry liveSize after extra)
    let updated := withSplitLayout w (splitGeometry liveSize after extra) pane focus cmd target
    let (next, changed) := stampFocus (freshPane st).2 w updated
    SplitEffect (has cmd 'f') st (replaceWindow { next with options := Options.addPane next.options pane.id w.id } changed) := by
  let before := { w.layout with next := pane.id, paneOrder := some w.layout.paneIds }
  let focus := w.focus.step before (splitCommand cmd target size) (has cmd 'd') (splitGeometry liveSize after extra)
  let updated := withSplitLayout w (splitGeometry liveSize after extra) pane focus cmd target
  let next := (freshPane st).2
  let stamped := stampFocus next w updated
  change SplitEffect (has cmd 'f') st (replaceWindow
    { stamped.1 with options := Options.addPane stamped.1.options pane.id w.id } stamped.2)
  have ready := freshPane_wellFormed wf
  have old := wf.windowsValid w live
  have valid : updated.Valid := split_valid liveSize old done
  have ids : (updated.panes.map Pane.id).Perm (pane.id :: w.panes.map Pane.id) :=
    splitPaneRecords_perm w pane cmd target
  have fresh : pane.id ∉ paneRegistry next := freshId.symm ▸ freshPane_not_registered wf
  have bound : pane.id < next.nextPane := by simp [next, freshPane, freshId]
  have tiled (notFull : has cmd 'f' = false) (root : WF w.layout.root) :
      WF updated.layout.root := by
    have safe : (splitCommand cmd target size).mayBreakTiling = false := by
      simp [splitCommand, notFull, Cmd.mayBreakTiling]
    have execEq : before.exec (splitCommand cmd target size) = .done after := by
      simpa [splitCommand, notFull, Layout.exec] using done
    have keep : WF after.root := (before.exec_spec (splitCommand cmd target size) safe root _ execEq).1
    change WF (splitGeometry liveSize after extra).root
    cases liveSize
    · exact Layout.refit_wf (extra := extra) after keep
    · exact keep
  by_cases same : (w.focus.active == updated.focus.active) = true
  · have found := addPane_window (new := updated) ready live rfl valid fresh bound ids
    simp only [stamped, stampFocus, same, ite_true]
    refine ⟨found.1, .inr (freshId ▸ found.2), ?_⟩
    intro notFull
    change TilingKept st (replaceWindow st updated)
    exact replaceWindow_tiling (st := st) (updated := updated) wf live rfl (tiled notFull)
  · let stamp := fun p : Pane => { p with activePoint := next.nextActivePoint }
    let changed := modifyPane updated updated.focus.active stamp
    have perm : (changed.panes.map Pane.id).Perm (pane.id :: w.panes.map Pane.id) := by
      change ((modifyPane updated _ stamp).panes.map Pane.id).Perm _
      rwa [modifyPane_ids updated updated.focus.active stamp (fun _ => rfl)]
    have found := addPane_window (new := changed) (freshActivePoint_wellFormed ready)
      live rfl (modifyPane_valid (f := stamp) valid (fun _ => rfl)) fresh bound perm
    simp only [stamped, stampFocus, same, Bool.false_eq_true, ite_false]
    refine ⟨found.1, .inr (freshId ▸ found.2), ?_⟩
    intro notFull
    change TilingKept st (replaceWindow st changed)
    exact replaceWindow_tiling (st := st) (updated := changed) wf live rfl (tiled notFull)

theorem optional_preserves {α : Type} (st : State) (value : Option α) (f : α → State)
    (one : ∀ a, Preserves st (f a)) : Preserves st (value.elim st f) := by
  cases value with
  | none => exact Preserves.refl _
  | some a => exact one a

theorem splitBorder_preserves (st : State) (id : Nat) (value : Bytes) :
    Preserves st ((splitBorder st id value).getD st) := by
  unfold splitBorder
  dsimp only
  split
  · exact setOption_preserves _ _ _ _
  · exact Preserves.refl _

theorem splitStyles_preserves (st : State) (cmd : Command) (id : Nat) :
    Preserves st (splitStyleOptions st cmd id) := by
  unfold splitStyleOptions
  refine (optional_preserves st (flag cmd 's') _ (assignStyle_preserves st id)).trans ?_
  let s := (flag cmd 's').elim st (assignStyle st id)
  refine (optional_preserves s (flag cmd 'S') (setString s (.pane id) "pane-active-border-style")
    (fun _ => setOption_preserves _ _ _ _)).trans ?_
  let a := (flag cmd 'S').elim s (setString s (.pane id) "pane-active-border-style")
  refine (optional_preserves a (flag cmd 'R') (setString a (.pane id) "pane-border-style")
    (fun _ => setOption_preserves _ _ _ _)).trans ?_
  let r := (flag cmd 'R').elim a (setString a (.pane id) "pane-border-style")
  refine (optional_preserves r (flag cmd 'B') (fun v => (splitBorder r id v).getD r)
    (splitBorder_preserves r id)).trans ?_
  let b := (flag cmd 'B').elim r (fun v => (splitBorder r id v).getD r)
  let k := if has cmd 'k' || has cmd 'm' then setNumber b (.pane id) "remain-on-exit" 3 else b
  have hk : Preserves b k := by
    unfold k
    split
    · exact setOption_preserves _ _ _ _
    · exact Preserves.refl _
  exact hk.trans (optional_preserves k (flag cmd 'm')
    (setString k (.pane id) "remain-on-exit-format") (fun _ => setOption_preserves _ _ _ _))

theorem printResult_effect {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {r : Step} {P : State → Prop} (base : P st) (good : P r.state) :
    P (printResult g st inv cmd t r).state := by
  unfold printResult
  split
  · split
    · exact base
    · exact good
  · exact good

theorem setCurrent_state (r : Step) (flag : Bool) (t : Find.FindState) :
    (setCurrent r flag t).state = r.state := by
  unfold setCurrent
  split <;> rfl

theorem optional_windows {α : Type} (st : State) (value : Option α) (f : α → State)
    (one : ∀ a, (f a).windows = st.windows) : (value.elim st f).windows = st.windows := by
  cases value with
  | none => rfl
  | some a => exact one a

theorem splitBorder_windows (st : State) (id : Nat) (value : Bytes) :
    ((splitBorder st id value).getD st).windows = st.windows := by
  unfold splitBorder
  dsimp only
  split <;> rfl

theorem splitStyles_windows (st : State) (cmd : Command) (id : Nat) :
    (splitStyleOptions st cmd id).windows = st.windows := by
  unfold splitStyleOptions
  let s := (flag cmd 's').elim st (assignStyle st id)
  let a := (flag cmd 'S').elim s (setString s (.pane id) "pane-active-border-style")
  let r := (flag cmd 'R').elim a (setString a (.pane id) "pane-border-style")
  let b := (flag cmd 'B').elim r (fun v => (splitBorder r id v).getD r)
  let k := if has cmd 'k' || has cmd 'm' then setNumber b (.pane id) "remain-on-exit" 3 else b
  change ((flag cmd 'm').elim k (setString k (.pane id) "remain-on-exit-format")).windows = st.windows
  rw [optional_windows k (flag cmd 'm') (setString k (.pane id) "remain-on-exit-format") (fun _ => rfl)]
  have hk : k.windows = b.windows := by
    unfold k
    split <;> rfl
  rw [hk]
  exact (optional_windows r _ _ (splitBorder_windows r id)).trans
    ((optional_windows a (flag cmd 'R') (setString a (.pane id) "pane-border-style") (fun _ => rfl)).trans
      ((optional_windows s (flag cmd 'S') (setString s (.pane id) "pane-active-border-style") (fun _ => rfl)).trans
        (optional_windows st (flag cmd 's') _ (fun _ => rfl))))

set_option maxHeartbeats 1000000 in
theorem splitWindow_effect (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) : SplitEffect (has cmd 'f') st (splitWindow g st inv cmd).state := by
  have clean := SplitEffect.refl (full := has cmd 'f') wf
  apply withWindow_prop clean _
  intro t w hw
  have live := targetWindow_mem hw
  by_cases stdin : has cmd 'I' = true
  · rw [ite_eq_left stdin]
    exact clean
  rw [ite_eq_right stdin]
  by_cases wait : has cmd 'W' = true
  · rw [ite_eq_left wait]
    exact clean
  rw [ite_eq_right wait]
  by_cases env : (splitSpawnRequest g st inv cmd t).isNone = true
  · rw [ite_eq_left env]
    exact clean
  rw [ite_eq_right env]
  let args := positionals cmd
  let empty := has cmd 'E' || args == [[]]
  by_cases badArgs : (empty && !args.isEmpty && args != [[]]) = true
  · rw [ite_eq_left badArgs]
    exact clean
  rw [ite_eq_right badArgs]
  by_cases badBorder : ((flag cmd 'B').any (fun v => (splitBorder st st.nextPane v).isNone)) = true
  · rw [ite_eq_left badBorder]
    exact clean
  rw [ite_eq_right badBorder]
  cases targetOf : t.pane with
  | none => exact clean
  | some target =>
    dsimp only
    cases wanted : splitSize g st inv cmd t (splitReference g st w cmd target) with
    | none => exact clean
    | some sized =>
      dsimp only
      cases sized with
      | error => exact clean
      | ok size =>
        dsimp only
        by_cases noSb : (!scrollbarExtraReady g st w target) = true
        · rw [ite_eq_left noSb]
          exact clean
        rw [ite_eq_right noSb]
        by_cases noSpace : (!splitHasSpace g st w cmd target) = true
        · rw [ite_eq_left noSpace]
          exact clean
        rw [ite_eq_right noSpace]
        dsimp only [freshPane]
        let allocation := { w.layout with next := st.nextPane, paneOrder := some w.layout.paneIds }
        cases done : allocation.exec (splitCommand cmd target size) (scrollbarExtra g st w) with
        | undefined => exact clean
        | noop => exact clean
        | done after =>
            let argv := splitArgv g st t args
            let raw := if empty then ({ id := st.nextPane } : Pane) else paneWithProcess g st.nextPane
            let pane := { raw with
              startCommand := (bytes " ").intercalate (argv.map Parse.escape)
              startPath := splitRequestedPath g st inv cmd t }
            have freshId : pane.id = st.nextPane := by
              dsimp only [pane, raw]
              split <;> rfl
            let before := { w.layout with next := pane.id, paneOrder := some w.layout.paneIds }
            let focus := w.focus.step before (splitCommand cmd target size) (has cmd 'd')
              (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w))
            let rebuilt := withSplitLayout w (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w))
              pane focus cmd target
            have good :
                let (next, changed) := stampFocus (freshPane st).2 w rebuilt
                let opts := Options.addPane next.options pane.id w.id
                SplitEffect (has cmd 'f') st (replaceWindow { next with options := opts } changed) :=
              installSplit_effect (pane := pane) (cmd := cmd) (target := target) (size := size)
                (extra := scrollbarExtra g st w) g.deferWindowSizes wf live freshId
                (by simpa only [freshId] using done)
            cases stamp : stampFocus (freshPane st).2 w rebuilt with
            | mk next changed =>
              rw [stamp] at good
              dsimp only at good
              have key : changed.id = w.id := by
                unfold stampFocus at stamp
                split at stamp <;> cases stamp <;> rfl
              have sameWindows : next.windows = st.windows := by
                unfold stampFocus at stamp
                split at stamp <;> cases stamp <;> rfl
              have installed : SplitEffect (has cmd 'f') st
                  (replaceWindow { next with options := Options.addPane next.options pane.id w.id } changed) := good
              rw [freshId] at installed
              let updated := replaceWindow { next with options := Options.addPane next.options st.nextPane w.id } changed
              let styled := splitStyleOptions updated cmd st.nextPane
              have prepared : SplitEffect (has cmd 'f') st styled :=
                installed.trans (splitStyles_preserves updated cmd st.nextPane)
              have mem : changed ∈ styled.windows := by
                change changed ∈ (splitStyleOptions updated cmd _).windows
                rw [splitStyles_windows]
                apply List.mem_map.mpr
                exact ⟨w, sameWindows.symm ▸ live, by simp [key]⟩
              have effectTitle (title : Bytes) :
                  SplitEffect (has cmd 'f') st (replaceWindow styled (modifyPane changed st.nextPane fun p => { p with title })) :=
                prepared.trans (modifyPane_preserves prepared.valid mem (fun _ => rfl))
              have equiv : { w.layout with next := pane.id, paneOrder := some w.layout.paneIds } =
                  { w.layout with next := st.nextPane, paneOrder := some w.layout.paneIds } := by
                rw [freshId]
              have stamp' := stamp
              change stampFocus (freshPane st).2 w
                (withSplitLayout w (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w)) pane
                  (w.focus.step before (splitCommand cmd target size) (has cmd 'd')
                    (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w))) cmd target) =
                  (next, changed) at stamp'
              rw [show before = _ from equiv] at stamp'
              dsimp only [pane, raw, argv, args, empty, freshPane] at stamp'
              dsimp only [Id.run, Pure.pure]
              rw [stamp']
              dsimp only
              have ready (nextState : State) (events : List String) (h : SplitEffect (has cmd 'f') st nextState) :
                  SplitEffect (has cmd 'f') st
                    (printResult g st inv cmd (paneTarget t st.nextPane)
                      (setCurrent (success nextState events) (has cmd 'd') (paneTarget t st.nextPane))).state :=
                printResult_effect clean (by simpa only [setCurrent_state, success] using h)
              repeat' first
                | exact clean
                | exact ready _ _ prepared
                | exact ready _ _ (effectTitle _)
                | split

end Tmuxspec.Server.Panes
