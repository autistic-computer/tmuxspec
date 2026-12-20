import Tmuxspec.Server.Base

namespace Tmuxspec.Server

theorem insertOrdered_perm (lt : α → α → Prop) [DecidableRel lt] (a : α) (xs : List α) :
    (insertOrdered lt a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons b bs ih =>
    by_cases h : lt a b
    · simp [insertOrdered, h]
    · simpa [insertOrdered, h] using (List.Perm.cons b ih).trans (.swap a b bs)

theorem insertOrdered_pairwise (lt : α → α → Prop) [DecidableRel lt]
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) {a : α} {xs : List α}
    (order : xs.Pairwise lt) (different : ∀ b ∈ xs, lt a b ∨ lt b a) :
    (insertOrdered lt a xs).Pairwise lt := by
  induction xs with
  | nil => simp [insertOrdered]
  | cons b bs ih =>
    obtain ⟨before, sorted⟩ := List.pairwise_cons.mp order
    by_cases h : lt a b
    · have first : ∀ c ∈ b :: bs, lt a c := by
        intro c mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact h
        · exact trans h (before c mem)
      simpa [insertOrdered, h] using List.pairwise_cons.mpr ⟨first, order⟩
    · have later := ih sorted (fun c hc => different c (List.mem_cons_of_mem _ hc))
      have first : ∀ c ∈ insertOrdered lt a bs, lt b c := by
        intro c mem
        rcases List.mem_cons.mp ((insertOrdered_perm lt a bs).mem_iff.mp mem) with rfl | mem
        · exact (different b (by simp)).resolve_left h
        · exact before c mem
      simpa [insertOrdered, h] using List.pairwise_cons.mpr ⟨first, later⟩

theorem map_replace_key {α β : Type} (key : α → Nat) (view : α → β) (a : α)
    (xs : List α) (same : ∀ b ∈ xs, key b = key a → view b = view a) :
    (xs.map fun b => if key b == key a then a else b).map view = xs.map view := by
  rw [List.map_map]
  apply List.map_congr_left
  intro b hb
  by_cases eq : key b = key a
  · simp [eq, same b hb eq]
  · simp [eq]

theorem mem_replace {α : Type} {key : α → Nat} {a b : α} {xs : List α}
    (mem : b ∈ xs.map (fun x => if key x == key a then a else x)) :
    b = a ∨ b ∈ xs := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  split <;> simp_all

theorem paneOwners_ids (ws : List Window) :
    (paneOwners ws).map Prod.fst = ws.flatMap (fun w => w.panes.map Pane.id) := by
  simp [paneOwners, List.map_flatMap, List.map_map, Function.comp_def]

theorem insertSession_registry {st : State} {s : Session} (wf : RegistryWF st)
    (unusedId : s.id ∉ st.sessions.map Session.id) (bound : s.id < st.nextSession)
    (newName : ∀ old ∈ st.sessions, old.name ≠ s.name) (valid : s.Valid) :
    RegistryWF (insertSession st s) := by
  let lt := fun a b : Session => List.Lex (· < ·) a.name b.name
  have perm : (insertSession st s).sessions.Perm (s :: st.sessions) :=
    insertOrdered_perm lt s st.sessions
  refine { wf with sessionIds := ?_, sessionOrder := ?_, sessionBound := ?_, sessionsValid := ?_ }
  · exact ((perm.map Session.id).symm).nodup (List.nodup_cons.mpr ⟨unusedId, wf.sessionIds⟩)
  · apply insertOrdered_pairwise lt (fun a b => List.lt_trans a b) wf.sessionOrder
    intro old hold
    rcases List.le_total s.name old.name with forward | backward
    · exact Or.inl ((List.le_iff_lt_or_eq.mp forward).resolve_right (Ne.symm (newName _ hold)))
    · exact Or.inr ((List.le_iff_lt_or_eq.mp backward).resolve_right (newName _ hold))
  · intro old mem
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | mem
    · exact bound
    · exact wf.sessionBound _ mem
  · intro old mem
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | mem
    · exact valid
    · exact wf.sessionsValid _ mem

theorem replaceSession_registry {st : State} {s : Session} (wf : RegistryWF st)
    (name : ∀ old ∈ st.sessions, old.id = s.id → old.name = s.name) (valid : s.Valid) :
    RegistryWF (replaceSession st s) := by
  have ids : (replaceSession st s).sessions.map Session.id = st.sessions.map Session.id :=
    map_replace_key Session.id Session.id s st.sessions (fun _ _ h => h)
  have names : (replaceSession st s).sessions.map Session.name = st.sessions.map Session.name :=
    map_replace_key Session.id Session.name s st.sessions name
  refine { wf with
    sessionIds := ?_
    sessionOrder := ?_
    sessionBound := ?_
    sessionsValid := ?_ }
  · rw [ids]
    exact wf.sessionIds
  · rw [← List.pairwise_map (f := Session.name), names, List.pairwise_map]
    exact wf.sessionOrder
  · intro a ha
    have hm := List.mem_map_of_mem (f := Session.id) ha
    rw [ids] at hm
    obtain ⟨old, hold, eq⟩ := List.mem_map.mp hm
    rw [← eq]
    exact wf.sessionBound old hold
  · intro a ha
    rcases mem_replace (key := Session.id) ha with rfl | old
    · exact valid
    · exact wf.sessionsValid _ old

theorem removeSession_registry {st : State} (wf : RegistryWF st) (id : Nat) :
    RegistryWF (removeSession st id) := by
  have sub : List.Sublist (removeSession st id).sessions st.sessions := List.filter_sublist
  exact { wf with
    sessionIds := (sub.map _).nodup wf.sessionIds
    sessionOrder := wf.sessionOrder.sublist sub
    sessionBound := fun s hs => wf.sessionBound s (sub.mem hs)
    sessionsValid := fun s hs => wf.sessionsValid s (sub.mem hs) }

theorem insertWindow_registry {st : State} {w : Window} (wf : RegistryWF st)
    (unusedId : w.id ∉ st.windows.map Window.id) (bound : w.id < st.nextWindow)
    (valid : w.Valid) (panesUnique : (w.panes.map Pane.id).Nodup)
    (panesBound : ∀ id ∈ w.panes.map Pane.id, id < st.nextPane)
    (panesFresh : ∀ id ∈ w.panes.map Pane.id, id ∉ (paneOwners st.windows).map Prod.fst) :
    RegistryWF (insertWindow st w) := by
  have perm : (insertWindow st w).windows.Perm (w :: st.windows) :=
    insertOrdered_perm (fun a b : Window => a.id < b.id) w st.windows
  have panes := perm.flatMap_right (fun w => w.panes.map Pane.id)
  refine { wf with
    windowIds := ?_
    windowOrder := ?_
    windowBound := ?_
    windowsValid := ?_
    paneIds := ?_
    paneBound := ?_ }
  · exact ((perm.map Window.id).symm).nodup (List.nodup_cons.mpr ⟨unusedId, wf.windowIds⟩)
  · rw [paneOwners_ids]
    apply panes.symm.nodup
    change (w.panes.map Pane.id ++ st.windows.flatMap (fun w => w.panes.map Pane.id)).Nodup
    refine List.nodup_append.mpr ⟨panesUnique, by simpa only [paneOwners_ids] using wf.paneIds,
      ?_⟩
    intro a ha b hb eq
    subst b
    exact panesFresh a ha (by rwa [paneOwners_ids])
  · apply insertOrdered_pairwise (fun a b : Window => a.id < b.id) Nat.lt_trans wf.windowOrder
    intro old hold
    exact Nat.lt_or_gt_of_ne (fun eq => unusedId (eq.symm ▸ List.mem_map_of_mem hold))
  · intro a ha
    rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | ha
    · exact bound
    · exact wf.windowBound _ ha
  · intro id hi
    rw [paneOwners_ids] at hi
    rcases List.mem_append.mp (panes.mem_iff.mp hi) with hp | hp
    · exact panesBound id hp
    · exact wf.paneBound id (by rwa [paneOwners_ids])
  · intro a ha
    rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | ha
    · exact valid
    · exact wf.windowsValid _ ha

theorem replaceWindow_registry {st : State} {w : Window} (wf : RegistryWF st)
    (valid : w.Valid)
    (panesUnique : ((paneOwners (replaceWindow st w).windows).map Prod.fst).Nodup)
    (panesBound : ∀ id ∈ (paneOwners (replaceWindow st w).windows).map Prod.fst,
      id < st.nextPane) :
    RegistryWF (replaceWindow st w) := by
  have ids : (replaceWindow st w).windows.map Window.id = st.windows.map Window.id :=
    map_replace_key Window.id Window.id w st.windows (fun _ _ h => h)
  refine { wf with
    windowIds := ?_
    windowOrder := ?_
    windowBound := ?_
    windowsValid := ?_
    paneIds := panesUnique
    paneBound := panesBound }
  · rw [ids]
    exact wf.windowIds
  · rw [← List.pairwise_map (f := Window.id), ids, List.pairwise_map]
    exact wf.windowOrder
  · intro a ha
    have hm := List.mem_map_of_mem (f := Window.id) ha
    rw [ids] at hm
    obtain ⟨old, hold, eq⟩ := List.mem_map.mp hm
    rw [← eq]
    exact wf.windowBound old hold
  · intro a ha
    rcases mem_replace (key := Window.id) ha with rfl | old
    · exact valid
    · exact wf.windowsValid _ old

theorem flatMap_sublist {xs ys : List α} (sub : List.Sublist xs ys) (f : α → List β) :
    List.Sublist (xs.flatMap f) (ys.flatMap f) := by
  induction sub with
  | slnil => exact .slnil
  | cons x _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons x _ ih =>
    simp only [List.flatMap_cons]
    exact (List.Sublist.refl (f x)).append ih

theorem removeWindow_registry {st : State} (wf : RegistryWF st) (id : Nat) :
    RegistryWF (removeWindow st id) := by
  have sub : List.Sublist (removeWindow st id).windows st.windows := List.filter_sublist
  have panes : List.Sublist ((paneOwners (removeWindow st id).windows).map Prod.fst)
      ((paneOwners st.windows).map Prod.fst) := by
    simp only [paneOwners_ids]
    exact flatMap_sublist sub _
  exact { wf with
    windowIds := (sub.map _).nodup wf.windowIds
    windowOrder := wf.windowOrder.sublist sub
    windowBound := fun w hw => wf.windowBound w (sub.mem hw)
    windowsValid := fun w hw => wf.windowsValid w (sub.mem hw)
    paneIds := panes.nodup wf.paneIds
    paneBound := fun i hi => wf.paneBound i (panes.mem hi) }

theorem freshSession_wellFormed {st : State} (wf : WellFormed st) :
    WellFormed (freshSession st).2 :=
  { wf with
    sessionBound := fun s hs => Nat.lt_succ_of_lt (wf.sessionBound s hs)
    optionsMatch := { wf.optionsMatch with } }

theorem freshWindow_wellFormed {st : State} (wf : WellFormed st) :
    WellFormed (freshWindow st).2 :=
  { wf with
    windowBound := fun w hw => Nat.lt_succ_of_lt (wf.windowBound w hw)
    optionsMatch := { wf.optionsMatch with } }

theorem freshPane_wellFormed {st : State} (wf : WellFormed st) :
    WellFormed (freshPane st).2 :=
  { wf with
    paneBound := fun i hi => Nat.lt_succ_of_lt (wf.paneBound i hi)
    optionsMatch := { wf.optionsMatch with } }

theorem tick_wellFormed {st : State} (wf : WellFormed st) :
    WellFormed (tick st).2 := { wf with optionsMatch := { wf.optionsMatch with } }

theorem freshActivePoint_wellFormed {st : State} (wf : WellFormed st) :
    WellFormed (freshActivePoint st).2 := { wf with optionsMatch := { wf.optionsMatch with } }

theorem registry_with_options {st : State} {options : Options.World}
    (registry : RegistryWF st) (refs : ReferencesMatch st)
    (trees : OptionsMatch { st with options }) : WellFormed { st with options } :=
  ⟨{ registry with }, { refs with }, trees⟩

theorem insertSession_wellFormed {st : State} {s : Session} {options : Options.World}
    (wf : WellFormed st) (unusedId : s.id ∉ st.sessions.map Session.id)
    (bound : s.id < st.nextSession) (newName : ∀ old ∈ st.sessions, old.name ≠ s.name)
    (valid : s.Valid) (links : ∀ l ∈ s.links, ∃ w ∈ st.windows, w.id = l.window)
    (trees : OptionsMatch { insertSession st s with options }) :
    WellFormed { insertSession st s with options } := by
  have perm : (insertSession st s).sessions.Perm (s :: st.sessions) :=
    insertOrdered_perm (fun a b : Session => List.Lex (· < ·) a.name b.name) _ _
  have keep : ∀ old ∈ st.sessions, old ∈ (insertSession st s).sessions :=
    fun _ mem => perm.mem_iff.mpr (List.mem_cons_of_mem _ mem)
  apply registry_with_options (insertSession_registry wf.toRegistryWF unusedId bound newName valid) _ trees
  constructor
  · intro a ha l hl
    rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | ha
    · exact links l hl
    · exact wf.linkWindows a ha l hl
  · intro w hw
    obtain ⟨old, ho, l, hl, eq⟩ := wf.windowLinks w hw
    exact ⟨old, keep old ho, l, hl, eq⟩
  · intro c hc id eq
    obtain ⟨old, ho, hid⟩ := wf.clientSessions c hc id eq
    exact ⟨old, keep old ho, hid⟩
  · intro m hm
    obtain ⟨old, ho, l, hl, w, hw, rest⟩ := wf.markedPane m hm
    exact ⟨old, keep old ho, l, hl, w, hw, rest⟩

theorem replaceSession_wellFormed {st : State} {s : Session} (wf : WellFormed st)
    (name : ∀ old ∈ st.sessions, old.id = s.id → old.name = s.name)
    (valid : s.Valid) (refs : ReferencesMatch (replaceSession st s)) :
    WellFormed (replaceSession st s) := by
  refine ⟨replaceSession_registry wf.toRegistryWF name valid, refs, ?_⟩
  have ids : (replaceSession st s).sessions.map Session.id = st.sessions.map Session.id :=
    map_replace_key Session.id Session.id s st.sessions (fun _ _ h => h)
  exact { wf.optionsMatch with sessions := by rw [ids]; exact wf.optionsMatch.sessions }

theorem removeSession_wellFormed {st : State} {id : Nat} {options : Options.World}
    (wf : RegistryWF st) (refs : ReferencesMatch (removeSession st id))
    (trees : OptionsMatch { removeSession st id with options }) :
    WellFormed { removeSession st id with options } :=
  registry_with_options (removeSession_registry wf id) refs trees

theorem insertWindow_wellFormed {st : State} {w : Window} {options : Options.World}
    (wf : RegistryWF st) (unusedId : w.id ∉ st.windows.map Window.id)
    (bound : w.id < st.nextWindow) (valid : w.Valid) (panesUnique : (w.panes.map Pane.id).Nodup)
    (panesBound : ∀ id ∈ w.panes.map Pane.id, id < st.nextPane)
    (panesFresh : ∀ id ∈ w.panes.map Pane.id, id ∉ (paneOwners st.windows).map Prod.fst)
    (refs : ReferencesMatch (insertWindow st w))
    (trees : OptionsMatch { insertWindow st w with options }) :
    WellFormed { insertWindow st w with options } :=
  registry_with_options (insertWindow_registry wf unusedId bound valid panesUnique panesBound panesFresh)
    refs trees

theorem replaceWindow_wellFormed {st : State} {w : Window} {options : Options.World}
    (wf : RegistryWF st) (valid : w.Valid)
    (panesUnique : ((paneOwners (replaceWindow st w).windows).map Prod.fst).Nodup)
    (panesBound : ∀ id ∈ (paneOwners (replaceWindow st w).windows).map Prod.fst,
      id < st.nextPane)
    (refs : ReferencesMatch (replaceWindow st w))
    (trees : OptionsMatch { replaceWindow st w with options }) :
    WellFormed { replaceWindow st w with options } :=
  registry_with_options (replaceWindow_registry wf valid panesUnique panesBound) refs trees

theorem removeWindow_wellFormed {st : State} {id : Nat} {options : Options.World}
    (wf : RegistryWF st) (refs : ReferencesMatch (removeWindow st id))
    (trees : OptionsMatch { removeWindow st id with options }) :
    WellFormed { removeWindow st id with options } :=
  registry_with_options (removeWindow_registry wf id) refs trees

theorem removeUnlinkedWindow_wellFormed {st : State} {id : Nat} {options : Options.World}
    (wf : RegistryWF st) (unused : ¬ LinkExists st.sessions id)
    (links : ∀ s ∈ st.sessions, ∀ l ∈ s.links, ∃ w ∈ st.windows, w.id = l.window)
    (hosted : ∀ w ∈ st.windows, w.id ≠ id → LinkExists st.sessions w.id)
    (clients : ∀ c ∈ st.clients, ∀ sid, c.session = some sid → ∃ s ∈ st.sessions, s.id = sid)
    (marks : ∀ m, st.marked = some m → MarkValid st.sessions st.windows m)
    (trees : OptionsMatch { removeWindow st id with options }) :
    WellFormed { removeWindow st id with options } := by
  apply removeWindow_wellFormed wf _ trees
  have keep : ∀ w, w ∈ (removeWindow st id).windows ↔ w ∈ st.windows ∧ w.id ≠ id := by
    intro w
    simp [removeWindow]
  constructor
  · intro s hs l hl
    obtain ⟨w, hw, eq⟩ := links s hs l hl
    exact ⟨w, (keep w).mpr ⟨hw, fun e => unused ⟨s, hs, l, hl, eq.symm.trans e⟩⟩, eq⟩
  · intro w hw
    obtain ⟨hw, ne⟩ := (keep w).mp hw
    exact hosted w hw ne
  · exact clients
  · intro m hm
    obtain ⟨s, hs, l, hl, w, hw, sid, idx, wid, pane⟩ := marks m hm
    exact ⟨s, hs, l, hl, w, (keep w).mpr ⟨hw, fun e => unused ⟨s, hs, l, hl, wid.symm.trans e⟩⟩,
      sid, idx, wid, pane⟩

theorem flatMap_replace_perm (key : α → Nat) (view : α → List β) (a : α)
    (xs : List α) (same : ∀ b ∈ xs, key b = key a → (view (a)).Perm (view b)) :
    ((xs.map fun b => if key b == key a then a else b).flatMap view).Perm (xs.flatMap view) := by
  induction xs with
  | nil => exact .nil
  | cons b bs ih =>
    have rest := ih (fun c hc eq => same c (List.mem_cons_of_mem _ hc) eq)
    simp only [List.map_cons, List.flatMap_cons]
    by_cases h : key b = key a
    · simpa [h] using (same b (by simp) h).append rest
    · simpa [h] using (List.Perm.refl (view b)).append rest

theorem replaceWindow_samePanes_wellFormed {st : State} {w : Window} (wf : WellFormed st)
    (valid : w.Valid)
    (panes : ∀ old ∈ st.windows, old.id = w.id → (w.panes.map Pane.id).Perm (old.panes.map Pane.id)) :
    WellFormed (replaceWindow st w) := by
  let replace := fun old : Window => if old.id == w.id then w else old
  have ids : ∀ old, (replace old).id = old.id := by
    intro old
    by_cases eq : old.id = w.id <;> simp [replace, eq]
  have mem : ∀ old ∈ st.windows, replace old ∈ (replaceWindow st w).windows :=
    fun _ h => List.mem_map_of_mem h
  have owners : (paneOwners (replaceWindow st w).windows).Perm (paneOwners st.windows) := by
    apply flatMap_replace_perm
    intro old ho eq
    simpa [eq, List.map_map, Function.comp_def] using (panes old ho eq).map (·, w.id)
  have paneIds := owners.map Prod.fst
  have windowIds : (replaceWindow st w).windows.map Window.id = st.windows.map Window.id :=
    map_replace_key Window.id Window.id w st.windows (fun _ _ eq => eq)
  refine ⟨replaceWindow_registry wf.toRegistryWF valid (paneIds.symm.nodup wf.paneIds)
    (fun i hi => wf.paneBound i (paneIds.mem_iff.mp hi)), ?_, ?_⟩
  · constructor
    · intro s hs l hl
      obtain ⟨old, ho, eq⟩ := wf.linkWindows s hs l hl
      exact ⟨replace old, mem old ho, (ids old).trans eq⟩
    · intro a ha
      obtain ⟨old, ho, eq⟩ := List.mem_map.mp ha
      have equal : old.id = a.id := (ids old).symm.trans (congrArg Window.id eq)
      exact equal ▸ wf.windowLinks old ho
    · exact wf.clientSessions
    · intro m hm
      obtain ⟨s, hs, l, hl, old, ho, sid, idx, wid, pane⟩ := wf.markedPane m hm
      refine ⟨s, hs, l, hl, replace old, mem old ho, sid, idx, (ids old).trans wid, ?_⟩
      by_cases h : old.id = w.id
      · simpa [replace, h] using (panes old ho h).mem_iff.mpr pane
      · simpa [replace, h] using pane
  · exact ⟨wf.optionsMatch.sessions, by rw [windowIds]; exact wf.optionsMatch.windows,
      wf.optionsMatch.panes.trans owners.symm⟩

end Tmuxspec.Server
