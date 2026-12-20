import Tmuxspec.Server.PanesZoomTiling

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)
open Tmuxspec.LayoutIds

set_option maxRecDepth 8192

theorem unzoom_zoom {g : Given} {st : State} {w : Window} {kept : List (Nat × Rect)} (plain : w.zoom = none) :
    unzoom (zoom g st w kept) = w := by
  unfold zoom
  split <;> cases w <;> simp_all [unzoom]

theorem zoom_unzoom {g : Given} {st : State} {w : Window} (plain : w.zoom = none) :
    let restored := unzoom (zoom g st w)
    restored.layout = w.layout ∧ restored.panes = w.panes ∧ restored.focus = w.focus ∧
      restored.zoom = none ∧ ∀ p, Formats.paneRect (zoomContext g) st restored p =
        Formats.paneRect (zoomContext g) st w p := by
  rw [unzoom_zoom plain]
  exact ⟨rfl, rfl, rfl, plain, fun _ => rfl⟩

def UnfittedPane (w : Window) (unfitted : Option Nat) : Prop :=
  ∀ id, unfitted = some id → id ≠ w.focus.active ∧ id ∈ w.panes.map Pane.id

def ZoomOK (_ : Given) (_ : State) (w : Window) : Prop :=
  ∀ cache, w.zoom = some cache →
    WF w.layout.root ∧ 1 < w.panes.length ∧
    w.layout.root.paneIds.Perm (w.panes.map Pane.id) ∧
    w.focus.active ∈ w.panes.map Pane.id ∧
    Formats.visibleRoot w = .pane w.focus.active w.layout.root.sx w.layout.root.sy ∧
    cache.map Prod.fst = w.panes.map Pane.id ∧ (cache.map Prod.fst).Nodup ∧
    ∃ unfitted status bars kept, UnfittedPane w unfitted ∧ status ∈ ([0, 1, 2] : List Int) ∧
      cache = zoomRectsAt status w unfitted bars kept

def ZoomOKState (g : Given) (st : State) : Prop :=
  ∀ w ∈ st.windows, ZoomOK g st w

theorem zoom_tiles {w : Window} (zoomed : w.zoom.isSome) (width : 1 ≤ w.layout.root.sx)
    (height : 1 ≤ w.layout.root.sy) : Tiles (Formats.visibleRoot w) := by
  rw [show Formats.visibleRoot w = .pane w.focus.active w.layout.root.sx w.layout.root.sy by
    simp [Formats.visibleRoot, zoomed]]
  exact tiles_of_wf (WF.pane width height)

theorem unzoom_wf {g : Given} {st : State} {w : Window} (h : ZoomOK g st w)
    (zoomed : w.zoom.isSome) :
    WF (unzoom w).layout.root ∧ ZoomOK g st (unzoom w) ∧
      (unzoom w).layout = w.layout ∧ (unzoom w).focus = w.focus := by
  obtain ⟨cache, eq⟩ := Option.isSome_iff_exists.mp zoomed
  exact ⟨(h cache eq).1, (fun _ impossible => by cases impossible), rfl, rfl⟩

theorem zoomState_paneOwners (st : State) (metadata : Window → Option (List (Nat × Rect))) :
    paneOwners (zoomState st metadata).windows = paneOwners st.windows := by
  simp [zoomState, paneOwners, List.flatMap_map]

theorem zoomState_windowIds (st : State) (metadata : Window → Option (List (Nat × Rect))) :
    (zoomState st metadata).windows.map Window.id = st.windows.map Window.id := by
  simp [zoomState, List.map_map, Function.comp_def]

theorem zoomState_wellFormed {st : State} (h : WellFormed st)
    (metadata : Window → Option (List (Nat × Rect))) : WellFormed (zoomState st metadata) := by
  refine ⟨⟨h.sessionIds, ?_, ?_, h.sessionOrder, ?_, h.sessionBound, ?_, ?_, h.sessionsValid, ?_⟩,
    ⟨?_, ?_, h.clientSessions, ?_⟩, ⟨h.optionsMatch.sessions, ?_, ?_⟩⟩
  · rw [zoomState_windowIds]; exact h.windowIds
  · rw [zoomState_paneOwners]; exact h.paneIds
  · simpa [zoomState, List.pairwise_map] using h.windowOrder
  · intro w hw
    obtain ⟨old, live, rfl⟩ := List.mem_map.mp hw
    exact h.windowBound old live
  · intro i hi
    rw [zoomState_paneOwners] at hi
    exact h.paneBound i hi
  · intro w hw
    obtain ⟨old, live, rfl⟩ := List.mem_map.mp hw
    have valid := h.windowsValid old live
    exact ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩
  · intro s hs l hl
    obtain ⟨old, live, eq⟩ := h.linkWindows s hs l hl
    exact ⟨{ old with zoom := metadata old }, List.mem_map_of_mem live, eq⟩
  · intro w hw
    obtain ⟨old, live, rfl⟩ := List.mem_map.mp hw
    exact h.windowLinks old live
  · intro m hm
    obtain ⟨s, hs, l, hl, old, live, eq⟩ := h.markedPane m hm
    exact ⟨s, hs, l, hl, { old with zoom := metadata old }, List.mem_map_of_mem live, eq⟩
  · rw [zoomState_windowIds]; exact h.optionsMatch.windows
  · rw [zoomState_paneOwners]; exact h.optionsMatch.panes

theorem zoomState_preserves (st : State) (metadata : Window → Option (List (Nat × Rect))) :
    Preserves st (zoomState st metadata) := by
  refine ⟨fun wf => zoomState_wellFormed wf metadata, ?_, ?_⟩
  · simp [paneRegistry, zoomState_paneOwners]
  · intro w hw
    obtain ⟨old, live, rfl⟩ := List.mem_map.mp hw
    exact ⟨old, live, rfl, id⟩

theorem zoomState_tiling {st out : State} (h : SurvivingTiling st out)
    (metadata : Window → Option (List (Nat × Rect))) :
    SurvivingTiling st (zoomState out metadata) := by
  intro old ho w hw eq wf
  obtain ⟨prior, live, rfl⟩ := List.mem_map.mp hw
  exact h old ho prior live eq wf

theorem paneRunArgs_name (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    entryName (paneRunArgs g st inv cmd).2 = entryName cmd := by
  unfold paneRunArgs zoomArguments
  split <;> try rfl
  split <;> try rfl
  split <;> cases cmd <;> rfl

theorem findFlag_withoutFlags {flags : List (UInt8 × Parse.FlagUse)} {ks : List UInt8}
    {key : UInt8} (keep : ks.contains key = false) :
    (flags.filter (fun p => !ks.contains p.1)).find? (·.1 == key) =
      flags.find? (·.1 == key) := by
  induction flags with
  | nil => rfl
  | cons first rest ih =>
    by_cases keyEq : first.1 = key
    · have retained : ks.contains first.1 = false := keyEq.symm ▸ keep
      have found : (first.1 == key) = true := beq_iff_eq.mpr keyEq
      simp only [List.filter_cons, retained, Bool.not_false, ite_true, List.find?_cons, found]
    · have ne : (first.1 == key) = false := by simpa using keyEq
      cases hk : ks.contains first.1 <;>
        simp only [List.filter_cons, List.find?_cons, hk, ne, ih, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_true, ite_false]

theorem paneRunArgs_has (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (key : Char) (keep : (['Z', 'P'].map Parse.Args.ascii).contains (Parse.Args.ascii key) = false) :
    has (paneRunArgs g st inv cmd).2 key = has cmd key := by
  have one : (['Z'].map Parse.Args.ascii).contains (Parse.Args.ascii key) = false := by
    simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false] at keep ⊢
    exact (Bool.or_eq_false_iff.mp keep).1
  have clean (keys : List Char)
      (h : (keys.map Parse.Args.ascii).contains (Parse.Args.ascii key) = false) :
      has (withoutFlags cmd (keys.map Parse.Args.ascii)) key = has cmd key := by
    cases cmd
    simp only [has, flagUse, withoutFlags, findFlag_withoutFlags h]
  unfold paneRunArgs
  split <;> try rfl
  split <;> try rfl
  unfold zoomArguments
  split <;> try rfl
  split
  · exact clean _ keep
  · exact clean _ one

theorem finishZoomPlan_state (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (plan : ZoomPlan) (r : Step) :
    (finishZoomPlan g st inv cmd plan r).state = st ∨
      (finishZoomPlan g st inv cmd plan r).state = r.state ∨
      ∃ metadata, (finishZoomPlan g st inv cmd plan r).state = zoomState r.state metadata := by
  unfold finishZoomPlan
  split
  · split <;> exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inr (.inl rfl)
      · dsimp only [Id.run, Pure.pure]
        split
        · split
          · unfold printResult
            split
            · split
              · exact .inl rfl
              · exact .inr (.inr ⟨_, rfl⟩)
            · exact .inr (.inr ⟨_, rfl⟩)
          · exact .inr (.inr ⟨_, rfl⟩)
        · exact .inr (.inr ⟨_, rfl⟩)

theorem finishZoomPlan_result_state (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (plan : ZoomPlan) (r : Step) :
    (finishZoomPlan g st inv cmd plan r).state = st ∨
      (finishZoomPlan g st inv cmd plan r).state = r.state ∨
      (finishZoomPlan g st inv cmd plan r).state = zoomResultState g
        (if r.status == .ok then plan else { plan with resume := [] }) r.state
        (if textOf (entryName cmd) == "split-window" && has cmd 'Z' then some st.nextPane else none)
        (r.state.keptRects.filter (!st.keptRects.contains ·)) := by
  unfold finishZoomPlan
  split
  · split <;> exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inr (.inl rfl)
      · dsimp only [Id.run, Pure.pure]
        split
        · split
          · unfold printResult
            split
            · split
              · exact .inl rfl
              · exact .inr (.inr rfl)
            · exact .inr (.inr rfl)
          · exact .inr (.inr rfl)
        · exact .inr (.inr rfl)

theorem decoratePaneStep_property {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} {P : State → Prop} (base : P st) (raw : P r.state)
    (metadata : ∀ fields, P (zoomState r.state fields)) :
    P (decoratePaneStep g st inv cmd r).state := by
  unfold decoratePaneStep
  split
  · exact raw
  · rcases finishZoomPlan_state (zoomTargetGiven g st cmd) st inv cmd
        (zoomPlan (zoomTargetGiven g st cmd) st inv cmd) r with h | h | ⟨fields, h⟩
    · rw [h]; exact base
    · rw [h]; exact raw
    · rw [h]; exact metadata fields

def checkSavedLayout (st : State) (r : Step) : Step :=
  if r.state.windows.all (fun w => !w.zoom.isSome || w.layout.root.wfb) then r
  else outside st "unsupported saved layout while zoomed"

theorem checkSavedLayout_property {st : State} {r : Step} {P : State → Prop}
    (base : P st) (raw : P r.state) : P (checkSavedLayout st r).state := by
  unfold checkSavedLayout
  split
  · exact raw
  · exact base

def PaneStateCases (g : Given) (st : State) (inv : Invocation) (cmd : Command) (out : State) : Prop :=
  (out = st ∨ ∃ fields, out = zoomState st fields) ∨
    (isZoomToggle cmd = true ∧ out = (runZoomToggle (zoomTargetGiven g st cmd) st inv cmd).state) ∨
    ∃ raw, runPlain (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2 = some raw ∧
      (out = raw.state ∨ ∃ fields, out = zoomState raw.state fields)

theorem paneTransition_state_cases {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {execute : Executor} (entry : executor (textOf (entryName cmd)) = some execute) :
    PaneStateCases g st inv cmd (paneTransition g st inv cmd execute).state := by
  unfold paneTransition
  split
  · rename_i toggle
    apply finish_property (P := PaneStateCases g st inv cmd) (.inl (.inl rfl))
    exact .inr (.inl ⟨toggle, rfl⟩)
  · let raw := finish st (textOf (entryName cmd))
      (execute (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2)
    have rawRan : runPlain (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2 =
        some raw := by
      simp [runPlain, paneRunArgs_name, entry, raw]
    have decorated : (decoratePaneStep g st inv cmd raw).state = st ∨
        (decoratePaneStep g st inv cmd raw).state = raw.state ∨
        ∃ fields, (decoratePaneStep g st inv cmd raw).state = zoomState raw.state fields :=
      decoratePaneStep_property (P := fun out => out = st ∨ out = raw.state ∨
        ∃ fields, out = zoomState raw.state fields) (.inl rfl) (.inr (.inl rfl))
        (fun fields => .inr (.inr ⟨fields, rfl⟩))
    change PaneStateCases g st inv cmd (completePaneStep g cmd (decoratePaneStep g st inv cmd raw)).state
    rcases decorated with h | h | ⟨fields, h⟩
    · exact .inl (.inl h)
    · exact .inr (.inr ⟨raw, rawRan, .inl h⟩)
    · exact .inr (.inr ⟨raw, rawRan, .inr ⟨fields, h⟩⟩)

theorem run_state_cases {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (ran : run g st inv cmd = some r) :
    PaneStateCases g st inv cmd r.state := by
  unfold run at ran
  obtain ⟨_, entry, rfl⟩ := Option.map_eq_some_iff.mp ran
  exact paneTransition_state_cases entry

theorem runUnchecked_state_cases {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (ran : runUnchecked g st inv cmd = some r) :
    PaneStateCases g st inv cmd r.state := by
  unfold runUnchecked at ran
  cases h : executor (textOf (entryName cmd)) with
  | none => simp [h] at ran
  | some f =>
    simp only [h, Option.map_some, Option.some.injEq] at ran
    rw [← ran]
    exact paneTransition_state_cases h

theorem runZoomToggle_preserves (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) : Preserves st (runZoomToggle g st inv cmd).state := by
  unfold runZoomToggle
  apply withWindow_prop (Preserves.refl st)
  intro t w found
  split
  · exact zoomState_preserves st _
  · split
    · exact Preserves.refl st
    · cases sel : Option.filter (fun id => (paneIn w id).isSome) t.pane with
      | none => exact Preserves.refl st
      | some id =>
        try dsimp only
        have isPane : (paneIn w id).isSome = true := (Option.filter_eq_some_iff.mp sel).2
        obtain ⟨pane, hp⟩ := Option.isSome_iff_exists.mp isPane
        have isId : pane.id = id := by simpa [paneIn] using List.find?_some hp
        have member : id ∈ w.panes.map Pane.id :=
          isId ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hp)
        exact (selectId_preserves wf (targetWindow_mem found) member).trans
          (zoomState_preserves _ _)

theorem runZoomToggle_ungrouped (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (un : Ungrouped st) : Ungrouped (runZoomToggle g st inv cmd).state := by
  unfold runZoomToggle
  apply withWindow_prop un
  intro t w _
  split
  · exact un
  · split
    · exact un
    · split
      · exact un
      · exact selectId_ungrouped t false un

def Exceptional (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  Exceptional_raw (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2

instance (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    Decidable (Exceptional g st inv cmd) :=
  inferInstanceAs (Decidable (Exceptional_raw (paneRunArgs g st inv cmd).1 st inv
    (paneRunArgs g st inv cmd).2))

def Plain (st : State) (cmd : Command) : Prop :=
  textOf (entryName cmd) ≠ "swap-pane" ∨ st.marked = none ∨
    has cmd 'D' = true ∨ has cmd 'U' = true

instance (st : State) (cmd : Command) : Decidable (Plain st cmd) := by
  unfold Plain
  infer_instance

theorem not_exceptional_of {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (plain : Plain st cmd) : ¬ Exceptional g st inv cmd := by
  rcases plain with h | h | h | h
  · exact not_exceptional_of_raw (.inl (by simpa only [paneRunArgs_name] using h))
  · exact not_exceptional_of_raw (.inr (.inl h))
  · exact not_exceptional_of_raw (.inr (.inr (.inr (.inl
      ((paneRunArgs_has g st inv cmd 'D' (by decide)).trans h)))))
  · exact not_exceptional_of_raw (.inr (.inr (.inr (.inr
      ((paneRunArgs_has g st inv cmd 'U' (by decide)).trans h)))))

theorem paneStateCases_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (ungrouped : Ungrouped st) (counts : PaneCountsFit st)
    (classified : PaneStateCases g st inv cmd r.state) : WellFormed r.state := by
  rcases classified with (h | ⟨fields, h⟩) | ⟨_, h⟩ | ⟨raw, step, h | ⟨fields, h⟩⟩
  · rw [h]; exact wf
  · rw [h]; exact zoomState_wellFormed wf fields
  · rw [h]; exact (runZoomToggle_preserves _ _ _ _ wf).wf wf
  · rw [h]; exact run_wellFormed_all_raw wf ungrouped counts step
  · rw [h]; exact zoomState_wellFormed (run_wellFormed_all_raw wf ungrouped counts step) fields

theorem run_wellFormed_all {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (un : Ungrouped st) (counts : PaneCountsFit st)
    (ran : run g st inv cmd = some r) (_ordinary : ¬ Exceptional g st inv cmd) :
    WellFormed r.state :=
  paneStateCases_wellFormed wf un counts (run_state_cases ran)

theorem runUnchecked_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (un : Ungrouped st) (counts : PaneCountsFit st)
    (ran : runUnchecked g st inv cmd = some r) (_ordinary : ¬ Exceptional g st inv cmd) :
    WellFormed r.state :=
  paneStateCases_wellFormed wf un counts (runUnchecked_state_cases ran)

theorem run_ungrouped {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (un : Ungrouped st) (ran : run g st inv cmd = some r) : Ungrouped r.state := by
  rcases run_state_cases ran with (h | ⟨fields, h⟩) | ⟨_, h⟩ | ⟨raw, step, h | ⟨fields, h⟩⟩
  · rw [h]; exact un
  · rw [h]; exact un
  · rw [h]; exact runZoomToggle_ungrouped _ _ _ _ un
  · rw [h]; exact run_ungrouped_raw un step
  · rw [h]; exact run_ungrouped_raw un step

theorem run_pane_registry_delta {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st)
    (ran : run g st inv cmd = some r) : PaneRegistryDelta st r.state cmd := by
  have reframe (out : State) (raw : PaneRegistryDelta st out (paneRunArgs g st inv cmd).2) :
      PaneRegistryDelta st out cmd := by
    simpa only [PaneRegistryDelta, paneRunArgs_name, paneRunArgs_has g st inv cmd 'a' (by decide)]
      using raw
  rcases run_state_cases ran with (h | ⟨fields, h⟩) | ⟨_, h⟩ | ⟨raw, step, h | ⟨fields, h⟩⟩
  · rw [h]; exact .inl (.refl _)
  · rw [h]; exact .inl (zoomState_preserves st fields).panes
  · rw [h]; exact .inl (runZoomToggle_preserves _ _ _ _ wf).panes
  · rw [h]; exact reframe _ (run_panes_changed_raw wf step)
  · rw [h]
    simpa only [PaneRegistryDelta, paneRegistry, zoomState_paneOwners] using
      reframe _ (run_panes_changed_raw wf step)

theorem TargetedBulkKill.reframe {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {raw r : Step} (h : TargetedBulkKill g st inv cmd raw)
    (status : r.status = raw.status) (ids : paneRegistry r.state = paneRegistry raw.state) :
    TargetedBulkKill g st inv cmd r := by
  simpa only [TargetedBulkKill, BulkKillExact, status, ids] using h

theorem run_bulk_kill_targeted {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (ran : run g st inv cmd = some r)
    (name : textOf (entryName cmd) = "kill-pane") (bulk : has cmd 'a' = true) :
    TargetedBulkKill (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2 r := by
  let given := (paneRunArgs g st inv cmd).1
  let args := (paneRunArgs g st inv cmd).2
  have rawName : textOf (entryName args) = "kill-pane" :=
    (congrArg textOf (paneRunArgs_name g st inv cmd)).trans name
  have rawBulk := (paneRunArgs_has g st inv cmd 'a' (by decide)).trans bulk
  let raw := finish st "kill-pane" (killPane given st inv args)
  have rawRun : runPlain given st inv args = some raw := by simp [runPlain, rawName, executor, raw]
  have exactRaw := run_kill_a_targeted wf rawRun rawName rawBulk
  simp only [run, name, executor, Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  have toggle : isZoomToggle cmd = false := by simp [isZoomToggle, name]
  have reader : zoomReadOnly cmd = false := by simp [zoomReadOnly, name]
  have style : zoomStyleQuery cmd = false := by simp [zoomStyleQuery, name]
  simp only [paneTransition, name, toggle, Bool.false_eq_true, ite_false, completePaneStep, reader,
    style, Bool.or_self]
  refine TargetedBulkKill.reframe (raw := decoratePaneStep g st inv cmd raw) ?_ rfl
    (by simp [paneRegistry, zoomState_paneOwners, raw, given, args])
  unfold decoratePaneStep
  simp only [reader, Bool.or_false]
  split
  · exact exactRaw
  let targetGiven := zoomTargetGiven g st cmd
  let plan := zoomPlan targetGiven st inv cmd
  have fields : plan.suppress = false ∧ plan.rejectFloat = false := by
    change (zoomPlan targetGiven st inv cmd).suppress = false ∧
      (zoomPlan targetGiven st inv cmd).rejectFloat = false
    cases h : zoomTarget targetGiven st inv cmd 't' .pane with
    | none => simp [zoomPlan, name, h]
    | some pair => obtain ⟨t, w⟩ := pair; simp [zoomPlan, name, bulk, h]
  change TargetedBulkKill given st inv args (finishZoomPlan targetGiven st inv cmd plan raw)
  unfold finishZoomPlan
  split
  · rename_i reason failure
    simp only [fields.2, Bool.false_eq_true, ite_false]
    exact .inl ⟨by simp [failure], rfl⟩
  · have notSplit : ("kill-pane" == "split-window") = false := by decide
    simp only [fields.1, Bool.false_eq_true, ite_false, name, notSplit, Bool.false_and, Id.run, Pure.pure]
    split
    · exact exactRaw
    · refine exactRaw.reframe rfl ?_
      simp [zoomResultState, paneRegistry, zoomState_paneOwners]

theorem run_panes_changed {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st)
    (ran : run g st inv cmd = some r) :
    PaneRegistryDelta st r.state cmd ∧
      (textOf (entryName cmd) = "kill-pane" → has cmd 'a' = true →
        TargetedBulkKill (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2 r) :=
  ⟨run_pane_registry_delta wf ran, run_bulk_kill_targeted wf ran⟩

def PaneStepSafe (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  PaneStepSafe_raw (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2

theorem run_surviving_tiles {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st)
    (ran : run g st inv cmd = some r) (safe : PaneStepSafe g st inv cmd) :
    SurvivingTiling st r.state := by
  rcases run_state_cases ran with (h | ⟨fields, h⟩) | ⟨_, h⟩ | ⟨raw, step, h | ⟨fields, h⟩⟩
  · rw [h]; exact (Preserves.refl st).geometry.surviving wf.windowIds
  · rw [h]; exact zoomState_tiling ((Preserves.refl st).geometry.surviving wf.windowIds) fields
  · rw [h]; exact (runZoomToggle_preserves _ _ _ _ wf).geometry.surviving wf.windowIds
  · rw [h]; exact run_tiles_all_raw wf step safe
  · rw [h]; exact zoomState_tiling (run_tiles_all_raw wf step safe) fields

theorem run_wellFormed_of_plain {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (un : Ungrouped st) (counts : PaneCountsFit st)
    (ran : run g st inv cmd = some r) (plain : Plain st cmd) : WellFormed r.state :=
  run_wellFormed_all wf un counts ran (not_exceptional_of plain)

theorem run_panes_changed_of_plain {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st)
    (ran : run g st inv cmd = some r) (_plain : Plain st cmd) : PaneRegistryDelta st r.state cmd :=
  (run_panes_changed wf ran).1

theorem run_tiles_of_plain {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st)
    (ran : run g st inv cmd = some r) (_plain : Plain st cmd) (safe : PaneStepSafe g st inv cmd) :
    SurvivingTiling st r.state :=
  run_surviving_tiles wf ran safe

theorem run_wellFormed_or_exceptional {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {r : Step} (wf : WellFormed st) (un : Ungrouped st) (counts : PaneCountsFit st)
    (ran : run g st inv cmd = some r) : WellFormed r.state ∨ Exceptional g st inv cmd := by
  by_cases he : Exceptional g st inv cmd
  · exact .inr he
  · exact .inl (run_wellFormed_all wf un counts ran he)

theorem run_panes_changed_or_exceptional {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {r : Step} (wf : WellFormed st)
    (ran : run g st inv cmd = some r) : PaneRegistryDelta st r.state cmd ∨ Exceptional g st inv cmd :=
  .inl (run_panes_changed wf ran).1

theorem run_tiles_or_exceptional {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {r : Step} (wf : WellFormed st)
    (ran : run g st inv cmd = some r) (safe : PaneStepSafe g st inv cmd) :
    SurvivingTiling st r.state ∨ Exceptional g st inv cmd :=
  .inl (run_surviving_tiles wf ran safe)

def LayoutInputFits (before : Layout) (choice : Cmd) (extra : Nat := 0) : Prop :=
  match choice with
  | .preset preset => preset.Fits before.root before.paneIds before.presetOptions
  | .spread pane => SpreadSafe pane before.root extra
  | .selectLayout input => LayoutV1.tilingInputFor input before.paneIds.length = true
  | .splitFull _ _ _ => False
  | _ => True

def TileBounds (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  let name := textOf (entryName cmd)
  let (given, args) := paneRunArgs g st inv cmd
  ((name = "split-window" ∨ name = "join-pane" ∨ name = "move-pane") → has cmd 'f' = false) ∧
  ∀ mode, (mode = .select ∧ name = "select-layout") ∨
      (mode = .next ∧ name = "next-layout") ∨
      (mode = .previous ∧ name = "previous-layout") →
    ∀ target w choice,
      resolveTarget given st inv (flag args 't') (if mode = .select then .pane else .window) {} =
        .found target →
      targetWindow st target = some w →
      arrangementChoice mode st args target w = some choice →
      LayoutInputFits (arrangementBefore given st w) choice (scrollbarExtra given st w) ∧
        BorderArrangementFits (paneBorder given st w) (arrangementBefore given st w) choice
          (scrollbarExtra given st w)

theorem TileBounds.stepSafe {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (fits : TileBounds g st inv cmd) : PaneStepSafe g st inv cmd := by
  constructor
  · simp only [paneRunArgs_name]
    intro name
    exact (transfer_splitSafe_iff _).mpr
      ((paneRunArgs_has g st inv cmd 'f' (by decide)).trans (fits.1 name))
  · simp only [LayoutCommand, LayoutCommandSafe, paneRunArgs_name]
    have safe (mode : LayoutSelection)
        (name : (mode = .select ∧ textOf (entryName cmd) = "select-layout") ∨
          (mode = .next ∧ textOf (entryName cmd) = "next-layout") ∨
          (mode = .previous ∧ textOf (entryName cmd) = "previous-layout")) :
        ArrangementSafe mode (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2 := by
      intro target w choice found selected picked
      obtain ⟨sizes, bordered⟩ := fits.2 mode name target w choice found selected picked
      refine ⟨bordered, ?_⟩
      cases choice
      case splitFull => exact False.elim sizes
      case selectLayout raw =>
        exact (LayoutV1.tilingInputFor_iff _ _).mp sizes
      case preset => exact fun _ _ => sizes
      case spread => exact fun _ _ => sizes
      all_goals exact fun _ _ => rfl
    rintro (sel | next | prev)
    · exact .inl ⟨sel, safe .select (.inl ⟨rfl, sel⟩)⟩
    · exact .inr (.inl ⟨next, safe .next (.inr (.inl ⟨rfl, next⟩))⟩)
    · exact .inr (.inr ⟨prev, safe .previous (.inr (.inr ⟨rfl, prev⟩))⟩)

theorem paneStateCases_allTiled {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {out : State} (wf : WellFormed st) (before : AllTiled st)
    (classified : PaneStateCases g st inv cmd out) (bounds : TileBounds g st inv cmd) : AllTiled out := by
  rcases classified with (h | ⟨fields, h⟩) | ⟨_, h⟩ | ⟨raw, step, h | ⟨fields, h⟩⟩
  · rw [h]; exact before
  · rw [h]; exact (zoomState_preserves st fields).geometry.allTiled before
  · rw [h]; exact (runZoomToggle_preserves _ _ _ _ wf).geometry.allTiled before
  · rw [h]; exact run_all_tilings_raw wf before step bounds.stepSafe
  · rw [h]; exact (zoomState_preserves _ fields).geometry.allTiled
      (run_all_tilings_raw wf before step bounds.stepSafe)

theorem TilingOrigins.zoomState {st out : State} {source : Option Window}
    (h : TilingOrigins st out source) (fields : Window → Option (List (Nat × Rect))) :
    TilingOrigins st (Panes.zoomState out fields) source := by
  intro w hw
  obtain ⟨prior, live, rfl⟩ := List.mem_map.mp hw
  exact h prior live

theorem run_tiles_all {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (ran : run g st inv cmd = some r) (safe : PaneStepSafe g st inv cmd) :
    TilingOrigins st r.state
      (paneTilingSource (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2) := by
  rcases run_state_cases ran with (h | ⟨fields, h⟩) | ⟨_, h⟩ | ⟨raw, step, h | ⟨fields, h⟩⟩
  · rw [h]; exact (Preserves.refl st).geometry.origins _
  · rw [h]; exact (zoomState_preserves st fields).geometry.origins _
  · rw [h]; exact (runZoomToggle_preserves _ _ _ _ wf).geometry.origins _
  · rw [h]; exact run_tiling_origins_raw wf step safe
  · rw [h]; exact (run_tiling_origins_raw wf step safe).zoomState fields

theorem runUnchecked_tiles_all {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (before : AllTiled st)
    (ran : runUnchecked g st inv cmd = some r) (bounds : TileBounds g st inv cmd) :
    AllTiled r.state :=
  paneStateCases_allTiled wf before (runUnchecked_state_cases ran) bounds

theorem checkSavedLayout_eq_of_tiled (st : State) (r : Step) (tiles : AllTiled r.state) :
    checkSavedLayout st r = r := by
  have every : r.state.windows.all (fun w => !w.zoom.isSome || w.layout.root.wfb) = true := by
    apply List.all_eq_true.mpr
    intro w mem
    simp [(wfb_iff _).mpr (tiles w mem)]
  simp only [checkSavedLayout, every, ite_true]

theorem checkSavedLayout_id {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (before : AllTiled st)
    (ran : runUnchecked g st inv cmd = some r) (bounds : TileBounds g st inv cmd) :
    checkSavedLayout st r = r :=
  checkSavedLayout_eq_of_tiled st r (runUnchecked_tiles_all wf before ran bounds)

theorem run_eq_unchecked_of_tiled {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (_wf : WellFormed st) (_before : AllTiled st) (_bounds : TileBounds g st inv cmd) :
    run g st inv cmd = runUnchecked g st inv cmd := rfl

theorem run_visible_tiles {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (before : AllTiled st)
    (ran : run g st inv cmd = some r) (bounds : TileBounds g st inv cmd)
    {w : Window} (live : w ∈ r.state.windows) : Tiles (Formats.visibleRoot w) := by
  have saved := (run_tiles_all wf ran bounds.stepSafe).allTiled before w live
  by_cases zoomed : w.zoom.isSome
  · obtain ⟨width, height⟩ := LayoutV1.wf_sizes saved
    exact zoom_tiles zoomed width height
  · simpa [Formats.visibleRoot, zoomed] using tiles_of_wf saved

theorem zoomState_same (st : State) : zoomState st Window.zoom = st := by
  have same : (fun w : Window => { w with zoom := w.zoom }) = id := by
    funext w
    cases w
    rfl
  unfold zoomState
  rw [same, List.map_id]

theorem zoomResultState_empty (g : Given) (st : State) (unfitted : Option Nat)
    {kept : List (Nat × Rect)} : zoomResultState g {} st unfitted kept = st := by
  exact zoomState_same st

theorem finishZoomPlan_empty_state (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    {r : Step} (frame : r.state = st) : (finishZoomPlan g st inv cmd {} r).state = st := by
  unfold finishZoomPlan
  split
  · rfl
  · simp only [Bool.false_eq_true, Bool.false_and,
      ite_false, Id.run, Pure.pure, ite_self, List.any_nil, Bool.and_false]
    split
    · split
      · unfold printResult
        split
        · split <;> simp only [outside, zoomResultState_empty, frame]
        · simp only [zoomResultState_empty, frame]
      · simp only [zoomResultState_empty, frame]
    · simp only [zoomResultState_empty, frame]

theorem runUnchecked_observation_state {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (ran : runUnchecked g st inv cmd = some r)
    (observer : textOf (entryName cmd) = "list-panes" ∨ textOf (entryName cmd) = "display-message") :
    r.state = st := by
  have toggle : isZoomToggle cmd = false := by
    rcases observer with name | name <;> simp [isZoomToggle, name]
  have reader : zoomReadOnly cmd = true := by
    rcases observer with name | name <;> simp [zoomReadOnly, name]
  have decorate (step : Step) : decoratePaneStep g st inv cmd step = step := by
    simp [decoratePaneStep, reader]
  unfold runUnchecked at ran
  rcases observer with name | name
  · simp only [name, executor, Option.map_some, paneTransition, toggle, Bool.false_eq_true, ite_false,
      decorate, completePaneStep, reader, Bool.true_or, ite_true, Option.some.injEq] at ran
    rw [← ran]
    exact finish_property (P := fun out => out = st) rfl (listPanes_state _ _ _ _)
  · simp only [name, executor, Option.map_some, paneTransition, toggle, Bool.false_eq_true, ite_false,
      decorate, completePaneStep, reader, Bool.true_or, ite_true, Option.some.injEq] at ran
    rw [← ran]
    exact finish_property (P := fun out => out = st) rfl (displayMessage_state _ _ _ _)

theorem run_checked_step {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (ran : run g st inv cmd = some r) :
    ∃ raw, runUnchecked g st inv cmd = some raw ∧ raw = r :=
  ⟨r, ran, rfl⟩

theorem run_observation_state {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (ran : run g st inv cmd = some r)
    (observer : textOf (entryName cmd) = "list-panes" ∨ textOf (entryName cmd) = "display-message") :
    r.state = st := by
  obtain ⟨raw, unchecked, rfl⟩ := run_checked_step ran
  exact runUnchecked_observation_state unchecked observer

theorem paneRunArgs_styleFlag (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (name : textOf (entryName cmd) = "select-pane") :
    flag (paneRunArgs g st inv cmd).2 'P' = flag cmd 'P' := by
  have keep : (['Z'].map Parse.Args.ascii).contains (Parse.Args.ascii 'P') = false := by decide
  have retained : flag (withoutFlags cmd (['Z'].map Parse.Args.ascii)) 'P' = flag cmd 'P' := by
    cases cmd
    simp only [flag, flagUse, withoutFlags, findFlag_withoutFlags keep]
  have notSplit : (textOf (entryName cmd) == "split-window") = false := by rw [name]; decide
  simp only [paneRunArgs, zoomArguments, notSplit, Bool.false_eq_true, ite_false]
  split <;> try rfl
  split <;> try rfl
  split <;> first | rfl | exact retained

theorem zoomPlan_style_query (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (name : textOf (entryName cmd) = "select-pane") (getStyle : has cmd 'g' = true)
    (last : has cmd 'l' = false) (mark : has cmd 'm' = false) (unmark : has cmd 'M' = false) :
    zoomPlan g st inv cmd = {} := by
  cases found : zoomTarget g st inv cmd 't' .pane with
  | none => simp [zoomPlan, name, found]
  | some result =>
    obtain ⟨t, w⟩ := result
    cases zoomed : w.zoom.isSome <;>
      simp [zoomPlan, name, found, selectZoomPlan, zoomed, last, mark, unmark, getStyle]

theorem raw_style_query_state (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (getStyle : has cmd 'g' = true) (noSet : flag cmd 'P' = none)
    (last : has cmd 'l' = false) (mark : has cmd 'm' = false) (unmark : has cmd 'M' = false) :
    (selectPane g st inv cmd).state = st := by
  unfold selectPane withWindow withTarget
  simp only [getStyle, noSet, last, mark, unmark, Bool.false_or, Bool.false_eq_true, ite_false, ite_true,
    Option.elim, Id.run, Pure.pure]
  unfold failedTarget
  repeat first | rfl | dsimp only | split

theorem runUnchecked_style_query_state {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (ran : runUnchecked g st inv cmd = some r) (name : textOf (entryName cmd) = "select-pane")
    (getStyle : has cmd 'g' = true) (noSet : flag cmd 'P' = none)
    (last : has cmd 'l' = false) (mark : has cmd 'm' = false) (unmark : has cmd 'M' = false) :
    r.state = st := by
  have toggle : isZoomToggle cmd = false := by simp [isZoomToggle, name]
  have query : zoomStyleQuery cmd = true := by
    simp [zoomStyleQuery, name, getStyle, noSet, last, mark, unmark]
  have frame : (selectPane (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2).state = st :=
    raw_style_query_state _ _ _ _
      ((paneRunArgs_has _ _ _ _ 'g' (by decide)).trans getStyle)
      ((paneRunArgs_styleFlag _ _ _ _ name).trans noSet)
      ((paneRunArgs_has _ _ _ _ 'l' (by decide)).trans last)
      ((paneRunArgs_has _ _ _ _ 'm' (by decide)).trans mark)
      ((paneRunArgs_has _ _ _ _ 'M' (by decide)).trans unmark)
  unfold runUnchecked at ran
  simp only [name, executor, Option.map_some, paneTransition, toggle, Bool.false_eq_true, ite_false,
    completePaneStep, query, Bool.or_true, ite_true, Option.some.injEq] at ran
  rw [← ran]
  have finished := finish_property (P := fun out => out = st) (name := "select-pane") rfl frame
  unfold decoratePaneStep
  split
  · exact finished
  · rw [zoomPlan_style_query _ _ _ _ name getStyle last mark unmark]
    exact finishZoomPlan_empty_state _ _ _ _ finished

theorem run_style_query_state {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (ran : run g st inv cmd = some r) (name : textOf (entryName cmd) = "select-pane")
    (getStyle : has cmd 'g' = true) (noSet : flag cmd 'P' = none)
    (last : has cmd 'l' = false) (mark : has cmd 'm' = false) (unmark : has cmd 'M' = false) :
    r.state = st := by
  obtain ⟨raw, unchecked, rfl⟩ := run_checked_step ran
  exact runUnchecked_style_query_state unchecked name getStyle noSet last mark unmark

theorem windowById_zoomState (st : State) (fields : Window → Option (List (Nat × Rect))) (id : Nat) :
    windowById (zoomState st fields) id =
      (windowById st id).map (fun w => { w with zoom := fields w }) := by
  simp [windowById, zoomState, List.find?_map, Function.comp_def]

set_option maxHeartbeats 4000000 in
theorem run_bulk_kill_windows {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (ran : run g st inv cmd = some r) (name : textOf (entryName cmd) = "kill-pane")
    (bulk : has cmd 'a' = true) (ok : r.status = .ok) :
    let (given, args) := paneRunArgs g st inv cmd
    ∃ t w keep, BulkKillTarget given st inv args t w keep ∧
      BulkKillWindows given st inv t w keep (flag args 'f') r.state := by
  let given := (paneRunArgs g st inv cmd).1
  let args := (paneRunArgs g st inv cmd).2
  let engine := zoomTargetGiven g st cmd
  let plan := zoomPlan engine st inv cmd
  let actual := killPane given st inv args
  let raw := finish st "kill-pane" actual
  have actualBulk : has args 'a' = true := (paneRunArgs_has g st inv cmd 'a' (by decide)).trans bulk
  have toggle : ¬isZoomToggle cmd = true := by simp [isZoomToggle, name]
  have reader : zoomReadOnly cmd = false := by simp [zoomReadOnly, name]
  have planFlags : plan.suppress = false ∧ plan.rejectFloat = false := by
    unfold plan
    cases hit : zoomTarget engine st inv cmd 't' .pane with
    | none => simp [zoomPlan, name, hit]
    | some pair =>
      obtain ⟨t, w⟩ := pair
      simp [zoomPlan, name, bulk, hit]
  have transition : decoratePaneStep g st inv cmd raw = r := by
    simpa only [run, name, executor, Option.map_some, Option.some.injEq, paneTransition, ite_eq_right toggle,
      completePaneStep] using ran
  have rawOK : raw.status = .ok := by
    rw [← transition] at ok
    unfold decoratePaneStep at ok
    split at ok
    · exact ok
    · change (finishZoomPlan engine st inv cmd plan raw).status = .ok at ok
      cases status : raw.status with
      | ok => rfl
      | error =>
        simp only [finishZoomPlan, status, planFlags.1, Bool.false_eq_true, ite_false, name,
          Id.run, Pure.pure] at ok
        split at ok <;> simp_all
      | outside reason =>
        simp [finishZoomPlan, status, planFlags.2] at ok
  have actualOK : actual.status = .ok := by
    cases status : actual.status <;> simp_all [raw, finish]
  have rawState : raw.state = actual.state := by simp [raw, finish, actualOK]
  rcases kill_a_windows (g := given) (inv := inv) (cmd := args) wf actualBulk with failed |
    ⟨t, w, keep, target, _, changed⟩
  · exact (failed.1 actualOK).elim
  change ∃ t w keep, BulkKillTarget given st inv args t w keep ∧
    BulkKillWindows given st inv t w keep (flag args 'f') r.state
  refine ⟨t, w, keep, target, ?_⟩
  by_cases fast : zoomFastPath st cmd = true
  · rw [← transition, decoratePaneStep]
    simpa [fast, rawState] using changed
  have keepFlag : flag (zoomArguments cmd) 't' = flag cmd 't' := by
    have preserve : (['Z'].map Parse.Args.ascii).contains (Parse.Args.ascii 't') = false := by decide
    have retain : flag (withoutFlags cmd (['Z'].map Parse.Args.ascii)) 't' = flag cmd 't' := by
      cases cmd
      simp only [flag, flagUse, withoutFlags, findFlag_withoutFlags preserve]
    simp only [zoomArguments, name]
    split <;> first | exact retain | rfl
  have argsEq : paneRunArgs g st inv cmd = (zoomExecGiven g st cmd plan, zoomArguments cmd) := by
    simp [paneRunArgs, fast, reader, engine, plan]
  have resolved : resolveTarget engine st inv (flag cmd 't') .pane {} = .found t := by
    have hit := target.1
    change resolveTarget (paneRunArgs g st inv cmd).1 st inv (flag (paneRunArgs g st inv cmd).2 't')
      .pane {} = .found t at hit
    rw [argsEq] at hit
    have sameFind : (zoomExecGiven g st cmd plan).find = engine.find := rfl
    have sameWorld : toFind (zoomExecGiven g st cmd plan) st = toFind engine st := rfl
    unfold resolveTarget at hit ⊢
    simpa only [sameFind, sameWorld, keepFlag] using hit
  have hit : zoomTarget engine st inv cmd 't' .pane = some (t, w) := by
    simp [zoomTarget, resolved, target.2.1]
  have exactPlan : plan = { leave := [w] } := by
    simp [plan, zoomPlan, name, bulk, hit]
  let fields : Window → Option (List (Nat × Rect)) := fun window =>
    if w.id == window.id then none else window.zoom
  have state : r.state = zoomState actual.state fields := by
    rw [← transition, decoratePaneStep]
    simp only [reader, Bool.or_false, ite_eq_right fast]
    change (finishZoomPlan engine st inv cmd plan raw).state = _
    rw [exactPlan]
    simp [finishZoomPlan, rawOK, name, zoomResultState, fields, rawState]
  obtain ⟨walked, gone, walk, registry, ⟨survivors, still, ids⟩, other⟩ := changed
  rw [state]
  refine ⟨walked, gone, walk, ?_, ⟨{ survivors with zoom := fields survivors }, ?_, ids⟩, ?_⟩
  · rwa [paneRegistry, zoomState_paneOwners]
  · rw [windowById_zoomState, still]
    rfl
  · intro id distinct
    rw [windowById_zoomState, ← other id distinct]
    cases atId : windowById actual.state id with
    | none => rfl
    | some win =>
      have key : win.id = id := by simpa using List.find?_some atId
      have sameZoom : fields win = win.zoom := by simp [fields, key, Ne.symm distinct]
      simp only [Option.map_some, sameZoom]

theorem resizeToggle_name {cmd : Command} (toggle : isZoomToggle cmd = true) :
    textOf (entryName cmd) = "resize-pane" :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp toggle).1).1

theorem resizeToggle_bounds {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (toggle : isZoomToggle cmd = true) : TileBounds g st inv cmd := by
  simp [TileBounds, resizeToggle_name toggle]

theorem runUnchecked_of_toggle {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (toggle : isZoomToggle cmd = true) :
    runUnchecked g st inv cmd =
      some (finish st "resize-pane" (runZoomToggle (zoomTargetGiven g st cmd) st inv cmd)) := by
  simp [runUnchecked, paneTransition, resizeToggle_name toggle, executor, toggle]

theorem runZoomToggle_eq {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window}
    (hit : resolveTarget g st inv (flag cmd 't') .pane {} = .found t)
    (target : targetWindow st t = some w) :
    runZoomToggle g st inv cmd =
      (if w.zoom.isSome then
        let next := zoomState st (fun other => if other.id == w.id then none else other.zoom)
        { success next ["after-resize-pane"] with
          events := leaveZoomEvents g st w ++ [bytes "after-resize-pane"] }
      else if w.panes.length ≤ 1 then success st ["after-resize-pane"]
      else match t.pane.filter (fun id => (paneIn w id).isSome) with
      | none => silentError st
      | some id =>
        let selected := selectId st t w id false
        let next := zoomState selected.state fun other =>
          if other.id == w.id then (zoom g selected.state other st.keptRects).zoom else other.zoom
        let entered := (windowById next w.id).toList.flatMap fun new =>
          enterZoomEvents g next (unzoom new) new
        { success next with events := selected.events ++ entered ++ [bytes "after-resize-pane"] }) := by
  simp only [runZoomToggle, withWindow, withTarget, hit, target]
  rfl

theorem resize_pane_Z_single {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    {t : Find.FindState} {w : Window} (toggle : isZoomToggle cmd = true)
    (hit : resolveTarget (zoomTargetGiven g st cmd) st inv (flag cmd 't') .pane {} = .found t)
    (target : targetWindow st t = some w) (plain : w.zoom = none) (single : w.panes.length = 1)
    (ran : run g st inv cmd = some r) : r.state = st := by
  unfold run at ran
  simp only [resizeToggle_name toggle, executor, Option.map_some, paneTransition, toggle, ite_true,
    runZoomToggle_eq hit target, plain, Option.isSome_none, Bool.false_eq_true, ite_false,
    single, Nat.le_refl, finish, success, Option.some.injEq] at ran
  rw [← ran]

theorem resize_pane_Z_zoomed {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    {t : Find.FindState} {w : Window} (wf : WellFormed st) (tiled : AllTiled st)
    (toggle : isZoomToggle cmd = true)
    (hit : resolveTarget (zoomTargetGiven g st cmd) st inv (flag cmd 't') .pane {} = .found t)
    (target : targetWindow st t = some w) (zoomed : w.zoom.isSome)
    (ran : run g st inv cmd = some r) : windowById r.state w.id = some (unzoom w) := by
  rw [run_eq_unchecked_of_tiled wf tiled (resizeToggle_bounds toggle), runUnchecked_of_toggle toggle,
    runZoomToggle_eq hit target, ite_eq_left zoomed] at ran
  cases ran
  simp [finish, success, windowById_zoomState, targetWindow_lookup target, unzoom]

theorem resize_pane_Z_active {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    {t : Find.FindState} {w : Window} (wf : WellFormed st) (tiled : AllTiled st)
    (toggle : isZoomToggle cmd = true)
    (hit : resolveTarget (zoomTargetGiven g st cmd) st inv (flag cmd 't') .pane {} = .found t)
    (target : targetWindow st t = some w) (plain : w.zoom = none) (many : 1 < w.panes.length)
    (active : t.pane = some w.focus.active)
    (ran : run g st inv cmd = some r) :
    windowById r.state w.id = some (zoom g st w st.keptRects) := by
  have member := (wf.windowsValid w (targetWindow_mem target)).activePane
  obtain ⟨pane, live, id⟩ := List.mem_map.mp member
  have existsPane : (paneIn w w.focus.active).isSome = true := by
    apply List.find?_isSome.mpr
    exact ⟨pane, live, beq_iff_eq.mpr id⟩
  rw [run_eq_unchecked_of_tiled wf tiled (resizeToggle_bounds toggle), runUnchecked_of_toggle toggle,
    runZoomToggle_eq hit target] at ran
  simp only [plain, Option.isSome_none, Bool.false_eq_true, ite_false, Nat.not_le.mpr many, active,
    Option.filter_some, existsPane, ite_true, selectId, beq_self_eq_true, success, finish,
    Option.some.injEq] at ran
  rw [← ran, windowById_zoomState, targetWindow_lookup target]
  have made : (zoom (zoomTargetGiven g st cmd) st w st.keptRects).zoom = (zoom g st w st.keptRects).zoom := by
    simp [zoom, plain, Nat.not_le.mpr many, zoomRects, zoomContext, zoomTargetGiven]
  simp only [Option.map_some, beq_self_eq_true, ite_true, made]
  simp [zoom, plain, Nat.not_le.mpr many]

theorem resize_pane_Z_twice {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {first second : Step} {t u : Find.FindState} {w : Window}
    (wf : WellFormed st) (tiled : AllTiled st)
    (toggle : isZoomToggle cmd = true)
    (hit : resolveTarget (zoomTargetGiven g st cmd) st inv (flag cmd 't') .pane {} = .found t)
    (target : targetWindow st t = some w) (plain : w.zoom = none) (many : 1 < w.panes.length)
    (active : t.pane = some w.focus.active)
    (ran : run g st inv cmd = some first)
    (hitAgain : resolveTarget (zoomTargetGiven g first.state cmd) first.state inv
      (flag cmd 't') .pane {} = .found u)
    (sameWindow : u.window = some w.id) (again : run g first.state inv cmd = some second) :
    windowById second.state w.id = some w := by
  have firstWindow := resize_pane_Z_active wf tiled toggle hit target plain many active ran
  have firstTarget : targetWindow first.state u = some (zoom g st w st.keptRects) := by
    simpa only [targetWindow, sameWindow, Option.bind_some] using firstWindow
  have firstTiled := (run_tiles_all wf ran (resizeToggle_bounds toggle).stepSafe).allTiled tiled
  have firstValid : WellFormed first.state := by
    rw [run_eq_unchecked_of_tiled wf tiled (resizeToggle_bounds toggle), runUnchecked_of_toggle toggle] at ran
    cases ran
    exact finish_property (P := WellFormed) wf ((runZoomToggle_preserves _ _ _ _ wf).wf wf)
  have firstZoomed : (zoom g st w st.keptRects).zoom.isSome := by simp [zoom, plain, Nat.not_le.mpr many]
  have id : (zoom g st w st.keptRects).id = w.id := by simp [zoom, plain, Nat.not_le.mpr many]
  rw [← id]
  rw [resize_pane_Z_zoomed firstValid firstTiled toggle hitAgain firstTarget firstZoomed again,
    unzoom_zoom plain]

theorem normalizePaneStatus_mem (status : Int) :
    Formats.normalizePaneStatus status ∈ ([0, 1, 2] : List Int) := by
  unfold Formats.normalizePaneStatus
  by_cases h1 : status = 1
  · simp [h1]
  · by_cases h2 : status = 2
    · simp [h2]
    · have hb1 : (status == 1) = false := beq_eq_false_iff_ne.mpr h1
      have hb2 : (status == 2) = false := beq_eq_false_iff_ne.mpr h2
      simp [hb1, hb2]

theorem paneRectInStatus_normalize (status : Int) (root : Cell) (p : Pane) :
    Formats.paneRectInStatus status root p =
      Formats.paneRectInStatus (Formats.normalizePaneStatus status) root p := by
  unfold Formats.normalizePaneStatus
  by_cases h : (status == 1 || status == 2) = true
  · simp [h]
  · have hfalse : (status == 1 || status == 2) = false := Bool.eq_false_iff.mpr h
    simp [Formats.paneRectInStatus, hfalse]

theorem unzoomedPaneRectAt_normalize (status : Int) (w : Window) (p : Pane) :
    Formats.unzoomedPaneRectAt status w p =
      Formats.unzoomedPaneRectAt (Formats.normalizePaneStatus status) w p := by
  unfold Formats.unzoomedPaneRectAt
  congr 1
  · cases w.floating with
    | none => rfl
    | some l =>
      simp only [Option.bind_some]
      cases l.root.lookup p.id with
      | none => rfl
      | some pair =>
        rcases pair with ⟨r, fl⟩
        cases fl
        · simp only
          cases l.root.tiles with
          | none => rfl
          | some root =>
            simp only [Option.bind_some]
            rw [paneRectInStatus_normalize status root p]
        · rfl
  · funext _
    exact paneRectInStatus_normalize status w.layout.root p

theorem fittedRectAt_normalize (status : Int) (w : Window) (p : Pane) :
    fittedRectAt status w p = fittedRectAt (Formats.normalizePaneStatus status) w p := by
  unfold fittedRectAt
  rw [unzoomedPaneRectAt_normalize]

theorem zoomRectsAt_normalize (status : Int) (w : Window) (unfitted : Option Nat) {bars : ZoomBars}
    {kept : List (Nat × Rect)} :
    zoomRectsAt status w unfitted bars kept =
      zoomRectsAt (Formats.normalizePaneStatus status) w unfitted bars kept := by
  unfold zoomRectsAt
  congr 1
  funext p
  split
  · rfl
  · rw [fittedRectAt_normalize]

theorem unzoomedPaneRectAt_exists {status : Int} {w : Window}
    (valid : w.Valid) {p : Pane} (live : p ∈ w.panes) :
    (Formats.unzoomedPaneRectAt status w p).isSome = true := by
  have member : p.id ∈ w.layout.root.paneIds := valid.paneCells.mem_iff.mp
    (valid.paneOrder ▸ List.mem_map_of_mem live)
  rw [← ids_at w.layout.root 0 0] at member
  obtain ⟨pair, hp, he⟩ := List.mem_map.mp member
  have found : ((w.layout.root.panes 0 0).find? (fun a => a.1 == p.id)).isSome = true :=
    List.find?_isSome.mpr ⟨pair, hp, beq_iff_eq.mpr he⟩
  obtain ⟨entry, existsEntry⟩ := Option.isSome_iff_exists.mp found
  unfold Formats.unzoomedPaneRectAt
  cases cached : w.floating.bind (fun l =>
    match l.root.lookup p.id with
    | some (r, true) => some r
    | some (r, false) => (l.root.tiles.bind fun root => Formats.paneRectInStatus status root p).or (some r)
    | none => l.actual.lookup p.id) with
  | some r => rfl
  | none =>
    unfold Option.orElse Formats.paneRectInStatus
    rw [existsEntry]
    simp only [bind, Option.bind]
    split <;> rfl

theorem fittedRectAt_exists {status : Int} {w : Window}
    (valid : w.Valid) {p : Pane} (live : p ∈ w.panes) :
    (fittedRectAt status w p).isSome = true := by
  unfold fittedRectAt
  cases (w.floating.bind fun l => l.actual.lookup p.id) with
  | some r => rfl
  | none => exact unzoomedPaneRectAt_exists valid live

theorem unzoomedPaneRect_exists {g : Given} {st : State} {w : Window}
    (valid : w.Valid) {p : Pane} (live : p ∈ w.panes) :
    (Formats.unzoomedPaneRect (zoomContext g) st w p).isSome = true :=
  unzoomedPaneRectAt_exists valid live

theorem filterMap_keys {α β γ : Type} {f : α → Option (β × γ)} {key : α → β}
    {xs : List α} (each : ∀ x ∈ xs, (f x).map Prod.fst = some (key x)) :
    (xs.filterMap f).map Prod.fst = xs.map key := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := each x (by simp)
    have tail := ih (fun y hy => each y (by simp [hy]))
    cases hx : f x with
    | none => simp [hx] at head
    | some pair =>
      simp only [hx, Option.map_some, Option.some.injEq] at head
      simp [List.filterMap_cons, hx, tail, head]

theorem zoomRectsAt_keys {status : Int} {w : Window} (valid : w.Valid)
    (unfitted : Option Nat) {bars : ZoomBars} {kept : List (Nat × Rect)} :
    (zoomRectsAt status w unfitted bars kept).map Prod.fst = w.panes.map Pane.id := by
  unfold zoomRectsAt
  apply filterMap_keys
  intro pane live
  split
  · rfl
  · split
    · rfl
    · obtain ⟨rect, layoutRect⟩ := Option.isSome_iff_exists.mp
        (fittedRectAt_exists (status := status) valid live)
      simp [layoutRect]

theorem zoomRects_keys {g : Given} {st : State} {w : Window} (valid : w.Valid)
    (unfitted : Option Nat) {bars : ZoomBars} {kept : List (Nat × Rect)} :
    (zoomRects g st w unfitted bars kept).map Prod.fst = w.panes.map Pane.id :=
  zoomRectsAt_keys valid unfitted

def unfittedZoomPane (w : Window) : Option Nat := do
  let cache ← w.zoom
  let entry ← cache.find? fun (id, rect) =>
    decide (rect = fullZoomRect w) && id != w.focus.active && w.panes.any (·.id == id)
  return entry.1

def validZoomCache (w : Window) (cache : List (Nat × Rect)) : Bool :=
  ([0, 1, 2] : List Int).any fun status =>
    decide (cache = zoomRectsAt status w (unfittedZoomPane w))

noncomputable def completeZoomCache (g : Given) (st : State) (w : Window) : Option (List (Nat × Rect)) :=
  match w.zoom with
  | some cache =>
    if 1 < w.panes.length then
      some (if validZoomCache w cache then cache else zoomRects g st w (unfittedZoomPane w))
    else none
  | none => none

theorem unfittedZoomPane_valid (w : Window) : UnfittedPane w (unfittedZoomPane w) := by
  intro id found
  unfold unfittedZoomPane at found
  cases cache : w.zoom with
  | none => simp [cache] at found
  | some cache =>
    simp only [cache, bind, Option.bind] at found
    split at found
    · contradiction
    · rename_i entry h
      have test := List.find?_some h
      simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at test
      rw [← Option.some.inj found]
      exact ⟨test.1.2, by
        obtain ⟨p, hp, pId⟩ := test.2
        exact pId ▸ List.mem_map_of_mem hp⟩

theorem zoomRectsAt_zoom_frame (status : Int) (w : Window)
    (cache : Option (List (Nat × Rect))) (unfitted : Option Nat) {bars : ZoomBars} {kept : List (Nat × Rect)} :
    zoomRectsAt status w unfitted bars kept = zoomRectsAt status { w with zoom := cache } unfitted bars kept := by
  cases w
  rfl

theorem zoomRects_frame (g h : Given) (st out : State) (w : Window)
    (cache : Option (List (Nat × Rect))) (unfitted : Option Nat) {bars : ZoomBars} {kept : List (Nat × Rect)}
    (ctx : zoomContext g = zoomContext h) (opts : st.options = out.options) :
    zoomRects g st w unfitted bars kept = zoomRects h out { w with zoom := cache } unfitted bars kept := by
  unfold zoomRects
  have hps : Formats.paneStatus (zoomContext g) st w =
      Formats.paneStatus (zoomContext h) out { w with zoom := cache } := by
    rw [ctx]
    cases w
    simp only [Formats.paneStatus, Formats.optionNumber, opts]
  rw [hps]
  exact zoomRectsAt_zoom_frame _ w cache unfitted

theorem zoomOK_from_rectanglesAt {g : Given} {st : State} {w : Window}
    {rects : List (Nat × Rect)} {unfitted : Option Nat} {status : Int} {bars : ZoomBars}
    {kept : List (Nat × Rect)}
    (valid : w.Valid) (tiled : WF w.layout.root) (many : 1 < w.panes.length)
    (present : w.zoom = some rects) (unique : (w.panes.map Pane.id).Nodup)
    (skip : UnfittedPane w unfitted) (validStatus : status ∈ ([0, 1, 2] : List Int))
    (entries : rects = zoomRectsAt status w unfitted bars kept) : ZoomOK g st w := by
  intro cache same
  rw [present] at same
  cases same
  have keys : rects.map Prod.fst = w.panes.map Pane.id :=
    congrArg (List.map Prod.fst) entries |>.trans (zoomRectsAt_keys valid unfitted)
  exact ⟨tiled, many, valid.paneCells.symm.trans (valid.paneOrder ▸ List.Perm.refl _),
    valid.activePane, by simp [Formats.visibleRoot, present], keys, keys.symm ▸ unique,
    unfitted, status, bars, kept, skip, validStatus, entries⟩

theorem zoomOK_from_rectangles {g : Given} {st : State} {w : Window}
    {rects : List (Nat × Rect)} {unfitted : Option Nat} {bars : ZoomBars} {kept : List (Nat × Rect)}
    (valid : w.Valid) (tiled : WF w.layout.root) (many : 1 < w.panes.length)
    (present : w.zoom = some rects) (unique : (w.panes.map Pane.id).Nodup)
    (skip : UnfittedPane w unfitted)
    (entries : rects = zoomRects g st w unfitted bars kept) : ZoomOK g st w :=
  zoomOK_from_rectanglesAt valid tiled many present unique skip
    (normalizePaneStatus_mem (Formats.paneStatus (zoomContext g) st w))
    (entries.trans (zoomRectsAt_normalize _ w unfitted))

theorem zoomOK_irrelevant (g h : Given) (st out : State) {w : Window}
    (before : ZoomOK g st w) : ZoomOK h out w := before

theorem zoomOK_options_frame {g h : Given} {st out : State} {w : Window}
    (_ : zoomContext g = zoomContext h) (_ : st.options = out.options)
    (before : ZoomOK g st w) : ZoomOK h out w := before

theorem completeZoomCache_preserves_valid (g : Given) (st : State) (w : Window)
    {cache : List (Nat × Rect)} {status : Int}
    (present : w.zoom = some cache) (many : 1 < w.panes.length)
    (validStatus : status ∈ ([0, 1, 2] : List Int))
    (cached : cache = zoomRectsAt status w (unfittedZoomPane w)) :
    completeZoomCache g st w = some cache := by
  have hvalid : validZoomCache w cache = true :=
    List.any_eq_true.mpr ⟨status, validStatus, decide_eq_true cached⟩
  simp [completeZoomCache, present, many, hvalid]

theorem completeZoomCache_refreshes_invalid (g : Given) (st : State) (w : Window)
    {cache : List (Nat × Rect)}
    (present : w.zoom = some cache) (many : 1 < w.panes.length)
    (invalid : validZoomCache w cache = false) :
    completeZoomCache g st w = some (zoomRects g st w (unfittedZoomPane w)) := by
  simp [completeZoomCache, present, many, invalid]

theorem windowPaneIds_unique {st : State} {w : Window}
    (wf : WellFormed st) (live : w ∈ st.windows) : (w.panes.map Pane.id).Nodup :=
  (flatMap_has_sublist live (fun w => w.panes.map Pane.id)).nodup
    (by simpa only [paneOwners_ids] using wf.paneIds)

theorem completeZoomState_zoomOK (g : Given) (st : State)
    (wf : WellFormed (zoomState st (completeZoomCache g st)))
    (tiled : AllTiled (zoomState st (completeZoomCache g st))) :
    ZoomOKState g (zoomState st (completeZoomCache g st)) := by
  intro w live
  have valid := wf.windowsValid w live
  have unique := windowPaneIds_unique wf live
  have tiles := tiled w live
  obtain ⟨old, prior, rfl⟩ := List.mem_map.mp live
  change ZoomOK g (zoomState st (completeZoomCache g st))
    { old with zoom := completeZoomCache g st old }
  unfold completeZoomCache at valid tiles ⊢
  cases hzoom : old.zoom with
  | none =>
    intro _ impossible
    cases impossible
  | some cache =>
    by_cases many : 1 < old.panes.length
    · simp only [hzoom, many, ite_true] at valid tiles ⊢
      by_cases hok : validZoomCache old cache = true
      · simp only [hok, ite_true] at valid tiles ⊢
        obtain ⟨status, hst, hdec⟩ := List.any_eq_true.mp hok
        exact zoomOK_from_rectanglesAt valid tiles many rfl unique
          (unfittedZoomPane_valid old) hst
          ((of_decide_eq_true hdec).trans (zoomRectsAt_zoom_frame status old _ _))
      · simp only [hok, Bool.false_eq_true, ite_false] at valid tiles ⊢
        exact zoomOK_from_rectangles valid tiles many rfl unique
          (unfittedZoomPane_valid old) (zoomRects_frame g g st _ old _ _ rfl rfl)
    · simp only [hzoom, many, ite_false]
      intro _ impossible
      cases impossible

theorem filteredPane_mem {w : Window} {candidate : Option Nat} {id : Nat}
    (sel : candidate.filter (fun i => (paneIn w i).isSome) = some id) :
    id ∈ w.panes.map Pane.id := by
  have isPane : (paneIn w id).isSome = true := (Option.filter_eq_some_iff.mp sel).2
  obtain ⟨pane, hp⟩ := Option.isSome_iff_exists.mp isPane
  have isId : pane.id = id := by simpa [paneIn] using List.find?_some hp
  exact isId ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hp)

theorem selectId_options {st : State} {t : Find.FindState} {w : Window} {id : Nat} {hook : Bool} :
    (selectId st t w id hook).state.options = st.options := by
  by_cases same : id = w.focus.active
  · simp [selectId, same, success]
  · simp [selectId, activate, same, success, replaceWindow, freshActivePoint]

theorem selectId_window_frame {st : State} {t : Find.FindState} {w out : Window}
    {id : Nat} {hook : Bool} (wf : WellFormed st) (prior : w ∈ st.windows)
    (live : out ∈ (selectId st t w id hook).state.windows) :
    (out.id = w.id ∧ out.zoom = w.zoom ∧ out.panes.length = w.panes.length) ∨
      (out.id ≠ w.id ∧ out ∈ st.windows) := by
  by_cases same : id = w.focus.active
  · have original : out ∈ st.windows := by simpa [selectId, same, success] using live
    by_cases key : out.id = w.id
    · have eq := same_of_mem_nodup_map wf.windowIds original prior key
      subst out
      exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨key, original⟩
  · let updated : Window :=
      { modifyPane w id (fun p => {p with activePoint := st.nextActivePoint}) with focus := w.focus.select id }
    have no : (id == w.focus.active) = false := beq_eq_false_iff_ne.mpr same
    have members : out ∈ (replaceWindow st updated).windows := by
      simpa only [selectId, activate, no, Bool.false_eq_true, ite_false, success, replaceWindow,
        freshActivePoint, updated, modifyPane] using live
    obtain ⟨old, oldLive, eq⟩ := List.mem_map.mp members
    change (if old.id == w.id then updated else old) = out at eq
    by_cases key : old.id = w.id
    · have selected : updated = out := by simpa [updated, modifyPane, key] using eq
      rw [← selected]
      exact .inl ⟨rfl, rfl, by simp [updated, modifyPane]⟩
    · have unchanged : old = out := by simpa [updated, modifyPane, key] using eq
      rw [← unchanged]
      exact .inr ⟨key, oldLive⟩

theorem runZoomToggle_zoomOK {g engine : Given} {st : State} {inv : Invocation} {cmd : Command}
    (ctx : zoomContext engine = zoomContext g) (wf : WellFormed st) (tiles : AllTiled st)
    (before : ZoomOKState g st) : ZoomOKState g (runZoomToggle engine st inv cmd).state := by
  unfold runZoomToggle
  apply withWindow_prop (P := ZoomOKState g) before
  intro t target found
  have prior := targetWindow_mem found
  split
  · intro w live
    obtain ⟨old, oldLive, rfl⟩ := List.mem_map.mp live
    change ZoomOK g (zoomState st _) { old with zoom := if old.id == target.id then none else old.zoom }
    split
    · intro _ impossible
      cases impossible
    · cases old
      exact zoomOK_options_frame rfl rfl (before _ oldLive)
  · rename_i plain
    split
    · exact before
    · rename_i many
      cases selected : t.pane.filter (fun id => (paneIn target id).isSome) with
      | none => exact before
      | some id =>
        try dsimp only
        let mid := (selectId st t target id false).state
        let fields := fun w : Window => if w.id == target.id then (zoom engine mid w st.keptRects).zoom else w.zoom
        have preservation := selectId_preserves (t := t) (hook := false) (clearZoom := false) wf prior
          (filteredPane_mem selected)
        have valid := preservation.wf wf
        have tiled := preservation.geometry.allTiled tiles
        change ZoomOKState g (zoomState mid fields)
        intro w live
        obtain ⟨old, oldLive, rfl⟩ := List.mem_map.mp live
        rcases selectId_window_frame wf prior oldLive with ⟨key, oldZoom, length⟩ | ⟨other, oldPrior⟩
        · have off : old.zoom = none := by
            rw [oldZoom]
            cases h : target.zoom <;> simp [h] at plain ⊢
          have enough : 1 < old.panes.length := by omega
          change ZoomOK g (zoomState mid fields)
            { old with zoom := if old.id == target.id then (zoom engine mid old st.keptRects).zoom else old.zoom }
          have chosen : (old.id == target.id) = true := beq_iff_eq.mpr key
          have made : (zoom engine mid old st.keptRects).zoom =
              some (zoomRects engine mid old none (zoomBars (zoomContext engine) mid old) st.keptRects) := by
            simp [zoom, off, Nat.not_le.mpr enough]
          simp only [chosen, ite_true, made]
          have v := valid.windowsValid old oldLive
          exact zoomOK_from_rectangles
            (w := { old with zoom := some (zoomRects engine mid old none (zoomBars (zoomContext engine) mid old) st.keptRects) })
            ⟨v.layoutHasPane, v.paneOrder, v.paneCells, v.activePane, v.lastPanes⟩
            (tiled old oldLive) enough rfl (windowPaneIds_unique (w := old) valid oldLive) (fun _ h => by cases h)
            (zoomRects_frame engine g mid _ old _ none ctx rfl)
        · have opts : st.options = (zoomState mid fields).options := selectId_options.symm
          change ZoomOK g (zoomState mid fields)
            { old with zoom := if old.id == target.id then (zoom engine mid old st.keptRects).zoom else old.zoom }
          simp only [beq_eq_false_iff_ne.mpr other, Bool.false_eq_true, ite_false]
          cases old
          exact zoomOK_options_frame rfl opts (before _ oldPrior)

theorem filterMap_agrees {α β : Type} {xs : List α} {f h : α → Option β}
    (same : ∀ x ∈ xs, f x = h x) : xs.filterMap f = xs.filterMap h := by
  simpa only [List.filterMap_map, Function.comp_def, id_eq] using
    congrArg (List.filterMap id) (List.map_congr_left same)

example : [0, 1].filterMap some = [0, 1].filterMap (fun i => if i = 2 then none else some i) := by
  apply filterMap_agrees
  intro i live
  rcases List.mem_cons.mp live with rfl | live
  · rfl
  · have eq := List.mem_singleton.mp live
    subst i
    rfl

set_option maxHeartbeats 1000000 in
theorem runPlain_zoomOK {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (before : ZoomOKState g st) (ran : runPlain g st inv cmd = some r) :
    ZoomOKState g r.state := by
  let Good := ZoomOKState g
  have empty (s : State) (w : Window) (off : w.zoom = none) : ZoomOK g s w := by
    intro cache present
    rw [off] at present
    cases present
  have frame {s u : State} (same : u.windows = s.windows) (ok : Good s) : Good u :=
    fun w member => zoomOK_irrelevant g g s u (ok w (same ▸ member))
  have withTarget_prop {key : Char} {kind : Find.FindType} {flags : Find.Flags}
      {next : Find.FindState → Step} (ok : Good st)
      (step : ∀ t, resolveTarget g st inv (flag cmd key) kind flags = .found t → Good (next t).state) :
      Good (withTarget g st inv cmd key kind flags next).state := by
    unfold withTarget
    split
    · exact step _ (by assumption)
    · unfold failedTarget
      split <;> exact ok
    · exact ok
  have put {s : State} {w : Window} (ok : Good s) (cached : ZoomOK g s w) :
      Good (replaceWindow s w) := by
    intro out member
    obtain ⟨old, live, eq⟩ := List.mem_map.mp member
    split at eq
    · exact eq ▸ zoomOK_irrelevant g g s _ cached
    · exact eq ▸ zoomOK_irrelevant g g s _ (ok old live)
  have putEmpty {s : State} {w : Window} (ok : Good s) (off : w.zoom = none) :
      Good (replaceWindow s w) :=
    put ok (empty s w off)
  have stampEmpty {s : State} (ok : Good s) (old w : Window) (off : w.zoom = none) :
      Good (replaceWindow (stampFocus s old w).1 (stampFocus s old w).2) := by
    unfold stampFocus
    split
    · exact putEmpty ok off
    · exact putEmpty (frame rfl ok) off
  have activateEmpty {s : State} (ok : Good s) (w : Window) (id : Nat) (off : w.zoom = none) :
      Good ((activate s w id).1) ∧ (activate s w id).2.zoom = none := by
    unfold activate
    split
    · exact ⟨ok, off⟩
    · exact ⟨frame rfl ok, off⟩
  have edit {s : State} {w : Window} (cached : ZoomOK g s w) (id : Nat) (f : Pane → Pane)
      (ids : ∀ p, (f p).id = p.id) : ZoomOK g s (modifyPane w id f) := by
    intro cache present
    obtain ⟨tiled, many, owns, active, view, ordered, unique, skip, status, bars, kept, fits, statusOK, rects⟩ :=
      cached cache present
    have order := modifyPane_ids w id f ids
    refine ⟨tiled, by simpa [modifyPane] using many, order.symm ▸ owns, order.symm ▸ active,
      view, ordered.trans order.symm, unique, skip, status, bars, kept, ?_, statusOK, rects.trans ?_⟩
    · intro id found
      obtain ⟨ne, live⟩ := fits id found
      exact ⟨ne, order.symm ▸ live⟩
    · unfold zoomRectsAt modifyPane
      rw [List.filterMap_map]
      apply filterMap_agrees
      intro p _
      by_cases matchId : (p.id == id) = true
      · simp only [Function.comp_apply, matchId, ite_true, ids, fittedRectAt, Formats.unzoomedPaneRectAt,
          Formats.paneRectInStatus, fullZoomRect]
      · simp only [Function.comp_apply, matchId, ite_false]
        rfl
  have select {s : State} (ok : Good s) (t : Find.FindState) (w : Window) (id : Nat) (hook : Bool) :
      Good (selectId s t w id hook true).state := by
    by_cases same : (id == w.focus.active) = true
    · simpa only [selectId, same, ite_true, success] using ok
    · simp only [selectId, activate, same, ite_false, success]
      exact putEmpty (frame rfl ok) rfl
  have input {s : State} (ok : Good s) (w : Window) (live : w ∈ s.windows) (id : Nat)
      {step : Step} (hit : inputControl s w cmd id = some step) : Good step.state := by
    unfold inputControl at hit
    split at hit
    · cases hit
      exact put ok (edit (ok w live) _ _ (fun _ => rfl))
    · contradiction
  have last (t : Find.FindState) (w : Window) (live : w ∈ st.windows) :
      Good (lastSelection st cmd t w).state := by
    unfold lastSelection
    split
    · exact before
    · rename_i id _
      cases hit : inputControl st w cmd id with
      | none => exact select before t w id false
      | some _ => exact input before w live id hit
  have print {s : State} {t : Find.FindState} {step : Step} (base : Good s) (ready : Good step.state) :
      Good (printResult g s inv cmd t step).state := by
    unfold printResult
    split
    · split
      · exact base
      · exact ready
    · exact ready
  have killOne {s : State} (ok : Good s) {w : Window} {id : Nat}
      {result : State × List String} (done : killFromWindow s w id = some result) : Good result.1 := by
    unfold killFromWindow removeTiledPane at done
    split at done
    · cases done
      exact frame rfl (putEmpty (frame rfl ok) rfl)
    · contradiction
  have killAll (t : Find.FindState) (w : Window) (id : Nat) (filter : Option Bytes) :
      Good (killOthers g st inv t w id filter).state := by
    unfold killOthers
    simp only [Id.run, Bind.bind, Pure.pure]
    generalize hLoop : (forIn w.panes _ _ : Id (Option Step × State × List String)) = loop
    let Inv := fun (b : Option Step × State × List String) =>
      (∀ r, b.1 = some r → Good r.state) ∧ Good b.2.1
    have loopOK : Inv loop := by
      rw [← hLoop]
      apply forIn_keeps (P := Inv)
      · exact ⟨by simp, before⟩
      · intro p _ b hb
        obtain ⟨result, mid, ev⟩ := b
        have unchanged : Inv (none, mid, ev) := ⟨by simp, hb.2⟩
        have stopped (step : Step) (ok : Good step.state) : Inv (some step, mid, ev) :=
          ⟨fun _ h => (Option.some.inj h) ▸ ok, hb.2⟩
        have visit (current : Window) :
            match killFromWindow mid current p.id with
            | none => Inv (some (outside st "kill layout"), mid, ev)
            | some v => Inv (none, v.1, ev ++ v.2) := by
          cases done : killFromWindow mid current p.id with
          | none => exact stopped _ before
          | some v => exact ⟨by simp, killOne hb.2 (result := v) done⟩
        by_cases other : (p.id != id) = true
        · simp only [other, ite_true]
          cases filter with
          | none =>
            dsimp only [Bind.bind, Pure.pure, Id.instMonad]
            cases owner : windowById mid w.id with
            | none => exact stopped _ hb.2
            | some current =>
              cases done : killFromWindow mid current p.id <;> simpa only [done] using visit current
          | some text =>
            cases expanded : g.expand mid { inv with client := none } (paneTarget t p.id) text with
            | none => simpa only [expanded] using stopped (outside st "kill-pane filter format") before
            | some value =>
              simp only [expanded]
              by_cases accepted : formatTrue value = true
              · simp only [accepted, ite_true]
                cases owner : windowById mid w.id with
                | none => exact stopped _ hb.2
                | some current =>
                  cases done : killFromWindow mid current p.id <;> simpa only [done] using visit current
              · simpa only [accepted, Bool.false_eq_true, ite_false] using unchanged
        · simpa only [other, Bool.false_eq_true, ite_false] using unchanged
    cases stop : loop.1 with
    | none => exact loopOK.2
    | some r => exact loopOK.1 r stop
  have removed (s : State) (w : Window) (ok : Good s) : Good (destroyWindow g s w) := by
    intro out live
    exact zoomOK_irrelevant g g s _ (ok out (List.mem_filter.mp live).1)
  have removeZoom {w : Window} {id : Nat} {after : Window}
      (hit : removeTiledPane w id = some after) : after.zoom = none := by
    unfold removeTiledPane at hit
    split at hit <;> cases hit
    rfl
  have addEmpty {s : State} {w : Window} (ok : Good s) (off : w.zoom = none) :
      Good (insertWindow s w) := by
    intro out live
    rcases List.mem_cons.mp ((insertOrdered_perm (fun a b : Window => a.id < b.id)
      w s.windows).mem_iff.mp live) with eq | member
    · subst out
      exact empty _ _ off
    · exact zoomOK_irrelevant g g s _ (ok _ member)
  have existing (s : State) (ok : Good s) (src dst : Session) (old index : Nat)
      (w : Window) (live : w ∈ s.windows) (p : Pane) (name : Option Bytes) :
      Good (breakExisting g st s inv cmd src dst old index w p name).state := by
    let attached := attachLink dst ⟨index, w.id⟩ (has cmd 'd')
    let synced := synchronizeGroup s attached
    let retargeted := relinkPaneMark synced src.id attached.id old index
    have rename : Good (match name with
      | none => retargeted
      | some n => setNumber (replaceWindow retargeted { w with name := n })
          (.window w.id) "automatic-rename" 0) := by
      have okMid : Good retargeted := frame (synchronizeGroup_windows _ _) ok
      cases name with
      | none => exact okMid
      | some n => exact frame rfl (put okMid (okMid w ((synchronizeGroup_windows _ _).symm ▸ live)))
    have detach (mid : State) (ready : Good mid) :
        Good (detachLink mid ((sessionById mid src.id).getD src) old) :=
      frame (detachLink_windows _ _ _) ready
    unfold breakExisting
    simp only [Id.run, Pure.pure]
    repeat' first
      | exact ok
      | exact detach _ rename
      | (apply print before; exact detach _ rename)
      | split
  have splitOff (s : State) (ok : Good s) (dst : Session) (index : Nat)
      (w : Window) (p : Pane) (name : Option Bytes) :
      Good (breakNew g st s inv cmd dst index w p name).state := by
    unfold breakNew
    simp only [Id.run, Pure.pure]
    split
    · exact ok
    · split
      next remaining h =>
        apply print before
        rw [setCurrent_state]
        apply frame (synchronizeGroup_windows _ _)
        have ready (new : Window) (off : new.zoom = none) :
            Good (insertWindow (replaceWindow (clearPaneMark (freshWindow s).2 p.id) remaining) new) :=
          addEmpty (putEmpty (frame rfl ok) (removeZoom h)) off
        split <;> exact frame rfl (ready _ rfl)
      next => exact before
  have pick {s : State} (ok : Good s) (w : Window) (off : w.zoom = none)
      (id : Nat) (choose : Bool) :
      let pair := if choose then activate s w id else (s, w)
      Good pair.1 ∧ pair.2.zoom = none := by
    cases choose
    · exact ⟨ok, off⟩
    · exact activateEmpty ok w id off
  have swapGood (src dst : Window) (source target : Pane) (detached : Bool) :
      Good (applySwap st src dst source target detached).state := by
    unfold applySwap
    split
    · exact before
    · split
      · let base := { src.layout with paneOrder := some src.layout.paneIds }
        let w := withSwappedLayout src (match base.exec (.swap source.id target.id) with | .done l => l | _ => base) source target
        let d := swapDetachedFor src detached
        have second (mid : State) (cur : Window) (good : Good mid) (off : cur.zoom = none) :
            Good (replaceWindow
              (if d && cur.focus.active == target.id then (activate mid cur source.id).1 else mid)
              (if d && cur.focus.active == target.id then (activate mid cur source.id).2 else cur)) := by
          split
          · have active := activateEmpty good cur source.id off
            exact putEmpty active.1 active.2
          · exact putEmpty good off
        change Good (let (mid, cur, _) :=
          if !d || w.focus.active == source.id then
            let (mid, cur) := activate st w target.id
            (mid, cur, if cur.focus.active == src.focus.active then [] else ["window-pane-changed"])
          else (st, w, [])
          let (mid, cur, _) := if d && cur.focus.active == target.id then
            let (mid, cur) := activate mid cur source.id
            (mid, cur, ["window-pane-changed"])
          else (mid, cur, [])
          replaceWindow mid cur)
        by_cases hit : (!d || w.focus.active == source.id) = true
        · rw [ite_eq_left hit]
          dsimp only
          have active := activateEmpty before w target.id rfl
          have new := second _ _ active.1 active.2
          split <;> rename_i h
          · simpa only [ite_eq_left h] using new
          · simpa only [ite_eq_right h] using new
        · rw [ite_eq_right hit]
          dsimp only
          have new := second st w before rfl
          split <;> rename_i h
          · simpa only [ite_eq_left h] using new
          · simpa only [ite_eq_right h] using new
      · let l := exchangeLayoutPane src source target
        let r := exchangeLayoutPane dst target source
        let left := if !swapDetachedFor l detached || l.focus.active == source.id
          then activate st l target.id else (st, l)
        let right := if !swapDetachedFor r detached || r.focus.active == target.id
          then activate left.1 r source.id else (left.1, r)
        have leftOK : Good left.1 ∧ left.2.zoom = none := pick before l rfl target.id _
        have rightOK : Good right.1 ∧ right.2.zoom = none := pick leftOK.1 r rfl source.id _
        exact putEmpty (putEmpty (frame rfl rightOK.1) leftOK.2) rightOK.2
  have transferGood (t : Find.FindState) (src dst : Window) (p : Pane)
      (id : Nat) (after : Layout) : Good (transferPane g st cmd t src dst p id after).state := by
    dsimp only [transferPane, Id.run, Pure.pure]
    let order := Layout.insertPane id p.id (has cmd 'b') (dst.layout.paneIds.filter (· != p.id))
    let rename := fun i => if i == st.nextPane then p.id else i
    generalize he : (if (src.id == dst.id) = true then
      match ({ after with paneOrder := some order } : Layout).exec (.kill p.id) with
      | .done closed => some { closed with root := closed.root.mapPaneIds rename, paneOrder := some order }
      | _ => none
      else some { after with root := after.root.mapPaneIds rename, paneOrder := some order }) = result
    cases result with
    | none => exact before
    | some layout =>
      dsimp only
      let afterLayout := { layout with next := dst.layout.next }
      let updated := transferLayoutPane dst (manualRefit g st dst afterLayout) p id (has cmd 'b')
      generalize hrem : (if (src.id == dst.id || src.panes.length == 1) = true then none
        else removeTiledPane src p.id) = rest
      have rem (w : Window) (found : rest = some w) : w.zoom = none := by
        rw [← hrem] at found
        split at found
        · cases found
        · exact removeZoom found
      by_cases failure : (! (src.id == dst.id) && rest.isNone && src.panes.length != 1) = true
      · rw [ite_eq_left failure]; exact before
      rw [ite_eq_right failure]
      have finishPair (remOpt : Option Window) (allClear : ∀ w, remOpt = some w → w.zoom = none) :
          let pair := if transferKeepsFocus cmd dst p.id then (st, updated) else activate st updated p.id
          let base := replaceWindow (if src.id == dst.id then pair.1 else clearPaneMark pair.1 p.id) pair.2
          let next := if src.id == dst.id then base else
            match remOpt with
            | none => destroyWindow g base { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
            | some old => replaceWindow base old
          Good { next with options := Options.reparentPane next.options p.id dst.id } := by
        have active := pick before updated rfl p.id (!transferKeepsFocus cmd dst p.id)
        have picked : (let pair := if transferKeepsFocus cmd dst p.id then (st, updated) else activate st updated p.id
            Good pair.1 ∧ pair.2.zoom = none) := by
          cases h : transferKeepsFocus cmd dst p.id <;> simpa only [h, Bool.not_false, Bool.not_true, ite_true,
            Bool.false_eq_true, ite_false] using active
        generalize hp : (if transferKeepsFocus cmd dst p.id then (st, updated) else activate st updated p.id) = pair
        obtain ⟨mid, changed⟩ := pair
        simp only [hp] at picked
        dsimp only at picked ⊢
        let base := replaceWindow (if src.id == dst.id then mid else clearPaneMark mid p.id) changed
        have baseOK : Good base := by
          apply putEmpty _ picked.2
          split <;> exact picked.1
        apply frame rfl
        by_cases same : (src.id == dst.id) = true
        · rw [ite_eq_left same]; exact baseOK
        · rw [ite_eq_right same]
          cases remOpt with
          | none => exact removed _ _ baseOK
          | some w => exact putEmpty baseOK (allClear w rfl)
      cases hRest : rest with
      | none =>
        have nextOK := finishPair none (by simp)
        simp only [Option.map_none]
        split
        · split
          · split
            · exact frame rfl nextOK
            · exact nextOK
          · exact nextOK
        · exact nextOK
      | some old =>
        by_cases hsb : (scrollbarExtraOption g st old).isNone = true
        · simp only [hsb, ite_true, outside]
          exact before
        · have nextOK := finishPair (some { old with layout := manualRefit g st old old.layout })
            (fun w eq => by cases eq; exact rem old hRest)
          simp only [hsb, Bool.false_eq_true, ite_false, Option.map_some]
          split
          · split
            · split
              · exact frame rfl nextOK
              · exact nextOK
            · exact nextOK
          · exact nextOK
  have arranged (mode : LayoutSelection) : Good (arrangeLayout mode g st inv cmd).state := by
    apply withWindow_prop (P := Good) before
    intro t w _
    simp only [Id.run, Pure.pure]
    have saved (w : Window) : Good (saveLayoutFor g st inv w) := by
      unfold saveLayoutFor saveLayout
      repeat' first | exact before | exact frame rfl before | split
    have json (raw hook : String) (border : Option Bool) (extra : Nat → Option Nat) :
        Good (arrangeJson st (saveLayoutFor g st inv w) w
        (arrangementBefore g st w) raw hook border extra).state := by
      unfold arrangeJson
      split
      · split
        · exact before
        · exact stampEmpty (saved w) _ _ rfl
      all_goals exact before
    generalize h : (if (mode == LayoutSelection.next || has cmd 'n') = true then _ else _) = choice
    cases choice with
    | none => exact saved w
    | some choice =>
      dsimp only
      repeat' first
        | exact before
        | exact json _ _ _ _
        | (apply putEmpty (saved w); rfl)
        | split
  obtain ⟨exec, entry, rfl⟩ := run_finish ran
  apply finish_property (P := Good) before
  rcases executorName_cases entry with kept | splitName | killName | arrange | breaking | swap | join | move
  · rcases kept with metadata | resize | resize | rotate
    · rcases metadata with name | name | name | name | name | name | name | name <;> rw [name] at entry <;> cases entry
      · apply withWindow_prop (P := Good) before
        intro t w hit
        have live := targetWindow_mem hit
        simp only [Id.run, Pure.pure]
        have styles : ∀ id, let s := (flag cmd 'P').elim st (assignStyle st id)
            Good s ∧ w ∈ s.windows := by
          intro id
          cases flag cmd 'P' <;> exact ⟨before, live⟩
        repeat' first
          | exact before
          | exact last t w live
          | exact (styles _).1
          | (apply select (styles _).1)
          | (apply input (styles _).1 w (styles _).2; assumption)
          | (refine put (styles _).1 (edit ((styles _).1 w (styles _).2) _ _ (fun _ => rfl)))
          | unfold changeMark
          | (split <;> try dsimp only)
      · apply withWindow_prop (P := Good) before
        intro t w hit
        exact last t w (targetWindow_mem hit)
      · rw [listPanes_state]; exact before
      · rw [displayMessage_state]; exact before
      all_goals exact before
    · rw [resize] at entry
      cases entry
      apply withWindow_prop (P := Good) before
      intro t w _
      simp only [Id.run, Pure.pure]
      by_cases hT : has cmd 'T' = true
      · simp only [hT, ite_true, success]; exact before
      by_cases hM : has cmd 'M' = true
      · simp only [hT, hM, ite_true, ite_false, success]; exact before
      simp only [hT, hM, ite_false]
      cases ht : t.pane with
      | none => exact before
      | some id =>
        dsimp only
        by_cases hsb : (scrollbarExtraOption g st w).isNone = true
        · simp only [hsb, ite_true, outside]; exact before
        simp only [hsb, Bool.false_eq_true, ite_false, Bind.bind]
        generalize hLoop : (forIn (paneResizeArguments g st w cmd id)
          _ _ : Id (Option Step × State × Layout)) = loop
        let Inv := fun (b : Option Step × State × Layout) =>
          (∀ r, b.1 = some r → Good r.state) ∧ Good b.2.1
        have effect : Inv loop := by
          rw [← hLoop]
          apply forIn_keeps (P := Inv)
          · exact ⟨by simp, before⟩
          · intro arg _ b hb
            rcases arg with err | c
            · refine ⟨?_, hb.2⟩
              intro r hr
              cases hr
              exact hb.2
            · exact ⟨by simp, putEmpty before rfl⟩
        cases hit : loop.1 with
        | none => exact effect.2
        | some r => exact effect.1 r hit
    · rw [resize] at entry
      cases entry
      apply withWindow_prop (P := Good) before
      intro t w _
      simp only [Id.run, Pure.pure]
      repeat' first | exact before | exact frame rfl (putEmpty before rfl) | split
    · rw [rotate] at entry
      cases entry
      apply withWindow_prop (P := Good) before
      intro t w _
      exact stampEmpty before _ _ rfl
  · rw [splitName] at entry
    cases entry
    apply withWindow_prop (P := Good) before
    intro t w _
    by_cases stdin : has cmd 'I' = true
    · rw [ite_eq_left stdin]; exact before
    rw [ite_eq_right stdin]
    by_cases wait : has cmd 'W' = true
    · rw [ite_eq_left wait]; exact before
    rw [ite_eq_right wait]
    by_cases env : (splitSpawnRequest g st inv cmd t).isNone = true
    · rw [ite_eq_left env]; exact before
    rw [ite_eq_right env]
    let args := positionals cmd
    let empty := has cmd 'E' || args == [[]]
    by_cases badArgs : (empty && !args.isEmpty && args != [[]]) = true
    · rw [ite_eq_left badArgs]; exact before
    rw [ite_eq_right badArgs]
    by_cases badBorder : ((flag cmd 'B').any (fun v => (splitBorder st st.nextPane v).isNone)) = true
    · rw [ite_eq_left badBorder]; exact before
    rw [ite_eq_right badBorder]
    cases targetOf : t.pane with
    | none => exact before
    | some target =>
      dsimp only
      cases wanted : splitSize g st inv cmd t (splitReference g st w cmd target) with
      | none => exact before
      | some sized =>
        dsimp only
        cases sized with
        | error => exact before
        | ok size =>
          dsimp only
          by_cases noSb : (!scrollbarExtraReady g st w target) = true
          · rw [ite_eq_left noSb]; exact before
          rw [ite_eq_right noSb]
          by_cases noSpace : (!splitHasSpace g st w cmd target) = true
          · rw [ite_eq_left noSpace]; exact before
          rw [ite_eq_right noSpace]
          dsimp only [freshPane]
          let allocation := { w.layout with next := st.nextPane, paneOrder := some w.layout.paneIds }
          cases done : allocation.exec (splitCommand cmd target size) (scrollbarExtra g st w) with
          | undefined => exact before
          | noop => exact before
          | done after =>
            let argv := splitArgv g st t args
            let raw := if empty then ({ id := st.nextPane } : Pane) else paneWithProcess g st.nextPane
            let pane := { raw with
              startCommand := (bytes " ").intercalate (argv.map Parse.escape)
              startPath := splitRequestedPath g st inv cmd t }
            have freshId : pane.id = st.nextPane := by
              dsimp only [pane, raw]
              split <;> rfl
            let previous := { w.layout with next := pane.id, paneOrder := some w.layout.paneIds }
            let focus := w.focus.step previous (splitCommand cmd target size) (has cmd 'd')
              (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w))
            let rebuilt := withSplitLayout w (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w))
              pane focus cmd target
            cases stamp : stampFocus (freshPane st).2 w rebuilt with
            | mk next changed =>
              have equiv : { w.layout with next := pane.id, paneOrder := some w.layout.paneIds } =
                  { w.layout with next := st.nextPane, paneOrder := some w.layout.paneIds } := by
                rw [freshId]
              have stamp' := stamp
              change stampFocus (freshPane st).2 w
                (withSplitLayout w (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w)) pane
                  (w.focus.step previous (splitCommand cmd target size) (has cmd 'd')
                    (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w))) cmd target) =
                  (next, changed) at stamp'
              rw [show previous = _ from equiv] at stamp'
              dsimp only [pane, raw, argv, args, empty, freshPane] at stamp'
              dsimp only [Id.run, Pure.pure]
              rw [stamp']
              dsimp only
              have stamped := stampEmpty (s := (freshPane st).2) (frame rfl before) w rebuilt rfl
              rw [stamp] at stamped
              have cleared : changed.zoom = none := by
                have beforeStamp : (stampFocus (freshPane st).2 w rebuilt).2.zoom = none := by
                  unfold stampFocus
                  split <;> rfl
                simpa only [stamp] using beforeStamp
              let installed := replaceWindow { next with options := Options.addPane next.options st.nextPane w.id } changed
              let styled := splitStyleOptions installed cmd st.nextPane
              have styledOK : Good styled :=
                frame (splitStyles_windows installed cmd st.nextPane) (frame rfl stamped)
              have styledTitle (title : Bytes) : Good (replaceWindow styled
                  (modifyPane changed st.nextPane fun p => {p with title})) :=
                putEmpty styledOK cleared
              have finish (b : State) (events : List String) (ready : Good b) :
                  Good (printResult g st inv cmd (paneTarget t st.nextPane)
                    (setCurrent (success b events) (has cmd 'd') (paneTarget t st.nextPane))).state :=
                printResult_property (P := Good) before (by simpa only [setCurrent_state, success] using ready)
              repeat' first | exact before | (apply finish; exact styledOK) |
                (apply finish; exact styledTitle _) | split
  · rw [killName] at entry
    cases entry
    apply withWindow_prop (P := Good) before
    intro t w _
    repeat' first
      | exact before
      | apply killAll
      | exact removed st w before
      | (exact killOne before (result := (_, _)) (by assumption))
      | (split <;> try dsimp only)
  · rcases arrange with name | name | name <;> rw [name] at entry <;> cases entry <;> exact arranged _
  · rw [breaking] at entry
    cases entry
    apply withTarget_prop before
    intro source _
    apply withTarget_prop before
    intro target _
    simp only [Id.run, Pure.pure]
    split
    · exact before
    split
    next w hw =>
      split
      next p hp =>
        split
        next sourceSession hs =>
          split
          next targetSession ht =>
            split
            · exact before
            · split
              next mid link old index packed =>
                have same := breakIndex_windows packed
                have ready := frame same before
                split
                · exact existing mid ready _ _ _ _ w (same.symm ▸ targetWindow_mem hw) _ _
                · exact splitOff mid ready _ _ _ _ _
              next => exact before
          next => exact before
        next => exact before
      next => exact before
    next => exact before
  · rw [swap] at entry
    cases entry
    unfold swapPane
    apply withTarget_prop before
    intro source _
    apply withWindow_prop (P := Good) before
    intro target w _
    simp only [Id.run, Pure.pure]
    repeat' first
      | exact before
      | exact swapGood _ _ _ _ _
      | (split <;> try dsimp only)
  · rw [join] at entry
    cases entry
    unfold joinPane joinOrMove
    apply withTarget_prop before
    intro source _
    apply withWindow_prop (P := Good) before
    intro target w _
    simp only [Id.run, Pure.pure]
    repeat' first | exact before | exact transferGood _ _ _ _ _ _ | (split <;> try dsimp only)
  · rw [move] at entry
    cases entry
    unfold movePane joinOrMove
    apply withTarget_prop before
    intro source _
    apply withWindow_prop (P := Good) before
    intro target w _
    simp only [Id.run, Pure.pure]
    repeat' first | exact before | exact transferGood _ _ _ _ _ _ | (split <;> try dsimp only)

theorem run_zoomOK {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (before : ZoomOKState g st) (wf : WellFormed st) (un : Ungrouped st) (counts : PaneCountsFit st)
    (tiles : AllTiled st) (bounds : TileBounds g st inv cmd)
    (ran : runUnchecked g st inv cmd = some r) (ordinary : ¬ Exceptional g st inv cmd) :
    ZoomOKState g r.state := by
  by_cases toggle : isZoomToggle cmd = true
  · rw [runUnchecked_of_toggle toggle] at ran
    cases ran
    exact finish_property (P := ZoomOKState g) before (runZoomToggle_zoomOK rfl wf tiles before)
  have newWF := runUnchecked_wellFormed wf un counts ran ordinary
  have newTiles := runUnchecked_tiles_all wf tiles ran bounds
  have generate (engine : Given) (s : State) (plan : ZoomPlan) (skip : Option Nat)
      (kept : List (Nat × Rect))
      (prior : ZoomOKState g s) (valid : WellFormed (zoomResultState engine plan s skip kept))
      (tiled : AllTiled (zoomResultState engine plan s skip kept)) :
      ZoomOKState g (zoomResultState engine plan s skip kept) := by
    intro out live
    have wfOut := valid.windowsValid out live
    have tilesOut := tiled out live
    have nodup := windowPaneIds_unique valid live
    obtain ⟨w, member, rfl⟩ := List.mem_map.mp live
    have fresh (candidate : Option Nat) (bars : ZoomBars) (held : List (Nat × Rect))
        (enough : 1 < w.panes.length) :
        ZoomOK g (zoomResultState engine plan s skip kept)
          { w with zoom := some (zoomRects engine s w candidate bars held) } := by
      let keep := fun id => id != w.focus.active && (w.panes.map Pane.id).contains id
      let capture := candidate.filter keep
      have captured : UnfittedPane w capture := by
        intro id hit
        have h := (Option.filter_eq_some_iff.mp hit).2
        exact ⟨bne_iff_ne.mp (Bool.and_eq_true_iff.mp h).1,
          List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).2⟩
      have eq : zoomRects engine s w candidate bars held = zoomRects engine s w capture bars held := by
        cases candidate with
        | none => rfl
        | some id =>
          by_cases keepId : keep id = true
          · simp only [capture, Option.filter_some, keepId, ite_true]
          · unfold zoomRects zoomRectsAt
            apply filterMap_agrees
            intro pane member
            by_cases same : id = pane.id
            · subst id
              have liveId : w.panes.map Pane.id |>.contains pane.id :=
                List.contains_iff_mem.mpr (List.mem_map_of_mem member)
              have active : pane.id = w.focus.active := by
                by_cases equal : pane.id = w.focus.active
                · exact equal
                · exact (keepId (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr equal, liveId⟩)).elim
              simp [capture, keepId, active]
            · simp [capture, keepId, same]
      let status := Formats.paneStatus (zoomContext engine) s w
      exact zoomOK_from_rectanglesAt
        ⟨wfOut.layoutHasPane, wfOut.paneOrder, wfOut.paneCells, wfOut.activePane, wfOut.lastPanes⟩
        tilesOut enough rfl nodup captured (normalizePaneStatus_mem status)
        (eq.trans ((zoomRectsAt_normalize status w capture).trans (zoomRectsAt_zoom_frame _ _ _ _)))
    let data := fun w : Window =>
      if plan.resume.contains w.id && decide (1 < w.panes.length) then
        some (zoomRects engine s w skip (zoomBars (zoomContext engine) s w) kept)
      else if plan.leave.any (·.id == w.id) then none
      else if plan.cycle.any (·.id == w.id) then (zoom engine s (unzoom w)).zoom else w.zoom
    change ZoomOK g _ { w with zoom := data w }
    dsimp only [data]
    split
    · rename_i yes
      exact fresh skip _ kept (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2)
    · split
      · intro _ invalid
        cases invalid
      · split
        · by_cases enough : 1 < w.panes.length
          · have cacheEq : zoomRects engine s (unzoom w) none (zoomBars (zoomContext engine) s (unzoom w)) =
                zoomRects engine s w none (zoomBars (zoomContext engine) s w) :=
              (zoomRects_frame engine engine s s w none none rfl rfl).symm
            have zoomed : (zoom engine s (unzoom w)).zoom =
                some (zoomRects engine s w none (zoomBars (zoomContext engine) s w)) := by
              simp only [zoom, show (unzoom w).zoom = none from rfl, Option.isSome_none,
                show ¬(unzoom w).panes.length ≤ 1 from Nat.not_le.mpr enough, decide_false,
                Bool.or_false, Bool.false_eq_true, ite_false, cacheEq]
            rw [zoomed]
            exact fresh none _ [] enough
          · simp only [zoom, unzoom, Option.isSome_none, Nat.le_of_not_gt enough,
              decide_true, Bool.or_true, ite_true]
            intro _ invalid
            cases invalid
        · cases w
          exact zoomOK_irrelevant g g s _ (prior _ member)
  unfold runUnchecked at ran
  cases dispatch : executor (textOf (entryName cmd)) with
  | none => simp [dispatch] at ran
  | some execute =>
    simp only [dispatch, Option.map_some, paneTransition, if_neg toggle, completePaneStep,
      Option.some.injEq] at ran
    rw [← ran] at newWF newTiles ⊢
    let args := paneRunArgs g st inv cmd
    let raw := finish st (textOf (entryName cmd)) (execute args.1 st inv args.2)
    have plain : runPlain args.1 st inv args.2 = some raw := by
      simp [runPlain, args, paneRunArgs_name, dispatch, raw]
    have good := runPlain_zoomOK (g := args.1) (fun w live => zoomOK_irrelevant g args.1 st st (before w live)) plain
    have rawGood : ZoomOKState g raw.state := fun w live => zoomOK_irrelevant args.1 g _ _ (good w live)
    change WellFormed (decoratePaneStep g st inv cmd raw).state at newWF
    change AllTiled (decoratePaneStep g st inv cmd raw).state at newTiles
    change ZoomOKState g (decoratePaneStep g st inv cmd raw).state
    by_cases fast : (zoomFastPath st cmd || zoomReadOnly cmd) = true
    · rw [decoratePaneStep, ite_eq_left fast]
      exact rawGood
    · rw [decoratePaneStep, ite_eq_right fast] at newWF newTiles ⊢
      let engine := zoomTargetGiven g st cmd
      let plan := zoomPlan engine st inv cmd
      let skip := if textOf (entryName cmd) == "split-window" && has cmd 'Z' then some st.nextPane else none
      let planned := if raw.status == .ok then plan else { plan with resume := [] }
      have result : (finishZoomPlan engine st inv cmd plan raw).state = st ∨
          (finishZoomPlan engine st inv cmd plan raw).state = raw.state ∨
          (finishZoomPlan engine st inv cmd plan raw).state = zoomResultState engine planned raw.state skip
            (raw.state.keptRects.filter (!st.keptRects.contains ·)) :=
        finishZoomPlan_result_state engine st inv cmd plan raw
      rcases result with same | same | same
      · rw [same]; exact before
      · rw [same]; exact rawGood
      · rw [same] at newWF newTiles ⊢
        exact generate engine raw.state planned skip _ rawGood newWF newTiles

theorem checkSavedLayout_zoomOK {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (before : ZoomOKState g st) (wf : WellFormed st) (un : Ungrouped st) (counts : PaneCountsFit st)
    (tiles : AllTiled st) (bounds : TileBounds g st inv cmd)
    (ran : runUnchecked g st inv cmd = some r) (ordinary : ¬ Exceptional g st inv cmd) :
    checkSavedLayout st r = r ∧ ZoomOKState g r.state :=
  ⟨checkSavedLayout_id wf tiles ran bounds, run_zoomOK before wf un counts tiles bounds ran ordinary⟩

theorem run_checked_zoomOK {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (before : ZoomOKState g st) (wf : WellFormed st) (un : Ungrouped st) (counts : PaneCountsFit st)
    (tiles : AllTiled st) (bounds : TileBounds g st inv cmd)
    (ran : run g st inv cmd = some r) (ordinary : ¬ Exceptional g st inv cmd) :
    ZoomOKState g r.state :=
  run_zoomOK before wf un counts tiles bounds
    ((run_eq_unchecked_of_tiled wf tiles bounds).symm.trans ran) ordinary

def markedSwapZCmd : Command :=
  ((directArgv ["swap-pane", "-Z", "-s", "%0", "-t", "%1"]).toOption.bind List.head?).getD default

theorem markedSwapZ_not_exceptional :
    ¬ Exceptional fixtureGiven beforeMarkedSwap fixtureInv markedSwapZCmd := by
  decide +kernel

theorem markedSwapZ_wellFormed :
    let step := (run fixtureGiven beforeMarkedSwap fixtureInv markedSwapZCmd).getD default
    WellFormed beforeMarkedSwap ∧ step.status = .ok ∧ WellFormed step.state ∧ (findMark step.state).isNone := by
  simp only [beforeMarkedSwap]
  checkPaneSequence

end Tmuxspec.Server.Panes
