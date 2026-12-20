import Tmuxspec.Server.PanesFloating
import Tmuxspec.Server.PanesGroupsThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

theorem printResult_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (step : Step) :
    (printResult g st inv cmd t step).state.sessions = step.state.sessions ∨
    (printResult g st inv cmd t step).state.sessions = st.sessions := by
  unfold printResult
  split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem setCurrent_sessions (step : Step) (detached : Bool) (t : Find.FindState) :
    (setCurrent step detached t).state.sessions = step.state.sessions := by
  unfold setCurrent
  split <;> rfl

theorem updateFloatingWindow_sessions (st : State) (w : Window) (l : Floating.Layout) :
    (updateFloatingWindow st w l).sessions = st.sessions := rfl

theorem installMixedPane_sessions (g : Given) (st : State) (w : Window) (l : Floating.Layout)
    (cmd : Command) (tiled : Bool) (target : Nat) (pane : Pane) (cascade : Int × Int)
    (detached restore : Bool) (zoomTarget : Window → Nat) :
    (installMixedPane g st w l cmd tiled target pane cascade detached restore zoomTarget).1.sessions =
      st.sessions := by
  unfold installMixedPane
  dsimp only
  split
  · rfl
  · exact activate_sessions _ _ _

theorem finishMixedSpawn_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w changed : Window) (next : State) (restore : Bool)
    (same : next.sessions = st.sessions) :
    (finishMixedSpawn g st inv cmd t w changed next restore).state.sessions = st.sessions := by
  have sStyle : (splitStyleOptions next cmd st.nextPane).sessions = st.sessions := by
    rw [splitStyles_sessions, same]
  have pr (x : State) (hx : x.sessions = st.sessions) (ev : List String) :
      (printResult g st inv cmd (paneTarget t st.nextPane)
        { setCurrent (success x (ev ++ ["after-split-window"])) (has cmd 'd') (paneTarget t st.nextPane) with
          events := leaveZoomEvents g st w ++ placeZoomEvents "split-window"
            (setCurrent (success x (ev ++ ["after-split-window"])) (has cmd 'd') (paneTarget t st.nextPane)).events
            (if restore then enterZoomEvents g x (unzoom changed) changed else []) }).state.sessions = st.sessions := by
    rcases printResult_sessions g st inv cmd _ _ with h | h
    · rw [h, setCurrent_sessions]; exact hx
    · exact h
  unfold finishMixedSpawn
  simp only [Id.run, Pure.pure]
  by_cases hAct : (changed.focus.active != w.focus.active) = true
  all_goals
    simp only [hAct, ite_true, Bool.false_eq_true, ite_false]
    cases hf : flag cmd 'T' with
    | none => simp only [hf]; exact pr _ sStyle _
    | some fmt =>
      simp only [hf]
      cases he : g.expand (g.recordStyles (splitStyleOptions next cmd st.nextPane)) inv t fmt with
      | none => simp only [he]; rfl
      | some title =>
        simp only [he]
        cases hc : cleanTitle title with
        | none => simp only [hc]; exact pr _ sStyle _
        | some clean => simp only [hc]; exact pr (replaceWindow (splitStyleOptions next cmd st.nextPane) _) sStyle _

theorem spawnMixed_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (target : Nat) (tiled : Bool)
    (l : Floating.Layout) (root : Floating.Tree) (cascade : Int × Int) :
    (spawnMixed g st inv cmd t w target tiled l root cascade).state.sessions = st.sessions := by
  unfold spawnMixed
  simp only [Id.run, Pure.pure]
  exact finishMixedSpawn_sessions g st inv cmd t w _ _ _ (installMixedPane_sessions ..)

theorem floatCreate_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (target : Nat) (isSplit : Bool) :
    (floatCreate g st inv cmd t w target isSplit).state.sessions = st.sessions := by
  unfold floatCreate
  simp only [Id.run, Pure.pure]
  generalize floatLayoutOf g st w = initial
  generalize (mixedUnzoom w initial).floating.getD initial = layout
  repeat first
    | rfl
    | exact spawnMixed_sessions ..
    | dsimp only
    | split

theorem mixedTileCreate_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (l : Floating.Layout) (id : Nat) :
    (mixedTileCreate g st inv cmd t w l id).state.sessions = st.sessions := by
  unfold mixedTileCreate
  simp only [Id.run, Pure.pure]
  repeat first
    | rfl
    | exact spawnMixed_sessions ..
    | dsimp only
    | split

theorem floatActivateStep_sessions (st : State) (cmd : Command) (w : Window) (l : Floating.Layout)
    (id : Nat) : (floatActivateStep st cmd w l id).state.sessions = st.sessions := by
  unfold floatActivateStep
  dsimp only
  split
  · rfl
  · exact activate_sessions _ _ _

theorem convertToFloat_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    (convertToFloat g st inv cmd).state.sessions = st.sessions := by
  unfold convertToFloat withTarget
  split
  · split
    · simp only [Id.run, Pure.pure]
      repeat first
        | rfl
        | exact floatActivateStep_sessions ..
        | dsimp only
        | split
    · unfold failedTarget; split <;> rfl
    · rfl
  · unfold failedTarget; split <;> rfl
  · rfl

theorem retileFloating_sessions (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) :
    (retileFloating g st cmd w l id).state.sessions = st.sessions := by
  unfold retileFloating
  simp only [Id.run, Pure.pure]
  repeat first
    | rfl
    | exact floatActivateStep_sessions ..
    | dsimp only
    | split

theorem moveFloating_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (l : Floating.Layout) (id : Nat) :
    (moveFloating g st inv cmd t w l id).state.sessions = st.sessions := by
  unfold moveFloating
  simp only [Id.run, Pure.pure]
  repeat first
    | rfl
    | dsimp only
    | split

theorem resizeOverZoomFloating_sessions (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) :
    (resizeOverZoomFloating g st cmd w l id).state.sessions = st.sessions := by
  unfold resizeOverZoomFloating updateLiveFloating
  simp only [Id.run, Pure.pure]
  repeat' first | rfl | split

theorem resizeFloating_sessions (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) :
    (resizeFloating g st cmd w l id).state.sessions = st.sessions := by
  unfold resizeFloating
  repeat first
    | rfl
    | dsimp only
    | split

theorem resizeMixedTile_sessions (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) :
    (resizeMixedTile g st cmd w l id).state.sessions = st.sessions := by
  unfold resizeMixedTile
  simp only [Id.run, Pure.pure]
  split
  · split
    · rfl
    · have loop (args : List (Except Bytes Cmd)) (lay : Layout) (cur : Window) :
          (Id.run do
            let mut layout := lay
            let mut next := cur
            for argument in args do
              match argument with
              | .error err => return message (replaceWindow st next) err
              | .ok operation =>
                layout := resizeBorderStep (paneBorder g st w) layout operation (scrollbarExtra g st w)
                let root := (((mixedUnzoom w l).floating.getD l).root.restoreTileSizes (layout.root.panes 0 0)).fixOffsets 0 0
                next := { next with floating := some { (mixedUnzoom w l).floating.getD l with root } }
            let geometry := (next.floating.getD ((mixedUnzoom w l).floating.getD l)).fixStatus
              (Formats.paneStatus (zoomContext g) st (mixedUnzoom w l))
            let events := leaveZoomEvents g st w ++ ["window-layout-changed", "after-resize-pane"].map bytes
            return { success (updateFloatingWindow st next geometry) with events }).state.sessions = st.sessions := by
        induction args generalizing lay cur with
        | nil => rfl
        | cons hd tl ih =>
          simp only [Id.run, Pure.pure, Bind.bind, forIn, List.forIn', List.forIn'_cons]
          cases hd with
          | error err => rfl
          | ok op => exact ih _ _
      exact loop _ _ _
  · rfl

theorem floatEditSelect_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (w : Window) (l : Floating.Layout) (select : Bool) :
    (floatEditSelect g st inv cmd w l select).state.sessions = st.sessions := by
  have selSess : (selectPane g st inv (withoutFlags cmd [Parse.Args.ascii 'Z'])).state.sessions = st.sessions :=
    selectPane_sessions g inv _
  have baseSess : ((if select then selectPane else lastPane) g st inv
      (withoutFlags cmd [Parse.Args.ascii 'Z'])).state.sessions = st.sessions := by
    cases select
    · exact lastPane_sessions g inv _
    · exact selSess
  unfold floatEditSelect
  simp only [Id.run, Pure.pure]
  repeat first
    | rfl
    | exact selSess
    | exact baseSess
    | exact (activate_sessions ..).trans selSess
    | dsimp only
    | split

theorem swapMixed_sessions (g : Given) (st : State) (cmd : Command)
    (src dst : Window) (source target : Pane) :
    (swapMixed g st cmd src dst source target).state.sessions = st.sessions := by
  have foldSess : ∀ (xs : List (Window × Floating.Layout)) (acc : State)
      (f : State → Window × Floating.Layout → State),
      (∀ acc x, (f acc x).sessions = acc.sessions) →
      (xs.foldl f acc).sessions = acc.sessions := by
    intro xs
    induction xs with
    | nil => intro acc f _; rfl
    | cons hd tl ih => intro acc f hf; exact (ih _ f hf).trans (hf acc hd)
  unfold swapMixed
  simp only [Id.run, Pure.pure]
  repeat first
    | rfl
    | (refine (foldSess _ _ _ ?_).trans (applySwap_sessions ..)
       intro acc x
       obtain ⟨old, data⟩ := x
       dsimp only
       split <;> rfl)
    | dsimp only
    | split

theorem rotateMixed_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (w : Window) (l : Floating.Layout) :
    (rotateMixed g st inv cmd w l).state.sessions = st.sessions := by
  unfold rotateMixed
  simp only [Id.run, Pure.pure]
  have rSess := rotateWindow_sessions g (st := st) inv (withoutFlags cmd [Parse.Args.ascii 'Z'])
  split
  · exact rSess
  · exact rSess

theorem resizeMixedWindow_sessions (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (session : Option Nat) :
    (resizeMixedWindow g st cmd w l session).state.sessions = st.sessions := by
  unfold resizeMixedWindow
  simp only [Id.run, Pure.pure]
  repeat first
    | rfl
    | dsimp only
    | split

theorem arrangeMixedJson_sessions (g : Given) (st saved : State) (w shell : Window)
    (l : Floating.Layout) (raw : Bytes) (savedSame : saved.sessions = st.sessions) :
    (arrangeMixedJson g st saved w shell l raw).state.sessions = st.sessions := by
  unfold arrangeMixedJson
  simp only [Id.run, Pure.pure]
  repeat first
    | rfl
    | exact (stampFocus_sessions saved w _).trans savedSame
    | dsimp only
    | split

theorem arrangeMixedStep_sessions (g : Given) (st saved : State) (hook : String)
    (w shell : Window) (l : Floating.Layout) (choice : Cmd) (savedSame : saved.sessions = st.sessions) :
    (arrangeMixedStep g st saved hook w shell l choice).state.sessions = st.sessions := by
  unfold arrangeMixedStep
  simp only [Id.run, Pure.pure]
  repeat first
    | rfl
    | exact savedSame
    | exact arrangeMixedJson_sessions _ _ _ _ _ _ _ savedSame
    | dsimp only
    | split

theorem arrangeMixed_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (mode : LayoutSelection) (t : Find.FindState) (w : Window) (l : Floating.Layout) :
    (arrangeMixed g st inv cmd mode t w l).state.sessions = st.sessions := by
  unfold arrangeMixed
  let shell := if w.zoom.isSome then fixWindowStatus g st (mixedUnzoom w l) else mixedUnzoom w l
  have savedSess :
      (replaceWindow
        (match Formats.renderFloatingWindow (zoomContext g) st
            { creator := inv.client.bind (fun i => st.clients[i]?) } shell
            (shell.floating.getD l) false with
          | .text raw => setOption st (.window w.id) undoName (.string raw)
          | _ => st)
        shell).sessions = st.sessions := by
    cases Formats.renderFloatingWindow (zoomContext g) st
        { creator := inv.client.bind (fun i => st.clients[i]?) } shell
        (shell.floating.getD l) false <;> rfl
  cases arrangeMixedChoice mode st cmd t w with
  | none => exact savedSess
  | some choice => exact arrangeMixedStep_sessions g st _ _ w _ _ choice savedSess

theorem removeFromMixed_sessions {st next : State} {w : Window} {l : Floating.Layout} {id : Nat}
    {status : Int} {evs : List String} (ran : removeFromMixed st w l id status = some (next, evs)) :
    next.sessions = st.sessions := by
  unfold removeFromMixed at ran
  simp only [bind, Option.bind, pure] at ran
  cases h1 : removeFloatMetadata ((mixedUnzoom w l).floating.getD l) id with
  | none => simp [h1] at ran
  | some l' =>
    simp only [h1] at ran
    cases h2 : killFromWindow st w id with
    | none => simp [h2] at ran
    | some pair =>
      simp only [h2] at ran
      cases h3 : windowById pair.1 w.id with
      | none => simp [h3] at ran
      | some ch =>
        simp only [h3, Option.some.injEq, Prod.mk.injEq] at ran
        rw [← ran.1]
        exact killFromWindow_sessions h2

theorem zoomState_sessions (st : State) (metadata : Window → Option (List (Nat × Rect))) :
    (zoomState st metadata).sessions = st.sessions := rfl

theorem zoomResultState_sessions (g : Given) (plan : ZoomPlan) (st : State) (unfitted : Option Nat)
    {kept : List (Nat × Rect)} : (zoomResultState g plan st unfitted kept).sessions = st.sessions := rfl

theorem finish_sessions (st : State) (name : String) (step : Step) :
    (finish st name step).state.sessions = step.state.sessions ∨
    (finish st name step).state.sessions = st.sessions := by
  unfold finish
  split
  · exact Or.inr rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inl rfl

theorem finishZoomPlan_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (plan : ZoomPlan) (step : Step) :
    (finishZoomPlan g st inv cmd plan step).state.sessions = step.state.sessions ∨
    (finishZoomPlan g st inv cmd plan step).state.sessions = st.sessions := by
  unfold finishZoomPlan
  split
  · split
    · rcases finish_sessions st "break-pane" (message st (bytes "can't float a pane while window is zoomed")) with h | h <;>
        exact Or.inr h
    · exact Or.inr rfl
  · split
    · exact Or.inr rfl
    · split
      · exact Or.inl rfl
      · simp only [Id.run, Pure.pure]
        split
        · split
          · rcases printResult_sessions g st inv cmd _ _ with h | h
            · exact Or.inl (h.trans (zoomResultState_sessions ..))
            · exact Or.inr h
          · exact Or.inl (zoomResultState_sessions ..)
        · exact Or.inl (zoomResultState_sessions ..)

theorem decoratePaneStep_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (step : Step) :
    (decoratePaneStep g st inv cmd step).state.sessions = step.state.sessions ∨
    (decoratePaneStep g st inv cmd step).state.sessions = st.sessions := by
  unfold decoratePaneStep
  split
  · exact Or.inl rfl
  · exact finishZoomPlan_sessions ..

theorem completePaneStep_sessions (g : Given) (cmd : Command) (step : Step) :
    (completePaneStep g cmd step).state.sessions = step.state.sessions := rfl

theorem splitWindowIdx_name :
    ((Parse.table[(Parse.table.toList.map (·.name)).idxOf (bytes "split-window")]?).map Parse.Entry.name).getD [] =
      bytes "split-window" := by decide +kernel

theorem syntheticSplit_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    let synthetic := match cmd with
      | .mk _ line group flags args =>
        .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args
    ((runUnchecked g st inv synthetic).getD (silentError st)).state.sessions = st.sessions := by
  cases cmd with
  | mk _ line group flags args =>
    let synthetic : Command :=
      .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args
    have hName : entryName synthetic = bytes "split-window" := splitWindowIdx_name
    have hText : textOf (entryName synthetic) = "split-window" := by
      rw [hName]; decide +kernel
    have hExec : executor (textOf (entryName synthetic)) = some splitWindow := by
      rw [hText]; rfl
    have hNotZoom : isZoomToggle synthetic = false := by
      unfold isZoomToggle
      rw [hText]
      simp
    change ((runUnchecked g st inv synthetic).getD (silentError st)).state.sessions = st.sessions
    simp only [runUnchecked, hExec, Option.map_some, Option.getD_some, paneTransition,
      hNotZoom, Bool.false_eq_true, ite_false, completePaneStep_sessions]
    rcases decoratePaneStep_sessions g st inv synthetic _ with h | h
    · rw [h]
      rcases finish_sessions st _ _ with h2 | h2
      · rw [h2]; exact splitWindow_sessions _ _ _
      · exact h2
    · exact h

theorem killPaneForGroups_groups {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (before : GroupStateWF st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (safe : (dispose.isSome || st.sessions.any (·.group.isSome)) = true → Groups.SafeGroupedKill g st) :
    Groups.GroupsOK (killPaneForGroups dispose g st inv cmd).state ∧
    Groups.Synchronized (killPaneForGroups dispose g st inv cmd).state := by
  unfold killPaneForGroups
  by_cases hG : (dispose.isSome || st.sessions.any (·.group.isSome)) = true
  · simp only [hG, ite_true]
    have h := killPaneGrouped_preserves g inv cmd before (safe hG) (dispose := dispose) (contract := contract)
    exact ⟨h.2.1, h.2.2⟩
  · simp only [hG, Bool.false_eq_true, ite_false]
    have un : Ungrouped st := by
      intro s hs
      cases hg : s.group with
      | none => rfl
      | some v =>
        exfalso
        exact hG (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨s, hs, by simp [hg]⟩)))
    have unAfter := killPane_ungrouped g inv cmd un
    exact ⟨Groups.allUngrouped_groupsOK unAfter, Groups.allUngrouped_synchronized unAfter⟩

theorem breakPaneForGroups_groups {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (before : GroupStateWF st)
    (noSame : st.sessions.any (·.group.isSome) = true →
      ¬ ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ BreakSameGroup g st inv cmd))
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Groups.GroupsOK (breakPaneForGroups dispose g st inv cmd).state ∧
    Groups.Synchronized (breakPaneForGroups dispose g st inv cmd).state := by
  unfold breakPaneForGroups
  by_cases hG : (dispose.isSome || st.sessions.any (·.group.isSome)) = true
  · simp only [hG, ite_true]
    have h := breakPaneGrouped_preserves g inv cmd before (dispose := dispose) (contract := contract) (by
      intro bad
      obtain ⟨src, dst, w, s, d, _, _, _, _, found, _, same⟩ := bad.2
      obtain ⟨sid, _, lookup⟩ := Option.bind_eq_some_iff.mp found
      have mem := List.mem_of_find?_eq_some lookup
      have grouped : s.group.isSome = true := by
        cases h : s.group <;> simp_all [Sessions.sameGroup]
      exact noSame (List.any_eq_true.mpr ⟨s, mem, grouped⟩) bad)
    exact ⟨h.2.1, h.2.2⟩
  · simp only [hG, Bool.false_eq_true, ite_false]
    have un : Ungrouped st := by
      intro s hs
      cases hg : s.group with
      | none => rfl
      | some v =>
        exfalso
        exact hG (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨s, hs, by simp [hg]⟩)))
    have unAfter := breakPane_ungrouped g inv cmd un
    exact ⟨Groups.allUngrouped_groupsOK unAfter, Groups.allUngrouped_synchronized unAfter⟩

theorem transferPaneGrouped_groups {g : Given} {st : State} {cmd : Command} {t : Find.FindState}
    {src dst : Window} {source : Pane} {target : Nat} {after : Layout}
    (before : GroupStateWF st) (safe : Groups.SafeGroupedKill g st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Groups.GroupsOK (transferPaneGrouped g st cmd t src dst source target after dispose).state ∧
    Groups.Synchronized (transferPaneGrouped g st cmd t src dst source target after dispose).state := by
  unfold transferPaneGrouped
  simp only [Id.run, Pure.pure]
  by_cases plain : (src.id == dst.id || src.panes.length != 1) = true
  · simp only [plain, ite_true]
    have hNonempty : src.id = dst.id ∨ src.panes.length ≠ 1 := by simpa using plain
    exact transferPane_nonempty_groups g cmd t source target after before.2.1 before.2.2 hNonempty
  · simp only [plain, Bool.false_eq_true, ite_false]
    let base := clearPaneMark st source.id
    have wfBase : WellFormed base :=
      (clearPaneMark_preserves st source.id).wf before.1
    have baseSafe : Groups.SafeGroupedKill g base := clearPaneMark_safeGroupedKill source.id safe
    have selProp :
        let triple := if has cmd 'd' then (base, [], none) else
          match t.session >>= sessionById base with
          | none => (base, [], none)
          | some s =>
            match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
                (fun () => s.links.find? (·.window == dst.id)) with
            | none => (base, [], none)
            | some l =>
              let (next, evs) := Groups.selectSlot base s l.index
              (next, evs, some s.id)
        GroupStateWF triple.1 ∧ Groups.SafeGroupedKill g triple.1 := by
      dsimp only
      split
      · exact ⟨⟨wfBase, before.2.1, before.2.2⟩, baseSafe⟩
      · cases hS : t.session >>= sessionById base with
        | none => exact ⟨⟨wfBase, before.2.1, before.2.2⟩, baseSafe⟩
        | some s =>
          dsimp only
          have sMem : s ∈ base.sessions := by
            cases ts : t.session with
            | none => simp [ts] at hS
            | some sid => exact List.mem_of_find?_eq_some (by simpa [ts, sessionById] using hS)
          cases ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => exact ⟨⟨wfBase, before.2.1, before.2.2⟩, baseSafe⟩
          | some l =>
            have live := Groups.selectSlot_preserves_live (Groups.live_nil wfBase before.2.1) sMem l.index
            have sync := Groups.selectSlot_synchronized (st := base) before.2.2 sMem l.index
            have sf := selectSlot_safeGroupedKill l.index wfBase before.2.1 sMem baseSafe
            exact ⟨⟨live.1.close, live.2, sync⟩, sf⟩
    cases hSel : (if has cmd 'd' then (base, [], none) else
        match t.session >>= sessionById base with
        | none => (base, [], none)
        | some s =>
          match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => (base, [], none)
          | some l =>
            let (next, evs) := Groups.selectSlot base s l.index
            (next, evs, some s.id)) with
    | mk selected rest =>
      rcases rest with ⟨selectEvs, targetSid⟩
      rw [hSel] at selProp
      dsimp only at selProp ⊢
      have killedSpec := Groups.killWindowId_safe g selected src.id true
        (Groups.live_nil selProp.1.1 selProp.1.2.1) selProp.1.2.2 selProp.2 (dispose := dispose) (contract := contract)
      cases hKill : Groups.killWindowId g selected src.id true dispose with
      | error failed =>
        rw [hKill] at killedSpec
        have hAt := atomicOutside_groupStateWF before killedSpec
        exact ⟨hAt.2.1, hAt.2.2⟩
      | ok res =>
        rw [hKill] at killedSpec
        rcases res with ⟨killed, killEvs⟩
        dsimp only at killedSpec ⊢
        have kGood : Groups.GroupsOK killed ∧ Groups.Synchronized killed :=
          ⟨killedSpec.1.2, killedSpec.2.1⟩
        cases windowById killed src.id with
        | some _ => exact ⟨before.2.1, before.2.2⟩
        | none =>
          cases windowById killed dst.id with
          | none => exact ⟨before.2.1, before.2.2⟩
          | some liveDst =>
            cases st.options.panes.find? (·.id == source.id) with
            | none => exact ⟨before.2.1, before.2.2⟩
            | some saved =>
              have actSess (w : Window) :
                  (if transferKeepsFocus cmd dst source.id then (killed, w) else activate killed w source.id).1.sessions = killed.sessions := by
                split
                · rfl
                · exact activate_sessions _ _ _
              exact ⟨Groups.groupsOK_of_sessions (actSess _) kGood.1,
                Groups.synchronized_of_sessions (actSess _) kGood.2⟩

theorem transferPaneForGroups_groups {g : Given} {st : State} {cmd : Command} {t : Find.FindState}
    {src dst : Window} {source : Pane} {target : Nat} {after : Layout}
    (before : GroupStateWF st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (safe : (dispose.isSome || st.sessions.any (·.group.isSome)) = true → Groups.SafeGroupedKill g st) :
    Groups.GroupsOK (transferPaneForGroups g st cmd t src dst source target after dispose).state ∧
    Groups.Synchronized (transferPaneForGroups g st cmd t src dst source target after dispose).state := by
  unfold transferPaneForGroups
  by_cases hG : (dispose.isSome || st.sessions.any (·.group.isSome)) = true
  · simp only [hG, ite_true]
    exact transferPaneGrouped_groups before (safe hG) (dispose := dispose) (contract := contract)
  · simp only [hG, Bool.false_eq_true, ite_false]
    have un : Ungrouped st := by
      intro s hs
      cases hg : s.group with
      | none => rfl
      | some v =>
        exfalso
        exact hG (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨s, hs, by simp [hg]⟩)))
    have unAfter := transferPane_ungrouped g cmd t src dst source target after un
    exact ⟨Groups.allUngrouped_groupsOK unAfter, Groups.allUngrouped_synchronized unAfter⟩

theorem killMixed_forIn_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (ps : List Pane) (acc : State) (evs : List String)
    (hAcc : acc.sessions = st.sessions) :
    let res := Id.run (forIn (m := Id) ps (none, acc, evs) fun p s => do
      let next := s.2.1
      let events := s.2.2
      let passes ← if let some format := flag cmd 'f' then
        match g.expand next { inv with client := none } (paneTarget t p.id) format with
        | some value => pure (formatTrue value)
        | none => return ForInStep.done (some (outside st "kill-pane filter format"), next, events)
        else pure true
      if passes then
        let some old := windowById next w.id | return ForInStep.done (some (silentError st), next, events)
        let some layout := old.floating | return ForInStep.done (some (silentError st), next, events)
        let some (updated, notes) := removeFromMixed next old layout p.id
          (Formats.paneStatus (zoomContext g) next old)
          | return ForInStep.done (some (outside st "kill mixed layout"), next, events)
        pure (ForInStep.yield (none, updated, events ++ notes))
      else pure (ForInStep.yield (none, next, events)))
    (∀ step, res.1 = some step → step.state.sessions = st.sessions) ∧
      (res.1 = none → res.2.1.sessions = st.sessions) := by
  induction ps generalizing acc evs with
  | nil => exact ⟨(fun _ h => nomatch h), (fun _ => hAcc)⟩
  | cons p rest ih =>
    simp only [forIn, List.forIn', List.forIn'_cons, Id.run, Pure.pure, Bind.bind]
    cases hf : flag cmd 'f' with
    | none =>
      simp only [hf, ite_true]
      cases ho : windowById acc w.id with
      | none => simp only [ho]; exact ⟨(fun _ h => by cases h; rfl), (fun h => nomatch h)⟩
      | some old =>
        simp only [ho]
        cases hl : old.floating with
        | none => simp only [hl]; exact ⟨(fun _ h => by cases h; rfl), (fun h => nomatch h)⟩
        | some lay =>
          simp only [hl]
          cases hr : removeFromMixed acc old lay p.id
              (Formats.paneStatus (zoomContext g) acc old) with
          | none => simp only [hr]; exact ⟨(fun _ h => by cases h; rfl), (fun h => nomatch h)⟩
          | some pair =>
            simp only [hr]
            simpa only [forIn, List.forIn', Id.run, Pure.pure, Bind.bind, hf, ite_true] using
              ih pair.1 (evs ++ pair.2) ((removeFromMixed_sessions hr).trans hAcc)
    | some fmt =>
      simp only [hf]
      cases he : g.expand acc { inv with client := none } (paneTarget t p.id) fmt with
      | none => simp only [he]; exact ⟨(fun _ h => by cases h; rfl), (fun h => nomatch h)⟩
      | some val =>
        simp only [he]
        by_cases hp : formatTrue val = true
        · simp only [hp, ite_true]
          cases ho : windowById acc w.id with
          | none => simp only [ho]; exact ⟨(fun _ h => by cases h; rfl), (fun h => nomatch h)⟩
          | some old =>
            simp only [ho]
            cases hl : old.floating with
            | none => simp only [hl]; exact ⟨(fun _ h => by cases h; rfl), (fun h => nomatch h)⟩
            | some lay =>
              simp only [hl]
              cases hr : removeFromMixed acc old lay p.id
                  (Formats.paneStatus (zoomContext g) acc old) with
              | none => simp only [hr]; exact ⟨(fun _ h => by cases h; rfl), (fun h => nomatch h)⟩
              | some pair =>
                simp only [hr]
                simpa only [forIn, List.forIn', Id.run, Pure.pure, Bind.bind, hf] using
                  ih pair.1 (evs ++ pair.2) ((removeFromMixed_sessions hr).trans hAcc)
        · simp only [hp, Bool.false_eq_true, ite_false]
          simpa only [forIn, List.forIn', Id.run, Pure.pure, Bind.bind, hf] using ih acc evs hAcc

theorem killMixed_property {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {id : Nat} {dispose : Option Groups.Dispose}
    (P : State → Prop) (original : P st)
    (same : ∀ {next : State}, next.sessions = st.sessions → P next)
    (single : P (killPaneForGroups dispose g st inv cmd).state) :
    P (killMixed g st inv cmd t w id dispose).state := by
  suffices h : (fun step : Step => P step.state) (killMixed g st inv cmd t w id dispose) from h
  unfold killMixed
  dsimp only [Id.run, Pure.pure]
  split
  · exact original
  · split
    · exact single
    · have hLoop := killMixed_forIn_sessions g st inv cmd t w
        (if has cmd 'a' then w.panes.filter (·.id != id) else w.panes.filter (·.id == id))
        (killMixedStart g st cmd w.id) [] (killMixedStart_sessions ..)
      cases hRes : forIn (m := Id) (if has cmd 'a' then w.panes.filter (·.id != id) else w.panes.filter (·.id == id))
          (none, killMixedStart g st cmd w.id, []) (fun p s => do
            let next := s.2.1
            let events := s.2.2
            let passes ← if let some format := flag cmd 'f' then
              match g.expand next { inv with client := none } (paneTarget t p.id) format with
              | some value => pure (formatTrue value)
              | none => return ForInStep.done (some (outside st "kill-pane filter format"), next, events)
              else pure true
            if passes then
              let some old := windowById next w.id | return ForInStep.done (some (silentError st), next, events)
              let some layout := old.floating | return ForInStep.done (some (silentError st), next, events)
              let some (updated, notes) := removeFromMixed next old layout p.id
                (Formats.paneStatus (zoomContext g) next old)
                | return ForInStep.done (some (outside st "kill mixed layout"), next, events)
              pure (ForInStep.yield (none, updated, events ++ notes))
            else pure (ForInStep.yield (none, next, events))) with
      | mk ret rest =>
        rcases rest with ⟨next, evs⟩
        rw [hRes] at hLoop
        cases ret with
        | some early =>
          have hSess := hLoop.1 early rfl
          exact same hSess
        | none =>
          have hNext := hLoop.2 rfl
          have hFin : (if (has cmd 'a' == false && w.floating.any (·.overZoom.contains id)) && w.zoom.isSome then
              match windowById next w.id with
              | some changed =>
                match changed.floating with
                | some l =>
                  let zoomed := mixedZoom g next changed l (popZoomTarget changed l ((w.floating.bind (·.live)).map Prod.fst))
                  (replaceWindow next zoomed, zoomed.zoom.isSome)
                | none => (next, false)
              | none => (next, false)
            else (next, false)).1.sessions = st.sessions := by
            split
            · split
              · split <;> exact hNext
              · exact hNext
            · exact hNext
          exact same hFin

theorem killMixed_groups {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {id : Nat}
    (before : GroupStateWF st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (safe : (dispose.isSome || st.sessions.any (·.group.isSome)) = true → Groups.SafeGroupedKill g st) :
    Groups.GroupsOK (killMixed g st inv cmd t w id dispose).state ∧
    Groups.Synchronized (killMixed g st inv cmd t w id dispose).state := by
  apply killMixed_property (fun s => Groups.GroupsOK s ∧ Groups.Synchronized s) ⟨before.2.1, before.2.2⟩
  · intro _ sessions
    exact ⟨Groups.groupsOK_of_sessions sessions before.2.1, Groups.synchronized_of_sessions sessions before.2.2⟩
  · exact killPaneForGroups_groups before safe (dispose := dispose) (contract := contract)

theorem has_withoutFlags_ne (cmd : Command) (c : Char) (drop : List UInt8)
    (keep : !drop.contains (Parse.Args.ascii c) = true) :
    has (withoutFlags cmd drop) c = has cmd c := by
  cases cmd with
  | mk entry line group flags args =>
    have findEq : (flags.filter fun p => !drop.contains p.1).find? (fun p => p.1 == Parse.Args.ascii c) =
        flags.find? (fun p => p.1 == Parse.Args.ascii c) := by
      induction flags with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.filter_cons]
        by_cases hMatch : (hd.1 == Parse.Args.ascii c) = true
        · have hEq : hd.1 = Parse.Args.ascii c := beq_iff_eq.mp hMatch
          have hKeep : (!drop.contains hd.1) = true := hEq ▸ keep
          simp only [hKeep, ite_true, List.find?_cons, hMatch]
        · by_cases hDrop : (!drop.contains hd.1) = true
          · simp only [hDrop, ite_true, List.find?_cons, hMatch, ih]
          · simp only [hDrop, Bool.false_eq_true, ite_false, List.find?_cons, hMatch, ih]
    simp only [has, flagUse, withoutFlags, findEq]

theorem breakMixed_groups {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {w : Window} {l : Floating.Layout} {id : Nat}
    (before : GroupStateWF st)
    (noSame : st.sessions.any (·.group.isSome) = true →
      ¬ ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧
        BreakSameGroup g st inv (withoutFlags cmd [Parse.Args.ascii 'P'])))
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Groups.GroupsOK (breakMixed g st inv cmd w l id dispose).state ∧
    Groups.Synchronized (breakMixed g st inv cmd w l id dispose).state := by
  have noSameW : st.sessions.any (·.group.isSome) = true →
      ¬ ((has (withoutFlags cmd [Parse.Args.ascii 'P']) 'a' = true ∨
          has (withoutFlags cmd [Parse.Args.ascii 'P']) 'b' = true) ∧
        BreakSameGroup g st inv (withoutFlags cmd [Parse.Args.ascii 'P'])) := by
    rw [has_withoutFlags_ne cmd 'a' _ (by decide +kernel),
      has_withoutFlags_ne cmd 'b' _ (by decide +kernel)]
    exact noSame
  suffices h : (fun step : Step => Groups.GroupsOK step.state ∧ Groups.Synchronized step.state)
      (breakMixed g st inv cmd w l id dispose) from h
  unfold breakMixed
  dsimp only [Id.run, Pure.pure]
  split
  · exact ⟨before.2.1, before.2.2⟩
  · have hRes := breakPaneForGroups_groups (g := g) (inv := inv)
      (cmd := withoutFlags cmd [Parse.Args.ascii 'P']) before noSameW (dispose := dispose) (contract := contract)
    have hPrintedSess (step : Step) :
        (withTarget g st inv cmd 't' .window { windowIndex := true } fun target =>
          match target.session.bind (sessionById step.state), paneById step.state id with
          | some session, some (owner, _) =>
            match session.links.find? (·.window == owner.id) with
            | some link => printResult g st inv cmd (linkTarget session link id) step
            | none => step
          | _, _ => step).state.sessions = step.state.sessions ∨
        (withTarget g st inv cmd 't' .window { windowIndex := true } fun target =>
          match target.session.bind (sessionById step.state), paneById step.state id with
          | some session, some (owner, _) =>
            match session.links.find? (·.window == owner.id) with
            | some link => printResult g st inv cmd (linkTarget session link id) step
            | none => step
          | _, _ => step).state.sessions = st.sessions := by
      simp only [withTarget]
      split
      · split
        · split
          · exact printResult_sessions g st inv cmd _ step
          · exact Or.inl rfl
        · exact Or.inl rfl
      · unfold failedTarget
        split <;> exact Or.inr rfl
      · exact Or.inr rfl
    have hPrinted (step : Step)
        (hStep : Groups.GroupsOK step.state ∧ Groups.Synchronized step.state) :
        Groups.GroupsOK (withTarget g st inv cmd 't' .window { windowIndex := true } fun target =>
          match target.session.bind (sessionById step.state), paneById step.state id with
          | some session, some (owner, _) =>
            match session.links.find? (·.window == owner.id) with
            | some link => printResult g st inv cmd (linkTarget session link id) step
            | none => step
          | _, _ => step).state ∧
        Groups.Synchronized (withTarget g st inv cmd 't' .window { windowIndex := true } fun target =>
          match target.session.bind (sessionById step.state), paneById step.state id with
          | some session, some (owner, _) =>
            match session.links.find? (·.window == owner.id) with
            | some link => printResult g st inv cmd (linkTarget session link id) step
            | none => step
          | _, _ => step).state := by
      rcases hPrintedSess step with h | h
      · exact ⟨Groups.groupsOK_of_sessions h hStep.1, Groups.synchronized_of_sessions h hStep.2⟩
      · exact ⟨Groups.groupsOK_of_sessions h before.2.1, Groups.synchronized_of_sessions h before.2.2⟩
    split
    · refine unzoomMixedBreakError_property _ _ _ _ _ _ _
        (fun s => Groups.GroupsOK s ∧ Groups.Synchronized s) hRes ?_
      exact ⟨Groups.groupsOK_of_sessions (unzoomMixedAt_sessions ..) hRes.1,
        Groups.synchronized_of_sessions (unzoomMixedAt_sessions ..) hRes.2⟩
    · split
      · exact hPrinted _ hRes
      · split
        · next changed _ =>
          split
          · next created _ =>
            split
            · next layout _ =>
              let res0 := breakPaneForGroups dispose g st inv (withoutFlags cmd [Parse.Args.ascii 'P'])
              let root := Cell.pane id l.width l.height
              let final := replaceWindow (updateFloatingWindow res0.state (unzoom changed)
                (layout.fixStatus (Formats.paneStatus (zoomContext g) st w)))
                { created with layout := { created.layout with root } }
              exact hPrinted { res0 with state := final, events := leaveZoomEvents g st w ++ res0.events } hRes
            · exact ⟨before.2.1, before.2.2⟩
          · exact hRes
        · exact hRes

theorem mixedUnzoom_valid (w : Window) (l : Floating.Layout) (v : w.Valid) :
    (mixedUnzoom w l).Valid := by
  unfold mixedUnzoom
  split
  · exact v
  · exact ⟨v.layoutHasPane, v.paneOrder, v.paneCells, v.activePane, v.lastPanes⟩

theorem mixedUnzoom_id (w : Window) (l : Floating.Layout) : (mixedUnzoom w l).id = w.id := by
  unfold mixedUnzoom
  split <;> rfl

theorem mixedUnzoom_panes (w : Window) (l : Floating.Layout) : (mixedUnzoom w l).panes = w.panes := by
  unfold mixedUnzoom
  split <;> rfl

theorem replaceWindow_unzoom_wellFormed {st : State} {w changed : Window}
    (wf : WellFormed st) (mem : w ∈ st.windows)
    (idEq : changed.id = w.id) (panesEq : changed.panes = w.panes) (val : changed.Valid) :
    WellFormed (replaceWindow st changed) := by
  apply replaceWindow_samePanes_wellFormed (w := changed) wf val
  intro old prior key
  have same : old = w := same_of_mem_nodup_map wf.windowIds prior mem (key.trans idEq)
  subst old
  rw [panesEq]

theorem joinMixed_groups {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {src dst : Window} {p : Pane} {id : Nat}
    (before : GroupStateWF st) (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (safe : (dispose.isSome || st.sessions.any (·.group.isSome)) = true → Groups.SafeGroupedKill g st) :
    Groups.GroupsOK (joinMixed g st inv cmd t src dst p id dispose).state ∧
    Groups.Synchronized (joinMixed g st inv cmd t src dst p id dispose).state := by
  let dest := floatLayoutOf g st dst
  let origin := floatLayoutOf g st src
  let same := src.id == dst.id
  let dstPlain := if dst.floating.isSome then mixedUnzoom dst dest else unzoom dst
  let srcPlain := if same then dstPlain else if src.floating.isSome then mixedUnzoom src origin else unzoom src
  let unz1 := replaceWindow st dstPlain
  let unzoomed := if same then unz1 else replaceWindow unz1 srcPlain
  have dstId : dstPlain.id = dst.id := by
    dsimp only [dstPlain]; split
    · exact mixedUnzoom_id dst dest
    · rfl
  have dstPanes : dstPlain.panes = dst.panes := by
    dsimp only [dstPlain]; split
    · exact mixedUnzoom_panes dst dest
    · rfl
  have dstVal : dstPlain.Valid := by
    dsimp only [dstPlain]; split
    · exact mixedUnzoom_valid dst dest (before.1.windowsValid dst dm)
    · have v := before.1.windowsValid dst dm
      exact ⟨v.layoutHasPane, v.paneOrder, v.paneCells, v.activePane, v.lastPanes⟩
  have wf1 : WellFormed unz1 := replaceWindow_unzoom_wellFormed before.1 dm dstId dstPanes dstVal
  have srcIn1 : src.id ≠ dst.id → src ∈ unz1.windows := by
    intro ne
    exact List.mem_map.mpr ⟨src, sm, by simp [dstId, ne]⟩
  have unzWF : WellFormed unzoomed := by
    dsimp only [unzoomed]
    by_cases hs : same = true
    · simp only [hs, ite_true]; exact wf1
    · simp only [hs, Bool.false_eq_true, ite_false]
      have ne : src.id ≠ dst.id := fun h => hs (beq_iff_eq.mpr h)
      have srcId : srcPlain.id = src.id := by
        dsimp only [srcPlain]; simp only [hs, Bool.false_eq_true, ite_false]
        split
        · exact mixedUnzoom_id src origin
        · rfl
      have srcPanes : srcPlain.panes = src.panes := by
        dsimp only [srcPlain]; simp only [hs, Bool.false_eq_true, ite_false]
        split
        · exact mixedUnzoom_panes src origin
        · rfl
      have srcVal : srcPlain.Valid := by
        dsimp only [srcPlain]; simp only [hs, Bool.false_eq_true, ite_false]
        split
        · exact mixedUnzoom_valid src origin (before.1.windowsValid src sm)
        · have v := before.1.windowsValid src sm
          exact ⟨v.layoutHasPane, v.paneOrder, v.paneCells, v.activePane, v.lastPanes⟩
      exact replaceWindow_unzoom_wellFormed wf1 (srcIn1 ne) srcId srcPanes srcVal
  have unzSess : unzoomed.sessions = st.sessions := by
    dsimp only [unzoomed, unz1]; split <;> rfl
  have unzOpts : unzoomed.options = st.options := by
    dsimp only [unzoomed, unz1]; split <;> rfl
  have srcMemUnz : srcPlain ∈ unzoomed.windows := by
    dsimp only [unzoomed, srcPlain]
    by_cases hs : same = true
    · simp only [hs, ite_true]
      exact List.mem_map.mpr ⟨dst, dm, by simp [dstId]⟩
    · simp only [hs, Bool.false_eq_true, ite_false]
      have ne : src.id ≠ dst.id := fun h => hs (beq_iff_eq.mpr h)
      have srcId : (if src.floating.isSome then mixedUnzoom src origin else unzoom src).id = src.id := by
        split
        · exact mixedUnzoom_id src origin
        · rfl
      exact List.mem_map.mpr ⟨src, srcIn1 ne, by simp [srcId]⟩
  have unzGood : GroupStateWF unzoomed :=
    ⟨unzWF, Groups.groupsOK_of_sessions unzSess before.2.1,
      Groups.synchronized_of_sessions unzSess before.2.2⟩
  have unzSafe : (dispose.isSome || unzoomed.sessions.any (·.group.isSome)) = true → Groups.SafeGroupedKill g unzoomed := by
    intro hG
    rw [unzSess] at hG
    have s0 := safe hG
    unfold Groups.SafeGroupedKill Sessions.AutomaticRenumberOff Sessions.DistinctSessionWindows
      Groups.SameGroupBaseIndex Sessions.baseIndex Sessions.optionNumber at s0 ⊢
    rw [unzSess, unzOpts]
    exact s0
  unfold joinMixed
  by_cases hM : (origin.modal == some p.id || dest.modal == some id) = true
  · simp only [dest, origin, hM, ite_true, Id.run, Pure.pure]
    exact ⟨before.2.1, before.2.2⟩
  · simp only [dest, origin, hM, Bool.false_eq_true, ite_false]
    let dest1 := dstPlain.floating.getD dest
    let origin1 := srcPlain.floating.getD origin
    by_cases hEq : (p.id == id) = true
    · simp only [hEq, ite_true]
      by_cases hFl : dest1.root.isFloat id = true
      · simp only [dest1, dstPlain, same, dest, hFl, ite_true, Id.run, Pure.pure]
        have hRet := retileFloating_sessions g unzoomed cmd dstPlain dest1 id
        rw [unzSess] at hRet
        exact ⟨Groups.groupsOK_of_sessions hRet before.2.1, Groups.synchronized_of_sessions hRet before.2.2⟩
      · simp only [dest1, dstPlain, same, dest, hFl, Bool.false_eq_true, ite_false, Id.run, Pure.pure]
        exact ⟨Groups.groupsOK_of_sessions unzSess before.2.1, Groups.synchronized_of_sessions unzSess before.2.2⟩
    · simp only [hEq, Bool.false_eq_true, ite_false]
      by_cases hFl : dest1.root.isFloat id = true
      · simp only [dest1, dstPlain, same, dest, hFl, ite_true, Id.run, Pure.pure]
        exact ⟨Groups.groupsOK_of_sessions unzSess before.2.1, Groups.synchronized_of_sessions unzSess before.2.2⟩
      · simp only [dest1, dstPlain, same, dest, hFl, Bool.false_eq_true, ite_false]
        · cases hP : splitSize g unzoomed inv cmd t (mixedSplitReference cmd dest1
              (((dest1.root.lookup id).map (fun (r, _) => Floating.dimension r (axis cmd))).getD 0)) with
          | none =>
            simp only [unzoomed, unz1, srcPlain, dstPlain, same, dest1, dest, origin, hP, Id.run, Pure.pure]
            exact ⟨before.2.1, before.2.2⟩
          | some parsed =>
            simp only [unzoomed, unz1, srcPlain, dstPlain, same, dest1, dest, origin, hP]
            cases parsed with
            | error err =>
              simp only [Id.run, Pure.pure]
              exact ⟨Groups.groupsOK_of_sessions unzSess before.2.1, Groups.synchronized_of_sessions unzSess before.2.2⟩
            | ok size =>
              by_cases hsb : (!scrollbarExtraReady g unzoomed dstPlain id) = true
              · simp only [unzoomed, unz1, srcPlain, origin, dest1, dstPlain, same, dest, hsb, ite_true, Id.run, Pure.pure]
                exact ⟨before.2.1, before.2.2⟩
              simp only [unzoomed, unz1, srcPlain, origin, dest1, dstPlain, same, dest, hsb, Bool.false_eq_true, ite_false]
              cases hRoot : reserveMixedTile g unzoomed dstPlain cmd dest1.root id st.nextPane size with
              | none =>
                simp only [unzoomed, unz1, srcPlain, origin, dest1, dstPlain, same, dest, hRoot, Id.run, Pure.pure]
                exact ⟨Groups.groupsOK_of_sessions unzSess before.2.1, Groups.synchronized_of_sessions unzSess before.2.2⟩
              | some root =>
                simp only [unzoomed, unz1, srcPlain, origin, dest1, dstPlain, same, dest, hRoot]
                let backed := addFloatingSlot dstPlain st.nextPane
                  (Layout.insertPane id st.nextPane (has cmd 'b') dstPlain.layout.paneIds)
                let res := transferPaneForGroups g unzoomed cmd t srcPlain dstPlain p id backed dispose
                have hTr : Groups.GroupsOK res.state ∧ Groups.Synchronized res.state :=
                  transferPaneForGroups_groups unzGood unzSafe (dispose := dispose) (contract := contract)
                by_cases hBad : (res.status != .ok) = true
                · simp only [res, backed, unzoomed, unz1, srcPlain, dstPlain, same, dest, origin, hBad, ite_true, Id.run, Pure.pure]
                  exact hTr
                · simp only [res, backed, unzoomed, unz1, srcPlain, dstPlain, same, dest, origin, hBad, Bool.false_eq_true, ite_false]
                  cases hTgt : windowById res.state dst.id with
                  | none =>
                    simp only [res, backed, unzoomed, unz1, srcPlain, dstPlain, same, dest, origin, hTgt, Id.run, Pure.pure]
                    exact ⟨before.2.1, before.2.2⟩
                  | some target =>
                    simp only [res, backed, unzoomed, unz1, srcPlain, dstPlain, same, dest, origin, hTgt]
                    cases hD2 : (if same then removeFloatMetadata { dest1 with root } p.id else some { dest1 with root }) with
                    | none =>
                      simp only [same, dest1, dstPlain, dest, hD2, Id.run, Pure.pure]
                      exact ⟨before.2.1, before.2.2⟩
                    | some d2 =>
                      simp only [same, dest1, dstPlain, dest, hD2, Id.run, Pure.pure]
                      have postSess (base : State) :
                          (if (src.id == dst.id) = true then base else
                            match windowById base src.id, removeFloatMetadata origin1 p.id with
                            | some changed, some l => updateFloatingWindow base (unzoom changed)
                                ((manualRefitMixed g base changed l).fixStatus
                                  (Formats.paneStatus (zoomContext g) base changed))
                            | _, _ => base).sessions = base.sessions := by
                        split
                        · rfl
                        · split <;> rfl
                      exact ⟨Groups.groupsOK_of_sessions (postSess _) hTr.1,
                        Groups.synchronized_of_sessions (postSess _) hTr.2⟩

theorem safeGroupedKill_floatingTargetGiven (g : Given) (st : State) (cmd : Command) :
    Groups.SafeGroupedKill (floatingTargetGiven g st cmd) st ↔ Groups.SafeGroupedKill g st :=
  Iff.rfl

theorem zoomTarget_window_mem {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {key : Char} {kind : Find.FindType} {flags : Find.Flags} {t : Find.FindState} {w : Window}
    (found : zoomTarget g st inv cmd key kind flags = some (t, w)) :
    w ∈ st.windows := by
  unfold zoomTarget at found
  simp only [bind, Option.bind, Pure.pure] at found
  cases hr : resolveTarget g st inv (flag cmd key) kind flags with
  | fatal => simp [hr] at found
  | failed _ _ _ => simp [hr] at found
  | found t0 =>
    simp only [hr] at found
    cases hw : targetWindow st t0 with
    | none => simp [hw] at found
    | some w0 =>
      simp only [hw, Option.some.injEq, Prod.mk.injEq] at found
      rw [← found.2]
      unfold targetWindow at hw
      cases tw : t0.window with
      | none => simp [tw] at hw
      | some wid =>
        simp only [tw, Option.bind_some] at hw
        exact List.mem_of_find?_eq_some hw

theorem safeGroupedKill_paneRunArgs (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    Groups.SafeGroupedKill (paneRunArgs g st inv cmd).1 st ↔ Groups.SafeGroupedKill g st := by
  unfold paneRunArgs zoomArguments
  split
  · exact Iff.rfl
  · split
    · exact Iff.rfl
    · split <;> exact Iff.rfl

def FloatingBreakSameGroup (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  st.windows.any (·.floating.isSome) = true ∧
  st.sessions.any (·.group.isSome) = true ∧
  textOf (entryName cmd) = "break-pane" ∧
  (has cmd 'a' = true ∨ has cmd 'b' = true) ∧
  BreakSameGroup (floatingTargetGiven g st cmd) st inv (withoutFlags cmd [Parse.Args.ascii 'P'])

theorem floatTransition_window_groups {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (before : GroupStateWF st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (safeKill : textOf (entryName cmd) = "kill-pane" →
      (dispose.isSome || st.sessions.any (·.group.isSome)) = true → Groups.SafeGroupedKill (floatingTargetGiven g st cmd) st)
    (ran : (let name := textOf (entryName cmd)
            let given := floatingTargetGiven g st cmd
            let id := t.pane.getD w.focus.active
            if name == "split-window" then
              some (if l.root.isFloat id then floatCreate given st inv cmd t w id true
                else mixedTileCreate given st inv cmd t w l id)
            else if name == "resize-pane" then
              if has cmd 'T' || has cmd 'M' then none
              else if has cmd 'Z' then
                if w.zoom.isSome then
                  let changed := fixWindowStatus given st (mixedUnzoom w l)
                  some { success (replaceWindow st changed) with
                    events := viewportEvents given st w changed ++ [bytes "after-resize-pane"] }
                else if w.panes.length ≤ 1 then some (success st ["after-resize-pane"])
                else
                  let keepFocus := l.modal.any (· != id) ||
                    (l.overZoom.contains w.focus.active && l.root.isFloat w.focus.active)
                  let selected := if keepFocus then success st else selectId st t w id false
                  let next := (windowById selected.state w.id).getD w
                  let changed := mixedZoom given selected.state next l id st.keptRects
                  some { success (replaceWindow selected.state changed) with
                    events := selected.events ++ viewportEvents given st next changed ++ [bytes "after-resize-pane"] }
              else if w.zoom.isSome && Formats.paneIsFloating w id then
                some (resizeOverZoomFloating given st cmd w l id)
              else some (if l.root.isFloat id then resizeFloating given st cmd w l id
                else resizeMixedTile given st cmd w l id)
            else if name == "move-pane" && !has cmd 'M' && floatMoveFlags.any (has cmd) then
              some (withTarget given st inv cmd 's' .pane { defaultMarked := true } fun _ =>
                moveFloating given st inv cmd t w l id)
            else if name == "kill-pane" then some (killMixed given st inv cmd t w id dispose)
            else if name == "rotate-window" then some (rotateMixed given st inv cmd w l)
            else if name == "resize-window" then some (resizeMixedWindow given st cmd w l t.session)
            else if name == "select-layout" then some (arrangeMixed given st inv cmd .select t w l)
            else if name == "next-layout" then some (arrangeMixed given st inv cmd .next t w l)
            else if name == "previous-layout" then some (arrangeMixed given st inv cmd .previous t w l)
            else if name == "select-pane" || name == "last-pane" then
              some (floatEditSelect given st inv cmd w l (name == "select-pane"))
            else none) = some step) :
    Groups.GroupsOK step.state ∧ Groups.Synchronized step.state := by
  dsimp only at ran
  split at ran
  · injection ran with ran; rw [← ran]
    have hSess : (if l.root.isFloat (t.pane.getD w.focus.active) then
        floatCreate (floatingTargetGiven g st cmd) st inv cmd t w (t.pane.getD w.focus.active) true
      else mixedTileCreate (floatingTargetGiven g st cmd) st inv cmd t w l (t.pane.getD w.focus.active)).state.sessions = st.sessions := by
      split
      · exact floatCreate_sessions ..
      · exact mixedTileCreate_sessions ..
    exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
  · split at ran
    · split at ran
      · cases ran
      · split at ran
        · split at ran
          · injection ran with ran; rw [← ran]; exact ⟨before.2.1, before.2.2⟩
          · split at ran
            · injection ran with ran; rw [← ran]; exact ⟨before.2.1, before.2.2⟩
            · injection ran with ran; rw [← ran]
              have hSel : (if (l.modal.any (· != t.pane.getD w.focus.active) ||
                  (l.overZoom.contains w.focus.active && l.root.isFloat w.focus.active)) = true then
                  success st else selectId st t w (t.pane.getD w.focus.active) false).state.sessions = st.sessions := by
                split
                · rfl
                · exact selectId_sessions t false
              exact ⟨Groups.groupsOK_of_sessions hSel before.2.1, Groups.synchronized_of_sessions hSel before.2.2⟩
        · split at ran
          · injection ran with ran; rw [← ran]
            have sessions := resizeOverZoomFloating_sessions (floatingTargetGiven g st cmd) st cmd w l
              (t.pane.getD w.focus.active)
            exact ⟨Groups.groupsOK_of_sessions sessions before.2.1,
              Groups.synchronized_of_sessions sessions before.2.2⟩
          · injection ran with ran; rw [← ran]
            have hSess : (if l.root.isFloat (t.pane.getD w.focus.active) then
                resizeFloating (floatingTargetGiven g st cmd) st cmd w l (t.pane.getD w.focus.active)
              else resizeMixedTile (floatingTargetGiven g st cmd) st cmd w l (t.pane.getD w.focus.active)).state.sessions = st.sessions := by
              split
              · exact resizeFloating_sessions ..
              · exact resizeMixedTile_sessions ..
            exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
    · split at ran
      · injection ran with ran; rw [← ran]
        have hSess : (withTarget (floatingTargetGiven g st cmd) st inv cmd 's' .pane { defaultMarked := true } fun _ =>
            moveFloating (floatingTargetGiven g st cmd) st inv cmd t w l (t.pane.getD w.focus.active)).state.sessions = st.sessions := by
          simp only [withTarget]
          split
          · exact moveFloating_sessions ..
          · unfold failedTarget; split <;> rfl
          · rfl
        exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
      · split at ran
        · next hKP =>
          injection ran with ran; rw [← ran]
          exact killMixed_groups before (safeKill (beq_iff_eq.mp hKP)) (dispose := dispose) (contract := contract)
        · split at ran
          · injection ran with ran; rw [← ran]
            have hSess := rotateMixed_sessions (floatingTargetGiven g st cmd) st inv cmd w l
            exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
          · split at ran
            · injection ran with ran; rw [← ran]
              have hSess := resizeMixedWindow_sessions (floatingTargetGiven g st cmd) st cmd w l t.session
              exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
            · split at ran
              · injection ran with ran; rw [← ran]
                have hSess := arrangeMixed_sessions (floatingTargetGiven g st cmd) st inv cmd .select t w l
                exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
              · split at ran
                · injection ran with ran; rw [← ran]
                  have hSess := arrangeMixed_sessions (floatingTargetGiven g st cmd) st inv cmd .next t w l
                  exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
                · split at ran
                  · injection ran with ran; rw [← ran]
                    have hSess := arrangeMixed_sessions (floatingTargetGiven g st cmd) st inv cmd .previous t w l
                    exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
                  · split at ran
                    · injection ran with ran; rw [← ran]
                      have hSess := floatEditSelect_sessions (floatingTargetGiven g st cmd) st inv cmd w l
                        (textOf (entryName cmd) == "select-pane")
                      exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
                    · cases ran

theorem newPaneBody_sessions (given : Given) (st : State) (inv : Invocation) (cmd : Command) :
    (withWindow given st inv cmd .pane fun t w =>
      match t.pane with
      | none => silentError st
      | some id =>
        if has cmd 'L' then
          if has cmd 'O' then message st (bytes "modal pane must be floating")
          else if w.floating.any (fun l => l.root.isFloat id) then
            message st (bytes "can't split a floating pane")
          else if let some l := w.floating then mixedTileCreate given st inv cmd t w l id
          else if w.zoom.isSome || has cmd 'Z' then
            let synthetic := match cmd with
              | .mk _ line group flags args =>
                .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args
            (runUnchecked given st inv synthetic).getD (silentError st)
          else splitWindow given st inv cmd
        else floatCreate given st inv cmd t w id false).state.sessions = st.sessions := by
  have hSyn := syntheticSplit_sessions given st inv cmd
  simp only [withWindow, withTarget]
  cases hr : resolveTarget given st inv (flag cmd 't') .pane {} with
  | fatal => simp only [hr]; rfl
  | failed _ _ _ => simp only [hr]; unfold failedTarget; split <;> rfl
  | found t =>
    simp only [hr]
    cases hw : targetWindow st t with
    | none => simp only [hw]; rfl
    | some w =>
      simp only [hw]
      cases hp : t.pane with
      | none => simp only [hp]; rfl
      | some id =>
        simp only [hp]
        by_cases hL : has cmd 'L' = true
        · simp only [hL, ite_true]
          by_cases hO : has cmd 'O' = true
          · simp only [hO, ite_true]; rfl
          · simp only [hO, Bool.false_eq_true, ite_false]
            by_cases hF : w.floating.any (fun l => l.root.isFloat id) = true
            · simp only [hF, ite_true]; rfl
            · simp only [hF, Bool.false_eq_true, ite_false]
              cases hfl : w.floating with
              | some l => simp only [hfl]; exact mixedTileCreate_sessions ..
              | none =>
                simp only [hfl]
                by_cases hZ : (w.zoom.isSome || has cmd 'Z') = true
                · simp only [hZ, ite_true]
                  exact hSyn
                · simp only [hZ, Bool.false_eq_true, ite_false]
                  exact splitWindow_sessions ..
        · simp only [hL, Bool.false_eq_true, ite_false]
          exact floatCreate_sessions ..

theorem floatTransition_groups {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} (before : GroupStateWF st)
    (ordinary : ¬ GroupedExceptional g st inv cmd)
    (noBreak : ¬ FloatingBreakSameGroup g st inv cmd)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (safeDispose : dispose.isSome = true →
      (textOf (entryName cmd) = "kill-pane" ∨
        textOf (entryName cmd) = "join-pane" ∨ textOf (entryName cmd) = "move-pane") →
      Groups.SafeGroupedKill g st := by simp)
    (ran : floatTransition g st inv cmd dispose = some step) :
    Groups.GroupsOK step.state ∧ Groups.Synchronized step.state := by
  let given := floatingTargetGiven g st cmd
  have safeOf (hName : textOf (entryName cmd) = "kill-pane" ∨
      textOf (entryName cmd) = "join-pane" ∨ textOf (entryName cmd) = "move-pane") :
      (dispose.isSome || st.sessions.any (·.group.isSome)) = true → Groups.SafeGroupedKill given st := by
    intro enabled
    rw [safeGroupedKill_floatingTargetGiven]
    rcases Bool.or_eq_true_iff.mp enabled with active | hG
    · exact safeDispose active hName
    · apply Classical.byContradiction
      intro notSafe
      apply ordinary
      change GroupedExceptionalRaw (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2
      unfold GroupedExceptionalRaw
      apply Or.inr
      refine ⟨hG, Or.inl ⟨?_, ?_⟩⟩
      · rw [paneRunArgs_entryName]
        exact hName
      · rw [safeGroupedKill_paneRunArgs]
        exact notSafe
  unfold floatTransition at ran
  by_cases hNew : (textOf (entryName cmd) == "new-pane") = true
  · simp only [hNew, ite_true, Pure.pure, Option.some.injEq] at ran
    rw [← ran]
    have hSess := newPaneBody_sessions given st inv cmd
    exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
  · simp only [hNew, Bool.false_eq_true, ite_false] at ran
    by_cases hBrk : (textOf (entryName cmd) == "break-pane") = true
    · simp only [hBrk, ite_true] at ran
      by_cases hW : has cmd 'W' = true
      · simp only [hW, ite_true, Pure.pure, Option.some.injEq] at ran
        rw [← ran]
        have hSess := convertToFloat_sessions given st inv cmd
        exact ⟨Groups.groupsOK_of_sessions hSess before.2.1, Groups.synchronized_of_sessions hSess before.2.2⟩
      · simp only [hW, Bool.false_eq_true, ite_false, bind, Option.bind, Pure.pure] at ran
        cases hz : zoomTarget given st inv cmd 's' .pane with
        | none => rw [hz] at ran; cases ran
        | some pair =>
          rw [hz] at ran
          dsimp only at ran
          cases hl : pair.2.floating with
          | none => rw [hl] at ran; cases ran
          | some l =>
            rw [hl] at ran
            dsimp only at ran
            cases hp : pair.1.pane with
            | none => rw [hp] at ran; cases ran
            | some id =>
              rw [hp] at ran
              injection ran with ran
              rw [← ran]
              have hasFl : st.windows.any (·.floating.isSome) = true :=
                List.any_eq_true.mpr ⟨pair.2, zoomTarget_window_mem hz, by simp [hl]⟩
              apply breakMixed_groups before (dispose := dispose) (contract := contract)
              intro hG bad
              exact noBreak ⟨hasFl, hG, beq_iff_eq.mp hBrk, bad.1, bad.2⟩
    · simp only [hBrk, Bool.false_eq_true, ite_false] at ran
      by_cases hOut : (!["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
          "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
          "previous-layout"].contains (textOf (entryName cmd))) = true
      · simp only [hOut, ite_true] at ran
        cases ran
      · simp only [hOut, Bool.false_eq_true, ite_false, bind, Option.bind, Pure.pure] at ran
        cases hz : zoomTarget given st inv cmd 't' _ with
        | none => rw [hz] at ran; cases ran
        | some tpair =>
          rcases tpair with ⟨t, w⟩
          rw [hz] at ran
          dsimp only at ran
          have wm : w ∈ st.windows := zoomTarget_window_mem hz
          by_cases hTrans : (textOf (entryName cmd) == "swap-pane" || textOf (entryName cmd) == "join-pane" ||
              (textOf (entryName cmd) == "move-pane" && !has cmd 'M' && !floatMoveFlags.any (has cmd))) = true
          · simp only [hTrans, ite_true] at ran
            cases hsz : zoomTarget given st inv cmd 's' .pane { defaultMarked := true } with
            | none => rw [hsz] at ran; cases ran
            | some spair =>
              rcases spair with ⟨source, src⟩
              rw [hsz] at ran
              dsimp only at ran
              have sm : src ∈ st.windows := zoomTarget_window_mem hsz
              cases hsp : source.pane with
              | none => rw [hsp] at ran; cases ran
              | some sp =>
                rw [hsp] at ran
                dsimp only at ran
                cases hp : paneIn src sp with
                | none => rw [hp] at ran; cases ran
                | some pane =>
                  rw [hp] at ran
                  dsimp only at ran
                  by_cases hNone : (src.floating.isNone && w.floating.isNone) = true
                  · simp only [hNone, ite_true] at ran; cases ran
                  · simp only [hNone, Bool.false_eq_true, ite_false] at ran
                    by_cases hSwap : (textOf (entryName cmd) == "swap-pane") = true
                    · simp only [hSwap, ite_true] at ran
                      cases ht : paneIn w (t.pane.getD w.focus.active) with
                      | none => rw [ht] at ran; cases ran
                      | some target =>
                        rw [ht] at ran
                        injection ran with ran
                        rw [← ran]
                        have hSess := swapMixed_sessions given st cmd src w pane target
                        exact ⟨Groups.groupsOK_of_sessions hSess before.2.1,
                          Groups.synchronized_of_sessions hSess before.2.2⟩
                    · simp only [hSwap, Bool.false_eq_true, ite_false] at ran
                      injection ran with ran
                      rw [← ran]
                      have hName : textOf (entryName cmd) = "join-pane" ∨ textOf (entryName cmd) = "move-pane" := by
                        rcases Bool.or_eq_true_iff.mp hTrans with h1 | h2
                        · rcases Bool.or_eq_true_iff.mp h1 with hS | hJ
                          · exact (hSwap hS).elim
                          · exact Or.inl (beq_iff_eq.mp hJ)
                        · exact Or.inr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h2).1).1)
                      exact joinMixed_groups before sm wm (safeOf (Or.inr hName)) (dispose := dispose) (contract := contract)
          · simp only [hTrans, Bool.false_eq_true, ite_false] at ran
            by_cases hJson : (textOf (entryName cmd) == "select-layout" && w.floating.isNone &&
                (positionals cmd).head?.any LayoutV2.isJsonBytes) = true
            · simp only [hJson, ite_true] at ran
              cases hHead : (positionals cmd).head? with
              | none => rw [hHead] at ran; cases ran
              | some raw =>
                rw [hHead] at ran
                dsimp only at ran
                cases hRead : LayoutV2.read raw with
                | error _ => rw [hRead] at ran; cases ran
                | ok parsed =>
                  rw [hRead] at ran
                  by_cases hZ : parsed.leaves.any (·.zindex.isSome) = true
                  · simp only [hZ, ite_true] at ran
                    injection ran with ran
                    rw [← ran]
                    have hSess := arrangeMixed_sessions given st inv cmd .select t w (floatLayoutOf given st w)
                    exact ⟨Groups.groupsOK_of_sessions hSess before.2.1,
                      Groups.synchronized_of_sessions hSess before.2.2⟩
                  · simp only [hZ, Bool.false_eq_true, ite_false] at ran; cases ran
            · simp only [hJson, Bool.false_eq_true, ite_false] at ran
              cases hl : w.floating with
              | none => rw [hl] at ran; cases ran
              | some l =>
                rw [hl] at ran
                dsimp only at ran
                exact floatTransition_window_groups before (dispose := dispose) (contract := contract) (fun h => safeOf (Or.inl h)) ran

theorem runFloatingUnchecked_groups {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} (before : GroupStateWF st)
    (ordinary : ¬ GroupedExceptional g st inv cmd)
    (noBreak : ¬ FloatingBreakSameGroup g st inv cmd)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (safeDispose : dispose.isSome = true →
      (textOf (entryName cmd) = "kill-pane" ∨
        textOf (entryName cmd) = "join-pane" ∨ textOf (entryName cmd) = "move-pane") →
      Groups.SafeGroupedKill g st := by simp)
    (ran : runFloatingUnchecked g st inv cmd dispose = some step) :
    Groups.GroupsOK step.state ∧ Groups.Synchronized step.state := by
  unfold runFloatingUnchecked at ran
  obtain ⟨raw, hTrans, rfl⟩ := Option.map_eq_some_iff.mp ran
  have hRaw := floatTransition_groups before ordinary noBreak (dispose := dispose) (contract := contract) (safeDispose := safeDispose) hTrans
  unfold finishFloating
  split
  · exact hRaw
  · rcases finish_sessions st _ raw with h | h
    · exact ⟨Groups.groupsOK_of_sessions h hRaw.1, Groups.synchronized_of_sessions h hRaw.2⟩
    · exact ⟨Groups.groupsOK_of_sessions h before.2.1, Groups.synchronized_of_sessions h before.2.2⟩

theorem floatTransition_direct_some (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (direct : entryName cmd = bytes "new-pane" ∨ (entryName cmd = bytes "break-pane" ∧ has cmd 'W' = true)) :
    (runFloatingUnchecked g st inv cmd).isSome = true := by
  unfold runFloatingUnchecked floatTransition
  rcases direct with hNew | ⟨hBrk, hW⟩
  · have hT : textOf (entryName cmd) = "new-pane" := by rw [hNew]; decide +kernel
    simp [hT]
  · have hT : textOf (entryName cmd) = "break-pane" := by rw [hBrk]; decide +kernel
    simp [hT, hW]

end Tmuxspec.Server.Panes
