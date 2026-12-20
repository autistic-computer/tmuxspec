import Tmuxspec.Server.ExecRawSessionIdentity
import Tmuxspec.Server.PanesWfUngrouped

namespace Tmuxspec.Server.Exec.RawClientFrame

open Panes

set_option maxHeartbeats 800000

theorem withTarget_keeps {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {key : Char} {kind : Find.FindType} {flags : Find.Flags} {next : Find.FindState → Step}
    (found : ∀ target, StepKeeps st (next target)) :
    StepKeeps st (withTarget g st inv cmd key kind flags next) :=
  withTarget_prop (P := Keeps st) (Keeps.refl _) found

theorem withWindow_keeps {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {kind : Find.FindType} {next : Find.FindState → Window → Step}
    (found : ∀ target w, StepKeeps st (next target w)) :
    StepKeeps st (withWindow g st inv cmd kind next) :=
  withWindow_prop (P := Keeps st) (Keeps.refl _) (fun t w _ => found t w)

theorem activate_keeps (st : State) (w : Window) (id : Nat) : Keeps st (activate st w id).1 := by
  unfold activate
  split <;> exact Keeps.refl _

theorem stampFocus_keeps (st : State) (before after : Window) :
    Keeps st (stampFocus st before after).1 := by
  unfold stampFocus
  split <;> exact Keeps.refl _

theorem chooseActivation_keeps (st : State) (w : Window) (id : Nat) (keep : Bool) :
    Keeps st (if keep then (st, w) else activate st w id).1 := by
  cases keep
  · exact activate_keeps _ _ _
  · exact Keeps.refl _

theorem selectId_keeps (st : State) (t : Find.FindState) (w : Window) (id : Nat) (hook clear : Bool) :
    StepKeeps st (selectId st t w id hook clear) := by
  unfold selectId
  split
  · exact Keeps.refl _
  · exact activate_keeps _ _ _

theorem inputControl_keeps (st : State) (w : Window) (cmd : Command) (id : Nat)
    {step : Step} (ran : inputControl st w cmd id = some step) : StepKeeps st step := by
  unfold inputControl at ran
  split at ran
  · cases ran; exact Keeps.refl st
  · contradiction

theorem lastSelection_keeps (st : State) (cmd : Command) (t : Find.FindState) (w : Window) :
    StepKeeps st (lastSelection st cmd t w) := by
  unfold lastSelection
  split
  · exact Keeps.refl _
  · rename_i id _
    cases input : inputControl st w cmd id with
    | none => exact selectId_keeps _ _ _ _ _ _
    | some step => exact inputControl_keeps _ _ _ _ input

theorem optionEdit_keeps {α : Type} (st : State) (value : Option α) (edit : α → State)
    (valid : ∀ v, Keeps st (edit v)) : Keeps st (value.elim st edit) := by
  cases value
  · exact Keeps.refl _
  · exact valid _

theorem splitStyleOptions_keeps (st : State) (cmd : Command) (id : Nat) :
    Keeps st (splitStyleOptions st cmd id) := by
  unfold splitStyleOptions
  let styled := (flag cmd 's').elim st (assignStyle st id)
  let active := (flag cmd 'S').elim styled (setString styled (.pane id) "pane-active-border-style")
  let border := (flag cmd 'R').elim active (setString active (.pane id) "pane-border-style")
  let lined := (flag cmd 'B').elim border (fun v => (splitBorder border id v).getD border)
  let remain := if has cmd 'k' || has cmd 'm' then setNumber lined (.pane id) "remain-on-exit" 3 else lined
  have first : Keeps st styled := optionEdit_keeps _ _ _ (fun _ => Keeps.refl _)
  have second : Keeps styled active := optionEdit_keeps _ _ _ (fun _ => Keeps.refl _)
  have third : Keeps active border := optionEdit_keeps _ _ _ (fun _ => Keeps.refl _)
  have fourth : Keeps border lined := by
    apply optionEdit_keeps
    intro value
    unfold splitBorder
    try dsimp only
    split <;> exact Keeps.refl _
  have fifth : Keeps lined remain := by
    unfold remain
    split <;> exact Keeps.refl _
  exact (first.trans (second.trans (third.trans (fourth.trans fifth)))).trans
    (optionEdit_keeps _ _ _ (fun _ => Keeps.refl _))

theorem panePrint_keeps {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {target : Find.FindState} {step : Step} (h : StepKeeps st step) :
    StepKeeps st (Panes.printResult g st inv cmd target step) :=
  printResult_effect (Keeps.refl st) h

theorem setCurrent_keeps {st : State} {step : Step} (h : StepKeeps st step) (detached : Bool)
    (target : Find.FindState) :
    StepKeeps st (setCurrent step detached target) := by
  change Keeps st (setCurrent step detached target).state
  rw [setCurrent_state]
  exact h

theorem splitWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (splitWindow g st inv cmd) := by
  apply withWindow_keeps
  intro t w
  by_cases stdin : has cmd 'I' = true
  · rw [ite_eq_left stdin]
    exact Keeps.refl st
  rw [ite_eq_right stdin]
  by_cases waiting : has cmd 'W' = true
  · rw [ite_eq_left waiting]
    exact Keeps.refl st
  rw [ite_eq_right waiting]
  by_cases environment : (splitSpawnRequest g st inv cmd t).isNone = true
  · rw [ite_eq_left environment]
    exact Keeps.refl st
  rw [ite_eq_right environment]
  let args := positionals cmd
  let empty := has cmd 'E' || args == [[]]
  by_cases badArgs : (empty && !args.isEmpty && args != [[]]) = true
  · rw [ite_eq_left badArgs]
    exact Keeps.refl st
  rw [ite_eq_right badArgs]
  by_cases badBorder : ((flag cmd 'B').any (fun v => (splitBorder st st.nextPane v).isNone)) = true
  · rw [ite_eq_left badBorder]
    exact Keeps.refl st
  rw [ite_eq_right badBorder]
  cases t.pane with
  | none => exact Keeps.refl st
  | some target =>
    dsimp only
    cases splitSize g st inv cmd t (splitReference g st w cmd target) with
    | none => exact Keeps.refl st
    | some sized =>
      dsimp only
      cases sized with
      | error => exact Keeps.refl st
      | ok size =>
        dsimp only
        by_cases noSb : (!scrollbarExtraReady g st w target) = true
        · rw [ite_eq_left noSb]
          exact Keeps.refl st
        rw [ite_eq_right noSb]
        by_cases noSpace : (!splitHasSpace g st w cmd target) = true
        · rw [ite_eq_left noSpace]
          exact Keeps.refl st
        rw [ite_eq_right noSpace]
        dsimp only [freshPane]
        let allocation := { w.layout with next := st.nextPane, paneOrder := some w.layout.paneIds }
        cases allocation.exec (splitCommand cmd target size) (scrollbarExtra g st w) with
        | undefined => exact Keeps.refl st
        | noop => exact Keeps.refl st
        | done after =>
          let argv := splitArgv g st t args
          let raw := if empty then ({ id := st.nextPane } : Pane) else paneWithProcess g st.nextPane
          let pane := { raw with
            startCommand := (Parse.bytes " ").intercalate (argv.map Parse.escape)
            startPath := splitRequestedPath g st inv cmd t }
          let layout := splitGeometry g.deferWindowSizes after (scrollbarExtra g st w)
          let rebuilt := withSplitLayout w layout pane
            (w.focus.step allocation (splitCommand cmd target size) (has cmd 'd') layout) cmd target
          have kept := stampFocus_keeps (freshPane st).2 w rebuilt
          cases stamped : stampFocus (freshPane st).2 w rebuilt with
          | mk next changed =>
            rw [stamped] at kept
            dsimp only [Id.run, Pure.pure]
            change stampFocus (freshPane st).2 w
              (withSplitLayout w layout pane
                (w.focus.step allocation (splitCommand cmd target size) (has cmd 'd') layout) cmd target) =
                (next, changed) at stamped
            dsimp only [allocation, layout, argv, args, empty, raw, pane, freshPane] at stamped
            rw [stamped]
            dsimp only
            let updated := replaceWindow { next with options := Options.addPane next.options st.nextPane w.id } changed
            have installed : Keeps st updated := kept
            have styled := installed.trans (splitStyleOptions_keeps updated cmd st.nextPane)
            repeat' first
              | exact Keeps.refl st
              | (apply panePrint_keeps; apply setCurrent_keeps; exact styled)
              | split

theorem lastPane_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (lastPane g st inv cmd) := by
  apply withWindow_keeps
  intro t w
  exact lastSelection_keeps _ _ _ _

private theorem changeMark_keeps (st : State) (cmd : Command) (t : Find.FindState) (id : Nat) :
    StepKeeps st (changeMark st cmd t id) := by
  unfold changeMark
  repeat' first | exact Keeps.refl st | dsimp only | split

theorem selectPane_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (selectPane g st inv cmd) := by
  apply withWindow_keeps
  intro t w
  simp only [Id.run, Pure.pure, Id.instMonad]
  split
  · exact lastSelection_keeps _ _ _ _
  split
  · rename_i id _
    split
    · exact changeMark_keeps _ _ _ _
    · let styled := (flag cmd 'P').elim st (assignStyle st id)
      have ready : Keeps st styled := optionEdit_keeps _ _ _ (fun _ => Keeps.refl _)
      repeat' first
        | exact ready
        | exact Keeps.refl st
        | exact ready.trans (selectId_keeps _ _ _ _ _ _)
        | (rename_i raw picked; exact ready.trans (inputControl_keeps _ _ _ _ picked))
        | split
  · exact Keeps.refl _

theorem rotateWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (rotateWindow g st inv cmd) := by
  apply withWindow_keeps
  intro t w
  exact stampFocus_keeps _ _ _

private theorem resizeWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (Panes.resizeWindow g st inv cmd) := by
  apply withWindow_keeps
  intro t w
  simp only [Id.run, Pure.pure, Id.instMonad]
  repeat' first | exact Keeps.refl st | split

private theorem resizePane_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (resizePane g st inv cmd) := by
  apply withWindow_keeps
  intro t w
  simp only [Id.run, Pure.pure, Id.instMonad]
  split
  · exact Keeps.refl _
  split
  · exact Keeps.refl _
  split
  · rename_i pane _
    split
    · exact Keeps.refl _
    simp only [Bind.bind, Id.instMonad]
    generalize hLoop : (forIn (paneResizeArguments g st w cmd pane)
      _ _ : Id (Option Step × State × Layout)) = loop
    let Valid := fun (b : Option Step × State × Layout) =>
      (∀ r, b.1 = some r → StepKeeps st r) ∧ Keeps st b.2.1
    have effect : Valid loop := by
      rw [← hLoop]
      apply forIn_keeps (P := Valid)
      · exact ⟨by simp, Keeps.refl _⟩
      · intro arg _ b hb
        rcases arg with err | command
        · refine ⟨?_, hb.2⟩
          intro r hr
          cases hr
          exact hb.2
        · exact ⟨by simp, Keeps.refl _⟩
    cases h : loop.1 with
    | none => exact effect.2
    | some raw => exact effect.1 raw h
  · exact Keeps.refl _

private theorem arrangeJson_keeps {st saved : State} (ready : Keeps st saved) (w : Window) (before : Layout)
    (raw hook : String) (border : Option Bool) (extra : Nat → Option Nat) :
    StepKeeps st (arrangeJson st saved w before raw hook border extra) := by
  unfold arrangeJson
  split
  · split
    · exact Keeps.refl _
    · exact ready.trans (stampFocus_keeps _ _ _)
  all_goals exact Keeps.refl _

private theorem arrangeLayout_keeps (mode : LayoutSelection) (g : Given) (st : State)
    (inv : Invocation) (cmd : Command) : StepKeeps st (arrangeLayout mode g st inv cmd) := by
  apply withWindow_keeps
  intro t w
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | exact arrangeJson_keeps (saved := saveLayoutFor g st inv w) (Keeps.refl st) _ _ _ _ _ _ | split

theorem killFromWindow_keeps {st : State} {w : Window} {id : Nat} {pair : State × List String}
    (ran : killFromWindow st w id = some pair) : Keeps st pair.1 := by
  unfold killFromWindow at ran
  obtain ⟨after, _, made⟩ := Option.bind_eq_some_iff.mp ran
  have same := Option.some.inj made
  rw [← same]
  exact Keeps.refl st

private theorem killOthers_keeps (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (w : Window) (keep : Nat) (filter : Option Bytes) : StepKeeps st (Panes.killOthers g st inv target w keep filter) := by
  unfold Panes.killOthers
  simp only [Id.run, Bind.bind, Pure.pure]
  generalize loopEq : (forIn w.panes _ _ : Id (Option Step × State × List String)) = loop
  let Valid := fun (b : Option Step × State × List String) =>
    (∀ r, b.1 = some r → StepKeeps st r) ∧ Keeps st b.2.1
  have valid : Valid loop := by
    rw [← loopEq]
    apply forIn_keeps (P := Valid)
    · exact ⟨by simp, Keeps.refl _⟩
    · intro pane _ b frame
      rcases b with ⟨result, mid, events⟩
      dsimp only [Valid] at frame
      try dsimp only
      have keepGoing : Valid (none, mid, events) := ⟨by simp, frame.2⟩
      have early (step : Step) (h : StepKeeps st step) :
          Valid (some step, mid, events) := ⟨fun _ eq => Option.some.inj eq ▸ h, frame.2⟩
      have remove (current : Window) :
          (match killFromWindow mid current pane.id with
           | none => Valid (some (Panes.outside st "kill layout"), mid, events)
           | some (next, added) => Valid (none, next, events ++ added)) := by
        cases cut : killFromWindow mid current pane.id with
        | none => exact early _ (Keeps.refl _)
        | some result =>
          obtain ⟨next, added⟩ := result
          exact ⟨by simp, frame.2.trans (killFromWindow_keeps (pair := (next, added)) cut)⟩
      by_cases pass : (pane.id != keep) = true
      · rw [ite_eq_left pass]
        cases f : filter with
        | none =>
          try dsimp only
          rw [ite_eq_left trivial]
          cases cur : windowById mid w.id with
          | none => exact early _ frame.2
          | some win =>
            try dsimp only
            cases cut : killFromWindow mid win pane.id with
            | none => exact early _ (Keeps.refl _)
            | some result => simpa only [cut] using remove win
        | some format =>
          try dsimp only
          cases expanded : g.expand mid { inv with client := none } (paneTarget target pane.id) format with
          | none => exact early _ (Keeps.refl _)
          | some value =>
            try dsimp only
            by_cases yes : formatTrue value = true
            · rw [ite_eq_left yes]
              cases cur : windowById mid w.id with
              | none => exact early _ frame.2
              | some win =>
                try dsimp only
                cases cut : killFromWindow mid win pane.id with
                | none => exact early _ (Keeps.refl _)
                | some result => simpa only [cut] using remove win
            · rw [ite_eq_right yes]
              exact keepGoing
      · rw [ite_eq_right pass]
        exact keepGoing
  cases done : loop.1 with
  | none => exact valid.2
  | some step => exact valid.1 step done

theorem reconcileLinks_keeps (st : State) (sessions : List Session) :
    Keeps st (Panes.reconcileLinks st sessions) := by
  refine ⟨?_, Nat.le_refl _⟩
  suffices same : (Panes.reconcileLinks st sessions).clients.map Client.created = st.clients.map Client.created by
    rw [same]
    exact .refl _
  unfold Panes.reconcileLinks
  dsimp only
  rw [List.map_map]
  apply List.map_congr_left
  intro client _
  dsimp only [Function.comp_def]
  split <;> rfl

theorem destroyWindow_keeps (g : Given) (st : State) (w : Window) :
    Keeps st (Panes.destroyWindow g st w) :=
  reconcileLinks_keeps _ _

private theorem killPane_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (killPane g st inv cmd) := by
  apply withWindow_keeps
  intro t w
  repeat' first
    | exact Keeps.refl st
    | exact killOthers_keeps _ _ _ _ _ _ _
    | exact destroyWindow_keeps _ _ _
    | (rename_i next events cut; exact killFromWindow_keeps cut)
    | split

theorem killPaneGrouped_keeps (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose)
    (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (killPaneGrouped dispose g st inv cmd) := by
  apply withWindow_keeps
  intro t w
  repeat' first
    | exact Keeps.refl st
    | exact killOthers_keeps _ _ _ _ _ _ _
    | (rename_i failed ran; apply atomicOutside_keeps; simpa only [ran, Sessions.Outcomes] using
        groupKillWindowId_keeps g st w.id true dispose safe)
    | (rename_i next events ran; simpa only [ran, Sessions.Outcomes] using
        groupKillWindowId_keeps g st w.id true dispose safe)
    | (rename_i next events cut; exact killFromWindow_keeps cut)
    | split

theorem applySwap_keeps (st : State) (src dst : Window) (source target : Pane) (detached : Bool) :
    StepKeeps st (applySwap st src dst source target detached) := by
  unfold applySwap
  by_cases samePane : (source.id == target.id) = true
  · simp only [samePane, ite_true]
    exact Keeps.refl st
  · simp only [samePane, ite_false]
    by_cases sameWindow : (src.id == dst.id) = true
    · simp only [sameWindow, ite_true]
      let before := { src.layout with paneOrder := some src.layout.paneIds }
      let after := match before.exec (.swap source.id target.id) with | .done l => l | _ => before
      let swapped := withSwappedLayout src after source target
      let detach := swapDetachedFor src detached
      let start := if !detach || swapped.focus.active == source.id then
          let (next, row) := activate st swapped target.id
          (next, row, if row.focus.active == src.focus.active then [] else ["window-pane-changed"])
        else (st, swapped, [])
      have prepared : Keeps st start.1 := by
        unfold start
        split
        · exact activate_keeps st swapped target.id
        · exact Keeps.refl st
      change Keeps st (match start with
        | (mid, row, first) =>
          let (final, row, second) := if detach && row.focus.active == target.id then
            let (next, row) := activate mid row source.id
            (next, row, ["window-pane-changed"])
            else (mid, row, [])
          success (replaceWindow final row) (first ++ second ++ ["window-layout-changed"])).state
      cases ready : start with
      | mk mid rest =>
        obtain ⟨row, events⟩ := rest
        rw [ready] at prepared
        dsimp only
        split
        · exact prepared.trans (activate_keeps mid row source.id)
        · exact prepared
    · simp only [sameWindow, ite_false]
      let left := exchangeLayoutPane src source target
      let right := exchangeLayoutPane dst target source
      let mid := if !(swapDetachedFor left detached) || left.focus.active == source.id then
        activate st left target.id else (st, left)
      have first : Keeps st mid.1 := by
        unfold mid
        split
        · exact activate_keeps _ _ _
        · exact Keeps.refl _
      have second : Keeps mid.1 (if !(swapDetachedFor right detached) || right.focus.active == target.id then
          activate mid.1 right source.id else (mid.1, right)).1 := by
        split
        · exact activate_keeps _ _ _
        · exact Keeps.refl _
      exact first.trans second

private theorem swapPane_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (swapPane g st inv cmd) := by
  apply withTarget_keeps
  intro source
  apply withWindow_keeps
  intro t w
  split
  · exact Keeps.refl _
  · dsimp only
    split
    · exact Keeps.refl _
    · exact applySwap_keeps _ _ _ _ _ _

private theorem synchronizeGroup_keeps (st : State) (s : Session) :
    Keeps st (synchronizeGroup st s) := by
  unfold synchronizeGroup
  split
  · exact Keeps.refl _
  · exact reconcileLinks_keeps _ _

private theorem detachPaneLink_keeps (st : State) (s : Session) (index : Nat) :
    Keeps st (Panes.detachLink st s index) := by
  unfold Panes.detachLink
  split
  · exact synchronizeGroup_keeps _ _
  · exact reconcileLinks_keeps _ _

private theorem breakIndex_keeps (st : State) (s : Session) (source target : Find.FindState) (cmd : Command)
    {out : State × Session × Nat × Int}
    (ran : breakIndex st s source target cmd = some out) : Keeps st out.1 := by
  unfold breakIndex at ran
  split at ran
  · dsimp only at ran
    let anchor := (target.link.map Find.LinkRef.index).getD s.current
    let index := if has cmd 'b' then anchor else anchor + 1
    by_cases over : (decide (Int.ofNat anchor ≥ intMax) ||
        decide (Int.ofNat (firstFree s.links index) ≥ intMax)) = true
    · simp only [index, anchor, over, ite_true] at ran
      contradiction
    · simp only [index, anchor, over, ite_false] at ran
      have same := Option.some.inj ran
      rw [← same]
      exact Keeps.refl st
  · have same := Option.some.inj ran
    rw [← same]
    exact Keeps.refl st

private theorem breakIndexGrouped_keeps (st : State) (s : Session) (source target : Find.FindState) (cmd : Command)
    {out : State × Session × Nat × Option Nat}
    (ran : breakIndexGrouped st s source target cmd = some out) : Keeps st out.1 := by
  unfold breakIndexGrouped at ran
  split at ran
  · obtain ⟨⟨mid, row, index, key⟩, shuffled, made⟩ := Option.bind_eq_some_iff.mp ran
    have same := Option.some.inj made
    rw [← same]
    exact shuffleLinks_keeps _ _ _ _ (out := (mid, row, index, key)) shuffled
  · cases ran; exact Keeps.refl st

private theorem renamedBreakWindow_keeps (st : State) (w : Window) (name : Option Bytes) :
    Keeps st (match name with
      | none => st
      | some name => setNumber (replaceWindow st { w with name }) (.window w.id) "automatic-rename" 0) := by
  cases name <;> exact Keeps.refl _

private theorem selectBreakSlot_keeps (st : State) (sid index : Nat) (detached : Bool) :
    Keeps st (if detached then (st, []) else
      match sessionById st sid with
      | some live => Groups.selectSlot st live index
      | none => (st, [])).1 := by
  split
  · exact Keeps.refl _
  · split
    · exact selectSlot_keeps _ _ _
    · exact Keeps.refl _

private theorem breakExisting_keeps (g : Given) {original st : State} (earlier : Keeps original st)
    (inv : Invocation) (cmd : Command) (src dst : Session) (sourceIndex index : Nat)
    (w : Window) (p : Pane) (name : Option Bytes) :
    StepKeeps original (breakExisting g original st inv cmd src dst sourceIndex index w p name) := by
  unfold breakExisting
  simp only [Id.run, Pure.pure]
  split
  · exact earlier
  split
  · exact earlier
  · split
    · split
      · exact earlier
      · let destination := attachLink dst ⟨index, w.id⟩ (has cmd 'd')
        let synced := relinkPaneMark (synchronizeGroup st destination) src.id destination.id sourceIndex index
        have attached : Keeps original synced := earlier.trans (synchronizeGroup_keeps st destination)
        have renamed := attached.trans (renamedBreakWindow_keeps synced w name)
        let titled := match name with
          | none => synced
          | some n => setNumber (replaceWindow synced { w with name := n }) (.window w.id) "automatic-rename" 0
        have detached := renamed.trans
          (detachPaneLink_keeps titled ((sessionById titled src.id).getD src) sourceIndex)
        split
        · split
          · exact panePrint_keeps detached
          · exact detached
        · exact detached
    · exact earlier

private theorem breakNew_keeps (g : Given) {original st : State} (earlier : Keeps original st)
    (inv : Invocation) (cmd : Command) (dst : Session) (index : Nat)
    (w : Window) (p : Pane) (name : Option Bytes) :
    StepKeeps original (breakNew g original st inv cmd dst index w p name) := by
  unfold breakNew
  simp only [Id.run, Pure.pure]
  split
  · exact earlier
  · split
    · next remaining _ =>
      apply panePrint_keeps
      apply setCurrent_keeps
      let windows := insertWindow (replaceWindow (clearPaneMark (freshWindow st).2 p.id) remaining)
        { id := st.nextWindow, name := breakName p name,
          layout := { Layout.init w.layout.root.sx w.layout.root.sy with
            root := .pane p.id w.layout.root.sx w.layout.root.sy, next := st.nextPane },
          panes := [p], focus := ⟨p.id, []⟩ }
      let options := Options.reparentPane (Options.addWindow windows.options st.nextWindow) p.id st.nextWindow
      let styled := if name.isSome then setNumber { windows with options }
        (.window st.nextWindow) "automatic-rename" 0 else { windows with options }
      have styledKeeps : Keeps original styled := by unfold styled; split <;> exact earlier
      exact styledKeeps.trans (synchronizeGroup_keeps _ _)
    · exact Keeps.refl _

private theorem breakPane_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (breakPane g st inv cmd) := by
  apply withTarget_keeps
  intro source
  apply withTarget_keeps
  intro target
  simp only [Id.run, Pure.pure]
  split
  · exact Keeps.refl _
  · split
    next w _ =>
      split
      next p _ =>
        split
        next src _ =>
          split
          next dst _ =>
            split
            · exact Keeps.refl _
            · split
              next mid shifted old requested chosen =>
                have ready := breakIndex_keeps _ _ _ _ _ chosen
                split
                · exact breakExisting_keeps g ready inv cmd src shifted old _ w p _
                · exact breakNew_keeps g ready inv cmd shifted _ w p _
              next => exact Keeps.refl _
          next => exact Keeps.refl _
        next => exact Keeps.refl _
      next => exact Keeps.refl _
    next => exact Keeps.refl _

private theorem breakExistingGrouped_keeps (g : Given) {original st : State} (earlier : Keeps original st)
    (inv : Invocation) (cmd : Command) (src dst : Session) (sourceIndex index : Nat)
    (w : Window) (p : Pane) (name : Option Bytes)
    (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    StepKeeps original (breakExistingGrouped g original st inv cmd src dst sourceIndex index w p name dispose) := by
  unfold breakExistingGrouped
  simp only [Id.run, Pure.pure]
  split
  · exact earlier
  split
  · exact earlier
  · split
    · split
      · exact Keeps.refl _
      · let destination := Sessions.insertLink dst ⟨index, w.id⟩
        let synced := relinkPaneMark (Groups.syncFrom (replaceSession st destination) destination.id).1
          src.id destination.id sourceIndex index
        have attached : Keeps original synced := earlier.trans (syncFrom_keeps (replaceSession st destination) destination.id)
        have selected := attached.trans (selectBreakSlot_keeps synced destination.id index (has cmd 'd'))
        have renamed := selected.trans (renamedBreakWindow_keeps _ w name)
        split
        · rename_i srcLive _
          split
          · rename_i sourceLink _
            have keeps := commandKeeps_trans renamed (detachLink_keeps _ srcLive sourceLink none dispose safe)
            split
            · rename_i failed ran
              apply atomicOutside_keeps
              exact commandKeeps_error keeps ran
            · rename_i next events ran
              have final : Keeps original next :=
                commandKeeps_ok (state := Prod.fst) keeps ran
              repeat' first | exact Keeps.refl original | exact panePrint_keeps final | split
          · exact Keeps.refl _
        · exact Keeps.refl _
    · exact Keeps.refl _

private theorem breakNewGrouped_keeps (g : Given) {original st : State} (earlier : Keeps original st)
    (inv : Invocation) (cmd : Command) (dst : Session) (index : Nat)
    (w : Window) (p : Pane) (name : Option Bytes) :
    StepKeeps original (breakNewGrouped g original st inv cmd dst index w p name) := by
  unfold breakNewGrouped
  simp only [Id.run, Pure.pure]
  split
  · exact earlier
  · split
    · next remaining _ =>
      apply panePrint_keeps
      apply setCurrent_keeps
      let windows := insertWindow (replaceWindow (clearPaneMark (freshWindow st).2 p.id) remaining)
        { id := st.nextWindow, name := breakName p name,
          layout := { Layout.init w.layout.root.sx w.layout.root.sy with
            root := .pane p.id w.layout.root.sx w.layout.root.sy, next := st.nextPane },
          panes := [p], focus := ⟨p.id, []⟩ }
      let options := Options.reparentPane (Options.addWindow windows.options st.nextWindow) p.id st.nextWindow
      let styled := if name.isSome then setNumber { windows with options }
        (.window st.nextWindow) "automatic-rename" 0 else { windows with options }
      have styledKeeps : Keeps original styled := by unfold styled; split <;> exact earlier
      let linked := replaceSession styled (Sessions.insertLink dst ⟨index, st.nextWindow⟩)
      have synced := styledKeeps.trans (syncFrom_keeps linked dst.id)
      exact synced.trans (selectBreakSlot_keeps _ dst.id index (has cmd 'd'))
    · exact Keeps.refl _

theorem breakPaneGrouped_keeps (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose)
    (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (breakPaneGrouped dispose g st inv cmd) := by
  apply withTarget_keeps
  intro source
  apply withTarget_keeps
  intro target
  simp only [Id.run, Pure.pure]
  split
  · exact Keeps.refl _
  · split
    next w _ =>
      split
      next p _ =>
        split
        next src _ =>
          split
          next dst _ =>
            split
            · exact Keeps.refl _
            · split
              next mid shifted old requested chosen =>
                have ready := breakIndexGrouped_keeps _ _ _ _ _ chosen
                split
                next index _ =>
                  split
                  · exact breakExistingGrouped_keeps g ready inv cmd src shifted old index w p _ dispose safe
                  · exact breakNewGrouped_keeps g ready inv cmd shifted index w p _
                next => exact ready
              next => exact Keeps.refl _
          next => exact Keeps.refl _
        next => exact Keeps.refl _
      next => exact Keeps.refl _
    next => exact Keeps.refl _

private theorem keeps_ite {P : Prop} [Decidable P] {st : State} {a b : Step}
    (ha : StepKeeps st a) (hb : StepKeeps st b) : StepKeeps st (if P then a else b) := by
  by_cases h : P <;> simp only [h, ite_true, ite_false] <;> assumption

theorem transferPane_keeps (g : Given) (st : State) (cmd : Command) (t : Find.FindState)
    (src dst : Window) (source : Pane) (target : Nat) (after : Layout) :
    StepKeeps st (transferPane g st cmd t src dst source target after) := by
  unfold transferPane
  dsimp only [Id.run, Pure.pure]
  split
  · rename_i layout _
    let layout := { layout with next := dst.layout.next }
    let w := transferLayoutPane dst (manualRefit g st dst layout) source target (has cmd 'b')
    let active := if transferKeepsFocus cmd dst source.id then (st, w) else activate st w source.id
    let replaced := replaceWindow (if src.id == dst.id then active.1 else clearPaneMark active.1 source.id) active.2
    have chosen : Keeps st active.1 := chooseActivation_keeps _ _ _ _
    have edited : Keeps st replaced := by unfold replaced; split <;> exact chosen
    have baseKeeps (remOpt : Option Window) :
        let core := if src.id == dst.id then replaced else
          match remOpt with
          | none => destroyWindow g replaced { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
          | some old => replaceWindow replaced old
        Keeps st { core with options := Options.reparentPane core.options source.id dst.id } := by
      split
      · exact edited
      · cases remOpt with
        | none => exact edited.trans (destroyWindow_keeps _ _ _)
        | some old => exact edited
    apply keeps_ite (Keeps.refl st)
    split
    · apply keeps_ite (Keeps.refl st)
      apply keeps_ite _ (baseKeeps _)
      split
      · split <;> exact baseKeeps _
      · exact baseKeeps _
    · apply keeps_ite _ (baseKeeps _)
      split
      · split <;> exact baseKeeps _
      · exact baseKeeps _
  · exact Keeps.refl _

private theorem transferSelected_keeps (st : State) (cmd : Command) (t : Find.FindState)
    (dst : Window) (source : Pane) :
    let base := clearPaneMark st source.id
    Keeps st (if has cmd 'd' then (base, [], none) else
      match t.session >>= sessionById base with
      | none => (base, [], none)
      | some s =>
        match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
            (fun () => s.links.find? (·.window == dst.id)) with
        | none => (base, [], none)
        | some l =>
          match Groups.selectSlot base s l.index with
          | (next, evs) => (next, evs, some s.id)).1 := by
  try dsimp only
  split
  · exact Keeps.refl _
  · split
    · exact Keeps.refl _
    · split
      · exact Keeps.refl _
      · exact selectSlot_keeps _ _ _

theorem transferPaneGrouped_keeps (g : Given) (st : State) (cmd : Command) (t : Find.FindState)
    (src dst : Window) (source : Pane) (target : Nat) (after : Layout)
    (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    StepKeeps st (transferPaneGrouped g st cmd t src dst source target after dispose) := by
  unfold transferPaneGrouped
  simp only [Id.run, Pure.pure]
  split
  · exact transferPane_keeps _ _ _ _ _ _ _ _ _
  · have ready := transferSelected_keeps st cmd t dst source
    split
    · rename_i failed ran
      apply atomicOutside_keeps
      refine commandKeeps_error (state := Prod.fst) ?_ ran
      exact commandKeeps_trans ready (groupKillWindowId_keeps g _ src.id true dispose safe)
    · rename_i live events ran
      have alive : Keeps st live := by
        refine commandKeeps_ok (state := Prod.fst) ?_ ran
        exact commandKeeps_trans ready (groupKillWindowId_keeps g _ src.id true dispose safe)
      repeat' first | exact Keeps.refl st | exact alive.trans (chooseActivation_keeps _ _ _ _) | split

private theorem joinOrMove_keeps (move : Bool) (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (joinOrMove move g st inv cmd) := by
  apply withTarget_keeps
  intro source
  apply withWindow_keeps
  intro target dst
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | exact transferPane_keeps .. | split

theorem joinOrMoveGrouped_keeps (move : Bool) (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose)
    (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (joinOrMoveGrouped move dispose g st inv cmd) := by
  apply withTarget_keeps
  intro source
  apply withWindow_keeps
  intro target dst
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | exact transferPaneGrouped_keeps _ _ _ _ _ _ _ _ _ _ safe | split

theorem killPaneForGroups_keeps (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose)
    (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (killPaneForGroups dispose g st inv cmd) := by
  unfold killPaneForGroups
  split
  · exact killPaneGrouped_keeps dispose safe g st inv cmd
  · exact killPane_keeps g st inv cmd

theorem breakPaneForGroups_keeps (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose)
    (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (breakPaneForGroups dispose g st inv cmd) := by
  unfold breakPaneForGroups
  split
  · exact breakPaneGrouped_keeps dispose safe g st inv cmd
  · exact breakPane_keeps g st inv cmd

theorem transferPaneForGroups_keeps (g : Given) (st : State) (cmd : Command) (t : Find.FindState)
    (src dst : Window) (source : Pane) (target : Nat) (after : Layout)
    (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    StepKeeps st (transferPaneForGroups g st cmd t src dst source target after dispose) := by
  unfold transferPaneForGroups
  split
  · exact transferPaneGrouped_keeps _ _ _ _ _ _ _ _ _ _ safe
  · exact transferPane_keeps _ _ _ _ _ _ _ _ _

private theorem executor_keeps {name : String} {exec : Panes.Executor} (chosen : executor name = some exec)
    (g : Given) (st : State) (inv : Invocation) (cmd : Command) : StepKeeps st (exec g st inv cmd) := by
  unfold executor at chosen
  split at chosen
  all_goals first | contradiction | cases chosen
  · exact splitWindow_keeps g st inv cmd
  · exact killPane_keeps g st inv cmd
  · exact selectPane_keeps g st inv cmd
  · exact lastPane_keeps g st inv cmd
  · exact swapPane_keeps g st inv cmd
  · exact rotateWindow_keeps g st inv cmd
  · exact resizePane_keeps g st inv cmd
  · exact resizeWindow_keeps g st inv cmd
  · exact arrangeLayout_keeps .select g st inv cmd
  · exact arrangeLayout_keeps .next g st inv cmd
  · exact arrangeLayout_keeps .previous g st inv cmd
  · exact breakPane_keeps g st inv cmd
  · exact joinOrMove_keeps false g st inv cmd
  · exact joinOrMove_keeps true g st inv cmd
  · change Keeps st (listPanes g st inv cmd).state
    rw [listPanes_raw_frame]
    exact Keeps.refl st
  · change Keeps st (displayMessage g st inv cmd).state
    rw [displayMessage_raw_frame]
    exact Keeps.refl st
  all_goals exact Keeps.refl st

theorem paneFinish_keeps {st : State} {step : Step} (name : String) (h : StepKeeps st step) :
    StepKeeps st (Panes.finish st name step) := by
  unfold Panes.finish
  split
  · exact Keeps.refl _
  · dsimp only
    split
    · exact h
    · exact Keeps.refl _
  · exact h

private theorem zoomToggle_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (runZoomToggle g st inv cmd) := by
  apply withWindow_keeps
  intro t w
  repeat' first | exact Keeps.refl st | exact selectId_keeps .. | split

private theorem finishZoomPlan_keeps (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (plan : ZoomPlan) {step : Step} (h : StepKeeps st step) :
    StepKeeps st (finishZoomPlan g st inv cmd plan step) := by
  unfold finishZoomPlan
  simp only [Id.run, Pure.pure]
  split
  · split
    · exact paneFinish_keeps _ (Keeps.refl st)
    · exact Keeps.refl _
  · repeat' first | exact Keeps.refl st | exact h | exact panePrint_keeps h | split

theorem paneTransition_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (exec : Panes.Executor) (safe : ∀ given args, StepKeeps st (exec given st inv args)) :
    StepKeeps st (paneTransition g st inv cmd exec) := by
  unfold paneTransition
  split
  · exact paneFinish_keeps _ (zoomToggle_keeps ..)
  · unfold completePaneStep decoratePaneStep
    split
    rename_i args givenArgs _
    try dsimp only
    split
    · exact paneFinish_keeps _ (safe _ _)
    · exact finishZoomPlan_keeps _ _ _ _ (paneFinish_keeps _ (safe _ _))

theorem runPaneUnchecked_keeps {g : Given} {st : State} {inv : Invocation} {cmd : Command} {step : Step}
    (ran : Panes.runUnchecked g st inv cmd = some step) : StepKeeps st step := by
  obtain ⟨run, selected, rfl⟩ := Option.map_eq_some_iff.mp ran
  exact paneTransition_keeps _ _ _ _ run fun given args => executor_keeps selected given st inv args

theorem groupedPane_keeps {g : Given} {st : State} {inv : Invocation} {cmd : Command} {step : Step}
    (ran : Panes.runWithGroups g st inv cmd = some step) : StepKeeps st step := by
  obtain ⟨run, selected, rfl⟩ := Option.map_eq_some_iff.mp ran
  apply paneTransition_keeps
  intro given args
  unfold groupedExecutor at selected
  split at selected
  · exact executor_keeps selected given st inv args
  · split at selected
    · cases selected; exact killPaneGrouped_keeps none trivial given st inv args
    · cases selected; exact breakPaneGrouped_keeps none trivial given st inv args
    · cases selected; exact joinOrMoveGrouped_keeps false none trivial given st inv args
    · cases selected; exact joinOrMoveGrouped_keeps true none trivial given st inv args
    · exact executor_keeps selected given st inv args

end Tmuxspec.Server.Exec.RawClientFrame
