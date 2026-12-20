import Tmuxspec.Server.PanesZoomThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

def zoomReviewCommand (argv : List String) : Command :=
  ((directArgv argv).toOption.bind List.head?).getD default

def zoomReviewStep (st : State) (argv : List String) : Step :=
  (run fixtureGiven st fixtureInv (zoomReviewCommand argv)).getD default

theorem full_split_Z_check_not_identity :
    let before := beforeFullTilingLoss
    let cmd := zoomReviewCommand ["split-window", "-fhdZ", "-t", "%0"]
    let raw := (runUnchecked fixtureGiven before fixtureInv cmd).getD default
    WellFormed before ∧
      before.windows.all (fun w => w.zoom.isNone && w.layout.root.wfb) = true ∧
      raw.status = .ok ∧
      ((windowById raw.state 0).getD default).zoom.isSome = true ∧
      ¬ WF ((windowById raw.state 0).getD default).layout.root ∧
      (checkSavedLayout before raw).status = .outside (bytes "unsupported saved layout while zoomed") := by
  decide +kernel

theorem full_split_Z_keeps_zero_rows :
    let result := zoomReviewStep beforeFullTilingLoss ["split-window", "-fhdZ", "-t", "%0"]
    let w := (windowById result.state 0).getD default
    result.status = .ok ∧ w.zoom.isSome = true ∧
      (3, (⟨0, 2, 5, 0⟩ : Rect)) ∈ w.layout.root.panes 0 0 := by
  decide +kernel

theorem border_status_mixed_spread :
    let before : Layout := { Layout.init 20 13 with
      root := .node .tb 20 13 [
        .node .tb 20 5 [.pane 0 20 3, .pane 3 20 1],
        .pane 2 20 3, .pane 1 20 3]
      paneOrder := some [0, 3, 2, 1] }
    let base := before.step (.spread 0)
    let result := balanceBorder (some true) before base (.spread 0)
    WF before.root ∧ WF result.root ∧
      result.root.panes 0 0 =
        [(0, ⟨0, 0, 20, 3⟩), (3, ⟨0, 4, 20, 1⟩), (2, ⟨0, 6, 20, 3⟩), (1, ⟨0, 10, 20, 3⟩)] := by
  decide +kernel

theorem border_status_minimum_even_vertical :
    let before : Layout := { Layout.init 20 3 with
      root := .node .lr 20 3 [.pane 0 10 3, .pane 1 9 3]
      paneOrder := some [0, 1] }
    let c := Cmd.preset .evenVertical
    let result := balanceBorder (some true) before (before.step c) c
    WF before.root ∧ ¬WF result.root ∧
      result.root.panes 0 0 = [(0, ⟨0, 0, 20, 3⟩), (1, ⟨0, 4, 20, 3⟩)] := by
  decide +kernel

theorem resize_pane_Z_inactive_twice_changes_focus :
    let before := (sequenceWith directArgv [["split-window", "-h", "-t", "%0"]]
      fixtureState fixtureInv).state
    let target := ["resize-pane", "-Z", "-t", "%0"]
    let first := zoomReviewStep before target
    let second := zoomReviewStep first.state target
    ((windowById before 0).getD default).focus.active = 1 ∧ first.status = .ok ∧
      second.status = .ok ∧ ((windowById second.state 0).getD default).zoom = none ∧
      ((windowById second.state 0).getD default).focus.active = 0 := by
  decide +kernel

theorem detached_split_Z_keeps_initial_hidden_geometry :
    let before := (sequenceWith directArgv [["split-window", "-h", "-t", "%0"]]
      fixtureState fixtureInv).state
    let result := zoomReviewStep before ["split-window", "-dZ", "-t", "%0"]
    let w := (windowById result.state 0).getD default
    let p := (paneIn w 2).getD default
    result.status = .ok ∧ p.id = 2 ∧
      (w.zoom.bind (fun cache => cache.lookup p.id)) = some (fullZoomRect w) ∧
      Formats.unzoomedPaneRect (zoomContext fixtureGiven) result.state w p ≠ some (fullZoomRect w) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem kill_a_filter_keeps_resolved_pane :
    let before := (sequenceWith directArgv
      [["split-window", "-h", "-t", "%0"], ["split-window", "-vd", "-t", "%1"]]
      fixtureState fixtureInv).state
    let cmd := zoomReviewCommand ["kill-pane", "-a", "-t", "%0", "-f", "#{pane_active}"]
    let out := (run fixtureGiven before fixtureInv cmd).getD default
    let given := (paneRunArgs fixtureGiven before fixtureInv cmd).1
    let args := (paneRunArgs fixtureGiven before fixtureInv cmd).2
    paneRegistry out.state = [0, 2] ∧
      ∃ t w, BulkKillTarget given before fixtureInv args t w 0 ∧
        BulkKillExact given before fixtureInv t w 0 (flag args 'f') out.state := by
  let before := (sequenceWith directArgv
    [["split-window", "-h", "-t", "%0"], ["split-window", "-vd", "-t", "%1"]]
    fixtureState fixtureInv).state
  let cmd := zoomReviewCommand ["kill-pane", "-a", "-t", "%0", "-f", "#{pane_active}"]
  let out := (run fixtureGiven before fixtureInv cmd).getD default
  let given := (paneRunArgs fixtureGiven before fixtureInv cmd).1
  let args := (paneRunArgs fixtureGiven before fixtureInv cmd).2
  change paneRegistry out.state = [0, 2] ∧
    ∃ t w, BulkKillTarget given before fixtureInv args t w 0 ∧
      BulkKillExact given before fixtureInv t w 0 (flag args 'f') out.state
  have wf : WellFormed before := by decide +kernel
  have dispatched : (run fixtureGiven before fixtureInv cmd).isSome = true := by decide +kernel
  have ran : run fixtureGiven before fixtureInv cmd = some out := by
    exact (Option.getD_of_ne_none (by intro absent; simp [absent] at dispatched) default).symm
  have ok : out.status = .ok := by decide +kernel
  have delta := (run_panes_changed wf ran).2 (by decide +kernel) (by decide +kernel)
  rcases delta with ⟨failed, _⟩ | ⟨t, w, kept, target, effect, _⟩
  · exact (failed ok).elim
  · have resolves : (match resolveTarget given before fixtureInv (flag args 't') .pane {} with
        | .found found => found.pane
        | _ => none) = some 0 := by decide +kernel
    rw [target.1] at resolves
    change t.pane = some 0 at resolves
    rw [target.2.2.1] at resolves
    have id : kept = 0 := Option.some.inj resolves
    subst kept
    exact ⟨by decide +kernel, t, w, target, effect⟩

set_option maxHeartbeats 8000000 in
theorem break_tiles_with_untiled_other_window :
    let before := (sequenceWith directArgv [["split-window", "-hd", "-t", "%0"]]
      singletonTransferSource fixtureInv).state
    let cmd := zoomReviewCommand ["break-pane", "-ds", "%2"]
    let out := (run fixtureGiven before fixtureInv cmd).getD default
    ¬AllTiled before ∧ out.status = .ok ∧
      ∃ w, windowById out.state 2 = some w ∧ WF w.layout.root := by
  let before := (sequenceWith directArgv [["split-window", "-hd", "-t", "%0"]]
    singletonTransferSource fixtureInv).state
  let cmd := zoomReviewCommand ["break-pane", "-ds", "%2"]
  let out := (run fixtureGiven before fixtureInv cmd).getD default
  change ¬AllTiled before ∧ out.status = .ok ∧
    ∃ w, windowById out.state 2 = some w ∧ WF w.layout.root
  have wf : WellFormed before := by decide +kernel
  have dispatched : (run fixtureGiven before fixtureInv cmd).isSome = true := by decide +kernel
  have ran : run fixtureGiven before fixtureInv cmd = some out := by
    exact (Option.getD_of_ne_none (by intro absent; simp [absent] at dispatched) default).symm
  have name : textOf (entryName cmd) = "break-pane" := by decide +kernel
  have bounds : TileBounds fixtureGiven before fixtureInv cmd := by simp [TileBounds, name]
  have fresh : before.nextWindow = 2 := by decide +kernel
  have found : (windowById out.state 2).isSome = true := by decide +kernel
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp found
  have key : w.id = 2 := by simpa using List.find?_some hw
  have sourceWF : ((paneTilingSource (paneRunArgs fixtureGiven before fixtureInv cmd).1
      before fixtureInv (paneRunArgs fixtureGiven before fixtureInv cmd).2).map (·.layout.root.wfb)) =
      some true := by decide +kernel
  obtain ⟨old, live, origin, tiled⟩ := run_tiles_all wf ran bounds.stepSafe w (List.mem_of_find?_eq_some hw)
  refine ⟨by unfold AllTiled; decide +kernel, by decide +kernel, w, hw, tiled ?_⟩
  rcases origin with same | ⟨source, _⟩
  · have oldId := wf.windowBound old live
    omega
  · rw [source] at sourceWF
    exact (wfb_iff _).mp (Option.some.inj sourceWF)

set_option maxHeartbeats 8000000 in
theorem detached_split_preserves_zoom_cache :
    let cmd := zoomReviewCommand ["split-window", "-dZ", "-t", "%0"]
    let out := (runUnchecked fixtureGiven fixtureState fixtureInv cmd).getD default
    ZoomOKState fixtureGiven out.state ∧
      out.status = .ok ∧
      (windowById out.state 0).bind (fun w => w.zoom.bind (fun cache => cache.lookup 1)) =
        some ⟨0, 0, 81, 25⟩ := by
  let cmd := zoomReviewCommand ["split-window", "-dZ", "-t", "%0"]
  let out := (runUnchecked fixtureGiven fixtureState fixtureInv cmd).getD default
  have initial : fixtureState.windows.all (·.zoom.isNone) = true := by decide +kernel
  have ready : ZoomOKState fixtureGiven fixtureState := by
    intro w member cache present
    have empty := List.all_eq_true.mp initial w member
    simp [present] at empty
  have wf : WellFormed fixtureState := by decide +kernel
  have un : Ungrouped fixtureState := by unfold Ungrouped; decide +kernel
  have counts : PaneCountsFit fixtureState := by unfold PaneCountsFit; decide +kernel
  have tiled : AllTiled fixtureState := by unfold AllTiled; decide +kernel
  have name : textOf (entryName cmd) = "split-window" := by decide +kernel
  have notFull : has cmd 'f' = false := by decide +kernel
  have sized : TileBounds fixtureGiven fixtureState fixtureInv cmd := by
    simp [TileBounds, name, notFull]
  have ordinary : ¬ Exceptional fixtureGiven fixtureState fixtureInv cmd := by
    simp [Exceptional, Exceptional_raw, swapsMarkedAcross, paneRunArgs_name, name]
  have dispatched : (runUnchecked fixtureGiven fixtureState fixtureInv cmd).isSome = true := by
    decide +kernel
  have ran : runUnchecked fixtureGiven fixtureState fixtureInv cmd = some out :=
    (Option.getD_of_ne_none (by intro absent; simp [absent] at dispatched) default).symm
  exact ⟨run_zoomOK ready wf un counts tiled sized ran ordinary, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 8000000 in
example :
    let st := fixtureState
    let w := (windowById st 0).getD default
    let launch := zoomReviewCommand ["split-window", "-h", "-d", "-t", "%0"]
    let result := (runPlain fixtureGiven st fixtureInv launch).getD default
    let choice := Cmd.preset .evenHorizontal
    let resized := w.layout.step (.window 90 28)
    let balanced := balanceBorder (paneBorder fixtureGiven st w)
      (arrangementBefore fixtureGiven st w) w.layout choice
    ZoomOKState fixtureGiven result.state ∧
      Preserves st (selectId st {} w 0 false true).state ∧
      Ungrouped (selectId st {} w 0 false true).state ∧
      Preserves st (replaceWindow st { w with layout := resized, zoom := none }) ∧
      Preserves st (replaceWindow (saveLayoutFor fixtureGiven st fixtureInv w)
        { w with layout := balanced, zoom := none }) ∧
      WellFormed (replaceWindow (saveLayoutFor fixtureGiven st fixtureInv w)
        { w with layout := balanced, zoom := none }) := by
  let st := fixtureState
  let w := (windowById st 0).getD default
  let launch := zoomReviewCommand ["split-window", "-h", "-d", "-t", "%0"]
  let result := (runPlain fixtureGiven st fixtureInv launch).getD default
  have hasWindow : (windowById st 0).isSome = true := by decide +kernel
  have found : windowById st 0 = some w :=
    (Option.getD_of_ne_none (by intro absent; simp [absent] at hasWindow) default).symm
  have live : w ∈ st.windows := List.mem_of_find?_eq_some found
  have wf : WellFormed st := by decide +kernel
  have un : Ungrouped st := by unfold Ungrouped; decide +kernel
  have pane : 0 ∈ w.panes.map Pane.id := by decide +kernel
  have clear : st.windows.all (·.zoom.isNone) = true := by decide +kernel
  have cached : ZoomOKState fixtureGiven st := by
    intro owner member cache present
    have none := List.all_eq_true.mp clear owner member
    simp [present] at none
  have dispatched : (runPlain fixtureGiven st fixtureInv launch).isSome = true := by decide +kernel
  have raw : runPlain fixtureGiven st fixtureInv launch = some result :=
    (Option.getD_of_ne_none (by intro absent; simp [absent] at dispatched) default).symm
  have border : paneBorder fixtureGiven st w = none := by decide +kernel
  have fits : BorderArrangementFits (paneBorder fixtureGiven st w)
      (arrangementBefore fixtureGiven st w) (.preset .evenHorizontal) := by
    rw [border]
    trivial
  refine ⟨runPlain_zoomOK cached raw, selectId_preserves wf live pane,
    selectId_ungrouped {} false un, ?_, ?_, ?_⟩
  · exact resizeReplace_preserves wf live (resizeStep_from 0 _ _ rfl)
  · exact balanceOnNoop_preserves fixtureGiven st fixtureInv w wf live _ fits
  · exact (balanceOnNoop_frame fixtureGiven st fixtureInv w wf live _).1

set_option maxHeartbeats 8000000 in
example :
    let split := zoomReviewStep fixtureState ["split-window", "-h", "-t", "%0"]
    let zoomed := zoomReviewStep split.state ["resize-pane", "-Z", "-t", "%1"]
    let cmd := zoomReviewCommand ["resize-pane", "-x", "30", "-t", "%0"]
    let raw := (runPlain fixtureGiven zoomed.state fixtureInv cmd).getD default
    (windowById zoomed.state 0).any (·.zoom.isSome) = true ∧
      raw.status = .ok ∧ (windowById raw.state 0).any (·.zoom.isNone) = true ∧
      (windowById raw.state 0).bind (fun w => (w.layout.root.panes 0 0).lookup 0) =
        some ⟨0, 0, 30, 25⟩ := by
  decide +kernel

set_option maxHeartbeats 8000000 in
example :
    let before := (Layout.init 81 25).step (.split 0 .lr false none)
    let command := Cmd.selectLayout LayoutV1.emptyBranchInput
    ∃ after, before.RunSafe [command] ∧ before.exec command = .done after ∧ WF after.root := by
  let before := (Layout.init 81 25).step (.split 0 .lr false none)
  let command := Cmd.selectLayout LayoutV1.emptyBranchInput
  change ∃ after, before.RunSafe [command] ∧ before.exec command = .done after ∧ WF after.root
  have safe : LayoutV1.tilingInputFor LayoutV1.emptyBranchInput before.paneIds.length = true := by
    change LayoutV1.tilingInputFor LayoutV1.emptyBranchInput 2 = true
    rw [LayoutV1.tilingInputFor, LayoutV1.construct_empty_branch]
    decide +kernel
  have accepted : (match before.exec command with | .done _ => true | _ => false) = true := by
    have panes : before.paneIds = [0, 1] := by decide +kernel
    simp only [command, Layout.exec, panes, LayoutV1.select, LayoutV1.construct_empty_branch]
    change (match LayoutV1.prepare 2 LayoutV1.emptyBranchRoot with | .done _ => true | _ => false) = true
    rw [LayoutV1.tilingInput_empty_branch.2.1]
  cases result : before.exec command with
  | done after =>
    exact ⟨after, ⟨safe, trivial⟩, rfl,
      Layout.selectLayout_exec_wf (l := before) (input := LayoutV1.emptyBranchInput) safe result⟩
  | noop | undefined =>
    rw [result] at accepted
    cases accepted

set_option maxHeartbeats 8000000 in
example :
    let before := (sequenceWith directArgv [["split-window", "-hd", "-t", "%0"]]
      fixtureState fixtureInv).state
    let cmd := zoomReviewCommand ["select-layout", "-t", "%0", LayoutV1.emptyBranchInput]
    let out := (runUnchecked fixtureGiven before fixtureInv cmd).getD default
    LayoutV1.tilingInput LayoutV1.emptyBranchInput = false ∧
      PaneStepSafe fixtureGiven before fixtureInv cmd ∧ out.status = .ok ∧ AllTiled out.state := by
  let before := (sequenceWith directArgv [["split-window", "-hd", "-t", "%0"]]
    fixtureState fixtureInv).state
  let cmd := zoomReviewCommand ["select-layout", "-t", "%0", LayoutV1.emptyBranchInput]
  let out := (runUnchecked fixtureGiven before fixtureInv cmd).getD default
  let w := (windowById before 0).getD default
  have name : textOf (entryName cmd) = "select-layout" := by decide +kernel
  have fast : zoomFastPath before cmd = true := by decide +kernel
  have args : paneRunArgs fixtureGiven before fixtureInv cmd = (fixtureGiven, cmd) := by
    simp [paneRunArgs, fast]
  have hasWindow : (windowById before 0).isSome = true := by decide +kernel
  have owner : windowById before 0 = some w :=
    (Option.getD_of_ne_none (by intro absent; simp [absent] at hasWindow) default).symm
  have resolves : (match resolveTarget fixtureGiven before fixtureInv (flag cmd 't') .pane {} with
      | .found target => target.window
      | _ => none) = some 0 := by decide +kernel
  have choice (target : Find.FindState) :
      arrangementChoice .select before cmd target w =
        some (.selectLayout LayoutV1.emptyBranchInput) := by
    have switches : has cmd 'n' = false ∧ has cmd 'p' = false ∧ has cmd 'E' = false ∧ has cmd 'o' = false := by
      decide +kernel
    have layout : positionals cmd = [bytes LayoutV1.emptyBranchInput] := by decide +kernel
    have spelling : textOf (bytes LayoutV1.emptyBranchInput) = LayoutV1.emptyBranchInput := by decide +kernel
    have classic : Preset.lookup LayoutV1.emptyBranchInput = none := by decide +kernel
    simp [arrangementChoice, switches.1, switches.2.1, switches.2.2.1, switches.2.2.2,
      layout, spelling, classic]
  have paneCount : (arrangementBefore fixtureGiven before w).paneIds.length = 2 := by decide +kernel
  have noBorder : paneBorder fixtureGiven before w = none := by decide +kernel
  have guard : LayoutV1.tilingInputFor LayoutV1.emptyBranchInput 2 = true := by
    rw [LayoutV1.tilingInputFor, LayoutV1.construct_empty_branch]
    decide +kernel
  have fits : TileBounds fixtureGiven before fixtureInv cmd := by
    simp only [TileBounds, name, args]
    constructor
    · simp
    · intro mode chosen
      have select : mode = .select := by simpa using chosen
      subst mode
      intro t window c found picked selected
      change resolveTarget fixtureGiven before fixtureInv (flag cmd 't') .pane {} = .found t at found
      have key := resolves
      rw [found] at key
      change t.window = some 0 at key
      have hit : targetWindow before t = some w := by simp [targetWindow, key, owner]
      rw [hit] at picked
      have sameWindow := Option.some.inj picked
      subst window
      rw [choice t] at selected
      have sameCommand := Option.some.inj selected
      subst c
      refine ⟨?_, ?_⟩
      · simpa only [LayoutInputFits, paneCount] using guard
      · rw [noBorder]
        trivial
  have wf : WellFormed before := by decide +kernel
  have tiled : AllTiled before := by unfold AllTiled; decide +kernel
  have dispatched : (runUnchecked fixtureGiven before fixtureInv cmd).isSome = true := by decide +kernel
  have ran : runUnchecked fixtureGiven before fixtureInv cmd = some out :=
    (Option.getD_of_ne_none (by intro absent; simp [absent] at dispatched) default).symm
  exact ⟨LayoutV1.tilingInput_empty_branch.1, fits.stepSafe, by decide +kernel, runUnchecked_tiles_all wf tiled ran fits⟩

set_option maxHeartbeats 8000000 in
example :
    let wire := r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"i":0,"l":1},{"t":"p","w":40,"h":25,"x":41,"y":0,"i":1,"l":1}]}}"#
    let before := (sequenceWith directArgv [["split-window", "-h", "-t", "%0"]]
      fixtureState fixtureInv).state
    let out := zoomReviewStep before ["select-layout", "-t", "%0", wire]
    out.status = .error ∧ out.error = some (bytes ("duplicate last pane index: " ++ wire)) ∧
      ((windowById before 0).map Window.focus).map Focus.last = some [0] ∧
      ((windowById out.state 0).map Window.focus).map Focus.last = some [0] := by
  decide +kernel

set_option maxHeartbeats 8000000 in
example :
    let before := (sequenceWith directArgv
      [["split-window", "-h", "-t", "%0"], ["split-window", "-vd", "-t", "%2"],
        ["select-pane", "-t", "%3"], ["select-pane", "-t", "%2"]]
      singletonTransferSource fixtureInv).state
    let cmd := zoomReviewCommand ["kill-pane", "-a", "-t", "%0", "-f", "#{pane_active}"]
    let out := (run fixtureGiven before fixtureInv cmd).getD default
    (windowById out.state 0).map (fun w => w.panes.map Pane.id) = some [0] ∧
      (windowById before 1).isSome = true ∧
      windowById out.state 1 = windowById before 1 := by
  let before := (sequenceWith directArgv
    [["split-window", "-h", "-t", "%0"], ["split-window", "-vd", "-t", "%2"],
        ["select-pane", "-t", "%3"], ["select-pane", "-t", "%2"]]
    singletonTransferSource fixtureInv).state
  let cmd := zoomReviewCommand ["kill-pane", "-a", "-t", "%0", "-f", "#{pane_active}"]
  let out := (run fixtureGiven before fixtureInv cmd).getD default
  let given := (paneRunArgs fixtureGiven before fixtureInv cmd).1
  let args := (paneRunArgs fixtureGiven before fixtureInv cmd).2
  let owner := (windowById before 0).getD default
  have wf : WellFormed before := by decide +kernel
  have dispatched : (run fixtureGiven before fixtureInv cmd).isSome = true := by decide +kernel
  have ran : run fixtureGiven before fixtureInv cmd = some out :=
    (Option.getD_of_ne_none (by intro absent; simp [absent] at dispatched) default).symm
  have ok : out.status = .ok := by decide +kernel
  have present : (windowById before 0).isSome = true := by decide +kernel
  have ownerHit : windowById before 0 = some owner :=
    (Option.getD_of_ne_none (by intro absent; simp [absent] at present) default).symm
  have resolves : (match resolveTarget given before fixtureInv (flag args 't') .pane {} with
      | .found target => target.window
      | _ => none) = some 0 := by decide +kernel
  have certified : ∃ t w keep, BulkKillTarget given before fixtureInv args t w keep ∧
      BulkKillWindows given before fixtureInv t w keep (flag args 'f') out.state :=
    run_bulk_kill_windows wf ran (by decide +kernel) (by decide +kernel) ok
  obtain ⟨t, w, keep, target, _, _, _, _, _, other⟩ := certified
  rw [target.1] at resolves
  change t.window = some 0 at resolves
  have selected : targetWindow before t = some owner := by simp [targetWindow, resolves, ownerHit]
  have window := target.2.1
  rw [selected] at window
  cases window
  have raw := kill_a_windows (g := given) (inv := fixtureInv) (cmd := args) wf (by decide +kernel)
  have visits := killOthers_windows_result given fixtureInv t (flag args 'f') wf
    (targetWindow_lookup selected) target.2.2.2
  exact ⟨by decide +kernel, by decide +kernel, other 1 (by decide +kernel)⟩

theorem selectedJsonHistory_distinct {l next : Layout} {old focus : Focus} {input : String}
    {windowId : Nat} (distinct : l.paneIds.Nodup)
    (selected : selectLayoutV2 l old input windowId = .ok (next, focus)) : focus.last.Nodup :=
  LayoutV2.selectLayoutV2_last_nodup distinct selected

set_option maxHeartbeats 4000000 in
example :
    let l := (Layout.init 81 25).step (.split 0 .lr false none)
    let wire := r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"i":0,"l":1},{"t":"p","w":40,"h":25,"x":41,"y":0,"i":1,"a":true}]}}"#
    ∃ next focus, selectLayoutV2 l ⟨1, [0]⟩ wire 0 = .ok (next, focus) ∧ focus.last.Nodup := by
  let l := (Layout.init 81 25).step (.split 0 .lr false none)
  let wire := r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"i":0,"l":1},{"t":"p","w":40,"h":25,"x":41,"y":0,"i":1,"a":true}]}}"#
  have accepted : (selectLayoutV2 l ⟨1, [0]⟩ wire 0).toOption.isSome = true := by decide +kernel
  change ∃ next focus, selectLayoutV2 l ⟨1, [0]⟩ wire 0 = .ok (next, focus) ∧ focus.last.Nodup
  cases out : selectLayoutV2 l ⟨1, [0]⟩ wire 0 with
  | error reason =>
    rw [out] at accepted
    cases accepted
  | ok pair =>
    obtain ⟨next, focus⟩ := pair
    exact ⟨next, focus, rfl, selectedJsonHistory_distinct (l := l) (by decide +kernel) out⟩

end Tmuxspec.Server.Panes
