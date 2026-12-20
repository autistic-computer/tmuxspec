import Tmuxspec.Server.PanesFloatingThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds

theorem zoomContext_floatingTargetGiven (g : Given) (st : State) (cmd : Command) :
    zoomContext (floatingTargetGiven g st cmd) = zoomContext g := rfl

theorem zoomOK_paneStatus_frame {g h : Given} {st out : State} {w : Window}
    (_ : Formats.paneStatus (zoomContext g) st w = Formats.paneStatus (zoomContext h) out w)
    (before : ZoomOK g st w) : ZoomOK h out w := before

theorem paneStatus_windowTree_eq (ctx : Formats.Context) {st out : State} {w : Window}
    (hwin : out.options.windows.find? (fun pair => pair.1 == w.id) =
      st.options.windows.find? (fun pair => pair.1 == w.id))
    (hglob : out.options.globalWindow = st.options.globalWindow) :
    Formats.paneStatus ctx out w = Formats.paneStatus ctx st w := by
  unfold Formats.paneStatus Formats.optionNumber Options.options_get_number Options.get
    Options.chain Options.parent Options.options_get_only Options.options_entries Options.nodeTree
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, Option.toList_none,
    List.append_nil, List.findSome?_cons, List.findSome?_nil, hwin, hglob]

theorem paneStatus_addPane (ctx : Formats.Context) (st : State) (w : Window) (id wid : Nat) :
    Formats.paneStatus ctx { st with options := Options.addPane st.options id wid } w =
      Formats.paneStatus ctx st w := by
  apply paneStatus_windowTree_eq <;> unfold Options.addPane <;> split <;> rfl

theorem paneStatus_reparentPane (ctx : Formats.Context) (st : State) (w : Window) (id wid : Nat) :
    Formats.paneStatus ctx { st with options := Options.reparentPane st.options id wid } w =
      Formats.paneStatus ctx st w :=
  paneStatus_windowTree_eq ctx rfl rfl

theorem paneStatus_freePane (ctx : Formats.Context) (st : State) (w : Window) (id : Nat) :
    Formats.paneStatus ctx { st with options := Options.options_free st.options (.pane id) } w =
      Formats.paneStatus ctx st w :=
  paneStatus_windowTree_eq ctx rfl rfl

theorem paneStatus_setPaneOption (ctx : Formats.Context) (st : State) (w : Window)
    (id : Nat) (name : Bytes) (val : Options.Scalar) :
    Formats.paneStatus ctx (setOption st (.pane id) name val) w =
      Formats.paneStatus ctx st w :=
  paneStatus_windowTree_eq ctx rfl rfl

theorem paneStatus_setString_pane (ctx : Formats.Context) (st : State) (w : Window)
    (id : Nat) (name : String) (val : Bytes) :
    Formats.paneStatus ctx (setString st (.pane id) name val) w =
      Formats.paneStatus ctx st w :=
  paneStatus_setPaneOption ctx st w id (Parse.bytes name) (.string val)

theorem paneStatus_setNumber_pane (ctx : Formats.Context) (st : State) (w : Window)
    (id : Nat) (name : String) (val : Int) :
    Formats.paneStatus ctx (setNumber st (.pane id) name val) w =
      Formats.paneStatus ctx st w :=
  paneStatus_setPaneOption ctx st w id (Parse.bytes name) (.number val)

theorem paneStatus_splitStyleOptions (ctx : Formats.Context) (st : State) (w : Window)
    (cmd : Command) (id : Nat) :
    Formats.paneStatus ctx (splitStyleOptions st cmd id) w =
      Formats.paneStatus ctx st w := by
  have hassign (s : State) (v : Bytes) :
      Formats.paneStatus ctx (assignStyle s id v) w = Formats.paneStatus ctx s w := by
    unfold assignStyle
    rw [paneStatus_setString_pane, paneStatus_setString_pane]
  have hborder (s : State) (v : Bytes) :
      Formats.paneStatus ctx ((splitBorder s id v).getD s) w = Formats.paneStatus ctx s w := by
    unfold splitBorder
    dsimp only
    split
    · exact paneStatus_setNumber_pane ctx s w id _ _
    · rfl
  have step6 (s : State) : Formats.paneStatus ctx ((flag cmd 'm').elim s (setString s (.pane id) "remain-on-exit-format")) w =
      Formats.paneStatus ctx s w := by cases flag cmd 'm' <;> simp [paneStatus_setString_pane]
  have step5 (s : State) : Formats.paneStatus ctx (if has cmd 'k' || has cmd 'm' then setNumber s (.pane id) "remain-on-exit" 3 else s) w =
      Formats.paneStatus ctx s w := by split <;> simp [paneStatus_setNumber_pane]
  have step4 (s : State) : Formats.paneStatus ctx ((flag cmd 'B').elim s fun v => (splitBorder s id v).getD s) w =
      Formats.paneStatus ctx s w := by cases flag cmd 'B' <;> simp [hborder]
  have step3 (s : State) : Formats.paneStatus ctx ((flag cmd 'R').elim s (setString s (.pane id) "pane-border-style")) w =
      Formats.paneStatus ctx s w := by cases flag cmd 'R' <;> simp [paneStatus_setString_pane]
  have step2 (s : State) : Formats.paneStatus ctx ((flag cmd 'S').elim s (setString s (.pane id) "pane-active-border-style")) w =
      Formats.paneStatus ctx s w := by cases flag cmd 'S' <;> simp [paneStatus_setString_pane]
  have step1 (s : State) : Formats.paneStatus ctx ((flag cmd 's').elim s (assignStyle s id)) w =
      Formats.paneStatus ctx s w := by cases flag cmd 's' <;> simp [hassign]
  unfold splitStyleOptions
  rw [step6, step5, step4, step3, step2, step1]

theorem find_map_window_ne {xs : List (Nat × Options.Tree)} {a b : Nat}
    (f : Options.Tree → Options.Tree) (hne : b ≠ a) :
    (xs.map fun pair => if pair.1 == a then (pair.1, f pair.2) else pair).find? (fun pair => pair.1 == b) =
      xs.find? (fun pair => pair.1 == b) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases h1 : p.1 = a
    · have hne2 : p.1 ≠ b := fun h => hne (h.symm.trans h1)
      have hb1 : (p.1 == a) = true := beq_iff_eq.mpr h1
      have hb2 : (p.1 == b) = false := beq_eq_false_iff_ne.mpr hne2
      simp only [hb1, ite_true, hb2, ih]
    · have hb1 : (p.1 == a) = false := beq_eq_false_iff_ne.mpr h1
      simp only [hb1, Bool.false_eq_true, ite_false]
      cases (p.1 == b) <;> simp only [ih]

theorem modifyTree_window_find_ne (w : Options.World) (a b : Nat) (f : Options.Tree → Options.Tree)
    (hne : b ≠ a) :
    (Options.modifyTree w (.window a) f).windows.find? (fun pair => pair.1 == b) =
      w.windows.find? (fun pair => pair.1 == b) :=
  find_map_window_ne f hne

theorem paneStatus_setWindowOption_other (ctx : Formats.Context) (st : State) (w : Window)
    (wid : Nat) (name : Bytes) (val : Options.Scalar) (hne : w.id ≠ wid) :
    Formats.paneStatus ctx (setOption st (.window wid) name val) w =
      Formats.paneStatus ctx st w := by
  apply paneStatus_windowTree_eq
  · unfold setOption Options.options_replace Options.options_remove
    rw [modifyTree_window_find_ne _ _ _ _ hne, modifyTree_window_find_ne _ _ _ _ hne]
  · rfl

theorem paneStatus_addWindow_other (ctx : Formats.Context) (st : State) (w : Window)
    (wid : Nat) (hne : w.id ≠ wid) :
    Formats.paneStatus ctx { st with options := Options.addWindow st.options wid } w =
      Formats.paneStatus ctx st w := by
  apply paneStatus_windowTree_eq
  · unfold Options.addWindow
    split
    · rfl
    · simp [beq_eq_false_iff_ne.mpr hne.symm]
  · unfold Options.addWindow
    split <;> rfl

mutual
theorem mapBorderHeight_shape (top : Bool) (height : Nat → Nat) (c : Cell) :
    (c.mapBorderHeight top height).shape = c.shape := by
  cases c with
  | pane id sx sy => rfl
  | node d sx sy cs =>
    simp only [Cell.mapBorderHeight, Cell.shape, mapBorderHeights_shape top height d cs]
theorem mapBorderHeights_shape (top : Bool) (height : Nat → Nat) (d : Dir) (cs : List Cell) :
    Cell.shapes (Cell.mapBorderHeights top height d cs) = Cell.shapes cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [Cell.mapBorderHeights]
    split
    · simp [Cell.shapes, mapBorderHeight_shape, mapBorderHeights_shape]
    · split
      · simp [Cell.shapes, mapBorderHeight_shape]
      · split
        · rename_i hempty
          cases cs with
          | nil => simp [Cell.shapes, mapBorderHeight_shape]
          | cons _ _ => simp at hempty
        · simp [Cell.shapes, mapBorderHeights_shape]
end

theorem preservePaneOrder_shape {base candidate : Layout} {s : Shape}
    (hb : base.root.shape = s) (hc : candidate.root.shape = s) :
    (preservePaneOrder base candidate).root.shape = s := by
  unfold preservePaneOrder
  split
  · exact hc
  · exact hb

theorem resizeBorderStep_shape (border : Option Bool) (layout : Layout) (cmd : Cmd)
    {extra : Nat} (kind : cmd.isResize = true) :
    (resizeBorderStep border layout cmd extra).root.shape = layout.root.shape := by
  unfold resizeBorderStep
  have hbase : (layout.step cmd extra).root.shape = layout.root.shape :=
    Layout.step_resize_shape (extra := extra) layout cmd kind
  cases border with
  | none => exact hbase
  | some top =>
    cases cmd with
    | resize id dir delta =>
      simp only [adjustBorder]
      rw [mapBorderHeight_shape, Layout.step_resize_shape _ _ rfl, mapBorderHeight_shape]
    | resizeTo id dir size =>
      cases dir <;> cases size <;>
        (simp only [adjustBorder]
         rw [mapBorderHeight_shape, Layout.step_resize_shape _ _ rfl, mapBorderHeight_shape])
    | window sx sy =>
      simp only [adjustBorder]
      rw [mapBorderHeight_shape, Layout.step_resize_shape _ _ rfl, mapBorderHeight_shape]
    | split _ _ _ _ => simp [Cmd.isResize] at kind
    | splitFull _ _ _ => simp [Cmd.isResize] at kind
    | kill _ => simp [Cmd.isResize] at kind
    | swap _ _ => simp [Cmd.isResize] at kind
    | rotate _ => simp [Cmd.isResize] at kind
    | preset _ => simp [Cmd.isResize] at kind
    | spread _ => simp [Cmd.isResize] at kind
    | selectLayout _ => simp [Cmd.isResize] at kind

theorem resizeMixedTile_invariants {g : Given} {st : State} {cmd : Command}
    {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (before : FloatingOKState st) (zoomBefore : ZoomOKState g st) :
    Preserves st (resizeMixedTile g st cmd w l id).state ∧
      FloatingOKState (resizeMixedTile g st cmd w l id).state ∧
      ZoomOKState g (resizeMixedTile g st cmd w l id).state := by
  have props := mixedUnzoom_floating_props data (before w live)
  have hplain := mixedUnzoom_state_invariants_any wf live data before zoomBefore
  have hplainPres : Preserves st (replaceWindow st (mixedUnzoom w l)) :=
    replace_metadata_of_mem wf live (mixedUnzoom_id w l)
      (mixedUnzoom_valid w l (wf.windowsValid w live))
      (congrArg (List.map Pane.id) (mixedUnzoom_panes w l))
      (congrArg Layout.root (mixedUnzoom_layout w l)).symm
  unfold resizeMixedTile
  simp only [Id.run, Pure.pure]
  cases htile : l.root.tiles with
  | none =>
    simp only
    exact ⟨Preserves.refl st, before, zoomBefore⟩
  | some tile =>
    cases hsb : (scrollbarExtraOption g st w).isNone with
    | true => exact ⟨Preserves.refl st, before, zoomBefore⟩
    | false =>
    simp only [Bind.bind]
    let plain := mixedUnzoom w l
    let l' := plain.floating.getD l
    let startLayout : Layout := { w.layout with root := tile, manual := none }
    let target : Window := { w with layout := startLayout }
    have htileWf : WF tile := (before w live).tiled l data tile htile
    have hl'Tiles : l'.root.tiles = some tile := props.2.2.1.trans htile
    have hl'Nd : l'.root.owned.Nodup := by
      rw [Floating.Tree.owned_eq_classes, props.2.1]
      exact (before w live).unique l data
    have hdims : 1 ≤ l'.width ∧ 1 ≤ l'.height := by
      rw [props.2.2.2.2.2.2.2.1, props.2.2.2.2.2.2.2.2]
      exact (before w live).dimensions l data
    have hvpNone (root' : Floating.Tree) (hcls : root'.paneClasses = l'.root.paneClasses) :
        BoundedViewport { l' with root := root' } := by
      intro tree ht
      have ⟨hb, hfl⟩ := props.2.2.2.2.2.1 tree ht
      refine ⟨hb, fun p hp hpf => ?_⟩
      rw [tree_isFloat_of_paneClasses hcls p.1]
      exact hfl p hp hpf
    let GoodWin (cur : Window) : Prop :=
      cur.id = w.id ∧ cur.panes = w.panes ∧ cur.layout = w.layout ∧
        cur.zoom = none ∧ cur.Valid ∧ FloatingOK cur
    have hgoodStart : GoodWin plain :=
      ⟨mixedUnzoom_id w l, mixedUnzoom_panes w l, mixedUnzoom_layout w l,
        mixedUnzoom_zoom w l, mixedUnzoom_valid w l (wf.windowsValid w live),
        (mixedUnzoom_window_invariants_any (g := g) (st := st) data (before w live)).1⟩
    have hgoodReplace : ∀ cur, GoodWin cur →
        Preserves st (replaceWindow st cur) ∧
          FloatingOKState (replaceWindow st cur) ∧
          ZoomOKState g (replaceWindow st cur) := by
      intro cur ⟨hk, hp, hl, hz, hv, hfl⟩
      have hpr := replace_metadata_of_mem wf live hk hv
        (congrArg (List.map Pane.id) hp) (congrArg Layout.root hl).symm
      have hzk : ZoomOK g st cur := by
        intro cache imp
        rw [hz] at imp
        cases imp
      have hst := replaceMixed_invariants wf live before zoomBefore hk hv hp hl ⟨hfl, hzk⟩
      exact ⟨hpr, hst.2.1, hst.2.2⟩
    generalize hLoop : (forIn (paneResizeArguments g st target cmd id)
      (none, startLayout, plain) _ : Id (Option Step × Layout × Window)) = loop
    let Inv (b : Option Step × Layout × Window) : Prop :=
      (∀ r, b.1 = some r → Preserves st r.state ∧ FloatingOKState r.state ∧ ZoomOKState g r.state) ∧
      (WF b.2.1.root ∧ b.2.1.root.shape = tile.shape) ∧
      GoodWin b.2.2
    have hInv : Inv loop := by
      rw [← hLoop]
      apply forIn_keeps (P := Inv)
      · exact ⟨by simp, ⟨htileWf, rfl⟩, hgoodStart⟩
      · intro arg hm b hb
        rcases arg with err | operation
        · refine ⟨?_, hb.2.1, hb.2.2⟩
          intro r hr
          cases hr
          exact hgoodReplace b.2.2 hb.2.2
        · have hkind := paneResizeArguments_kind g st target cmd id hm
          have hfrom := resizeBorderStep_from (paneBorder g st w) b.2.1 operation
            (extra := scrollbarExtra g st w) hkind
          have hwf' : WF (resizeBorderStep (paneBorder g st w) b.2.1 operation (scrollbarExtra g st w)).root :=
            hfrom.geometry hb.2.1.1
          have hshape' : (resizeBorderStep (paneBorder g st w) b.2.1 operation (scrollbarExtra g st w)).root.shape = tile.shape :=
            (resizeBorderStep_shape (paneBorder g st w) b.2.1 operation (extra := scrollbarExtra g st w) hkind).trans hb.2.1.2
          let nextLayout := resizeBorderStep (paneBorder g st w) b.2.1 operation (scrollbarExtra g st w)
          let restored := l'.root.restoreTileSizes (nextLayout.root.panes 0 0)
          let root' := restored.fixOffsets 0 0
          have hspec := Floating.Tree.restoreTileSizes_wf_of_shape hl'Nd hl'Tiles hshape' hwf'
          have hcls : root'.paneClasses = l'.root.paneClasses :=
            (Floating.Tree.fixOffsets_paneClasses _ 0 0).trans
              (Floating.Tree.restoreTileSizes_paneClasses _ _)
          have hbd : root'.Bounded :=
            Floating.Tree.fixOffsets_bounded _ 0 0
              (Floating.Tree.restoreTileSizes_bounded _ _ props.2.2.2.2.1)
          have htiles' : root'.tiles = some nextLayout.root :=
            (Floating.Tree.fixOffsets_tiles _ 0 0).trans hspec.1
          have hfits' : root'.geometryFits = true :=
            (Floating.Tree.fixOffsets_geometryFits _ 0 0).trans hspec.2.1
          have ⟨hk, hp, hl, hz, hv, _⟩ := hb.2.2
          have hflNext : FloatingOK { b.2.2 with floating := some { l' with root := root' } } := by
            constructor <;> intro stored same <;> simp only [Option.some.injEq] at same <;> subst stored
            · rw [hp, hcls, props.2.1]
              exact (before w live).members l data
            · rw [hcls, props.2.1]
              exact (before w live).unique l data
            · rw [hp]
              exact props.2.2.2.2.2.2.1.trans ((before w live).stack l data)
            · exact hbd
            · exact hvpNone root' hcls
            · intro c hc
              rw [htiles'] at hc
              cases hc
              exact hwf'
            · exact hfits'
            · exact hdims
          refine ⟨by simp, ⟨hwf', hshape'⟩, hk, hp, hl, hz,
            ⟨hv.layoutHasPane, hv.paneOrder, hv.paneCells, hv.activePane, hv.lastPanes⟩, hflNext⟩
    cases hres : loop.1 with
    | some r => exact hInv.1 r hres
    | none =>
      have ⟨hk, hp, hl, hz, hv, hfl⟩ := hInv.2.2
      have hgeomFl : FloatingOK (floatWindowWith loop.2.2
          ((loop.2.2.floating.getD l').fixStatus (Formats.paneStatus (zoomContext g) st plain))) := by
        cases hlf : loop.2.2.floating with
        | none =>
          simp only [Option.getD_none]
          constructor <;> intro stored same <;> simp only [floatWindowWith, Option.some.injEq] at same <;>
            subst stored
          · change (l'.root.paneClasses.map Prod.fst).Perm (loop.2.2.panes.map Pane.id)
            rw [hp, props.2.1]; exact (before w live).members l data
          · change (l'.root.paneClasses.map Prod.fst).Nodup
            rw [props.2.1]; exact (before w live).unique l data
          · change l'.zOrder.Perm (loop.2.2.panes.map Pane.id)
            rw [hp]; exact props.2.2.2.2.2.2.1.trans ((before w live).stack l data)
          · exact props.2.2.2.2.1
          · exact props.2.2.2.2.2.1
          · intro c hc; exact (before w live).tiled l data c (props.2.2.1 ▸ hc)
          · exact props.2.2.2.1
          · exact hdims
        | some lf =>
          simp only [Option.getD_some]
          constructor <;> intro stored same <;> simp only [floatWindowWith, Option.some.injEq] at same <;>
            subst stored
          · exact hfl.members lf hlf
          · exact hfl.unique lf hlf
          · exact hfl.stack lf hlf
          · exact hfl.geometry lf hlf
          · exact hfl.liveGeometry lf hlf
          · exact hfl.tiled lf hlf
          · exact hfl.fits lf hlf
          · exact hfl.dimensions lf hlf
      have hfinal : GoodWin (floatWindowWith loop.2.2
          ((loop.2.2.floating.getD l').fixStatus (Formats.paneStatus (zoomContext g) st plain))) :=
        ⟨hk, hp, hl, hz, floatWindowWith_valid _ _ hv, hgeomFl⟩
      exact hgoodReplace _ hfinal

theorem runFloating_resize_all {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "resize-pane")
    (flags : (has cmd 'M' || has cmd 'T' || has cmd 'Z') = false)
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (data : w.floating = some l) (live : w ∈ st.windows)
    (wf : WellFormed st) (before : FloatingOKState st) (zoomBefore : ZoomOKState g st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧ ZoomOKState g step.state := by
  have noM : has cmd 'M' = false := by cases a : has cmd 'M' <;> simp_all
  have noT : has cmd 'T' = false := by cases a : has cmd 'T' <;> simp_all
  have noZ : has cmd 'Z' = false := by cases a : has cmd 'Z' <;> simp_all
  unfold runFloatingUnchecked at ran
  let engine := floatingTargetGiven g st cmd
  let id := t.pane.getD w.focus.active
  let resized := if w.zoom.isSome && Formats.paneIsFloating w id then
      resizeOverZoomFloating engine st cmd w l id
    else if l.root.isFloat id then resizeFloating engine st cmd w l id
    else resizeMixedTile engine st cmd w l id
  have dispatch : floatTransition g st inv cmd = some resized := by
    unfold floatTransition
    rw [name]
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [show ("resize-pane" == "new-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show ("resize-pane" == "break-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show (!["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
        "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
        "previous-layout"].contains "resize-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "resize-pane") = false from rfl,
      ite_eq_right Bool.false_ne_true, target]
    dsimp only
    rw [show ("resize-pane" == "swap-pane") = false from rfl,
      show ("resize-pane" == "join-pane") = false from rfl,
      show ("resize-pane" == "move-pane") = false from rfl,
      Bool.false_or, Bool.false_and, Bool.false_and, Bool.false_or, ite_eq_right Bool.false_ne_true,
      show ("resize-pane" == "select-layout") = false from rfl,
      Bool.false_and, Bool.false_and, ite_eq_right Bool.false_ne_true, data]
    dsimp only
    rw [show ("resize-pane" == "split-window") = false from rfl, ite_eq_right Bool.false_ne_true,
      show ("resize-pane" == "resize-pane") = true from rfl, ite_eq_left rfl,
      noT, noM, Bool.false_or, ite_eq_right Bool.false_ne_true, noZ, ite_eq_right Bool.false_ne_true]
    dsimp only [engine, id, resized]
    split <;> rfl
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property (P := fun out => WellFormed out ∧ FloatingOKState out ∧ ZoomOKState g out)
    ⟨wf, before, zoomBefore⟩
  unfold resized
  split
  · rename_i zoomed
    have effect := resizeOverZoomFloating_invariants (g := engine) (cmd := cmd) (id := id)
      wf live data (Bool.and_eq_true_iff.mp zoomed).1 before zoomBefore
    exact ⟨(resizeOverZoomFloating_effect wf live).wf wf, effect.1, effect.2.1⟩
  · split
    · exact ⟨(resizeFloating_effect wf live).wf wf,
        resizeFloating_preserves_floatingOK before live data,
        resizeFloating_zoomOK zoomBefore⟩
    · have h := resizeMixedTile_invariants (g := engine) (cmd := cmd) (id := id) wf live data before
        (fun x hx => zoomOK_options_frame rfl rfl (zoomBefore x hx))
      exact ⟨h.1.wf wf, h.2.1, fun x hx => zoomOK_options_frame rfl rfl (h.2.2 x hx)⟩

theorem fitMixed_invariants (g : Given) (st : State) {l : Floating.Layout} {width height : Nat}
    {border : Option Bool} {extra : Nat}
    (nd : l.root.owned.Nodup) (bounds : l.root.Bounded)
    (tiled : ∀ c, l.root.tiles = some c → WF c) (fits : l.root.geometryFits = true)
    (hw1 : 1 ≤ width) (hw2 : width < 4294967296)
    (hh1 : 1 ≤ height) (hh2 : height < 4294967296) :
    let out := fitMixed g st l width height border extra
    out.root.paneClasses = l.root.paneClasses ∧
      out.root.Bounded ∧
      (∀ c, out.root.tiles = some c → WF c) ∧
      out.root.geometryFits = true ∧
      out.zOrder = l.zOrder ∧
      out.live = l.live ∧
      (1 ≤ out.width ∧ 1 ≤ out.height) := by
  have hclamp := Floating.Tree.clampFloat_spec l.root width height
    (fun id => (floatBorder g st id).toNat) hw2 hh2 bounds
  unfold fitMixed
  dsimp only
  cases ht : (l.root.clampFloat width height fun id => (floatBorder g st id).toNat).tiles with
  | none =>
    cases hcl : l.root.clampFloat width height (fun id => (floatBorder g st id).toNat) with
    | pane id r fl =>
      simp only [hcl] at ht hclamp ⊢
      exact ⟨hclamp.1, hclamp.2.2.2, (fun c hc => by rw [ht] at hc; cases hc),
        hclamp.2.2.1.trans fits, trivial, trivial, hw1, hh1⟩
    | node d r cs =>
      simp only [hcl] at ht hclamp ⊢
      have hnone : Floating.Tree.tilesList cs = [] := by
        unfold Floating.Tree.tiles at ht
        cases htl : Floating.Tree.tilesList cs with
        | nil => rfl
        | cons x xs => cases xs <;> simp [htl] at ht
      have hfil : cs.filter Floating.Tree.tiled = [] := by
        have haux : ∀ ts : List Floating.Tree, Floating.Tree.tilesList ts = [] →
            ts.filter Floating.Tree.tiled = [] := by
          intro ts hts
          induction ts with
          | nil => rfl
          | cons c rest ih =>
            unfold Floating.Tree.tilesList at hts
            have hparts := List.append_eq_nil_iff.mp hts
            have hcNone : c.tiles = none := by
              cases hct : c.tiles with
              | none => rfl
              | some _ => simp [hct] at hparts
            have hctd : c.tiled = false := by simp [Floating.Tree.tiled, hcNone]
            simp [List.filter, hctd, ih hparts.2]
        exact haux cs hnone
      refine ⟨hclamp.1, hclamp.2.2.2, ?_, ?_, trivial, trivial,
        Nat.le_trans hw1 (Nat.le_max_left _ _), Nat.le_trans hh1 (Nat.le_max_left _ _)⟩
      · intro c hc
        simp [Floating.Tree.tiles, hnone] at hc
      · simp [Floating.Tree.geometryFits, hfil]
  | some tile =>
    simp only
    have htileWf : WF tile := tiled tile (hclamp.2.1 ▸ ht)
    have hresWf : WF (Tmuxspec.resizeWindowBorder border extra width height tile) :=
      wf_resizeWindowBorder border extra width height tile htileWf
    have hshape : (Tmuxspec.resizeWindowBorder border extra width height tile).shape = tile.shape :=
      shape_resizeWindowBorder border extra width height tile
    have hndClamp : (l.root.clampFloat width height fun id => (floatBorder g st id).toNat).owned.Nodup := by
      rw [Floating.Tree.owned_eq_classes, hclamp.1, ← Floating.Tree.owned_eq_classes]
      exact nd
    have hspec := Floating.Tree.restoreTileSizes_wf_of_shape hndClamp ht hshape hresWf
    have hsizes := LayoutV1.wf_sizes hresWf
    refine ⟨(Floating.Tree.fixOffsets_paneClasses _ 0 0).trans
        ((Floating.Tree.restoreTileSizes_paneClasses _ _).trans hclamp.1),
      Floating.Tree.fixOffsets_bounded _ 0 0
        (Floating.Tree.restoreTileSizes_bounded _ _ hclamp.2.2.2),
      fun c hc => ?_,
      (Floating.Tree.fixOffsets_geometryFits _ 0 0).trans hspec.2.1,
      trivial, trivial, hsizes⟩
    rw [Floating.Tree.fixOffsets_tiles, hspec.1] at hc
    cases hc
    exact hresWf

theorem resizeMixedWindow_invariants {g : Given} {st : State} {cmd : Command}
    {w : Window} {l : Floating.Layout} {session : Option Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (before : FloatingOKState st) (zoomBefore : ZoomOKState g st) :
    WellFormed (resizeMixedWindow g st cmd w l session).state ∧
      FloatingOKState (resizeMixedWindow g st cmd w l session).state ∧
      ZoomOKState g (resizeMixedWindow g st cmd w l session).state := by
  have props := mixedUnzoom_floating_props data (before w live)
  have hstep (x y : Nat) :
      let manual := requestedWindowSize g st w session cmd (x, y)
      let plain := mixedUnzoom w l
      let layout := fitMixed g st (plain.floating.getD l) manual.1 manual.2 (paneBorder g st w) (scrollbarExtra g st w)
      let fixed := layout.fixStatus (Formats.paneStatus (zoomContext g) st plain)
      let resized := { plain with floating := some fixed, layout := { w.layout with manual := some manual } }
      let styled := setNumber st (.window w.id) "window-size" 2
      let updated := if w.zoom.isSome then mixedZoom g styled resized fixed (mixedZoomTarget w) else resized
      let next := replaceWindow styled updated
      WellFormed next ∧ FloatingOKState next ∧ ZoomOKState g next := by
    let manual := requestedWindowSize g st w session cmd (x, y)
    let plain := mixedUnzoom w l
    let l' := plain.floating.getD l
    let layout := fitMixed g st l' manual.1 manual.2 (paneBorder g st w) (scrollbarExtra g st w)
    let fixed := layout.fixStatus (Formats.paneStatus (zoomContext g) st plain)
    let resized := { plain with floating := some fixed, layout := { w.layout with manual := some manual } }
    let styled := setNumber st (.window w.id) "window-size" 2
    let updated := if w.zoom.isSome then mixedZoom g styled resized fixed (mixedZoomTarget w) else resized
    let next := replaceWindow styled updated
    change WellFormed next ∧ FloatingOKState next ∧ ZoomOKState g next
    have hnd : l'.root.owned.Nodup := by
      rw [Floating.Tree.owned_eq_classes, props.2.1]
      exact (before w live).unique l data
    have hman : 1 ≤ manual.1 ∧ manual.1 < 4294967296 ∧ 1 ≤ manual.2 ∧ manual.2 < 4294967296 := by
      dsimp only [manual, requestedWindowSize]; omega
    have hfit := fitMixed_invariants (border := paneBorder g st w) (extra := scrollbarExtra g st w)
      g st hnd props.2.2.2.2.1
      (fun c hc => (before w live).tiled l data c (props.2.2.1 ▸ hc))
      props.2.2.2.1 hman.1 hman.2.1 hman.2.2.1 hman.2.2.2
    have hvp : BoundedViewport fixed := by
      intro tree ht
      have ht' : l'.live.map Prod.snd = some tree := by
        change layout.live.map Prod.snd = some tree at ht
        rwa [hfit.2.2.2.2.2.1] at ht
      have ⟨hb, hfl⟩ := props.2.2.2.2.2.1 tree ht'
      refine ⟨hb, fun p hp hpf => ?_⟩
      change layout.root.isFloat p.1 = true
      rw [tree_isFloat_of_paneClasses hfit.1 p.1]
      exact hfl p hp hpf
    have hflResized : FloatingOK resized := by
      constructor <;> intro stored same <;> simp only [resized, Option.some.injEq] at same <;>
        subst stored
      · change (layout.root.paneClasses.map Prod.fst).Perm (plain.panes.map Pane.id)
        rw [mixedUnzoom_panes, hfit.1, props.2.1]
        exact (before w live).members l data
      · change (layout.root.paneClasses.map Prod.fst).Nodup
        rw [hfit.1, props.2.1]
        exact (before w live).unique l data
      · change layout.zOrder.Perm (plain.panes.map Pane.id)
        rw [mixedUnzoom_panes, hfit.2.2.2.2.1]
        exact props.2.2.2.2.2.2.1.trans ((before w live).stack l data)
      · exact hfit.2.1
      · exact hvp
      · exact hfit.2.2.1
      · exact hfit.2.2.2.1
      · exact hfit.2.2.2.2.2.2
    have hstyledWf : WellFormed styled := (setOption_preserves _ _ _ _).wf wf
    have prior : plain.Valid := mixedUnzoom_valid w l (wf.windowsValid w live)
    have hvalResized : resized.Valid := by
      have root := mixedUnzoom_layout w l
      have cells : resized.layout.paneIds = plain.layout.paneIds := by
        rw [root]; rfl
      have ids : resized.layout.root.paneIds = plain.layout.root.paneIds := by simp [resized, plain, root]
      exact ⟨ids.symm ▸ prior.layoutHasPane, cells.symm ▸ prior.paneOrder,
        cells.symm ▸ ids.symm ▸ prior.paneCells, prior.activePane, prior.lastPanes⟩
    have hkey : updated.id = w.id := by
      cases hz : w.zoom.isSome <;> simp [updated, resized, plain, hz, mixedZoom_id, mixedUnzoom_id]
    have hpanes : updated.panes = w.panes := by
      cases hz : w.zoom.isSome <;> simp [updated, resized, plain, hz, mixedZoom_ids, mixedUnzoom_panes]
    have hroot : w.layout.root = updated.layout.root := by
      cases hz : w.zoom.isSome <;> simp [updated, resized, hz, mixedZoom_layout]
    have hvalUpdated : updated.Valid := by
      cases hz : w.zoom.isSome <;> simp only [updated, hz, Bool.false_eq_true, ite_false, ite_true]
      · exact hvalResized
      · exact mixedZoom_valid _ _ _ _ _ hvalResized
    have hnextWf : WellFormed next :=
      (replace_metadata_of_mem hstyledWf live hkey hvalUpdated
        (congrArg (List.map Pane.id) hpanes) hroot).wf hstyledWf
    have hupdInv : FloatingOK updated ∧ ZoomOK g styled updated := by
      cases hz : w.zoom with
      | none =>
        simp only [updated, hz, Option.isSome_none, Bool.false_eq_true, ite_false]
        refine ⟨hflResized, fun cache imp => ?_⟩
        change plain.zoom = some cache at imp
        rw [mixedUnzoom_zoom] at imp
        cases imp
      | some cache =>
        simp only [updated, hz, Option.isSome_some, ite_true]
        have ⟨hwfTile, hmany, _⟩ := zoomBefore w live cache hz
        have hmany' : 1 < resized.panes.length := by
          simpa [resized, plain, mixedUnzoom_panes] using hmany
        have hwfTile' : WF resized.layout.root := hwfTile
        have hndResized : (resized.panes.map Pane.id).Nodup := by
          simpa [resized, plain, mixedUnzoom_panes] using windowPaneIds_unique wf live
        have stayOrder : (if fixed.root.isFloat (mixedZoomTarget w) then
            fixed.zOrder.erase (mixedZoomTarget w) ++ [mixedZoomTarget w]
            else fixed.zOrder).Perm fixed.zOrder := by
          split
          next hit =>
            have inOrder := float_member_stack hflResized rfl hit
            exact List.perm_append_comm.trans (List.perm_cons_erase inOrder).symm
          next => exact .refl _
        constructor
        · constructor <;> intro stored same <;>
            simp only [mixedZoom, Nat.not_le.mpr hmany', ite_false, Option.some.injEq] at same <;>
            subst stored
          · simpa [mixedZoom, Nat.not_le.mpr hmany'] using hflResized.members fixed rfl
          · exact hflResized.unique fixed rfl
          · simpa [mixedZoom, Nat.not_le.mpr hmany'] using stayOrder.trans (hflResized.stack fixed rfl)
          · exact hflResized.geometry fixed rfl
          · intro tree present
            simp only [Option.map_some, Option.some.injEq] at present
            subst tree
            exact ⟨mixedZoom_overlays_bounded _ _ _ _ (hflResized.geometry fixed rfl)
                (by simp [Floating.Tree.Bounded, Floating.Tree.leaves]),
              mixedZoom_overlays_liveFloats _ _ _ _ (by simp [Floating.Tree.leaves])⟩
          · exact hflResized.tiled fixed rfl
          · exact hflResized.fits fixed rfl
          · exact hflResized.dimensions fixed rfl
        · apply zoomOK_from_rectangles
            (rects := zoomRects g styled resized none (zoomBars (zoomContext g) styled resized))
            (unfitted := none) (bars := zoomBars (zoomContext g) styled resized) (kept := [])
            (mixedZoom_valid _ _ _ _ _ hvalResized)
          · simpa only [mixedZoom_layout] using hwfTile'
          · simpa only [mixedZoom_ids] using hmany'
          · simp [mixedZoom, Nat.not_le.mpr hmany']
          · simpa only [mixedZoom_ids] using hndResized
          · intro other impossible
            cases impossible
          · simp [zoomRects, zoomRectsAt, fittedRectAt, mixedZoom, Nat.not_le.mpr hmany', Formats.unzoomedPaneRectAt, resized,
              Formats.paneRectInStatus, Formats.paneStatus]
    refine ⟨hnextWf, ?_, ?_⟩
    · intro out mem
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
      change (if old.id == updated.id then updated else old) = out at eq
      split at eq
      · exact eq ▸ hupdInv.1
      · exact eq ▸ before old oldMem
    · intro out mem
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
      change (if old.id == updated.id then updated else old) = out at eq
      split at eq
      · subst out
        exact zoomOK_options_frame rfl rfl hupdInv.2
      · rename_i hne
        subst out
        have hneId : old.id ≠ w.id := by
          intro heq
          apply hne
          simp [heq, hkey]
        exact zoomOK_paneStatus_frame
          (paneStatus_setWindowOption_other _ _ _ _ _ _ hneId).symm (zoomBefore old oldMem)
  unfold resizeMixedWindow
  dsimp only [Id.run, Pure.pure]
  split
  · split
    · split
      · by_cases hsb : (scrollbarExtraOption g st w).isNone = true
        · rw [ite_eq_left hsb]; exact ⟨wf, before, zoomBefore⟩
        · rw [ite_eq_right hsb]; exact hstep _ _
      · exact ⟨wf, before, zoomBefore⟩
    · exact ⟨wf, before, zoomBefore⟩
  · exact ⟨wf, before, zoomBefore⟩

theorem runFloating_resizeWindow_invariants {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "resize-window")
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .window = some (t, w))
    (data : w.floating = some l) (live : w ∈ st.windows)
    (wf : WellFormed st) (before : FloatingOKState st) (zoomBefore : ZoomOKState g st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧ ZoomOKState g step.state := by
  unfold runFloatingUnchecked at ran
  have dispatch : floatTransition g st inv cmd =
      some (resizeMixedWindow (floatingTargetGiven g st cmd) st cmd w l t.session) := by
    unfold floatTransition
    rw [name]
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [show ("resize-window" == "new-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show ("resize-window" == "break-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show (!["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
        "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
        "previous-layout"].contains "resize-window") = false from rfl, ite_eq_right Bool.false_ne_true,
      show (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "resize-window") = true from rfl,
      ite_eq_left rfl, target]
    dsimp only
    rw [show ("resize-window" == "swap-pane") = false from rfl,
      show ("resize-window" == "join-pane") = false from rfl,
      show ("resize-window" == "move-pane") = false from rfl,
      Bool.false_or, Bool.false_and, Bool.false_and, Bool.false_or, ite_eq_right Bool.false_ne_true,
      show ("resize-window" == "select-layout") = false from rfl,
      Bool.false_and, Bool.false_and, ite_eq_right Bool.false_ne_true, data]
    dsimp only
    rw [show ("resize-window" == "split-window") = false from rfl, ite_eq_right Bool.false_ne_true,
      show ("resize-window" == "resize-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      Bool.false_and, ite_eq_right Bool.false_ne_true,
      show ("resize-window" == "kill-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show ("resize-window" == "rotate-window") = false from rfl, ite_eq_right Bool.false_ne_true,
      show ("resize-window" == "resize-window") = true from rfl, ite_eq_left rfl]
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property (P := fun out => WellFormed out ∧ FloatingOKState out ∧ ZoomOKState g out)
    ⟨wf, before, zoomBefore⟩
  have h := resizeMixedWindow_invariants (g := floatingTargetGiven g st cmd) (cmd := cmd)
    (session := t.session) wf live data before (fun x hx => zoomOK_options_frame rfl rfl (zoomBefore x hx))
  exact ⟨h.1, h.2.1, fun x hx => zoomOK_options_frame rfl rfl (h.2.2 x hx)⟩

end Tmuxspec.Server.Panes
