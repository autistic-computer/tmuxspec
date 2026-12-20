import Tmuxspec.Server.PanesFloatingPresetThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds
open Tmuxspec.Parse (bytes)

def ArrangeMixedChoiceFits (g : Given) (st : State) (w : Window) (l : Floating.Layout)
    (choice : Cmd) : Prop :=
  match choice with
  | .selectLayout raw =>
    LayoutV2.isJson raw = false → LayoutV1.tilingInput raw = true
  | .preset p =>
    ∀ tiles, l.root.tiles = some tiles →
      let ids := (w.panes.map Pane.id).filter (fun id => !l.root.isFloat id)
      p.Fits tiles ids (presetOptions g st w) ∧
        (2 ≤ ids.length → tiles.sx < 2147483647 ∧ tiles.sy < 2147483647 ∧ 2 * ids.length < 2147483647)
  | .spread pid =>
    ∀ tiles, l.root.tiles = some tiles → SpreadSafe pid tiles (scrollbarExtra g st w)
  | _ => True

def ArrangeMixedFits (g : Given) (st : State) (cmd : Command) (mode : LayoutSelection)
    (t : Find.FindState) (w : Window) (l : Floating.Layout) : Prop :=
  ∀ choice, arrangeMixedChoice mode st cmd t w = some choice →
    ArrangeMixedChoiceFits g st w l choice

theorem arrangeMixedStep_invariants {g h : Given} {st saved : State} {hook : String}
    {w shell : Window} {l1 : Floating.Layout} {choice : Cmd}
    (wf : WellFormed st) (live : w ∈ st.windows)
    (hwfSaved : WellFormed saved) (hshMemSaved : shell ∈ saved.windows)
    (hshId : shell.id = w.id) (hshPanes : shell.panes = w.panes)
    (hshLayout : shell.layout = w.layout) (hshZoom : shell.zoom = none)
    (hshValid : shell.Valid)
    (hshFl : FloatingOK shell) (hl1Fl : FloatingOK { shell with floating := some l1 })
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st)
    (hsavedFl : FloatingOKState saved) (hsavedZoom : ZoomOKState g saved) (hsavedTiled : AllTiled saved)
    (hfailInv : WellFormed (replaceWindow st shell) ∧ FloatingOKState (replaceWindow st shell) ∧
      ZoomOKState g (replaceWindow st shell) ∧ AllTiled (replaceWindow st shell))
    (hchoiceCase : (∃ p, choice = .preset p) ∨ (∃ pid, choice = .spread pid) ∨
      (∃ raw, choice = .selectLayout raw))
    (hfit : ArrangeMixedChoiceFits h st w l1 choice) :
    let step := arrangeMixedStep h st saved hook w shell l1 choice
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  have hndPanes : (w.panes.map Pane.id).Nodup := windowPaneIds_unique wf live
  have hl1Bd : l1.root.Bounded := hl1Fl.geometry l1 rfl
  have hl1Nd : l1.root.owned.Nodup := by
    rw [Floating.Tree.owned_eq_classes]; exact hl1Fl.unique l1 rfl
  have hl1Own : l1.root.owned.Perm (w.panes.map Pane.id) := by
    rw [Floating.Tree.owned_eq_classes, ← hshPanes]; exact hl1Fl.members l1 rfl
  have hfinish : ∀ (changed : Floating.Tree) (afterRoot : Cell) (lastP : Option Preset) (doFix : Bool),
      changed.owned.Perm (w.panes.map Pane.id) →
      changed.owned.Nodup →
      changed.Bounded →
      (∀ c, changed.tiles = some c → WF c) →
      changed.geometryFits = true →
      WF afterRoot →
      let data : Floating.Layout := { l1 with root := changed, width := afterRoot.sx, height := afterRoot.sy, live := none }
      let fixed := if doFix then data.fixStatus (Formats.paneStatus (zoomContext h) st w) else data
      let updated : Window := { floatWindowWith shell fixed with layout := { shell.layout with lastPreset := lastP } }
      WellFormed (replaceWindow saved updated) ∧
        FloatingOKState (replaceWindow saved updated) ∧
        ZoomOKState g (replaceWindow saved updated) ∧
        AllTiled (replaceWindow saved updated) := by
    intro changed afterRoot lastP doFix hown hnd hbd hwfC hgf hwfAfter
    intro data fixed updated
    have hupdValid : updated.Valid :=
      ⟨hshValid.layoutHasPane, hshValid.paneOrder, hshValid.paneCells, hshValid.activePane, hshValid.lastPanes⟩
    have hupdFl : FloatingOK updated := by
      have hl1Stack : l1.zOrder.Perm (w.panes.map Pane.id) := by
        have hst := hl1Fl.stack l1 rfl
        dsimp only at hst
        rw [hshPanes] at hst
        exact hst
      have hfxRoot : fixed.root = changed := by cases doFix <;> rfl
      have hfxZ : fixed.zOrder = l1.zOrder := by cases doFix <;> rfl
      have hfxLive : fixed.live = none := by cases doFix <;> rfl
      have hfxW : fixed.width = afterRoot.sx := by cases doFix <;> rfl
      have hfxH : fixed.height = afterRoot.sy := by cases doFix <;> rfl
      constructor <;> intro stored eq <;> cases eq
      · dsimp only [updated, floatWindowWith]
        rw [hfxRoot, ← Floating.Tree.owned_eq_classes, hshPanes]
        exact hown
      · rw [hfxRoot, ← Floating.Tree.owned_eq_classes]
        exact hnd
      · dsimp only [updated, floatWindowWith]
        rw [hfxZ, hshPanes]
        exact hl1Stack
      · rw [hfxRoot]; exact hbd
      · intro tree hlv; simp [hfxLive] at hlv
      · intro c hc; rw [hfxRoot] at hc; exact hwfC c hc
      · rw [hfxRoot]; exact hgf
      · rw [hfxW, hfxH]; exact ⟨wf_sz_pos afterRoot hwfAfter .lr, wf_sz_pos afterRoot hwfAfter .tb⟩
    have hpr := replace_metadata_of_mem (w := updated) hwfSaved hshMemSaved rfl hupdValid rfl rfl
    refine ⟨hpr.wf hwfSaved, ?_, ?_, hpr.geometry.allTiled hsavedTiled⟩
    · intro u hu
      obtain ⟨oldW, oldMem, eq⟩ := List.mem_map.mp hu
      change (if oldW.id == updated.id then updated else oldW) = u at eq
      split at eq
      · exact eq ▸ hupdFl
      · exact eq ▸ hsavedFl oldW oldMem
    · intro u hu
      obtain ⟨oldW, oldMem, eq⟩ := List.mem_map.mp hu
      change (if oldW.id == updated.id then updated else oldW) = u at eq
      split at eq
      · subst eq; intro cache hit; simp [updated, floatWindowWith, hshZoom] at hit
      · subst eq; exact zoomOK_options_frame rfl rfl (hsavedZoom oldW oldMem)
  let P : Step → Prop := fun s =>
    WellFormed s.state ∧ FloatingOKState s.state ∧ ZoomOKState g s.state ∧ AllTiled s.state
  suffices hP : P (arrangeMixedStep h st saved hook w shell l1 choice) from hP
  rcases hchoiceCase with ⟨p, rfl⟩ | ⟨pid, rfl⟩ | ⟨raw, rfl⟩
  · unfold arrangeMixedStep
    dsimp only [Id.run, Pure.pure, ArrangeMixedChoiceFits] at hfit ⊢
    cases htiles : l1.root.tiles with
    | none =>
      simp only [htiles]
      exact ⟨hwfSaved, hsavedFl, hsavedZoom, hsavedTiled⟩
    | some tiles =>
      have hwfTiles : WF tiles := hl1Fl.tiled l1 rfl tiles htiles
      obtain ⟨hpFit, hpBounds⟩ := hfit tiles htiles
      simp only [htiles]
      let ids := (w.panes.map Pane.id).filter (fun id => !l1.root.isFloat id)
      by_cases hle1 : ids.length ≤ 1
      · have hselAux : ∀ xs : List Nat, xs.length ≤ 1 → p.select tiles xs (presetOptions h st w) = some tiles := by
          intro xs hx
          cases xs with
          | nil => rfl
          | cons _ r => cases r with | nil => rfl | cons _ _ => simp at hx
        have hsel := hselAux ids hle1
        let inputL : Layout := { w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w }
        let doneL : Layout := { inputL with root := tiles, paneOrder := some ids, lastPreset := some p }
        have hexec : ({ w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w } : Layout).exec (.preset p) (scrollbarExtra h st w) = .done doneL := by
          simp [doneL, inputL, Layout.exec, Layout.paneIds, hsel]
        have hle1' : ((w.panes.map Pane.id).filter (fun id => !l1.root.isFloat id)).length ≤ 1 := hle1
        dsimp only [ids] at hexec
        by_cases hsb : (scrollbarExtraOption h st w).isNone = true
        · simp only [hexec, hsb, ite_true]
          exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
        simp only [hexec, hsb, Bool.false_eq_true, ite_false, Option.getD_some, hle1', ite_true]
        let doneFitted := doneL.refitBorder (paneBorder h st w) (scrollbarExtra h st w)
        exact hfinish l1.root doneFitted.root doneFitted.lastPreset false hl1Own hl1Nd hl1Bd
          (hl1Fl.tiled l1 rfl) (hl1Fl.fits l1 rfl) (wf_refitBorder _ _ doneL hwfTiles)
      · have hge2 : 2 ≤ ids.length := by omega
        obtain ⟨hxLt, hyLt, hnLt⟩ := hpBounds hge2
        obtain ⟨r, hsel, hrIds, hrSh⟩ := preset_some_and_shape p tiles ids
          (presetOptions h st w) hge2 hpFit hxLt hyLt hnLt
        have hwfR : WF r := p.select_wf tiles ids hwfTiles (presetOptions h st w) hpFit hsel
        let inputL : Layout := { w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w }
        let after0 : Layout := { inputL with root := r, paneOrder := some ids, lastPreset := some p }
        let after := after0.refitBorder (paneBorder h st w) (scrollbarExtra h st w)
        have hexec : ({ w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w } : Layout).exec (.preset p) (scrollbarExtra h st w) = .done after0 := by
          simp [after0, inputL, Layout.exec, Layout.paneIds, hsel]
        have hwfAfter : WF after.root := wf_refitBorder _ _ after0 hwfR
        have hshAfter : after.root.shape = r.shape := shape_refitBorder _ _ after0
        have hidsAfter : after.root.paneIds.Perm ids := by
          rw [LayoutIds.ids_of_shape hshAfter]; exact hrIds
        have hpl := placeLayoutFloats_spec (.preset p) (w.panes.map Pane.id) l1.root
          after.root hwfAfter hidsAfter (PresetShapeSpec_of_shape hshAfter hrSh) hl1Bd hndPanes
        have hle1' : ¬ ((w.panes.map Pane.id).filter (fun id => !l1.root.isFloat id)).length ≤ 1 := hle1
        dsimp only [ids] at hexec
        by_cases hsb : (scrollbarExtraOption h st w).isNone = true
        · simp only [hexec, hsb, ite_true]
          exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
        simp only [hexec, hsb, Bool.false_eq_true, ite_false, Option.getD_some, hle1', ite_false]
        exact hfinish _ after.root after.lastPreset true hpl.2.2.2.1 hpl.2.2.2.2 hpl.2.2.1
          (fun c hc => by rw [hpl.1] at hc; cases hc; exact hwfAfter) hpl.2.1 hwfAfter
  · unfold arrangeMixedStep
    dsimp only [Id.run, Pure.pure, ArrangeMixedChoiceFits] at hfit ⊢
    cases htiles : l1.root.tiles with
    | none =>
      simp only [htiles]
      exact ⟨hwfSaved, hsavedFl, hsavedZoom, hsavedTiled⟩
    | some tiles =>
      have hwfTiles : WF tiles := hl1Fl.tiled l1 rfl tiles htiles
      have hsafe : SpreadSafe pid tiles (scrollbarExtra h st w) := hfit tiles htiles
      simp only [htiles]
      let ids := (w.panes.map Pane.id).filter (fun id => !l1.root.isFloat id)
      let input : Layout := { w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w }
      have hspreadCase : ∀ (after : Layout) (doFix : Bool),
          WF after.root → after.root.shape = tiles.shape →
          let changed := (l1.root.restoreTileSizes (after.root.panes 0 0)).fixOffsets 0 0
          let data : Floating.Layout := { l1 with root := changed, width := after.root.sx, height := after.root.sy, live := none }
          let fixed := if doFix then data.fixStatus (Formats.paneStatus (zoomContext h) st w) else data
          let updated := { floatWindowWith shell fixed with layout := { shell.layout with lastPreset := after.lastPreset } }
          WellFormed (replaceWindow saved updated) ∧
            FloatingOKState (replaceWindow saved updated) ∧
            ZoomOKState g (replaceWindow saved updated) ∧
            AllTiled (replaceWindow saved updated) := by
        intro after doFix hwfA hshA
        obtain ⟨htRest, hgfRest, _, _⟩ :=
          Floating.Tree.restoreTileSizes_wf_of_shape hl1Nd htiles hshA hwfA
        have hclsRest := Floating.Tree.restoreTileSizes_paneClasses l1.root (after.root.panes 0 0)
        have hbdRest := Floating.Tree.restoreTileSizes_bounded l1.root (after.root.panes 0 0) hl1Bd
        have hownRest : ((l1.root.restoreTileSizes (after.root.panes 0 0)).fixOffsets 0 0).owned.Perm
            (w.panes.map Pane.id) := by
          rw [Floating.Tree.owned_eq_classes, Floating.Tree.fixOffsets_paneClasses, hclsRest,
            ← Floating.Tree.owned_eq_classes]
          exact hl1Own
        have hndRest : ((l1.root.restoreTileSizes (after.root.panes 0 0)).fixOffsets 0 0).owned.Nodup :=
          hownRest.nodup_iff.mpr hndPanes
        exact hfinish _ after.root after.lastPreset doFix hownRest hndRest
          (Floating.Tree.fixOffsets_bounded _ 0 0 hbdRest)
          (fun c hc => by rw [Floating.Tree.fixOffsets_tiles, htRest] at hc; cases hc; exact hwfA)
          (by rw [Floating.Tree.fixOffsets_geometryFits]; exact hgfRest) hwfA
      cases hsp : spreadOut pid tiles (scrollbarExtra h st w) with
      | changed r =>
        have hexec : ({ w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w } : Layout).exec (.spread pid) (scrollbarExtra h st w) = .done { input with root := r, paneOrder := some ids } := by
          simp [input, Layout.exec, Layout.paneIds, hsp]
        have hwfR : WF r := (spreadOut_wf tiles hsafe hwfTiles hsp).1
        have hshR : r.shape = tiles.shape := spreadOut_shape hsp
        let after0 : Layout := { input with root := r, paneOrder := some ids }
        let after := after0.refitBorder (paneBorder h st w) (scrollbarExtra h st w)
        have hwfA : WF after.root := wf_refitBorder _ _ after0 hwfR
        have hshA : after.root.shape = tiles.shape := (shape_refitBorder _ _ after0).trans hshR
        dsimp only [ids] at hexec
        by_cases hsb : (scrollbarExtraOption h st w).isNone = true
        · simp only [hexec, hsb, ite_true]
          exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
        simp only [hexec, hsb, Bool.false_eq_true, ite_false, Option.getD_some, Option.isSome_some, ite_true]
        exact hspreadCase after true hwfA hshA
      | missing =>
        have hexec : ({ w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w } : Layout).exec (.spread pid) (scrollbarExtra h st w) = .noop := by
          simp [Layout.exec, hsp]
        dsimp only [ids] at hexec
        by_cases hsb : (scrollbarExtraOption h st w).isNone = true
        · simp only [hexec, hsb, ite_true]
          exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
        simp only [hexec, hsb, Bool.false_eq_true, ite_false, Option.getD_none, Option.isSome_none, ite_false]
        exact hspreadCase input false hwfTiles rfl
      | unchanged =>
        have hexec : ({ w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w } : Layout).exec (.spread pid) (scrollbarExtra h st w) = .noop := by
          simp [Layout.exec, hsp]
        dsimp only [ids] at hexec
        by_cases hsb : (scrollbarExtraOption h st w).isNone = true
        · simp only [hexec, hsb, ite_true]
          exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
        simp only [hexec, hsb, Bool.false_eq_true, ite_false, Option.getD_none, Option.isSome_none, ite_false]
        exact hspreadCase input false hwfTiles rfl
      | undefined =>
        have hexec : ({ w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w } : Layout).exec (.spread pid) (scrollbarExtra h st w) = .undefined := by
          simp [Layout.exec, hsp]
        dsimp only [ids] at hexec
        by_cases hsb : (scrollbarExtraOption h st w).isNone = true
        · simp only [hexec, hsb, ite_true]
          exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
        simp only [hexec, hsb, Bool.false_eq_true, ite_false, Option.getD_none, Option.isSome_none, ite_false]
        exact hspreadCase input false hwfTiles rfl
  · unfold arrangeMixedStep
    dsimp only [Id.run, Pure.pure, ArrangeMixedChoiceFits] at hfit ⊢
    cases hjs : LayoutV2.isJson raw with
    | true =>
      simp only [hjs, ite_true]
      exact arrangeMixedJson_invariants wf live hwfSaved hshMemSaved hshId hshPanes hshLayout
        hshZoom hshValid hshFl hl1Fl beforeFl beforeZoom beforeTiled
        hsavedFl hsavedZoom hsavedTiled
    | false =>
      have hpresV1 : LayoutV1.tilingInput raw = true := hfit hjs
      simp only [hjs, Bool.false_eq_true, ite_false]
      cases htiles : l1.root.tiles with
      | none =>
        simp only [htiles]
        exact hfailInv
      | some tiles =>
        have hwfTiles : WF tiles := hl1Fl.tiled l1 rfl tiles htiles
        simp only [htiles]
        let ids := (w.panes.map Pane.id).filter (fun id => !l1.root.isFloat id)
        let input : Layout := { w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w }
        cases hsel : LayoutV1.select raw ids with
        | refused =>
          have hexec : ({ w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w } : Layout).exec (.selectLayout raw) (scrollbarExtra h st w) = .noop := by
            simp [Layout.exec, Layout.paneIds, hsel]
          dsimp only [ids] at hexec
          simp only [hexec, Option.isNone_none, ite_true, Bool.false_eq_true, ite_false, ite_self]
          exact hfailInv
        | undefined =>
          have hexec : ({ w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w } : Layout).exec (.selectLayout raw) (scrollbarExtra h st w) = .undefined := by
            simp [Layout.exec, Layout.paneIds, hsel]
          dsimp only [ids] at hexec
          simp only [hexec, Option.isNone_none, ite_true, Bool.false_eq_true, ite_false, ite_self]
          exact hfailInv
        | done r =>
          have hexec : ({ w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions h st w } : Layout).exec (.selectLayout raw) (scrollbarExtra h st w) = .done { input with root := r } := by
            simp [input, Layout.exec, Layout.paneIds, hsel]
          have hwfR : WF r :=
            (Layout.exec_spec input (.selectLayout raw) (by simp [Cmd.mayBreakTiling, hpresV1])
              hwfTiles { input with root := r } hexec).1
          have hrIds : r.paneIds = ids := LayoutV1.select_ids hsel
          let after := ({ input with root := r } : Layout).refitBorder (paneBorder h st w) (scrollbarExtra h st w)
          have hwfA : WF after.root := wf_refitBorder _ _ _ hwfR
          have hidsA : after.root.paneIds.Perm ids := by
            rw [LayoutIds.ids_of_shape (shape_refitBorder _ _ _), hrIds]
          have hpl := placeLayoutFloats_spec (.selectLayout raw) (w.panes.map Pane.id) l1.root
            after.root hwfA hidsA trivial hl1Bd hndPanes
          dsimp only [ids] at hexec
          by_cases hsb : (scrollbarExtraOption h st w).isNone = true
          · simp only [hexec, hsb, ite_true]
            exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
          simp only [hexec, hsb, Option.isNone_some, Bool.false_eq_true, ite_false, Option.getD_some]
          exact hfinish _ after.root after.lastPreset true hpl.2.2.2.1 hpl.2.2.2.2 hpl.2.2.1
            (fun c hc => by rw [hpl.1] at hc; cases hc; exact hwfA) hpl.2.1 hwfA

theorem arrangeMixed_invariants {g h : Given} {st : State} {inv : Invocation} {cmd : Command}
    {mode : LayoutSelection} {t : Find.FindState} {w : Window} {l : Floating.Layout}
    (wf : WellFormed st) (live : w ∈ st.windows)
    (hcompat : w.floating = some l ∨ (w.floating = none ∧ l.live = none))
    (hflL : FloatingOK { w with floating := some l })
    (hfits : ArrangeMixedFits h st cmd mode t w l)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    let step := arrangeMixed h st inv cmd mode t w l
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  have hshProps0 := mixedUnzoom_of_floatingOK hcompat hflL
  let shell0 := mixedUnzoom w l
  let shell := if w.zoom.isSome then fixWindowStatus h st shell0 else shell0
  let l1 := shell.floating.getD l
  have hshProps : FloatingOK shell ∧ FloatingOK { shell with floating := some l1 } ∧
      l1.root.paneClasses = l.root.paneClasses ∧ l1.root.tiles = l.root.tiles ∧
      l1.root.geometryFits = l.root.geometryFits ∧ l1.width = l.width ∧ l1.height = l.height := by
    by_cases hzm : w.zoom.isSome = true
    · have hshellEq : shell = fixWindowStatus h st shell0 := by simp [shell, hzm]
      have hflShell : FloatingOK shell := hshellEq ▸ fixWindowStatus_floatingOK hshProps0.1
      cases hfl0 : shell0.floating with
      | none =>
        have hl1Eq : l1 = l := by simp [l1, hshellEq, fixWindowStatus, hfl0]
        have h0 : (mixedUnzoom w l).floating.getD l = l := by
          change shell0.floating.getD l = l; simp [hfl0]
        have hp := hshProps0
        dsimp only at hp
        rw [h0] at hp
        rw [hl1Eq]
        refine ⟨hflShell, ?_, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
        rw [hshellEq]
        exact hp.2.1
      | some fl0 =>
        have hl1Eq : l1 = fl0.fixStatus (Formats.paneStatus (zoomContext h) st shell0) := by
          simp [l1, hshellEq, fixWindowStatus, hfl0]
        have h0 : (mixedUnzoom w l).floating.getD l = fl0 := by
          change shell0.floating.getD l = fl0; simp [hfl0]
        have hp := hshProps0
        dsimp only at hp
        rw [h0] at hp
        refine ⟨hflShell, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hEq : ({ shell with floating := some l1 } : Window) = shell := by
            simp [hshellEq, fixWindowStatus, hfl0, hl1Eq]
          rw [hEq]; exact hflShell
        · rw [hl1Eq]; exact hp.2.2.1
        · rw [hl1Eq]; exact hp.2.2.2.1
        · rw [hl1Eq]; exact hp.2.2.2.2.1
        · rw [hl1Eq]; exact hp.2.2.2.2.2.1
        · rw [hl1Eq]; exact hp.2.2.2.2.2.2
    · have hshellEq : shell = shell0 := by simp [shell, hzm]
      have hl1Eq : l1 = shell0.floating.getD l := by simp [l1, hshellEq]
      rw [hshellEq, hl1Eq]
      exact hshProps0
  have hshId : shell.id = w.id := by
    dsimp only [shell]; split
    · exact (fixWindowStatus_id _ _ _).trans (mixedUnzoom_id w l)
    · exact mixedUnzoom_id w l
  have hshPanes : shell.panes = w.panes := by
    dsimp only [shell]; split
    · exact (fixWindowStatus_panes _ _ _).trans (mixedUnzoom_panes w l)
    · exact mixedUnzoom_panes w l
  have hshLayout : shell.layout = w.layout := by
    dsimp only [shell]; split
    · exact (fixWindowStatus_layout _ _ _).trans (mixedUnzoom_layout w l)
    · exact mixedUnzoom_layout w l
  have hshZoom : shell.zoom = none := by
    dsimp only [shell]; split
    · exact (fixWindowStatus_zoom _ _ _).trans (mixedUnzoom_zoom w l)
    · exact mixedUnzoom_zoom w l
  have hshValid : shell.Valid := by
    dsimp only [shell]; split
    · exact fixWindowStatus_valid (mixedUnzoom_valid w l (wf.windowsValid w live))
    · exact mixedUnzoom_valid w l (wf.windowsValid w live)
  have hfailInv : WellFormed (replaceWindow st shell) ∧ FloatingOKState (replaceWindow st shell) ∧
      ZoomOKState g (replaceWindow st shell) ∧ AllTiled (replaceWindow st shell) := by
    have hpr := replace_metadata_of_mem wf live hshId hshValid
      (congrArg (List.map Pane.id) hshPanes) (congrArg Layout.root hshLayout).symm
    refine ⟨hpr.wf wf, ?_, ?_, hpr.geometry.allTiled beforeTiled⟩
    · intro u hu
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
      change (if old.id == shell.id then shell else old) = u at eq
      split at eq
      · exact eq ▸ hshProps.1
      · exact eq ▸ beforeFl old oldMem
    · intro u hu
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
      change (if old.id == shell.id then shell else old) = u at eq
      split at eq
      · subst eq; intro cache hit; rw [hshZoom] at hit; cases hit
      · subst eq; exact zoomOK_options_frame rfl rfl (beforeZoom old oldMem)
  let old := Formats.renderFloatingWindow (zoomContext h) st
    { creator := inv.client.bind (fun i => st.clients[i]?) } shell l1 false
  let stOpt := match old with
    | .text raw => setOption st (.window w.id) undoName (.string raw)
    | _ => st
  have hstOptWin : stOpt.windows = st.windows := by
    dsimp only [stOpt]; cases old <;> rfl
  have hwfOpt : WellFormed stOpt := by
    dsimp only [stOpt]
    cases old with
    | text raw => exact (setOption_preserves st (.window w.id) undoName (.string raw)).wf wf
    | _ => exact wf
  have hstOptStatus : ∀ u : Window, u.id ≠ w.id →
      Formats.paneStatus (zoomContext g) stOpt u = Formats.paneStatus (zoomContext g) st u := by
    intro u hne
    dsimp only [stOpt]
    cases old with
    | text raw => exact paneStatus_setWindowOption_other (zoomContext g) st u w.id undoName (.string raw) hne
    | _ => rfl
  let saved := replaceWindow stOpt shell
  have hsavedPres : Preserves stOpt saved :=
    replace_metadata_of_mem hwfOpt (by rw [hstOptWin]; exact live) hshId hshValid
      (congrArg (List.map Pane.id) hshPanes) (congrArg Layout.root hshLayout).symm
  have hwfSaved : WellFormed saved := hsavedPres.wf hwfOpt
  have hshMemSaved : shell ∈ saved.windows := by
    apply List.mem_map.mpr
    refine ⟨w, by rw [hstOptWin]; exact live, ?_⟩
    simp [hshId]
  have hsavedFl : FloatingOKState saved := by
    intro u hu
    obtain ⟨oldW, oldMem, eq⟩ := List.mem_map.mp hu
    change (if oldW.id == shell.id then shell else oldW) = u at eq
    split at eq
    · exact eq ▸ hshProps.1
    · subst eq; rw [hstOptWin] at oldMem; exact beforeFl oldW oldMem
  have hsavedZoom : ZoomOKState g saved := by
    intro u hu
    obtain ⟨oldW, oldMem, eq⟩ := List.mem_map.mp hu
    change (if oldW.id == shell.id then shell else oldW) = u at eq
    split at eq
    · subst eq; intro cache hit; rw [hshZoom] at hit; cases hit
    · subst eq
      rename_i hne
      rw [hstOptWin] at oldMem
      have hneW : oldW.id ≠ w.id := fun h => hne (by simp [hshId, h])
      exact zoomOK_paneStatus_frame (hstOptStatus oldW hneW).symm (beforeZoom oldW oldMem)
  have hsavedTiled : AllTiled saved :=
    hsavedPres.geometry.allTiled (by intro u hu; rw [hstOptWin] at hu; exact beforeTiled u hu)
  unfold arrangeMixed
  cases hchoice : arrangeMixedChoice mode st cmd t w with
  | none =>
    exact ⟨hwfSaved, hsavedFl, hsavedZoom, hsavedTiled⟩
  | some choice =>
    have hchoiceCase : (∃ p, choice = .preset p) ∨ (∃ pid, choice = .spread pid) ∨
        (∃ raw, choice = .selectLayout raw) := by
      unfold arrangeMixedChoice at hchoice
      dsimp only at hchoice
      split at hchoice
      · cases hchoice; exact .inl ⟨_, rfl⟩
      · split at hchoice
        · cases hchoice; exact .inl ⟨_, rfl⟩
        · split at hchoice
          · cases hp : t.pane with
            | none => simp [hp] at hchoice
            | some pid => simp [hp] at hchoice; exact .inr (.inl ⟨pid, hchoice.symm⟩)
          · cases hr : (positionals cmd).head?.or (if has cmd 'o' then oldLayout st w else none) with
            | none =>
              rw [hr] at hchoice
              cases hlp : w.layout.lastPreset with
              | none => simp [hlp] at hchoice
              | some p => simp [hlp] at hchoice; exact .inl ⟨p, hchoice.symm⟩
            | some raw =>
              rw [hr] at hchoice
              by_cases ho : has cmd 'o' = true
              · simp [ho] at hchoice; exact .inr (.inr ⟨textOf raw, hchoice.symm⟩)
              · have hof : has cmd 'o' = false := Bool.eq_false_iff.mpr ho
                cases hlu : Preset.lookup (textOf raw) with
                | none => simp [hof, hlu] at hchoice; exact .inr (.inr ⟨textOf raw, hchoice.symm⟩)
                | some p => simp [hof, hlu] at hchoice; exact .inl ⟨p, hchoice.symm⟩
    have hfit0 := hfits choice hchoice
    have hisFlEq : ∀ id, l1.root.isFloat id = l.root.isFloat id :=
      tree_isFloat_of_paneClasses hshProps.2.2.1
    have hidsEq : (w.panes.map Pane.id).filter (fun id => !l1.root.isFloat id) =
        (w.panes.map Pane.id).filter (fun id => !l.root.isFloat id) := by
      congr 1; funext id; rw [hisFlEq]
    have hfit1 : ArrangeMixedChoiceFits h st w l1 choice := by
      cases choice with
      | selectLayout raw => exact hfit0
      | preset p =>
        intro tiles ht
        have ht0 : l.root.tiles = some tiles := hshProps.2.2.2.1.symm.trans ht
        simpa only [ArrangeMixedChoiceFits, hidsEq] using hfit0 tiles ht0
      | spread pid =>
        intro tiles ht
        exact hfit0 tiles (hshProps.2.2.2.1.symm.trans ht)
      | _ => trivial
    exact arrangeMixedStep_invariants wf live hwfSaved hshMemSaved hshId hshPanes hshLayout
      hshZoom hshValid hshProps.1 hshProps.2.1 beforeFl beforeZoom beforeTiled
      hsavedFl hsavedZoom hsavedTiled hfailInv hchoiceCase hfit1

theorem runFloating_selectLayout_invariants {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {mode : LayoutSelection} {t : Find.FindState} {w : Window} {step : Step}
    (name : (mode = .select ∧ textOf (entryName cmd) = "select-layout") ∨
      (mode = .next ∧ textOf (entryName cmd) = "next-layout") ∨
      (mode = .previous ∧ textOf (entryName cmd) = "previous-layout"))
    (tgt : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't'
      (if mode = .select then .pane else .window) = some (t, w))
    (hfits : ArrangeMixedFits (floatingTargetGiven g st cmd) st cmd mode t w
      (floatLayoutOf (floatingTargetGiven g st cmd) st w))
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let given := floatingTargetGiven g st cmd
  have hwMem := zoomTarget_mem tgt
  have hflOf : FloatingOK { w with floating := some (floatLayoutOf given st w) } :=
    floatLayoutOf_floatingOK wf hwMem beforeFl (beforeTiled w hwMem)
  have hdispatch : floatTransition g st inv cmd =
      some (arrangeMixed given st inv cmd mode t w (floatLayoutOf given st w)) := by
    unfold runFloatingUnchecked at ran
    cases htr : floatTransition g st inv cmd with
    | none => simp [htr] at ran
    | some rawStep =>
      have htr' := htr
      unfold floatTransition at htr'
      dsimp only at htr'
      rcases name with ⟨rfl, hnm⟩ | ⟨rfl, hnm⟩ | ⟨rfl, hnm⟩
      · have h1 : ("select-layout" == "new-pane") = false := rfl
        have h2 : ("select-layout" == "break-pane") = false := rfl
        have h3 : (["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
            "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
            "previous-layout"].contains "select-layout") = true := rfl
        have h4 : (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "select-layout") = false := rfl
        have h5 : ("select-layout" == "swap-pane") = false := rfl
        have h6 : ("select-layout" == "join-pane") = false := rfl
        have h7 : ("select-layout" == "move-pane") = false := rfl
        have h8 : ("select-layout" == "split-window") = false := rfl
        have h9 : ("select-layout" == "resize-pane") = false := rfl
        have h10 : ("select-layout" == "kill-pane") = false := rfl
        have h11 : ("select-layout" == "rotate-window") = false := rfl
        have h12 : ("select-layout" == "resize-window") = false := rfl
        rw [hnm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at htr'
        simp only [Bool.false_eq_true, Bool.not_true, ite_false, ite_true, beq_self_eq_true,
          Bool.false_or, Bool.false_and] at htr'
        have htgt : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w) := by
          simpa using tgt
        simp only [Bind.bind, htgt, Option.bind_some, Pure.pure] at htr'
        cases hfl : w.floating with
        | none =>
          simp only [hfl, Option.isNone_none, Bool.true_and] at htr'
          cases hpos : (positionals cmd).head? with
          | none => simp [hpos] at htr'
          | some raw =>
            simp only [hpos, Option.any_some] at htr'
            cases hjs : LayoutV2.isJsonBytes raw with
            | false => simp [hjs] at htr'
            | true =>
              simp only [hjs, ite_true, Option.bind_some] at htr'
              cases hread : LayoutV2.read raw with
              | error e => simp [hread] at htr'
              | ok parsed =>
                simp only [hread] at htr'
                split at htr'
                · cases htr'; rfl
                · simp at htr'
        | some l =>
          simp only [hfl, Option.isNone_some, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false,
            Option.bind_some, Option.some.injEq] at htr'
          have hflEq : floatLayoutOf given st w = l := by simp [floatLayoutOf, hfl]
          rw [hflEq, htr']
      · have h1 : ("next-layout" == "new-pane") = false := rfl
        have h2 : ("next-layout" == "break-pane") = false := rfl
        have h3 : (["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
            "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
            "previous-layout"].contains "next-layout") = true := rfl
        have h4 : (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "next-layout") = true := rfl
        have h5 : ("next-layout" == "swap-pane") = false := rfl
        have h6 : ("next-layout" == "join-pane") = false := rfl
        have h7 : ("next-layout" == "move-pane") = false := rfl
        have h8 : ("next-layout" == "select-layout") = false := rfl
        have h9 : ("next-layout" == "split-window") = false := rfl
        have h10 : ("next-layout" == "resize-pane") = false := rfl
        have h11 : ("next-layout" == "kill-pane") = false := rfl
        have h12 : ("next-layout" == "rotate-window") = false := rfl
        have h13 : ("next-layout" == "resize-window") = false := rfl
        rw [hnm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] at htr'
        simp only [Bool.false_eq_true, Bool.not_true, ite_false, ite_true, beq_self_eq_true,
          Bool.false_or, Bool.false_and] at htr'
        have htgt : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .window = some (t, w) := by
          simpa using tgt
        simp only [Bind.bind, htgt, Option.bind_some, Pure.pure] at htr'
        cases hfl : w.floating with
        | none => simp [hfl] at htr'
        | some l =>
          simp only [hfl, Option.bind_some, Option.some.injEq] at htr'
          have hflEq : floatLayoutOf given st w = l := by simp [floatLayoutOf, hfl]
          rw [hflEq, htr']
      · have h1 : ("previous-layout" == "new-pane") = false := rfl
        have h2 : ("previous-layout" == "break-pane") = false := rfl
        have h3 : (["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
            "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
            "previous-layout"].contains "previous-layout") = true := rfl
        have h4 : (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "previous-layout") = true := rfl
        have h5 : ("previous-layout" == "swap-pane") = false := rfl
        have h6 : ("previous-layout" == "join-pane") = false := rfl
        have h7 : ("previous-layout" == "move-pane") = false := rfl
        have h8 : ("previous-layout" == "select-layout") = false := rfl
        have h9 : ("previous-layout" == "split-window") = false := rfl
        have h10 : ("previous-layout" == "resize-pane") = false := rfl
        have h11 : ("previous-layout" == "kill-pane") = false := rfl
        have h12 : ("previous-layout" == "rotate-window") = false := rfl
        have h13 : ("previous-layout" == "resize-window") = false := rfl
        have h14 : ("previous-layout" == "next-layout") = false := rfl
        rw [hnm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] at htr'
        simp only [Bool.false_eq_true, Bool.not_true, ite_false, ite_true, beq_self_eq_true,
          Bool.false_or, Bool.false_and] at htr'
        have htgt : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .window = some (t, w) := by
          simpa using tgt
        simp only [Bind.bind, htgt, Option.bind_some, Pure.pure] at htr'
        cases hfl : w.floating with
        | none => simp [hfl] at htr'
        | some l =>
          simp only [hfl, Option.bind_some, Option.some.injEq] at htr'
          have hflEq : floatLayoutOf given st w = l := by simp [floatLayoutOf, hfl]
          rw [hflEq, htr']
  unfold runFloatingUnchecked at ran
  rw [hdispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property
    (P := fun u => WellFormed u ∧ FloatingOKState u ∧ ZoomOKState g u ∧ AllTiled u)
    ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  have hcompat : w.floating = some (floatLayoutOf given st w) ∨
      (w.floating = none ∧ (floatLayoutOf given st w).live = none) := by
    cases hfl : w.floating with
    | some l => exact .inl (by simp [floatLayoutOf, hfl])
    | none => exact .inr ⟨rfl, by simp [floatLayoutOf, hfl]⟩
  exact arrangeMixed_invariants wf hwMem hcompat hflOf hfits beforeFl beforeZoom beforeTiled

end Tmuxspec.Server.Panes
