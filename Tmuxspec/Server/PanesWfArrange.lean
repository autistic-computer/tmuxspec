import Tmuxspec.Server.PanesWfRemoval
import Tmuxspec.Layout.JsonReadThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds

def Arrangement (c : Cmd) : Prop :=
  (∃ p, c = .preset p) ∨ (∃ id, c = .spread id) ∨ (∃ raw, c = .selectLayout raw)

theorem arrangement_order {before after : Layout} {c : Cmd} {extra : Nat}
    (order : before.paneOrder = some before.paneIds) (kind : Arrangement c)
    (done : before.exec c extra = .done after) : after.refit.paneIds = before.paneIds := by
  rcases kind with ⟨p, rfl⟩ | ⟨i, rfl⟩ | ⟨raw, rfl⟩
  · simp only [Layout.exec] at done
    split at done <;> cases done
    simp only [Layout.paneIds, refit_paneOrder, Option.getD_some]
  · simp only [Layout.exec] at done
    split at done <;> cases done
    simp only [Layout.paneIds, refit_paneOrder, Option.getD_some]
  · simp only [Layout.exec] at done
    split at done <;> cases done
    simp only [Layout.paneIds, refit_paneOrder]
    exact (congrArg (fun x : Option (List Nat) => x.getD (_ : List Nat)) order).trans (Option.getD_some)

def arrangementBefore (g : Given) (st : State) (w : Window) : Layout :=
  { w.layout with paneOrder := some w.layout.paneIds, presetOptions := presetOptions g st w }

def arrangementChoice (mode : LayoutSelection) (st : State) (cmd : Command)
    (t : Find.FindState) (w : Window) : Option Cmd :=
  if mode == .next || has cmd 'n' then some (.preset (Preset.next w.layout.lastPreset))
  else if mode == .previous || has cmd 'p' then some (.preset (Preset.previous w.layout.lastPreset))
  else if has cmd 'E' then t.pane.map Cmd.spread
  else
    let raw := (positionals cmd).head?.or (if has cmd 'o' then oldLayout st w else none)
    if has cmd 'o' then raw.map (Cmd.selectLayout ∘ textOf)
    else match raw with
      | none => w.layout.lastPreset.map Cmd.preset
      | some text => some (match Preset.lookup (textOf text) with
        | some p => .preset p
        | none => .selectLayout (textOf text))

def BorderArrangementFits (border : Option Bool) (before : Layout) (cmd : Cmd)
    (extra : Nat := 0) : Prop :=
  match border, cmd with
  | some top, .spread id => SpreadSafe id (adjustBorder top (· - 1) before).root extra
  | some top, .preset .evenVertical =>
    2 ≤ before.paneIds.length →
      (before.root.sy = 1 ∧ 2 * before.paneIds.length - 1 < 4294967296) ∨
        (Preset.minimumSpan before.paneIds.length < before.root.sy ∧
          Preset.evenVertical.Fits (adjustBorder top (· - 1) before).root before.paneIds before.presetOptions)
  | some top, .preset .mainVertical
  | some top, .preset .mainVerticalMirrored =>
    2 ≤ before.paneIds.length →
      Preset.minimumSpan (before.paneIds.length - 1) < before.root.sy →
      Preset.mainVertical.Fits (adjustBorder top (· - 1) before).root before.paneIds before.presetOptions
  | _, _ => True

theorem balanceBorder_some (top : Bool) (before base : Layout) (cmd : Cmd) (extra : Nat := 0) :
    balanceBorder (some top) before base cmd extra =
      preservePaneOrder base (borderArrangement top before base cmd extra) := by
  have unchanged : preservePaneOrder base base = base := by simp [preservePaneOrder]
  cases cmd <;> try first | rfl | exact unchanged.symm
  case preset p => cases p <;> first | rfl | exact unchanged.symm

theorem balanceBorder_ids (border : Option Bool) (before base : Layout) (cmd : Cmd) (extra : Nat := 0) :
    (balanceBorder border before base cmd extra).paneIds = base.paneIds ∧
      (balanceBorder border before base cmd extra).root.paneIds = base.root.paneIds := by
  cases border with
  | none => exact ⟨rfl, rfl⟩
  | some top =>
    simp only [balanceBorder_some, preservePaneOrder]
    split
    · rename_i same
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      exact ⟨same.2, same.1⟩
    · exact ⟨rfl, rfl⟩

theorem borderWF_step_verticalPreset (top : Bool) (content : Layout) (preset : Preset) (extra : Nat := 0)
    (vertical : preset = .evenVertical ∨ preset = .mainVertical ∨ preset = .mainVerticalMirrored)
    (arity : 2 ≤ content.paneIds.length) (width : 1 ≤ content.root.sx) (height : 1 ≤ content.root.sy)
    (root : BorderWF top true content.root)
    (fits : preset.Fits content.root content.paneIds content.presetOptions) :
    BorderWF top true (content.step (.preset preset) extra).root := by
  let probe := Cell.pane 0 content.root.sx content.root.sy
  have equivalent :
      preset.select content.root content.paneIds content.presetOptions =
        preset.select probe content.paneIds content.presetOptions := by
    generalize eq : content.paneIds = ids at arity ⊢
    cases ids with
    | nil => simp at arity
    | cons a rest =>
      cases rest with
      | nil => simp at arity
      | cons b rest => rcases vertical with rfl | rfl | rfl <;> rfl
  have probeFits : preset.Fits probe content.paneIds content.presetOptions := by
    generalize eq : content.paneIds = ids at fits ⊢
    cases ids with
    | nil => trivial
    | cons a rest =>
      cases rest with
      | nil => trivial
      | cons b rest => rcases vertical with rfl | rfl | rfl <;> exact fits
  simp only [Layout.step, Layout.exec, equivalent]
  cases selected : preset.select probe content.paneIds content.presetOptions with
  | none => exact borderWF_refit (extra := extra) top true content root
  | some r =>
    exact borderWF_refit (extra := extra) top true _ (borderWF_of_wf top true
      (preset.select_wf probe content.paneIds (WF.pane width height) content.presetOptions probeFits selected))

theorem evenVertical_minimum_wf (before base : Layout) (wf : WF before.root)
    (arity : 2 ≤ before.paneIds.length) (height : before.root.sy = 1)
    (bound : 2 * before.paneIds.length - 1 < 4294967296) (extra : Nat := 0) :
    let children := before.paneIds.map fun id => Cell.pane id before.root.sx before.root.sy
    let root := Cell.node .tb before.root.sx (Preset.minimumSpan before.paneIds.length) children
    WF (({ base with root } : Layout).refit extra).root := by
  simp only
  apply Layout.refit_wf
  rw [wf_node_iff, List.length_map, Preset.minimumSpan_eq _ (by omega) bound]
  refine ⟨arity, ?_, ?_⟩
  · intro child mem
    obtain ⟨id, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨WF.pane (wf_sz_pos _ wf .lr) (by omega), rfl⟩
  · have spans (ids : List Nat) :
        span .tb (ids.map fun id => Cell.pane id before.root.sx before.root.sy) =
          2 * ids.length := by
      induction ids with
      | nil => rfl
      | cons id rest ih =>
        simp only [List.map_cons, span_cons, List.length_cons, ih]
        change before.root.sy + 1 + 2 * rest.length = 2 * (rest.length + 1)
        omega
    rw [spans]
    simp only [pick]
    omega

theorem balanceBorder_from {extra : Nat} (border : Option Bool) (before base : Layout) (cmd : Cmd)
    (wf : WF before.root) (safe : BorderArrangementFits border before cmd extra) :
    ResizeFrom base (balanceBorder border before base cmd extra) := by
  obtain ⟨listed, cells⟩ := balanceBorder_ids border before base cmd extra
  refine ⟨listed, cells, fun baseWF => ?_⟩
  cases border with
  | none => exact baseWF
  | some top =>
    simp only [balanceBorder_some, preservePaneOrder]
    split
    · rename_i samePanes
      clear samePanes
      let content := adjustBorder top (· - 1) before
      have root : BorderWF top true content.root := borderWF_map_sub top before.root wf
      have same : content.paneIds = before.paneIds := (adjustBorder_paneIds top _ before).1
      have presetWF (p : Preset)
          (vertical : p = .evenVertical ∨ p = .mainVertical ∨ p = .mainVerticalMirrored)
          (arity : 2 ≤ before.paneIds.length) (height : 1 < before.root.sy)
          (fits : p.Fits content.root before.paneIds before.presetOptions) :
          WF (adjustBorder top (· + 1) (content.step (.preset p) extra)).root := by
        apply wf_mapBorderHeight_add top true
        have args : 2 ≤ content.paneIds.length := by simpa only [same] using arity
        have bound : p.Fits content.root content.paneIds content.presetOptions := by
          change p.Fits content.root content.paneIds before.presetOptions
          simpa only [same] using fits
        apply borderWF_step_verticalPreset top content p extra vertical args
          (borderWF_sz_lr root) _ root bound
        change 1 ≤ (before.root.mapBorderHeight top (· - 1)).sy
        rw [mapBorderHeight_sy]
        omega
      cases cmd <;> try exact baseWF
      case spread id =>
        apply wf_mapBorderHeight_add top true
        change BorderWF top true (content.step (.spread id) extra).root
        simp only [Layout.step, Layout.exec]
        cases done : spreadOut id content.root extra with
        | changed result => exact borderWF_refit (extra := extra) top true _ (borderWF_spreadOut top true id _ safe root done).1
        | missing | unchanged | undefined => exact borderWF_refit (extra := extra) top true _ root
      case preset p =>
        have positiveSpan (n : Nat) : 1 ≤ Preset.minimumSpan n := by
          have odd : Preset.minimumSpan n % 2 = 1 := by
            unfold Preset.minimumSpan sub32 wrap32
            rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 4294967296 by exact ⟨2147483648, rfl⟩)]
            simp only [Nat.reduceMod]
            omega
          omega
        cases p <;> try exact baseWF
        case evenVertical =>
          simp only [borderArrangement]
          split
          · exact baseWF
          · rename_i arity
            have count : 2 ≤ before.paneIds.length := by omega
            rcases safe count with ⟨height, bound⟩ | ⟨room, fits⟩
            · have small : before.root.sy ≤ Preset.minimumSpan before.paneIds.length := by
                rw [height]
                exact positiveSpan _
              rw [ite_eq_left small]
              exact evenVertical_minimum_wf before base wf count height bound extra
            · rw [ite_eq_right (Nat.not_le.mpr room)]
              exact presetWF _ (.inl rfl) count (Nat.lt_of_le_of_lt (positiveSpan _) room) fits
        all_goals
          simp only [borderArrangement]
          split
          · exact baseWF
          · rename_i skip
            have notSmall : ¬ (before.paneIds.length ≤ 1 ∨
                before.root.sy ≤ Preset.minimumSpan (before.paneIds.length - 1)) := by
              simpa only [Bool.or_eq_true, decide_eq_true_eq] using skip
            have arity : 2 ≤ before.paneIds.length := by omega
            have room : Preset.minimumSpan (before.paneIds.length - 1) < before.root.sy := by omega
            exact presetWF _ (by first | exact .inr (.inl rfl) | exact .inr (.inr rfl))
              arity (Nat.lt_of_le_of_lt (positiveSpan _) room) (safe arity room)
    · exact baseWF

def ArrangementInputSafe (layout : Layout) (choice : Cmd) (extra : Nat := 0) : Prop :=
  match choice with
  | .selectLayout raw => LayoutV1.SafeFor raw layout.paneIds.length
  | choice => ∀ after, layout.exec choice extra = .done after → layout.StepSafe choice extra

theorem ArrangementInputSafe.stepSafe {extra : Nat} (layout : Layout) (choice : Cmd)
    (after : Layout) (safe : ArrangementInputSafe layout choice extra)
    (done : layout.exec choice extra = .done after) : layout.StepSafe choice extra := by
  cases choice <;> first | exact safe after done | exact (LayoutV1.tilingInputFor_iff _ _).mpr safe

theorem classicArrangementInputSafe_iff (layout : Layout) (raw : String) :
    ArrangementInputSafe layout (.selectLayout raw) ↔
      ∀ after, layout.exec (.selectLayout raw) = .done after → layout.StepSafe (.selectLayout raw) := by
  refine ⟨fun safe after done => safe.stepSafe layout (.selectLayout raw) after done, ?_⟩
  intro safe parsed constructed trimmed compact positive within cut clean checked
  have accepted : LayoutV1.AcceptedAt raw layout.paneIds.length compact :=
    ⟨parsed, trimmed, constructed, positive, within, cut, clean, (LayoutV1.rootSizesFit_eq compact).trans checked⟩
  have selected : LayoutV1.select raw layout.paneIds = .done
      (((LayoutV1.repairRoot compact).assignIds layout.paneIds).1) :=
    (LayoutV1.select_done_iff _ _ _).mpr ⟨compact, accepted, rfl⟩
  let after := { layout with root := ((LayoutV1.repairRoot compact).assignIds layout.paneIds).1 }
  have safeCount : LayoutV1.tilingInputFor raw layout.paneIds.length = true :=
    safe after (by simp only [Layout.exec, selected] <;> rfl)
  exact (LayoutV1.tilingInputFor_iff _ _).mp safeCount parsed constructed trimmed compact
    positive within cut clean checked

example :
    let l := (Layout.init 11 4).step (.split 0 .lr false none)
    let c := Cmd.selectLayout LayoutV1.emptyBranchInput
    ∃ after, l.exec c = .done after ∧ ArrangementInputSafe l c ∧ l.StepSafe c := by
  intro l c
  have safeCount : LayoutV1.tilingInputFor LayoutV1.emptyBranchInput 2 = true := by
    rw [LayoutV1.tilingInputFor, LayoutV1.construct_empty_branch]
    rfl
  have safe : ArrangementInputSafe l c := (LayoutV1.tilingInputFor_iff _ _).mp safeCount
  let after := { l with root := .node .lr 11 4 [.pane 0 3 4, .pane 1 7 4] }
  have done : l.exec c = .done after := by
    simp only [c, Layout.exec, LayoutV1.select, LayoutV1.construct_empty_branch]
    rfl
  exact ⟨after, done, safe, safe.stepSafe l c after done⟩

def ArrangementSafe (mode : LayoutSelection) (g : Given) (st : State) (inv : Invocation)
    (cmd : Command) : Prop :=
  ∀ t w choice,
    resolveTarget g st inv (flag cmd 't') (if mode = .select then .pane else .window) {} = .found t →
    targetWindow st t = some w →
    arrangementChoice mode st cmd t w = some choice →
    BorderArrangementFits (paneBorder g st w) (arrangementBefore g st w) choice
        (scrollbarExtra g st w) ∧
      ArrangementInputSafe (arrangementBefore g st w) choice (scrollbarExtra g st w)

theorem arrangeJson_preserves (g : Given) (st : State) (inv : Invocation) (w : Window)
    (live : w ∈ st.windows) (wf : WellFormed st) (input hook : String)
    (border : Option Bool := none) (extra : Nat → Option Nat := fun _ => some 0) :
    Preserves st (arrangeJson st (saveLayoutFor g st inv w) w (arrangementBefore g st w) input hook border extra).state := by
  unfold arrangeJson
  cases result : selectLayoutV2 (arrangementBefore g st w) w.focus input w.id with
  | error e => cases e <;> exact Preserves.refl _
  | ok pair =>
    obtain ⟨after, focus⟩ := pair
    dsimp only
    cases hextra : extra focus.active with
    | none => exact Preserves.refl _
    | some ex =>
      have ⟨tiles, listed, cells⟩ := LayoutV2.selectLayoutV2_wf result
      have v := wf.windowsValid w live
      let fitted := after.refitBorder border ex
      have order : fitted.paneIds = w.panes.map Pane.id :=
        (refitBorder_ids border ex after).trans (listed.trans v.paneOrder.symm)
      let rebuilt := withLayout w fitted focus
      have fit : rebuilt.layout.root.paneIds.Perm fitted.paneIds := by
        dsimp only [rebuilt, withLayout, fitted]
        rw [ids_refitBorder, refitBorder_ids, listed]
        exact cells
      have unique : (arrangementBefore g st w).paneIds.Nodup :=
        v.paneOrder ▸ window_pane_ids_nodup wf live
      have focused := LayoutV2.selectLayoutV2_focus_live result (v.paneOrder ▸ v.activePane)
      have focusIds : focus.LiveIn (w.panes.map Pane.id) :=
        focused.subset (fun _ mem => v.paneOrder.symm ▸ cells.mem_iff.mp mem)
      have valid : rebuilt.Valid := by
        refine ⟨?_, order.symm, fit.symm, focusIds.1,
          ⟨LayoutV2.selectLayoutV2_last_nodup unique result, fun _ mem => focusIds.2 mem⟩⟩
        · intro empty
          have pn : fitted.paneIds = [] := List.nil_perm.mp (empty ▸ fit)
          exact List.not_mem_nil (pn ▸ order.symm ▸ focusIds.1)
      have same : Preserves st (saveLayoutFor g st inv w) := by
        unfold saveLayoutFor
        exact setOption_preserves _ _ _ _
      have savedWf := same.wf wf
      have savedLive : w ∈ (saveLayoutFor g st inv w).windows := live
      exact same.trans (stampReplace_preserves (updated := rebuilt) savedWf savedLive rfl valid
        (.refl _) (fun _ => wf_refitBorder border ex after tiles))

theorem balanceOnNoop_frame (g : Given) (st : State) (inv : Invocation) (w : Window)
    (wf : WellFormed st) (mem : w ∈ st.windows) (c : Cmd) {cache : Option (List (Nat × Rect))}
    (extra : Nat := 0) :
    let out := replaceWindow (saveLayoutFor g st inv w)
      { w with layout := balanceBorder (paneBorder g st w) (arrangementBefore g st w) w.layout c extra, zoom := cache }
    WellFormed out ∧ (paneRegistry out).Perm (paneRegistry st) := by
  let saved := saveLayoutFor g st inv w
  let l := balanceBorder (paneBorder g st w) (arrangementBefore g st w) w.layout c extra
  let updated : Window := { w with layout := l, zoom := cache }
  have saving : Preserves st saved := setOption_preserves _ _ _ _
  have savedWF := saving.wf wf
  obtain ⟨listed, cells⟩ := balanceBorder_ids (paneBorder g st w) (arrangementBefore g st w) w.layout c extra
  have v := wf.windowsValid w mem
  have valid : updated.Valid :=
    ⟨cells.symm ▸ v.layoutHasPane, listed.symm ▸ v.paneOrder,
      listed.symm ▸ cells.symm ▸ v.paneCells, v.activePane, v.lastPanes⟩
  have same : ∀ old ∈ saved.windows, old.id = updated.id →
      (updated.panes.map Pane.id).Perm (old.panes.map Pane.id) := by
    intro old member key
    have eq := same_of_mem_nodup_map wf.windowIds member mem key
    subst old
    exact .refl _
  exact ⟨replaceWindow_samePanes_wellFormed savedWF valid same,
    (replace_preserves_pane_ids same).trans saving.panes⟩

theorem balanceOnNoop_preserves (g : Given) (st : State) (inv : Invocation) (w : Window)
    (wf : WellFormed st) (mem : w ∈ st.windows) (c : Cmd) {cache : Option (List (Nat × Rect))}
    {extra : Nat}
    (safe : BorderArrangementFits (paneBorder g st w) (arrangementBefore g st w) c extra) :
    Preserves st (replaceWindow (saveLayoutFor g st inv w)
      { w with layout := balanceBorder (paneBorder g st w) (arrangementBefore g st w) w.layout c extra, zoom := cache }) := by
  have bounded := balanceOnNoop_frame g st inv w wf mem c (cache := cache) extra
  refine ⟨fun _ => bounded.1, bounded.2, ?_⟩
  change TilingKept st (replaceWindow st
    { w with layout := balanceBorder (paneBorder g st w) (arrangementBefore g st w) w.layout c extra, zoom := cache })
  apply replaceWindow_tiling
    (updated := { w with layout := balanceBorder (paneBorder g st w) (arrangementBefore g st w) w.layout c extra, zoom := cache })
    wf mem rfl
  intro root
  exact (balanceBorder_from (paneBorder g st w) (arrangementBefore g st w) w.layout c root safe).geometry root

private theorem exec_wf_of_stepSafe {l after : Layout} {cmd : Cmd} {extra : Nat} (wf : WF l.root)
    (safe : l.StepSafe cmd extra) (done : l.exec cmd extra = .done after) : WF after.root := by
  cases cmd <;> try exact (l.exec_spec _ safe wf _ done).1
  case selectLayout input => exact Layout.selectLayout_exec_wf safe done
  case preset p =>
    simp only [Layout.exec] at done
    split at done
    · rename_i root selected
      cases done
      exact p.select_wf l.root l.paneIds wf l.presetOptions safe selected
    · contradiction
  case spread target =>
    simp only [Layout.exec] at done
    split at done
    · rename_i root spread
      cases done
      exact (spreadOut_wf l.root safe wf spread).1
    · contradiction
    · contradiction

theorem arrangeLayout_geometry (mode : LayoutSelection) (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (wf : WellFormed st) (safe : ArrangementSafe mode g st inv cmd) :
    TilingKept st (arrangeLayout mode g st inv cmd).state := by
  have unchanged := (Preserves.refl st).geometry
  unfold arrangeLayout withWindow withTarget
  cases hit : resolveTarget g st inv (flag cmd 't') (if mode = .select then .pane else .window) {} with
  | found t =>
    simp only
    cases selected : targetWindow st t with
    | none => exact unchanged
    | some w =>
      have ho := targetWindow_mem selected
      have kept (c : Cmd) (choice : arrangementChoice mode st cmd t w = some c) :=
        (balanceOnNoop_preserves g st inv w wf ho c (cache := none)
          (safe t w c hit selected choice).1).geometry
      have changed (c : Cmd) (after : Layout)
          (choice : arrangementChoice mode st cmd t w = some c)
          (done : (arrangementBefore g st w).exec c (scrollbarExtra g st w) = .done after) :
          TilingKept st (replaceWindow (saveLayoutFor g st inv w)
            (withLayout w (balanceBorder (paneBorder g st w) (arrangementBefore g st w)
              (after.refitBorder (paneBorder g st w) (scrollbarExtra g st w)) c (scrollbarExtra g st w)) w.focus)) := by
        change TilingKept st (replaceWindow st (withLayout w (balanceBorder (paneBorder g st w)
          (arrangementBefore g st w) (after.refitBorder (paneBorder g st w) (scrollbarExtra g st w)) c
          (scrollbarExtra g st w)) w.focus))
        apply replaceWindow_tiling (updated := withLayout w (balanceBorder (paneBorder g st w)
          (arrangementBefore g st w) (after.refitBorder (paneBorder g st w) (scrollbarExtra g st w)) c
          (scrollbarExtra g st w)) w.focus) wf ho rfl
        intro before
        have raw : WF after.root := exec_wf_of_stepSafe (l := arrangementBefore g st w) before
          ((safe t w c hit selected choice).2.stepSafe _ c after done) done
        have prev : WF (after.refitBorder (paneBorder g st w) (scrollbarExtra g st w)).root :=
          wf_refitBorder (paneBorder g st w) (scrollbarExtra g st w) after raw
        exact (balanceBorder_from (paneBorder g st w) (arrangementBefore g st w)
          (after.refitBorder (paneBorder g st w) (scrollbarExtra g st w)) c before
          (safe t w c hit selected choice).1).geometry prev
      simp only [Id.run, Pure.pure]
      generalize he : (if (mode == LayoutSelection.next || has cmd 'n') = true then _ else _) = choice
      have pickedChoice : arrangementChoice mode st cmd t w = choice := he
      cases choose : choice with
      | none => exact unchanged
      | some c =>
        try dsimp only
        repeat' first
          | exact unchanged
          | exact (arrangeJson_preserves g st inv w ho wf _ _ _ _).geometry
          | exact kept c (pickedChoice.trans (by assumption))
          | (apply changed _ _ (pickedChoice.trans (by assumption)); assumption)
          | split
  | failed => dsimp only [failedTarget]; split <;> exact unchanged
  | fatal => exact unchanged

set_option maxHeartbeats 550000 in
theorem arrangeLayout_registry (mode : LayoutSelection) (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (wf : WellFormed st) :
    (paneRegistry (arrangeLayout mode g st inv cmd).state).Perm (paneRegistry st) := by
  apply withWindow_prop (P := fun next => (paneRegistry next).Perm (paneRegistry st)) (List.Perm.refl _) _
  intro t w hw
  let before := { w.layout with paneOrder := some w.layout.paneIds, presetOptions := presetOptions g st w }
  have members := targetWindow_mem hw
  have wValid := wf.windowsValid w members
  have beforeIds : before.paneIds = w.layout.paneIds := rfl
  have beforeOrder : before.paneOrder = some before.paneIds := rfl
  have changed (c : Cmd) (after : Layout) (kind : Arrangement c)
      (done : before.exec c (scrollbarExtra g st w) = .done after) :
      (paneRegistry (replaceWindow (saveLayoutFor g st inv w) (withLayout w (balanceBorder (paneBorder g st w)
        (arrangementBefore g st w) (after.refitBorder (paneBorder g st w) (scrollbarExtra g st w)) c
        (scrollbarExtra g st w)) w.focus))).Perm
        (paneRegistry st) := by
    apply replace_preserves_pane_ids
    intro old ho key
    have same := same_of_mem_nodup_map wf.windowIds ho members key
    subst old
    exact .refl _
  simp only [Id.run, Pure.pure]
  generalize h : (if (mode == LayoutSelection.next || has cmd 'n') = true then _ else _) = choice
  have possible : ∀ c, choice = some c → Arrangement c := by
    rw [← h]
    intro c hc
    repeat' first | contradiction | (cases hc; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩)) | split at hc
    all_goals
      first
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact .inr (.inl ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact .inr (.inr ⟨_, rfl⟩))
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact .inl ⟨_, rfl⟩)
  cases hc : choice with
  | none => exact List.Perm.refl _
  | some c =>
    dsimp only
    have hc' := possible c hc
    repeat' first
      | exact List.Perm.refl _
      | exact (arrangeJson_preserves g st inv w members wf _ _ _ _).panes
      | exact (balanceOnNoop_frame g st inv w wf members _ (scrollbarExtra g st w)).2
      | (apply changed _ _ hc'; assumption)
      | split

end Tmuxspec.Server.Panes
