import Tmuxspec.Server.PanesFloatingThm
import Tmuxspec.Layout.StrThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds

def UnzoomedWindows (st : State) : Prop :=
  ∀ w ∈ st.windows, w.zoom = none

theorem UnzoomedWindows.zoomOK {g : Given} {st : State} (plain : UnzoomedWindows st) :
    ZoomOKState g st := by
  intro w live rect hit
  rw [plain w live] at hit
  contradiction

theorem floatLayoutOf_geometry {g : Given} {st : State} {w : Window}
    (previous : FloatingOK w) (tiled : WF w.layout.root) :
    let l := floatLayoutOf g st w
    l.root.Bounded ∧ (∀ c, l.root.tiles = some c → WF c) ∧
      l.root.geometryFits = true ∧ (1 ≤ l.width ∧ 1 ≤ l.height) := by
  unfold floatLayoutOf
  cases data : w.floating with
  | none =>
    have sizes := LayoutV1.wf_sizes tiled
    refine ⟨by simp [Floating.Tree.Bounded, Floating.Tree.leaves_fromCell], ?_,
      Floating.Tree.geometryFits_fromCell w.layout.root 0 0 tiled, sizes⟩
    intro c hc
    have eq := Floating.Tree.tiles_fromCell w.layout.root 0 0
    rw [LayoutV1.compat_wf tiled] at eq
    exact Option.some.inj (hc.symm.trans eq) ▸ tiled
  | some l =>
    exact ⟨previous.geometry l data, previous.tiled l data, previous.fits l data,
      previous.dimensions l data⟩

theorem orderTiledPanes_val {preferred ids : List Nat} (perm : preferred.Perm ids) :
    (orderTiledPanes preferred ids perm).val = preferred :=
  rfl

example : (orderTiledPanes [1, 0] [0, 1] (.swap 0 1 [])).val = [1, 0] :=
  orderTiledPanes_val (.swap 0 1 [])

example : ¬ ([9, 1] : List Nat).Perm [0, 1] := by decide +kernel

theorem tiledStack_stored {w : Window} {stack : List Nat}
    (stored : w.tiledZOrder = some stack) : tiledStack w = stack := by
  simp only [tiledStack, stored]

theorem withLayout_tiledStack (w : Window) (layout : Layout) (focus : Focus) :
    tiledStack (withLayout w layout focus) = tiledStack w :=
  rfl

theorem withSplitLayout_tiledStack (w : Window) (layout : Layout) (pane : Pane) (focus : Focus)
    (cmd : Command) (target : Nat) :
    tiledStack (withSplitLayout w layout pane focus cmd target) = tiledStack w ++ [pane.id] :=
  rfl

theorem withRemovedLayout_tiledStack (w : Window) (layout : Layout) (id : Nat) (focus : Focus) :
    tiledStack (withRemovedLayout w layout id focus) = (tiledStack w).filter (· != id) :=
  rfl

theorem withRotatedLayout_tiledStack (w : Window) (layout : Layout) (dir : RotateDir) (focus : Focus) :
    tiledStack (withRotatedLayout w layout dir focus) = tiledStack w :=
  rfl

theorem withSwappedLayout_tiledStack (w : Window) (layout : Layout) (source target : Pane) :
    tiledStack (withSwappedLayout w layout source target) =
      (tiledStack w).map (Cell.swapId source.id target.id) :=
  rfl

theorem exchangeLayoutPane_tiledStack (w : Window) (going incoming : Pane) :
    tiledStack (exchangeLayoutPane w going incoming) =
      (tiledStack w).map (fun id => if id == going.id then incoming.id else id) :=
  rfl

theorem transferLayoutPane_tiledStack (w : Window) (layout : Layout) (pane : Pane) (target : Nat)
    (before : Bool) :
    tiledStack (transferLayoutPane w layout pane target before) =
      Layout.insertPane target pane.id before ((tiledStack w).filter (· != pane.id)) :=
  rfl

theorem swapLayout_order {st : State} {w : Window} {source target : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows)
    (hs : source ∈ w.panes.map Pane.id) (ht : target ∈ w.panes.map Pane.id) :
    let layout := ({ w.layout with paneOrder := some w.layout.paneIds } : Layout).step (.swap source target)
    tiledStack (withSwappedLayout w layout { id := source } { id := target }) =
      (tiledStack w).map (Cell.swapId source target) :=
  rfl

theorem crossSwapLayout_order {w : Window} (wf : w.Valid) (going incoming : Pane) :
    tiledStack (exchangeLayoutPane w going incoming) =
      (tiledStack w).map (fun id => if id == going.id then incoming.id else id) :=
  rfl

theorem transferCommandLayout_order (g : Given) (geometry : State) {st : State} {w : Window}
    (wf : WellFormed st) (live : w ∈ st.windows) (layout : Layout) (pane : Pane)
    (target : Nat) (before : Bool) :
    let order := Layout.insertPane target pane.id before (w.layout.paneIds.filter (· != pane.id))
    let fitted := manualRefit g geometry w { layout with paneOrder := some order }
    tiledStack (transferLayoutPane w fitted pane target before) =
      Layout.insertPane target pane.id before ((tiledStack w).erase pane.id) := by
  intro order fitted
  rw [transferLayoutPane_tiledStack, ((tiledStack_perm w).symm.nodup (window_pane_ids_nodup wf live)).erase_eq_filter]

theorem floatLayoutOf_tiledStack {g : Given} {st : State} {w : Window} (tiled : w.floating = none) :
    (floatLayoutOf g st w).zOrder = tiledStack w := by
  simp only [floatLayoutOf, tiled, Option.getD_none]

example :
    let panes : List Pane := [{ id := 0 }, { id := 1 }]
    let layout := (Layout.init 81 25).step (.split 0 .lr false none)
    let w : Window := {
      id := 0, name := [], layout, focus := ⟨0, []⟩, panes, tiledZOrder := some [1, 0],
      tiledOrderValid := fun _ stored => Option.some.inj stored ▸ List.Perm.swap 0 1 [] }
    let next := layout.step (.split 1 .lr false none)
    tiledStack w = [1, 0] ∧
      tiledStack (withRotatedLayout w (layout.step (.rotate .down)) .down w.focus) = [1, 0] ∧
      tiledStack (withSwappedLayout w (layout.step (.swap 0 1)) { id := 0 } { id := 1 }) = [0, 1] ∧
      tiledStack (exchangeLayoutPane w { id := 0 } { id := 2 }) = [1, 2] ∧
      tiledStack (transferLayoutPane w next { id := 2 } 1 false) = [1, 2, 0] ∧
      (floatLayoutOf fixtureGiven fixtureState w).zOrder = [1, 0] := by
  exact ⟨tiledStack_stored rfl, rfl, rfl, rfl, rfl,
    (floatLayoutOf_tiledStack rfl).trans (tiledStack_stored rfl)⟩

set_option maxHeartbeats 8000000 in
example :
    let split := sequence [["split-window", "-bhd", "-t", "%0"]]
    let swapped := sequence [["swap-pane", "-ds", "%0", "-t", "%1"]] split.state
    let added := sequence [["split-window", "-vd", "-t", "%0"]] swapped.state
    let removed := sequence [["kill-pane", "-t", "%1"]] added.state
    (windowById split.state 0).map (fun w => w.layout.paneIds) = some [1, 0] ∧
      (windowById split.state 0).bind Window.tiledZOrder = some [0, 1] ∧
      (windowById added.state 0).bind Window.tiledZOrder = some [1, 0, 2] ∧
      (windowById removed.state 0).bind Window.tiledZOrder = some [0, 2] := by
  checkPaneSequence

example :
    let st := (sequence horizontalDetached).state
    let w := (windowById st 0).getD default
    let swapped := ({ w.layout with paneOrder := some w.layout.paneIds } : Layout).step (.swap 0 1)
    let joined := manualRefit fixtureGiven st w
      { w.layout with paneOrder := some (Layout.insertPane 1 2 false (w.layout.paneIds.filter (· != 2))) }
    tiledStack (withSwappedLayout w swapped { id := 0 } { id := 1 }) = [1, 0] ∧
      tiledStack (exchangeLayoutPane w { id := 0 } { id := 2 }) = [2, 1] ∧
      tiledStack (transferLayoutPane w joined { id := 2 } 1 false) = [0, 1, 2] := by
  let st := (sequence horizontalDetached).state
  let w := (windowById st 0).getD default
  have wf : WellFormed st := by unfold st; checkPaneSequence
  have live : w ∈ st.windows := by
    have found : (windowById st 0).isSome := by unfold st; checkPaneSequence
    exact List.mem_of_find?_eq_some (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp found) default).symm
  have hs : 0 ∈ w.panes.map Pane.id := by unfold w st; checkPaneSequence
  have ht : 1 ∈ w.panes.map Pane.id := by unfold w st; checkPaneSequence
  refine ⟨(swapLayout_order wf live hs ht).trans ?_,
    (crossSwapLayout_order (wf.windowsValid w live) _ _).trans ?_,
    (transferCommandLayout_order fixtureGiven st wf live w.layout _ _ _).trans ?_⟩
  all_goals
    unfold w st
    checkPaneSequence

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
example :
    let scene := sequenceWith directArgv [
      ["split-window", "-h", "-t", "%0"], ["swap-pane", "-ds", "%0", "-t", "%2"],
      ["rotate-window", "-D", "-t", "@0"], ["join-pane", "-ds", "%1", "-t", "%2"]]
      singletonTransferSource fixtureInv
    let newPane := ((directArgv ["new-pane", "-d", "-t", "%2"]).toOption.bind List.head?).getD default
    let floated := (runWithFloatingUnchecked fixtureGiven scene.state fixtureInv newPane).getD default
    scene.status = .ok ∧
      (windowById scene.state 0).bind Window.tiledZOrder = some [2, 1, 0] ∧
      floated.status = .ok ∧
      ((windowById floated.state 0).bind Window.floating).map Floating.Layout.zOrder = some [3, 2, 1, 0] := by
  decide +kernel

theorem floatLayoutOf_stack {g : Given} {st : State} {w : Window} (previous : FloatingOK w) :
    (floatLayoutOf g st w).zOrder.Perm (w.panes.map Pane.id) := by
  unfold floatLayoutOf
  cases data : w.floating with
  | none => exact tiledStack_perm w
  | some l => exact previous.stack l data

theorem installMixedPane_unzoomed (g : Given) {st : State} (w : Window)
    (l : Floating.Layout) (cmd : Command) (tiled : Bool) (target : Nat) (pane : Pane)
    (cascade : Int × Int) (detached : Bool) (zoomTarget : Window → Nat)
    (plain : UnzoomedWindows st) :
    UnzoomedWindows (installMixedPane g st w l cmd tiled target pane cascade detached false zoomTarget).1 := by
  let pending := floatedWindow w l cmd tiled target pane cascade
  let base := (freshPane st).2
  let selected := if detached then (base, pending) else activate base pending pane.id
  have clean : selected.2.zoom = none := by
    cases detached
    · change (activate base pending pane.id).2.zoom = none
      unfold activate
      split <;> rfl
    · rfl
  have unchanged : selected.1.windows = st.windows := by
    cases detached <;> simp [selected, base, freshPane, activate_windows]
  intro out found
  change out ∈ (replaceWindow
    { selected.1 with options := Options.addPane selected.1.options pane.id w.id
                      floatOverZoom := if !tiled && (has cmd 'A' || has cmd 'O') then pane.id :: selected.1.floatOverZoom
                        else selected.1.floatOverZoom } selected.2).windows at found
  obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp found
  split at eq
  · exact eq ▸ clean
  · exact eq ▸ plain old (unchanged ▸ oldMem)

theorem FloatingOK.sameData {w changed : Window} (before : FloatingOK w)
    (panes : changed.panes.map Pane.id = w.panes.map Pane.id) (data : changed.floating = w.floating) :
    FloatingOK changed := by
  constructor <;> intro l found <;> rw [data] at found
  · exact panes.symm ▸ before.members l found
  · exact before.unique l found
  · exact panes.symm ▸ before.stack l found
  · exact before.geometry l found
  · exact before.liveGeometry l found
  · exact before.tiled l found
  · exact before.fits l found
  · exact before.dimensions l found

theorem finishMixedSpawn_floating (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w changed : Window) (next : State) (restore : Bool)
    (before : FloatingOKState st ∧ UnzoomedWindows st)
    (spawned : FloatingOKState next ∧ UnzoomedWindows next) (live : changed ∈ next.windows) :
    FloatingOKState (finishMixedSpawn g st inv cmd t w changed next restore).state ∧
      UnzoomedWindows (finishMixedSpawn g st inv cmd t w changed next restore).state := by
  let property := fun s => FloatingOKState s ∧ UnzoomedWindows s
  change property _
  let styled := splitStyleOptions next cmd st.nextPane
  have prepared : property styled := by
    simpa only [property, FloatingOKState, UnzoomedWindows, styled, splitStyles_windows] using spawned
  have member : changed ∈ styled.windows := by
    simpa only [styled, splitStyles_windows] using live
  have titled (title : Bytes) :
      property (replaceWindow styled (modifyPane changed st.nextPane fun p => { p with title })) := by
    have details (w : Window) (mem : w ∈
        (replaceWindow styled (modifyPane changed st.nextPane fun p => { p with title })).windows) :
        FloatingOK w ∧ w.zoom = none := by
      obtain ⟨old, oldMem, new⟩ := List.mem_map.mp mem
      split at new
      · subst w
        exact ⟨(prepared.1 changed member).sameData (modifyPane_ids _ _ _ (fun _ => rfl)) rfl,
          prepared.2 changed member⟩
      · exact new ▸ ⟨prepared.1 old oldMem, prepared.2 old oldMem⟩
    exact ⟨fun w mem => (details w mem).1, fun w mem => (details w mem).2⟩
  have finishPrint {r : Step} {target : Find.FindState}
      (ready : property r.state) : property (printResult g st inv cmd target r).state :=
    printResult_property (P := property) before ready
  unfold finishMixedSpawn
  simp only [Id.run, Pure.pure]
  repeat' first
    | apply finishPrint
    | rw [setCurrent_state]
    | exact prepared
    | exact titled _
    | exact before
    | split

theorem floatRect_within {g : Given} {st : State} {inv : Invocation} {t : Find.FindState}
    {cmd : Command} {l : Floating.Layout} {prev : Int × Int} {pad : Int}
    {memory : Option Rect} {r : Rect} {cascade : Int × Int}
    (result : newFloatRect g st inv t cmd l prev pad memory = some (.ok r, cascade)) :
    Floating.FloatSize r := by
  unfold newFloatRect at result
  simp only [Bind.bind] at result
  repeat' first
    | exact False.elim (by
        have bad : Except.error _ = Except.ok r := congrArg Prod.fst (Option.some.inj result)
        contradiction)
    | obtain ⟨value, _, result⟩ := Option.bind_eq_some_iff.mp result
      cases value <;> simp only [Pure.pure] at result
  have good := congrArg Prod.fst (Option.some.inj result)
  dsimp only at good
  split at good
  · contradiction
  · rename_i width
    split at good
    · contradiction
    · rename_i height
      injection good with eq
      subst r
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at width height
      simp [Floating.FloatSize, Floating.rect]
      omega

theorem spawnMixed_float_unzoomed (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) {w : Window} (target : Nat)
    {l : Floating.Layout} {root : Floating.Tree} (cascade : Int × Int) {r : Rect}
    (wf : WellFormed st) (before : FloatingOKState st) (plain : UnzoomedWindows st)
    (noZoom : has cmd 'Z' = false)
    (live : w ∈ st.windows) (owner : l.root.owned.Perm (w.panes.map Pane.id))
    (stack : l.zOrder.Perm (w.panes.map Pane.id)) (bounds : l.root.Bounded)
    (tiled : ∀ c, l.root.tiles = some c → WF c) (fits : l.root.geometryFits = true)
    (dims : 1 ≤ l.width ∧ 1 ≤ l.height)
    (inserted : l.root.insertAfter target (.pane st.nextPane r true) = some root)
    (size : Floating.FloatSize r) :
    FloatingOKState (spawnMixed g st inv cmd t w target false l root cascade).state ∧
      UnzoomedWindows (spawnMixed g st inv cmd t w target false l root cascade).state := by
  let order := floatSpawnStack l false st.nextPane
  have orderOk : order.Perm (st.nextPane :: w.panes.map Pane.id) := by
    unfold order floatSpawnStack
    cases modal : l.modal with
    | none => exact stack.cons st.nextPane
    | some id =>
      exact (insertPane_perm id st.nextPane false _).trans (stack.cons st.nextPane)
  have owners : (root.paneClasses.map Prod.fst).Perm (st.nextPane :: w.panes.map Pane.id) := by
    rw [← Floating.Tree.owned_eq_classes]
    have tree := (Floating.Tree.insertAfter_leaves inserted).map Prod.fst
    have joined : root.owned.Perm (l.root.owned ++ [st.nextPane]) := by
      simpa [Floating.Tree.owned, Floating.Tree.leaves] using tree
    exact joined.trans (List.perm_append_comm.trans (owner.cons st.nextPane))
  have construction (data : Floating.Layout) (pane : Pane) (detached : Bool) (zoomTarget : Window → Nat)
      (unchanged : data.root = root) (placed : data.zOrder = order) (viewport : data.live = none)
      (sameW : data.width = l.width) (sameH : data.height = l.height)
      (fresh : pane.id = st.nextPane) :
      let next := installMixedPane g st w data cmd false target pane cascade detached false zoomTarget
      FloatingOKState (finishMixedSpawn g st inv cmd t w next.2 next.1 false).state ∧
        UnzoomedWindows (finishMixedSpawn g st inv cmd t w next.2 next.1 false).state := by
    intro next
    apply finishMixedSpawn_floating _ _ _ _ _ _ _ _ ⟨before, plain⟩
    · refine ⟨?_, installMixedPane_unzoomed _ _ _ _ _ _ _ _ _ _ plain⟩
      apply installMixedPane_FloatingOK _ _ _ _ _ _ _ _ _ wf before live fresh
      · rwa [unchanged, fresh]
      · rwa [placed, fresh]
      · rw [unchanged]
        exact Floating.Tree.insertAfter_bounded inserted bounds size
      · simp [BoundedViewport, viewport]
      · intro c eq
        rw [unchanged, Floating.Tree.insertAfter_keeps_tiles inserted] at eq
        exact tiled c eq
      · rw [unchanged]
        exact Floating.Tree.insertAfter_geometryFits inserted fits
      · rw [sameW, sameH]
        exact dims
    · exact installMixedPane_mem g data cmd false target pane cascade live detached false zoomTarget
  have calm : mixedSpawnRestoresZoom cmd w l target false = false := by
    simp [mixedSpawnRestoresZoom, noZoom, plain w live]
  unfold spawnMixed
  simp only [Id.run, Pure.pure, calm]
  apply construction
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl

theorem floatCascade_floating {st : State} {w : Window} (cascade : Int × Int)
    (before : FloatingOKState st) (plain : UnzoomedWindows st) (live : w ∈ st.windows) :
    FloatingOKState (replaceWindow st { w with floatCascade := cascade }) ∧
      UnzoomedWindows (replaceWindow st { w with floatCascade := cascade }) := by
  have details (out : Window) (mem : out ∈ (replaceWindow st { w with floatCascade := cascade }).windows) :
      FloatingOK out ∧ out.zoom = none := by
    obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
    split at eq
    · subst out
      exact ⟨(before w live).sameData rfl rfl, plain w live⟩
    · exact eq ▸ ⟨before old oldMem, plain old oldMem⟩
  exact ⟨fun x mem => (details x mem).1, fun x mem => (details x mem).2⟩

theorem floatCreate_unzoomed (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) {w : Window} (target : Nat) (wf : WellFormed st)
    (before : FloatingOKState st) (plain : UnzoomedWindows st) (noZoom : has cmd 'Z' = false)
    (live : w ∈ st.windows) (layout : WF w.layout.root) :
    FloatingOKState (floatCreate g st inv cmd t w target false).state ∧
      UnzoomedWindows (floatCreate g st inv cmd t w target false).state := by
  let l := floatLayoutOf g st w
  have ⟨bounds, tiled, fits, dims⟩ := floatLayoutOf_geometry (g := g) (st := st) (before w live) layout
  have hbase : (mixedUnzoom w l).floating.getD l = l := by
    simp only [mixedUnzoom, plain w live, Option.isSome_none, Bool.not_false, ite_true]
    cases hfl : w.floating with
    | none => rfl
    | some fl => simp [l, floatLayoutOf, hfl]
  have owned := floatLayoutOf_owned g wf before live
  have stack := floatLayoutOf_stack (g := g) (st := st) (before w live)
  let validAfter (next : State) := FloatingOKState next ∧ UnzoomedWindows next
  change validAfter (floatCreate g st inv cmd t w target false).state
  unfold floatCreate
  simp only [Id.run, Pure.pure]
  generalize baseEq : floatLayoutOf g st w = base
  have basePlain : (mixedUnzoom w base).floating.getD base = base := by
    rw [← baseEq]
    exact hbase
  rw [baseEq] at bounds tiled fits dims owned stack
  simp only [Bool.false_eq_true, ite_false, basePlain]
  split
  · exact ⟨before, plain⟩
  split
  · exact ⟨before, plain⟩
  split
  · exact ⟨before, plain⟩
  split
  · exact ⟨before, plain⟩
  split
  · exact ⟨before, plain⟩
  split
  · exact ⟨before, plain⟩
  split
  · exact ⟨before, plain⟩
  split
  · split
    · split
      · apply spawnMixed_float_unzoomed _ _ _ _ _ _ wf before plain noZoom live
          owned stack bounds tiled fits dims
        · assumption
        · apply floatRect_within
          assumption
      · exact ⟨before, plain⟩
    · exact floatCascade_floating _ before plain live
  · exact ⟨before, plain⟩

theorem runFloating_newPane_unzoomed {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} (name : textOf (entryName cmd) = "new-pane") (floating : has cmd 'L' = false)
    (noZoom : has cmd 'Z' = false)
    (wf : WellFormed st) (before : FloatingOKState st) (plain : UnzoomedWindows st)
    (tiled : ∀ w ∈ st.windows, WF w.layout.root)
    (ran : runWithFloating g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧ ZoomOKState g step.state := by
  have handled : (runFloatingUnchecked g st inv cmd).isSome = true := by
    simp [runFloatingUnchecked, floatTransition, name]
  have raw : runFloatingUnchecked g st inv cmd = some step := by
    unfold runWithFloating at ran
    cases h : runFloatingUnchecked g st inv cmd <;> simp_all
  have effects := runFloating_newPane_effect name floating wf raw
  unfold runFloatingUnchecked at raw
  simp only [floatTransition, name, beq_self_eq_true, ite_true, Pure.pure,
    floating, Bool.false_eq_true, ite_false, Option.map_some, Option.some.injEq] at raw
  have invariant : FloatingOKState step.state ∧ UnzoomedWindows step.state := by
    rw [← raw]
    apply finishFloating_property (P := fun s => FloatingOKState s ∧ UnzoomedWindows s) ⟨before, plain⟩
    apply withWindow_prop (P := fun s => FloatingOKState s ∧ UnzoomedWindows s) ⟨before, plain⟩
    intro target w matched
    split
    · exact ⟨before, plain⟩
    · exact floatCreate_unzoomed _ _ _ _ _ wf before plain noZoom (targetWindow_mem matched)
        (tiled w (targetWindow_mem matched))
  exact ⟨effects.valid, invariant.1, invariant.2.zoomOK⟩

end Tmuxspec.Server.Panes
