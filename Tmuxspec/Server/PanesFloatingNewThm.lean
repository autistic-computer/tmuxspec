import Tmuxspec.Server.PanesFloatingConvertThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds
open Tmuxspec.Parse (bytes)

theorem addFloatingSlot_wf {w : Window} (id : Nat) (order : List Nat) (hwf : WF w.layout.root) :
    WF (addFloatingSlot w id order).root := by
  unfold addFloatingSlot
  rw [wf_node_iff]
  have hpos := wf_sz_pos w.layout.root hwf .lr
  refine ⟨by simp, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hwf, rfl⟩
    · exact ⟨wf_pane_iff.mpr ⟨by simpa [Cell.sz, pick] using hpos, Nat.le_refl 1⟩, rfl⟩
  · simp [span, Cell.sz, Cell.sy, pick]

theorem modifyPane_zoomOK {g : Given} {st : State} {w : Window} {id : Nat} {f : Pane → Pane}
    (sameId : ∀ p, (f p).id = p.id) (before : ZoomOK g st w) :
    ZoomOK g st (modifyPane w id f) := by
  intro cache hit
  have hit0 : w.zoom = some cache := hit
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, unfitted, status, bars, kept, h8, hst, h9⟩ := before cache hit0
  have hids : (modifyPane w id f).panes.map Pane.id = w.panes.map Pane.id :=
    modifyPane_ids w id f sameId
  have hlen : (modifyPane w id f).panes.length = w.panes.length := by
    have := congrArg List.length hids
    simpa only [List.length_map] using this
  refine ⟨h1, by rw [hlen]; exact h2, by rw [hids]; exact h3, by rw [hids]; exact h4, h5,
    by rw [hids]; exact h6, h7, unfitted, status, bars, kept, ?_, hst, ?_⟩
  · intro u hu
    have ⟨hne, hmem⟩ := h8 u hu
    exact ⟨hne, by rw [hids]; exact hmem⟩
  · rw [h9]
    unfold zoomRectsAt
    simp only [modifyPane, List.filterMap_map]
    congr 1
    funext p
    dsimp only [Function.comp_def]
    by_cases hp : p.id = id
    · have hb : (p.id == id) = true := beq_iff_eq.mpr hp
      simp only [hb, ite_true, sameId p]
      cases hu : (unfitted == some p.id) <;>
        simp [hu, fullZoomRect, fittedRectAt, Formats.unzoomedPaneRectAt, Formats.paneRectInStatus,
          modifyPane, sameId p]
    · have hb : (p.id == id) = false := beq_eq_false_iff_ne.mpr hp
      simp only [hb, Bool.false_eq_true, ite_false]
      cases hu : (unfitted == some p.id) <;>
        simp [hu, fullZoomRect, fittedRectAt, Formats.unzoomedPaneRectAt, Formats.paneRectInStatus,
          modifyPane]

theorem mixedZoom_window_invariants_valid (g : Given) (st : State) (w : Window)
    (l : Floating.Layout) (id : Nat) {kept : List (Nat × Rect)}
    (data : w.floating = some l) (before : FloatingOK w) (valid : w.Valid)
    (tiled : WF w.layout.root) (many : 1 < w.panes.length) (nd : (w.panes.map Pane.id).Nodup) :
    FloatingOK (mixedZoom g st w l id kept) ∧ ZoomOK g st (mixedZoom g st w l id kept) := by
  have stayOrder : (if l.root.isFloat id then l.zOrder.erase id ++ [id] else l.zOrder).Perm l.zOrder := by
    split
    next hit =>
      have inOrder := float_member_stack before data hit
      exact List.perm_append_comm.trans (List.perm_cons_erase inOrder).symm
    next => exact .refl _
  constructor
  · constructor <;> intro stored same <;>
      simp only [mixedZoom, Nat.not_le.mpr many, ite_false, Option.some.injEq] at same <;>
      subst stored
    · simpa [mixedZoom, Nat.not_le.mpr many] using before.members l data
    · exact before.unique l data
    · simpa [mixedZoom, Nat.not_le.mpr many] using stayOrder.trans (before.stack l data)
    · exact before.geometry l data
    · intro tree present
      simp only [Option.map_some, Option.some.injEq] at present
      subst tree
      exact ⟨mixedZoom_overlays_bounded _ _ _ _ (before.geometry l data)
          (by simp [Floating.Tree.Bounded, Floating.Tree.leaves]),
        mixedZoom_overlays_liveFloats _ _ _ _ (by simp [Floating.Tree.leaves])⟩
    · exact before.tiled l data
    · exact before.fits l data
    · exact before.dimensions l data
  · apply zoomOK_from_rectangles (rects := zoomRects g st w none (zoomBars (zoomContext g) st w) kept)
      (unfitted := none) (bars := zoomBars (zoomContext g) st w) (kept := kept)
      (mixedZoom_valid _ _ _ _ _ valid)
    · simpa only [mixedZoom_layout] using tiled
    · simpa only [mixedZoom_ids] using many
    · simp [mixedZoom, Nat.not_le.mpr many]
    · simpa only [mixedZoom_ids] using nd
    · intro other impossible
      cases impossible
    · simp [zoomRects, zoomRectsAt, fittedRectAt, mixedZoom, Nat.not_le.mpr many, Formats.unzoomedPaneRectAt, data,
        Formats.paneRectInStatus, Formats.paneStatus]

theorem insertPane_perm (target new : Nat) (before : Bool) (xs : List Nat) :
    (Layout.insertPane target new before xs).Perm (new :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold Layout.insertPane
    split
    · cases before
      · exact List.Perm.swap new x xs
      · exact .refl _
    · exact (ih.cons x).trans (List.Perm.swap new x xs)

theorem installMixedPane_invariants (g : Given) {st : State} {w : Window}
    (l : Floating.Layout) (cmd : Command) (tiled : Bool) (target : Nat) (pane : Pane)
    (cascade : Int × Int) (detached restore : Bool) (zoomTarget : Window → Nat)
    (wf : WellFormed st) (before : FloatingOKState st) (zoomBefore : ZoomOKState g st)
    (tiledBefore : AllTiled st) (live : w ∈ st.windows) (freshId : pane.id = st.nextPane)
    (owners : (l.root.paneClasses.map Prod.fst).Perm (pane.id :: w.panes.map Pane.id))
    (order : l.zOrder.Perm (pane.id :: w.panes.map Pane.id)) (size : l.root.Bounded)
    (viewport : BoundedViewport l) (tiling : ∀ c, l.root.tiles = some c → WF c)
    (fits : l.root.geometryFits = true) (dims : 1 ≤ l.width ∧ 1 ≤ l.height) :
    let res := installMixedPane g st w l cmd tiled target pane cascade detached restore zoomTarget
    SplitEffect false st res.1 ∧ FloatingOKState res.1 ∧ ZoomOKState g res.1 ∧
      AllTiled res.1 ∧ res.2 ∈ res.1.windows := by
  have heff := installMixedPane_effect g l cmd tiled target pane cascade wf live freshId
    detached restore zoomTarget
  have hmem := installMixedPane_mem g l cmd tiled target pane cascade live detached restore zoomTarget
  let pending := floatedWindow w l cmd tiled target pane cascade
  let ready := (freshPane st).2
  let unfitted : List (Nat × Rect) := if has cmd 'Z' then [(pane.id, ⟨0, 0, l.width, l.height⟩)] else []
  let sel := if detached then (ready, pending) else activate ready pending pane.id
  let changed := if restore then mixedZoom g sel.1 sel.2 l (zoomTarget sel.2) unfitted else sel.2
  have hpendVal := floatedWindow_valid w l cmd tiled target pane cascade (wf.windowsValid w live)
  have hselVal : sel.2.Valid := by
    cases detached with
    | true => exact hpendVal.1
    | false =>
      apply activate_valid hpendVal.1
      exact hpendVal.2.symm.mem_iff.mp (by simp)
  have hselPanes : sel.2.panes.map Pane.id = pending.panes.map Pane.id := by
    cases detached <;> simp [sel, activate_ids]
  have hselFl : sel.2.floating = some l := by
    cases detached <;> simp [sel, pending, floatedWindow, activate_floating]
  have hselWins : sel.1.windows = st.windows := by
    cases detached <;> simp [sel, ready, freshPane, activate_windows]
  have hselOpts : sel.1.options = st.options := by
    cases detached <;> simp [sel, ready, freshPane, activate_options]
  have hselZoom : sel.2.zoom = none := by
    cases detached <;> simp [sel, pending, floatedWindow, activate_zoom]
  have hunique : (pane.id :: w.panes.map Pane.id).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, window_pane_ids_nodup wf live⟩
    intro member
    have global : pane.id ∈ paneRegistry st := by
      rw [paneRegistry, paneOwners_ids]
      exact List.mem_flatMap.mpr ⟨w, live, member⟩
    exact freshPane_not_registered wf (freshId ▸ global)
  have hselFlOK : FloatingOK sel.2 := by
    constructor <;> intro stored same <;> rw [hselFl] at same <;> cases same
    · rw [hselPanes]; exact owners.trans hpendVal.2.symm
    · exact owners.symm.nodup hunique
    · rw [hselPanes]; exact order.trans hpendVal.2.symm
    · exact size
    · exact viewport
    · exact tiling
    · exact fits
    · exact dims
  have hselLayout : WF sel.2.layout.root := by
    have hlay : sel.2.layout.root = pending.layout.root := by
      cases detached <;> simp [sel, activate_layout]
    rw [hlay]
    exact addFloatingSlot_wf _ _ (tiledBefore w live)
  have hmany : 1 < sel.2.panes.length := by
    have hne := (wf.windowsValid w live).layoutHasPane
    have hwPos : 1 ≤ w.panes.length := by
      have hids := (wf.windowsValid w live).paneOrder
      have hperm := (wf.windowsValid w live).paneCells
      cases hp : w.panes with
      | nil =>
        rw [hp] at hids
        have : w.layout.paneIds = [] := hids.symm
        rw [this] at hperm
        exact absurd hperm.nil_eq.symm hne
      | cons _ _ => simp
    have h1 : sel.2.panes.length = pending.panes.length := by
      simpa only [List.length_map] using congrArg List.length hselPanes
    have h2 : pending.panes.length = w.panes.length + 1 := by
      simpa only [List.length_map, List.length_cons] using hpendVal.2.length_eq
    omega
  have hselNd : (sel.2.panes.map Pane.id).Nodup := by
    rw [hselPanes]
    exact hpendVal.2.nodup_iff.mpr hunique
  have hchgInv : FloatingOK changed ∧ ZoomOK g sel.1 changed := by
    cases restore with
    | false =>
      refine ⟨hselFlOK, ?_⟩
      intro cache hit
      change sel.2.zoom = some cache at hit
      rw [hselZoom] at hit
      cases hit
    | true =>
      exact mixedZoom_window_invariants_valid g sel.1 sel.2 l (zoomTarget sel.2)
        hselFl hselFlOK hselVal hselLayout hmany hselNd
  refine ⟨heff, ?_, ?_, (heff.geometry rfl).allTiled tiledBefore, hmem⟩
  · intro out mem
    change out ∈ (replaceWindow
      { sel.1 with options := Options.addPane sel.1.options pane.id w.id
                   floatOverZoom := if !tiled && (has cmd 'A' || has cmd 'O') then pane.id :: sel.1.floatOverZoom
                     else sel.1.floatOverZoom } changed).windows at mem
    obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
    change old ∈ sel.1.windows at oldMem
    rw [hselWins] at oldMem
    split at eq
    · exact eq ▸ hchgInv.1
    · exact eq ▸ before old oldMem
  · intro out mem
    let midSt : State :=
      { sel.1 with options := Options.addPane sel.1.options pane.id w.id
                   floatOverZoom := if !tiled && (has cmd 'A' || has cmd 'O') then pane.id :: sel.1.floatOverZoom
                     else sel.1.floatOverZoom }
    change out ∈ (replaceWindow midSt changed).windows at mem
    obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
    change old ∈ sel.1.windows at oldMem
    rw [hselWins] at oldMem
    split at eq
    · subst out
      have hst : Formats.paneStatus (zoomContext g) (replaceWindow midSt changed) changed =
          Formats.paneStatus (zoomContext g) sel.1 changed := by
        apply paneStatus_windowTree_eq
        · change (Options.addPane sel.1.options pane.id w.id).windows.find? _ = _
          unfold Options.addPane
          split <;> rfl
        · change (Options.addPane sel.1.options pane.id w.id).globalWindow = _
          unfold Options.addPane
          split <;> rfl
      exact zoomOK_paneStatus_frame hst.symm hchgInv.2
    · subst out
      have hst : Formats.paneStatus (zoomContext g) (replaceWindow midSt changed) old =
          Formats.paneStatus (zoomContext g) st old := by
        apply paneStatus_windowTree_eq
        · change (Options.addPane sel.1.options pane.id w.id).windows.find? _ = _
          unfold Options.addPane
          split <;> simp [hselOpts]
        · change (Options.addPane sel.1.options pane.id w.id).globalWindow = _
          unfold Options.addPane
          split <;> simp [hselOpts]
      exact zoomOK_paneStatus_frame hst.symm (zoomBefore old oldMem)

theorem finishMixedSpawn_invariants (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w changed : Window) (next : State) (restore : Bool)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st)
    (eff : SplitEffect false st next) (nextFl : FloatingOKState next)
    (nextZoom : ZoomOKState g next) (nextTiled : AllTiled next) (live : changed ∈ next.windows) :
    SplitEffect false st (finishMixedSpawn g st inv cmd t w changed next restore).state ∧
      FloatingOKState (finishMixedSpawn g st inv cmd t w changed next restore).state ∧
      ZoomOKState g (finishMixedSpawn g st inv cmd t w changed next restore).state ∧
      AllTiled (finishMixedSpawn g st inv cmd t w changed next restore).state := by
  let P : State → Prop := fun s =>
    SplitEffect false st s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s
  have hbefore : P st := ⟨SplitEffect.refl wf, beforeFl, beforeZoom, beforeTiled⟩
  let styled := splitStyleOptions next cmd st.nextPane
  have hstyled : P styled := by
    refine ⟨eff.trans (splitStyles_preserves _ _ _), ?_, ?_, ?_⟩
    · simpa only [FloatingOKState, styled, splitStyles_windows] using nextFl
    · intro u hu
      have hu' : u ∈ next.windows := by simpa only [styled, splitStyles_windows] using hu
      exact zoomOK_paneStatus_frame
        (paneStatus_splitStyleOptions (zoomContext g) next u cmd st.nextPane).symm (nextZoom u hu')
    · simpa only [AllTiled, styled, splitStyles_windows] using nextTiled
  have member : changed ∈ styled.windows := by
    simpa only [styled, splitStyles_windows] using live
  have htitled (title : Bytes) :
      P (replaceWindow styled (modifyPane changed st.nextPane fun p => { p with title })) := by
    refine ⟨hstyled.1.trans (modifyPane_preserves hstyled.1.valid member (fun _ => rfl)), ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
      change (if old.id == changed.id then modifyPane changed st.nextPane (fun p => { p with title }) else old) = u at eq
      split at eq
      · subst u
        exact (hstyled.2.1 changed member).sameData (modifyPane_ids _ _ _ (fun _ => rfl)) rfl
      · subst u
        exact hstyled.2.1 old oldMem
    · intro u hu
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
      change (if old.id == changed.id then modifyPane changed st.nextPane (fun p => { p with title }) else old) = u at eq
      split at eq
      · subst u
        exact zoomOK_options_frame rfl rfl (modifyPane_zoomOK (fun _ => rfl) (hstyled.2.2.1 changed member))
      · subst u
        exact zoomOK_options_frame rfl rfl (hstyled.2.2.1 old oldMem)
    · intro u hu
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
      change (if old.id == changed.id then modifyPane changed st.nextPane (fun p => { p with title }) else old) = u at eq
      split at eq
      · subst u; exact hstyled.2.2.2 changed member
      · subst u; exact hstyled.2.2.2 old oldMem
  have finishPrint {r : Step} {target : Find.FindState} (ready : P r.state) :
      P (printResult g st inv cmd target r).state :=
    printResult_property (P := P) hbefore ready
  change P _
  unfold finishMixedSpawn
  simp only [Id.run, Pure.pure]
  repeat' first
    | apply finishPrint
    | rw [setCurrent_state]
    | exact hstyled
    | exact htitled _
    | exact hbefore
    | split

theorem spawnMixed_invariants (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) {w : Window} (target : Nat) (tiled : Bool)
    (l : Floating.Layout) (root : Floating.Tree) (cascade : Int × Int)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) (live : w ∈ st.windows)
    (owners : (root.paneClasses.map Prod.fst).Perm (st.nextPane :: w.panes.map Pane.id))
    (order : l.zOrder.Perm (w.panes.map Pane.id)) (size : root.Bounded)
    (tiling : ∀ c, root.tiles = some c → WF c) (fits : root.geometryFits = true)
    (dims : 1 ≤ l.width ∧ 1 ≤ l.height) :
    SplitEffect false st (spawnMixed g st inv cmd t w target tiled l root cascade).state ∧
      FloatingOKState (spawnMixed g st inv cmd t w target tiled l root cascade).state ∧
      ZoomOKState g (spawnMixed g st inv cmd t w target tiled l root cascade).state ∧
      AllTiled (spawnMixed g st inv cmd t w target tiled l root cascade).state := by
  let id := st.nextPane
  let zOrder := floatSpawnStack l tiled id
  have hzPerm : zOrder.Perm (id :: w.panes.map Pane.id) := by
    dsimp only [zOrder, floatSpawnStack]
    cases tiled with
    | true =>
      exact List.perm_append_singleton id l.zOrder |>.trans (order.cons id)
    | false =>
      cases hmod : l.modal with
      | none => exact order.cons id
      | some existing =>
        exact (insertPane_perm existing id false l.zOrder).trans (order.cons id)
  let joined0 : Floating.Layout :=
    { l with root, zOrder,
             modal := if has cmd 'O' then some id else l.modal,
             modalLast := if has cmd 'O' then some w.focus.active else l.modalLast,
             overZoom := if !tiled && (has cmd 'A' || has cmd 'O') then id :: l.overZoom else l.overZoom,
             live := none }
  let fitted := joined0.fixStatus (Formats.paneStatus (zoomContext g) st w)
  let initialRect : Rect := ⟨0, 0, l.width, l.height⟩
  let joined := if has cmd 'Z' then
    { fitted with actual := (id, initialRect) :: fitted.actual.filter (·.1 != id) }
    else fitted
  have hrootEq : joined.root = root := by
    dsimp only [joined, fitted, joined0, Floating.Layout.fixStatus]
    cases has cmd 'Z' <;> rfl
  have hzEq : joined.zOrder = zOrder := by
    dsimp only [joined, fitted, joined0, Floating.Layout.fixStatus]
    cases has cmd 'Z' <;> rfl
  have hliveEq : joined.live = none := by
    dsimp only [joined, fitted, joined0, Floating.Layout.fixStatus]
    cases has cmd 'Z' <;> rfl
  have hdimsEq : joined.width = l.width ∧ joined.height = l.height := by
    dsimp only [joined, fitted, joined0, Floating.Layout.fixStatus]
    cases has cmd 'Z' <;> exact ⟨rfl, rfl⟩
  have hvp : BoundedViewport joined := by
    intro tree present
    rw [hliveEq] at present
    cases present
  let args := positionals cmd
  let raw := if has cmd 'E' || args == [[]] then ({ id } : Pane) else paneWithProcess g id
  let pane := { raw with startCommand := (bytes " ").intercalate ((splitArgv g st t args).map Parse.escape)
                         startPath := splitRequestedPath g st inv cmd t }
  have hpid : pane.id = st.nextPane := by
    dsimp only [pane, raw]
    split <;> rfl
  let restore := mixedSpawnRestoresZoom cmd w l target tiled
  let keepFocus := (has cmd 'd' && !has cmd 'O') ||
    ((if has cmd 'O' then some id else l.modal).isSome && (if has cmd 'O' then some id else l.modal) != some id)
  let zoomTarget := fun (updated : Window) =>
    if has cmd 'A' || has cmd 'O' ||
        (joined.overZoom.contains updated.focus.active && joined.root.isFloat updated.focus.active) then
      mixedZoomTarget w
    else updated.focus.active
  have hinst := installMixedPane_invariants g joined cmd tiled target pane cascade keepFocus restore
    zoomTarget wf beforeFl beforeZoom beforeTiled live hpid
    (by rw [hrootEq, hpid]; exact owners)
    (by rw [hzEq, hpid]; exact hzPerm)
    (by rw [hrootEq]; exact size) hvp
    (by rw [hrootEq]; exact tiling)
    (by rw [hrootEq]; exact fits)
    (by rw [hdimsEq.1, hdimsEq.2]; exact dims)
  unfold spawnMixed
  simp only [Id.run, Pure.pure]
  exact finishMixedSpawn_invariants g inv cmd t w _ _ restore wf beforeFl beforeZoom beforeTiled
    hinst.1 hinst.2.1 hinst.2.2.1 hinst.2.2.2.1 hinst.2.2.2.2

theorem uint32_lt (n : Int) : Floating.uint32 n < 4294967296 := by
  unfold Floating.uint32
  have hmod : 0 ≤ n % 4294967296 ∧ n % 4294967296 < 4294967296 :=
    ⟨Int.emod_nonneg n (by decide), Int.emod_lt_of_pos n (by decide)⟩
  omega

theorem splitFloat_check {x y w h xx yy ww hh : Int} {reduced created : Rect}
    (hs : (if [w, h, ww, hh].any (fun dim => Floating.uint32 dim == 0) then none
      else some (Floating.rect x y (Floating.uint32 w) (Floating.uint32 h),
        Floating.rect xx yy (Floating.uint32 ww) (Floating.uint32 hh))) = some (reduced, created)) :
    Floating.FloatSize reduced ∧ Floating.FloatSize created := by
  split at hs
  · cases hs
  · rename_i hok
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
      not_or] at hok
    obtain ⟨hw, hh', hww, hhh⟩ := hok
    refine ⟨⟨?_, uint32_lt _, ?_, uint32_lt _⟩, ⟨?_, uint32_lt _, ?_, uint32_lt _⟩⟩ <;>
      dsimp only [Floating.rect] <;> omega

theorem splitFloat_size {old reduced created : Rect} {width height : Nat} {axis : Dir}
    {pad : Int} {before full : Bool}
    (hs : Floating.splitFloat old width height axis pad before full = some (reduced, created)) :
    Floating.FloatSize reduced ∧ Floating.FloatSize created := by
  unfold Floating.splitFloat at hs
  exact splitFloat_check hs

theorem floatCreate_invariants (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) {w : Window} (target : Nat) (isSplit : Bool)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) (live : w ∈ st.windows) :
    SplitEffect false st (floatCreate g st inv cmd t w target isSplit).state ∧
      FloatingOKState (floatCreate g st inv cmd t w target isSplit).state ∧
      ZoomOKState g (floatCreate g st inv cmd t w target isSplit).state ∧
      AllTiled (floatCreate g st inv cmd t w target isSplit).state := by
  let P : State → Prop := fun s =>
    SplitEffect false st s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s
  have clean : P st := ⟨SplitEffect.refl wf, beforeFl, beforeZoom, beforeTiled⟩
  have hlGeom := floatLayoutOf_geometry (g := g) (st := st) (beforeFl w live) (beforeTiled w live)
  have hlOwned := floatLayoutOf_owned g wf beforeFl live
  have hlStack := floatLayoutOf_stack (g := g) (st := st) (beforeFl w live)
  let raw := floatLayoutOf g st w
  let base := (mixedUnzoom w raw).floating.getD raw
  have hbaseProps : base.root.paneClasses = raw.root.paneClasses ∧
      base.root.tiles = raw.root.tiles ∧
      base.root.geometryFits = true ∧
      base.root.Bounded ∧
      base.zOrder.Perm raw.zOrder ∧
      base.width = raw.width ∧ base.height = raw.height := by
    cases hfl : w.floating with
    | some fl =>
      have hrawEq : raw = fl := by simp [raw, floatLayoutOf, hfl]
      have hp := mixedUnzoom_floating_props hfl (beforeFl w live)
      simpa only [base, hrawEq] using
        ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
    | none =>
      have hliveNone : raw.live = none := by simp [raw, floatLayoutOf, hfl]
      have hnotFl : ∀ k, raw.root.isFloat k = false := by
        intro k
        unfold Floating.Tree.isFloat Floating.Tree.lookup
        have hluMem : ∀ (xs : List (Nat × (Rect × Bool))) (a : Nat) (v : Rect × Bool),
            xs.lookup a = some v → (a, v) ∈ xs := by
          intro xs a v
          induction xs with
          | nil => simp
          | cons hd tl ih =>
            cases hd with
            | mk x y =>
              simp only [List.lookup]
              split
              · intro h; cases h; rename_i heq; simp only [beq_iff_eq] at heq; subst heq; exact List.Mem.head _
              · intro h; exact List.Mem.tail _ (ih h)
        cases hlu : raw.root.leaves.lookup k with
        | none => rfl
        | some pair =>
          have hmem := hluMem _ _ _ hlu
          simp only [raw, floatLayoutOf, hfl, Option.getD_none, Floating.Tree.leaves_fromCell] at hmem
          obtain ⟨⟨_, _⟩, _, hq⟩ := List.mem_map.mp hmem
          simp only [Prod.mk.injEq] at hq
          simp [← hq.2]
      cases hz : w.zoom with
      | none =>
        have hbaseEq : base = raw := by simp [base, mixedUnzoom, hz, hfl]
        rw [hbaseEq]
        exact ⟨rfl, rfl, hlGeom.2.2.1, hlGeom.1, .refl _, rfl, rfl⟩
      | some cache =>
        have hrawLive : ({ raw with live := none, liveApplied := [] } : Floating.Layout) = raw := by
          simp only [raw, floatLayoutOf, hfl, Option.getD_none]
        have hbaseEq : base = raw.fix := by
          simp only [base, mixedUnzoom, hz, Option.isSome_some, Bool.not_true, Bool.false_eq_true,
            ite_false, Option.getD_some, hliveNone, hnotFl]
          exact congrArg Floating.Layout.fix hrawLive
        rw [hbaseEq]
        exact ⟨rfl, rfl, hlGeom.2.2.1, hlGeom.1, .refl _, rfl, rfl⟩
  have hbaseOwned : base.root.owned.Perm (w.panes.map Pane.id) := by
    rw [Floating.Tree.owned_eq_classes, hbaseProps.1, ← Floating.Tree.owned_eq_classes]
    exact hlOwned
  have hbaseStack : base.zOrder.Perm (w.panes.map Pane.id) := hbaseProps.2.2.2.2.1.trans hlStack
  have hbaseTiled : ∀ c, base.root.tiles = some c → WF c := fun c hc => hlGeom.2.1 c (hbaseProps.2.1 ▸ hc)
  have hbaseDims : 1 ≤ base.width ∧ 1 ≤ base.height := by
    rw [hbaseProps.2.2.2.2.2.1, hbaseProps.2.2.2.2.2.2]; exact hlGeom.2.2.2
  have valid := wf.windowsValid w live
  have hcascade (pos : Int × Int) : P (replaceWindow st { w with floatCascade := pos }) := by
    have hv : ({ w with floatCascade := pos } : Window).Valid :=
      ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩
    have hpres : Preserves st (replaceWindow st { w with floatCascade := pos }) :=
      replace_metadata_of_mem wf live rfl hv rfl rfl
    refine ⟨(SplitEffect.refl wf).trans hpres, ?_, ?_, ?_⟩
    · intro out mem
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
      change (if old.id == w.id then { w with floatCascade := pos } else old) = out at eq
      split at eq
      · subst out; exact (beforeFl w live).sameData rfl rfl
      · subst out; exact beforeFl old oldMem
    · intro out mem
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
      change (if old.id == w.id then { w with floatCascade := pos } else old) = out at eq
      split at eq
      · subst out
        intro cache hit
        exact beforeZoom w live cache hit
      · subst out
        exact zoomOK_options_frame rfl rfl (beforeZoom old oldMem)
    · intro out mem
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
      change (if old.id == w.id then { w with floatCascade := pos } else old) = out at eq
      split at eq
      · subst out; exact beforeTiled w live
      · subst out; exact beforeTiled old oldMem
  change P _
  unfold floatCreate
  simp only [Id.run, Pure.pure]
  generalize rawEq : floatLayoutOf g st w = initial
  generalize baseEq : (mixedUnzoom w initial).floating.getD initial = layout
  have toInitial : raw = initial := rawEq
  have toLayout : base = layout := by
    dsimp only [base]
    rw [toInitial, baseEq]
  rw [toLayout, toInitial] at hbaseProps
  rw [toLayout] at hbaseOwned hbaseStack hbaseTiled hbaseDims
  generalize ((!isSplit && (flag cmd 'c').any Format.containsTemplate) ||
    (splitSpawnRequest g st inv cmd t).isNone) = unsupportedSpawn
  split
  · exact clean
  split
  · exact clean
  split
  · exact clean
  split
  · exact clean
  split
  · exact clean
  split
  · exact clean
  split
  · exact clean
  cases isSplit with
  | true =>
    cases hlook : layout.root.lookup target with
    | none => exact clean
    | some pair =>
      obtain ⟨old, _⟩ := pair
      dsimp only
      cases hsf : Floating.splitFloat old layout.width layout.height
          (axis cmd) _ (has cmd 'b') (has cmd 'f') with
      | none => exact clean
      | some rects =>
        obtain ⟨reduced, created⟩ := rects
        dsimp only
        obtain ⟨hredSize, hcreSize⟩ := splitFloat_size hsf
        let updated := layout.edit target reduced
        cases hins : updated.root.insertAfter target (.pane st.nextPane created true) with
        | none => exact clean
        | some root =>
          dsimp only
          have hupdOwn : updated.root.owned = layout.root.owned := by
            rw [Floating.Tree.owned_eq_classes, Floating.Tree.owned_eq_classes]
            exact congrArg (List.map Prod.fst) (layout.root.classes_editFloat target _)
          have hupdBd : updated.root.Bounded :=
            layout.root.bounded_editFloat target _ hbaseProps.2.2.2.1 (fun _ _ => hredSize)
          have hupdFits : updated.root.geometryFits = true :=
            (layout.root.geometryFits_editFloat target _).trans hbaseProps.2.2.1
          have hupdTiles : updated.root.tiles = layout.root.tiles :=
            layout.root.tiles_editFloat target _
          have hown : (root.paneClasses.map Prod.fst).Perm (st.nextPane :: w.panes.map Pane.id) := by
            rw [← Floating.Tree.owned_eq_classes]
            have hp1 := (Floating.Tree.insertAfter_leaves hins).map Prod.fst
            have hp2 : root.owned.Perm (updated.root.owned ++ [st.nextPane]) := by
              simpa [Floating.Tree.owned, Floating.Tree.leaves] using hp1
            exact hp2.trans ((List.perm_append_singleton st.nextPane _).trans
              (by rw [hupdOwn]; exact hbaseOwned.cons st.nextPane))
          have hbd : root.Bounded := Floating.Tree.insertAfter_bounded hins hupdBd hcreSize
          have htiled : ∀ c, root.tiles = some c → WF c := by
            intro c hc
            rw [Floating.Tree.insertAfter_keeps_tiles hins, hupdTiles] at hc
            exact hbaseTiled c hc
          have hfits : root.geometryFits = true :=
            Floating.Tree.insertAfter_geometryFits hins hupdFits
          exact spawnMixed_invariants g inv cmd t target false updated root w.floatCascade
            wf beforeFl beforeZoom beforeTiled live hown hbaseStack hbd htiled hfits hbaseDims
  | false =>
    cases hrect : newFloatRect g st inv t cmd layout (floatCascadeStart w initial) _ with
    | none => exact clean
    | some pair =>
      obtain ⟨res, cascade⟩ := pair
      dsimp only
      cases res with
      | error err => exact hcascade cascade
      | ok geometry =>
        dsimp only
        have hsize := floatRect_within hrect
        cases hins : layout.root.insertAfter target (.pane st.nextPane geometry true) with
        | none => exact clean
        | some root =>
          dsimp only
          have hown : (root.paneClasses.map Prod.fst).Perm (st.nextPane :: w.panes.map Pane.id) := by
            rw [← Floating.Tree.owned_eq_classes]
            have hp1 := (Floating.Tree.insertAfter_leaves hins).map Prod.fst
            have hp2 : root.owned.Perm (layout.root.owned ++ [st.nextPane]) := by
              simpa [Floating.Tree.owned, Floating.Tree.leaves] using hp1
            exact hp2.trans ((List.perm_append_singleton st.nextPane _).trans
              (hbaseOwned.cons st.nextPane))
          have hbd : root.Bounded := Floating.Tree.insertAfter_bounded hins hbaseProps.2.2.2.1 hsize
          have htiled : ∀ c, root.tiles = some c → WF c := by
            intro c hc
            rw [Floating.Tree.insertAfter_keeps_tiles hins] at hc
            exact hbaseTiled c hc
          have hfits : root.geometryFits = true :=
            Floating.Tree.insertAfter_geometryFits hins hbaseProps.2.2.1
          exact spawnMixed_invariants g inv cmd t target false layout root cascade
            wf beforeFl beforeZoom beforeTiled live hown hbaseStack hbd htiled hfits hbaseDims

theorem mixedTileCreate_invariants (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) {w : Window} {l : Floating.Layout} (id : Nat)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) (live : w ∈ st.windows) (data : w.floating = some l)
    (noFull : has cmd 'f' = false) :
    SplitEffect false st (mixedTileCreate g st inv cmd t w l id).state ∧
      FloatingOKState (mixedTileCreate g st inv cmd t w l id).state ∧
      ZoomOKState g (mixedTileCreate g st inv cmd t w l id).state ∧
      AllTiled (mixedTileCreate g st inv cmd t w l id).state := by
  let P : State → Prop := fun s =>
    SplitEffect false st s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s
  have clean : P st := ⟨SplitEffect.refl wf, beforeFl, beforeZoom, beforeTiled⟩
  change P _
  unfold mixedTileCreate
  simp only [Id.run, Pure.pure, mixedSplitReference, reserveMixedTile, noFull, Bool.false_eq_true, ite_false]
  split
  · exact clean
  split
  · exact clean
  split
  · exact clean
  split
  · exact clean
  let base := (mixedUnzoom w l).floating.getD l
  have hprops := mixedUnzoom_floating_props data (beforeFl w live)
  cases hlook : base.root.lookup id with
  | none => exact clean
  | some pair =>
    obtain ⟨r, fl⟩ := pair
    cases fl with
    | true => exact clean
    | false =>
      dsimp only
      cases hp : splitSize g st inv cmd t (Floating.dimension r (axis cmd)) with
      | none => exact clean
      | some parsed =>
        dsimp only
        cases parsed with
        | error err => exact clean
        | ok size =>
          dsimp only
          by_cases hsb : (!scrollbarExtraReady g st w id) = true
          · simp only [hsb, ite_true]
            exact clean
          simp only [hsb, Bool.false_eq_true, ite_false]
          by_cases hnarrow : (axis cmd == .lr && decide (r.w < max 3 (2 + scrollbarExtra g st w id))) = true
          · simp only [Option.map_some, Option.getD_some, hnarrow, ite_true]
            exact clean
          simp only [Option.map_some, Option.getD_some, hnarrow, Bool.false_eq_true, ite_false]
          cases hsp : base.root.splitTiled id st.nextPane (axis cmd) (has cmd 'b') size with
          | none => exact clean
          | some root =>
            dsimp only
            have hflW := beforeFl w live
            have hfits := hprops.2.2.2.1
            have hpos := Floating.Tree.wf_tiles_pos base.root (fun c hc => hflW.tiled l data c (hprops.2.2.1 ▸ hc))
            have hbd := hprops.2.2.2.2.1
            obtain ⟨hown, _, hfit', _, hbd', htiled'⟩ :=
              Floating.Tree.splitTiled_wf hsp hfits hpos hbd
            have howners : (root.paneClasses.map Prod.fst).Perm (st.nextPane :: w.panes.map Pane.id) := by
              rw [← Floating.Tree.owned_eq_classes]
              have hm := hflW.members l data
              rw [← hprops.2.1, ← Floating.Tree.owned_eq_classes] at hm
              exact hown.trans (hm.cons st.nextPane)
            have hstack : base.zOrder.Perm (w.panes.map Pane.id) :=
              hprops.2.2.2.2.2.2.1.trans (hflW.stack l data)
            have hdims : 1 ≤ base.width ∧ 1 ≤ base.height := by
              rw [hprops.2.2.2.2.2.2.2.1, hprops.2.2.2.2.2.2.2.2]
              exact hflW.dimensions l data
            exact spawnMixed_invariants g inv cmd t id true base root w.floatCascade
              wf beforeFl beforeZoom beforeTiled live howners hstack
              hbd' htiled' hfit' hdims

theorem splitWindow_window_frame (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    ((splitWindow g st inv cmd).state.windows = st.windows ∧
      (splitWindow g st inv cmd).state.options = st.options) ∨
      ∃ t w, resolveTarget g st inv (flag cmd 't') .pane {} = .found t ∧
        targetWindow st t = some w ∧
        (∀ u, Formats.paneStatus (zoomContext g) (splitWindow g st inv cmd).state u =
          Formats.paneStatus (zoomContext g) st u) ∧
        ∀ u ∈ (splitWindow g st inv cmd).state.windows, u ∈ st.windows ∨
          (u.id = w.id ∧ u.floating = w.floating ∧ u.zoom = none) := by
  let P : State → Prop := fun out =>
    (out.windows = st.windows ∧ out.options = st.options) ∨
      ∃ t w, resolveTarget g st inv (flag cmd 't') .pane {} = .found t ∧
        targetWindow st t = some w ∧
        (∀ u, Formats.paneStatus (zoomContext g) out u = Formats.paneStatus (zoomContext g) st u) ∧
        ∀ u ∈ out.windows, u ∈ st.windows ∨
          (u.id = w.id ∧ u.floating = w.floating ∧ u.zoom = none)
  have clean : P st := Or.inl ⟨rfl, rfl⟩
  change P _
  unfold splitWindow withWindow withTarget
  cases hres : resolveTarget g st inv (flag cmd 't') .pane {} with
  | failed err rep _ =>
    change P (failedTarget st err rep).state
    unfold failedTarget
    split <;> exact clean
  | fatal => exact clean
  | found t =>
    dsimp only
    cases hwin : targetWindow st t with
    | none => exact clean
    | some w =>
      simp only [Id.run, Pure.pure]
      by_cases hI : has cmd 'I' = true; · simp [hI, outside, clean]
      simp only [hI, Bool.false_eq_true, ite_false]
      by_cases hW : has cmd 'W' = true; · simp [hW, outside, clean]
      simp only [hW, Bool.false_eq_true, ite_false]
      by_cases hce : (splitSpawnRequest g st inv cmd t).isNone = true; · simp [hce, outside, clean]
      simp only [hce, Bool.false_eq_true, ite_false]
      by_cases harg : ((has cmd 'E' || positionals cmd == [[]]) && !(positionals cmd).isEmpty &&
          positionals cmd != [[]]) = true
      · simp [harg, message, clean]
      simp only [harg, Bool.false_eq_true, ite_false]
      by_cases hB : ((flag cmd 'B').any (fun v => (splitBorder st st.nextPane v).isNone)) = true
      · simp [hB, message, clean]
      simp only [hB, Bool.false_eq_true, ite_false]
      cases htp : t.pane with
      | none => exact clean
      | some target =>
        dsimp only
        cases hsp : splitSize g st inv cmd t (splitReference g st w cmd target) with
        | none => exact clean
        | some parsed =>
          dsimp only
          cases parsed with
          | error err => exact clean
          | ok size =>
            dsimp only
            by_cases hsb : scrollbarExtraReady g st w target = false
            · simp [hsb, outside, clean]
            have hsbT : scrollbarExtraReady g st w target = true := by
              cases h : scrollbarExtraReady g st w target <;> simp [h] at hsb ⊢
            simp only [hsbT, Bool.not_true, Bool.false_eq_true, ite_false]
            by_cases hhas : splitHasSpace g st w cmd target = false
            · simp [hhas, message, clean]
            have hhasT : splitHasSpace g st w cmd target = true := by
              cases h : splitHasSpace g st w cmd target <;> simp [h] at hhas ⊢
            simp only [hhasT, Bool.not_true, Bool.false_eq_true, ite_false]
            let before := { w.layout with next := (freshPane st).1, paneOrder := some w.layout.paneIds }
            let command := splitCommand cmd target size
            cases hex : before.exec command (scrollbarExtra g st w) with
            | undefined => exact clean
            | noop => exact clean
            | done after =>
              dsimp only
              let id := (freshPane st).1
              let next0 := (freshPane st).2
              let args := positionals cmd
              let empty := has cmd 'E' || args == [[]]
              let raw := if empty then ({ id } : Pane) else paneWithProcess g id
              let pane := { raw with
                startCommand := (bytes " ").intercalate ((splitArgv g st t args).map Parse.escape)
                startPath := splitRequestedPath g st inv cmd t }
              let geometry := splitGeometry g.deferWindowSizes after (scrollbarExtra g st w)
              let rebuilt := withSplitLayout w geometry pane
                (w.focus.step before command (has cmd 'd') geometry) cmd target
              cases stamp : stampFocus next0 w rebuilt with
              | mk next changed =>
                have hsfW : next.windows = st.windows := by
                  unfold stampFocus at stamp
                  split at stamp <;> cases stamp <;> rfl
                have hsfO : next.options = st.options := by
                  unfold stampFocus at stamp
                  split at stamp <;> cases stamp <;> rfl
                have hsfId : changed.id = w.id := by
                  unfold stampFocus at stamp
                  split at stamp <;> cases stamp <;> rfl
                have hsfFl : changed.floating = w.floating := by
                  unfold stampFocus at stamp
                  split at stamp <;> cases stamp <;> rfl
                have hsfZm : changed.zoom = none := by
                  unfold stampFocus at stamp
                  split at stamp <;> cases stamp <;> rfl
                let added : State := replaceWindow { next with options := Options.addPane next.options id w.id } changed
                let styled : State := splitStyleOptions added cmd id
                have hstStatus : ∀ u, Formats.paneStatus (zoomContext g) styled u =
                    Formats.paneStatus (zoomContext g) st u := by
                  intro u
                  have h1 := paneStatus_splitStyleOptions (zoomContext g) added u cmd id
                  have h2 : Formats.paneStatus (zoomContext g) added u =
                      Formats.paneStatus (zoomContext g) st u := by
                    apply paneStatus_windowTree_eq
                    · change (Options.addPane next.options id w.id).windows.find? _ = _
                      unfold Options.addPane
                      split <;> simp [hsfO]
                    · change (Options.addPane next.options id w.id).globalWindow = _
                      unfold Options.addPane
                      split <;> simp [hsfO]
                  exact h1.trans h2
                have hstWins : ∀ u ∈ styled.windows, u ∈ st.windows ∨
                    (u.id = w.id ∧ u.floating = w.floating ∧ u.zoom = none) := by
                  intro u hu
                  have hu' : u ∈ added.windows := by simpa only [styled, splitStyles_windows] using hu
                  obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu'
                  change old ∈ next.windows at oldMem
                  rw [hsfW] at oldMem
                  split at eq
                  · subst u; exact Or.inr ⟨hsfId, hsfFl, hsfZm⟩
                  · subst u; exact Or.inl oldMem
                have hbase : P styled := Or.inr ⟨t, w, hres, hwin, hstStatus, hstWins⟩
                have htitle (cleanT : Bytes) :
                    P (replaceWindow styled (modifyPane changed id fun p => { p with title := cleanT })) := by
                  refine Or.inr ⟨t, w, hres, hwin, hstStatus, ?_⟩
                  intro u hu
                  obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
                  split at eq
                  · subst u; exact Or.inr ⟨hsfId, hsfFl, hsfZm⟩
                  · subst u; exact hstWins old oldMem
                have hfinish (s : State) (es : List String) (hs : P s) :
                    P (printResult g st inv cmd (paneTarget t id)
                      (setCurrent (success s es) (has cmd 'd') (paneTarget t id))).state := by
                  apply printResult_property (P := P) clean
                  rw [setCurrent_state]
                  exact hs
                dsimp only
                split <;> (
                  cases flag cmd 'T' with
                  | none => exact hfinish styled _ hbase
                  | some format =>
                    dsimp only
                    cases g.expand (g.recordStyles styled) inv t format with
                    | none => exact clean
                    | some title =>
                      dsimp only
                      cases cleanTitle title with
                      | none => exact hfinish styled _ hbase
                      | some cleanT => exact hfinish _ _ (htitle cleanT))

theorem splitWindow_floatingOK_plain (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (beforeFl : FloatingOKState st)
    (plainTarget : ∀ t w, resolveTarget g st inv (flag cmd 't') .pane {} = .found t →
      targetWindow st t = some w → w.floating = none) :
    FloatingOKState (splitWindow g st inv cmd).state := by
  rcases splitWindow_window_frame g st inv cmd with ⟨hw, _⟩ | ⟨t, w, hres, hwin, _, hmem⟩
  · intro u hu; exact beforeFl u (hw ▸ hu)
  · have hflNone := plainTarget t w hres hwin
    intro u hu
    rcases hmem u hu with old | ⟨_, hfl, _⟩
    · exact beforeFl u old
    · constructor <;> intro l h <;> rw [hfl, hflNone] at h <;> cases h

theorem splitWindow_zoomOK_plain (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (beforeZoom : ZoomOKState g st)
    (_unzoomedTarget : ∀ t w, resolveTarget g st inv (flag cmd 't') .pane {} = .found t →
      targetWindow st t = some w → w.zoom = none) :
    ZoomOKState g (splitWindow g st inv cmd).state := by
  rcases splitWindow_window_frame g st inv cmd with ⟨hw, ho⟩ | ⟨t, w, hres, hwin, hstat, hmem⟩
  · intro u hu; exact zoomOK_options_frame rfl ho.symm (beforeZoom u (hw ▸ hu))
  · intro u hu
    rcases hmem u hu with old | ⟨_, _, hzm⟩
    · exact zoomOK_paneStatus_frame (hstat u).symm (beforeZoom u old)
    · intro cache hit; rw [hzm] at hit; cases hit

theorem splitWindow_noFloat (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (hno : ∀ u ∈ st.windows, u.floating = none) :
    ∀ u ∈ (splitWindow g st inv cmd).state.windows, u.floating = none := by
  rcases splitWindow_window_frame g st inv cmd with ⟨hw, _⟩ | ⟨t, w, _, hwin, _, hmem⟩
  · intro u hu; exact hno u (hw ▸ hu)
  · intro u hu
    rcases hmem u hu with old | ⟨_, hfl, _⟩
    · exact hno u old
    · exact hfl.trans (hno w (targetWindow_mem hwin))

theorem runFloating_newPane_noL_invariants {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {step : Step}
    (name : textOf (entryName cmd) = "new-pane") (noL : has cmd 'L' = false)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let P : State → Prop := fun s => WellFormed s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s
  unfold runFloatingUnchecked at ran
  have dispatch : floatTransition g st inv cmd =
      some (withWindow (floatingTargetGiven g st cmd) st inv cmd .pane fun t w =>
        match t.pane with
        | none => silentError st
        | some id => floatCreate (floatingTargetGiven g st cmd) st inv cmd t w id false) := by
    simp [floatTransition, name, noL]
    rfl
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property (P := P) ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  apply withWindow_prop (P := P) ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  intro t w hw
  have live := targetWindow_mem hw
  cases t.pane with
  | none => exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  | some id =>
    have h := floatCreate_invariants (floatingTargetGiven g st cmd) inv cmd t id false
      wf beforeFl (fun x hx => zoomOK_options_frame rfl rfl (beforeZoom x hx)) beforeTiled live
    exact ⟨h.1.valid, h.2.1, fun x hx => zoomOK_options_frame rfl rfl (h.2.2.1 x hx), h.2.2.2⟩

theorem runFloating_newPane_tiled_floating_invariants {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "new-pane") (flagL : has cmd 'L' = true)
    (resolved : resolveTarget (floatingTargetGiven g st cmd) st inv (flag cmd 't') .pane {} = .found t)
    (found : targetWindow st t = some w) (data : w.floating = some l)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) (noFull : has cmd 'f' = false)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let P : State → Prop := fun s => WellFormed s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s
  have live := targetWindow_mem found
  unfold runFloatingUnchecked at ran
  simp only [floatTransition, name, beq_self_eq_true, ite_true, withWindow, withTarget, resolved,
    found, flagL, Pure.pure, Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property (P := P) ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  cases t.pane with
  | none => exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  | some id =>
    dsimp only
    split
    · exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
    · split
      · exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
      · simp only [data]
        have h := mixedTileCreate_invariants (floatingTargetGiven g st cmd) inv cmd t id
          wf beforeFl (fun x hx => zoomOK_options_frame rfl rfl (beforeZoom x hx)) beforeTiled live data noFull
        exact ⟨h.1.valid, h.2.1, fun x hx => zoomOK_options_frame rfl rfl (h.2.2.1 x hx), h.2.2.2⟩

theorem syntheticSplit_name (cmd : Command) :
    textOf (entryName (match cmd with
      | .mk _ line group flags args =>
        .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args)) =
      "split-window" := by
  have hmem : bytes "split-window" ∈ Parse.table.toList.map (·.name) :=
    List.mem_of_getElem? (i := 82) rfl
  let idx := (Parse.table.toList.map (·.name)).idxOf (bytes "split-window")
  have hlt : idx < (Parse.table.toList.map (·.name)).length := List.idxOf_lt_length_of_mem hmem
  have hget : (Parse.table.toList.map (·.name))[idx]? = some (bytes "split-window") := by
    rw [List.getElem?_eq_getElem hlt]
    exact congrArg some (List.getElem_idxOf hlt)
  have htab : Parse.table[idx]?.map (·.name) = some (bytes "split-window") := by
    simpa [List.getElem?_map] using hget
  cases cmd
  change textOf ((Parse.table[idx]?.map (·.name)).getD []) = "split-window"
  rw [htab]
  decide +kernel

theorem syntheticSplit_has (cmd : Command) (c : Char) :
    has (match cmd with
      | .mk _ line group flags args =>
        .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args) c =
      has cmd c := by
  cases cmd
  rfl

theorem runUnchecked_split_plain_invariants {g g' : Given} {st : State} {inv : Invocation}
    {synthetic : Command}
    (hctx : zoomContext g' = zoomContext g)
    (hsynName : textOf (entryName synthetic) = "split-window")
    (hsynNoF : has synthetic 'f' = false)
    (wf : WellFormed st) (un : Ungrouped st) (counts : PaneCountsFit st)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st)
    (hnoFloat : ∀ u ∈ st.windows, u.floating = none) :
    let step := (runUnchecked g' st inv synthetic).getD (silentError st)
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  have hnoExc : ¬ Exceptional g' st inv synthetic :=
    not_exceptional_of (.inl (by rw [hsynName]; decide))
  have htb : TileBounds g' st inv synthetic := by
    refine ⟨fun _ => hsynNoF, ?_⟩
    intro mode hm
    rw [hsynName] at hm
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  cases hrun : runUnchecked g' st inv synthetic with
  | none => exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  | some out =>
    simp only [Option.getD_some]
    have hwf' := runUnchecked_wellFormed wf un counts hrun hnoExc
    have htl' := runUnchecked_tiles_all wf beforeTiled hrun htb
    have hzm' := run_zoomOK (fun x hx => zoomOK_options_frame hctx.symm rfl (beforeZoom x hx))
      wf un counts beforeTiled htb hrun hnoExc
    have hfl' : FloatingOKState out.state := by
      have hflNoneAll : ∀ u ∈ out.state.windows, u.floating = none := by
        rcases runUnchecked_state_cases hrun with (heq | ⟨fields, heq⟩) | ⟨htog, _⟩ | ⟨raw, step, heq | ⟨fields, heq⟩⟩
        · rw [heq]; exact hnoFloat
        · rw [heq]; intro u hu
          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
          rw [← eq]; exact hnoFloat old oldMem
        · unfold isZoomToggle at htog
          simp [hsynName] at htog
        · obtain ⟨exec, hex, hrfl⟩ := run_finish step
          have hnm : textOf (entryName (paneRunArgs g' st inv synthetic).2) = "split-window" := by
            simpa only [paneRunArgs_name] using hsynName
          rw [hnm] at hex
          cases hex
          rw [heq, ← hrfl]
          exact finish_property (P := fun s => ∀ u ∈ s.windows, u.floating = none)
            hnoFloat (splitWindow_noFloat _ _ _ hnoFloat)
        · obtain ⟨exec, hex, hrfl⟩ := run_finish step
          have hnm : textOf (entryName (paneRunArgs g' st inv synthetic).2) = "split-window" := by
            simpa only [paneRunArgs_name] using hsynName
          rw [hnm] at hex
          cases hex
          rw [heq]
          intro u hu
          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
          rw [← eq]
          have hrawNo : ∀ x ∈ raw.state.windows, x.floating = none := by
            rw [← hrfl]
            exact finish_property (P := fun s => ∀ u ∈ s.windows, u.floating = none)
              hnoFloat (splitWindow_noFloat _ _ _ hnoFloat)
          exact hrawNo old oldMem
      intro u hu
      constructor <;> intro l hl <;> rw [hflNoneAll u hu] at hl <;> cases hl
    exact ⟨hwf', hfl', fun x hx => zoomOK_options_frame hctx rfl (hzm' x hx), htl'⟩

theorem runFloating_newPane_tiled_plain_invariants {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {step : Step}
    (name : textOf (entryName cmd) = "new-pane") (flagL : has cmd 'L' = true)
    (noFull : has cmd 'f' = false)
    (resolved : resolveTarget (floatingTargetGiven g st cmd) st inv (flag cmd 't') .pane {} = .found t)
    (found : targetWindow st t = some w) (plain : w.floating = none)
    (wf : WellFormed st) (un : Ungrouped st) (counts : PaneCountsFit st)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st)
    (allPlain : w.zoom.isSome ∨ has cmd 'Z' = true → ∀ u ∈ st.windows, u.floating = none)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let P : State → Prop := fun s => WellFormed s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s
  unfold runFloatingUnchecked at ran
  simp only [floatTransition, name, beq_self_eq_true, ite_true, withWindow, withTarget, resolved,
    found, flagL, Pure.pure, Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property (P := P) ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  cases t.pane with
  | none => exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  | some id =>
    dsimp only
    split
    · exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
    · simp only [plain, Option.any_none, Bool.false_eq_true, ite_false]
      cases hcond : (w.zoom.isSome || has cmd 'Z') with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hunz : w.zoom = none := by
          cases hz : w.zoom with
          | none => rfl
          | some _ => simp [hz] at hcond
        have heff := splitWindow_effect (floatingTargetGiven g st cmd) inv cmd wf
        have hfl := splitWindow_floatingOK_plain (floatingTargetGiven g st cmd) inv cmd beforeFl
          (fun t' w' hr hw => by
            rw [resolved] at hr; cases hr; rw [found] at hw; cases hw; exact plain)
        have hzm := splitWindow_zoomOK_plain (floatingTargetGiven g st cmd) inv cmd
          (fun x hx => zoomOK_options_frame rfl rfl (beforeZoom x hx))
          (fun t' w' hr hw => by
            rw [resolved] at hr; cases hr; rw [found] at hw; cases hw; exact hunz)
        have htl := (heff.geometry noFull).allTiled beforeTiled
        exact ⟨heff.valid, hfl, fun x hx => zoomOK_options_frame rfl rfl (hzm x hx), htl⟩
      | true =>
        simp only [ite_true]
        have hnoFloat : ∀ u ∈ st.windows, u.floating = none :=
          allPlain (Bool.or_eq_true_iff.mp hcond)
        exact runUnchecked_split_plain_invariants rfl (syntheticSplit_name cmd)
          ((syntheticSplit_has cmd 'f').trans noFull)
          wf un counts beforeFl beforeZoom beforeTiled hnoFloat

end Tmuxspec.Server.Panes
