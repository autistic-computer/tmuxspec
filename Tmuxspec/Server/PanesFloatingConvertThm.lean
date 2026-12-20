import Tmuxspec.Layout.FloatingOpsThm
import Tmuxspec.Server.PanesFloatingCreateThm
import Tmuxspec.Server.PanesFloatingMoveThm
import Tmuxspec.Server.PanesZoomTiling

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds

theorem activate_options (st : State) (w : Window) (id : Nat) :
    (activate st w id).1.options = st.options := by
  unfold activate
  split <;> rfl

theorem activate_floating (st : State) (w : Window) (id : Nat) :
    (activate st w id).2.floating = w.floating := by
  unfold activate
  split <;> rfl

theorem activate_zoom (st : State) (w : Window) (id : Nat) :
    (activate st w id).2.zoom = w.zoom := by
  unfold activate
  split <;> rfl

theorem floatLayoutOf_floatingOK {g : Given} {st : State} {w : Window}
    (wf : WellFormed st) (live : w ∈ st.windows) (ok : FloatingOKState st)
    (tiled : WF w.layout.root) :
    FloatingOK { w with floating := some (floatLayoutOf g st w) } := by
  have geom := floatLayoutOf_geometry (g := g) (st := st) (ok w live) tiled
  have owned := floatLayoutOf_owned g wf ok live
  have stack := floatLayoutOf_stack (g := g) (st := st) (ok w live)
  have ndPanes : (w.panes.map Pane.id).Nodup :=
    windowPaneIds_unique wf live
  have ndOwned : (floatLayoutOf g st w).root.owned.Nodup :=
    owned.nodup_iff.mpr ndPanes
  constructor <;> intro stored same <;> cases same
  · rw [← Floating.Tree.owned_eq_classes]
    exact owned
  · rw [← Floating.Tree.owned_eq_classes]
    exact ndOwned
  · exact stack
  · exact geom.1
  · intro tree present
    unfold floatLayoutOf at present
    cases hfl : w.floating with
    | none => simp [hfl] at present
    | some l =>
      simp only [hfl, Option.getD_some] at present
      have hbd := (ok w live).liveGeometry l hfl tree present
      simpa [floatLayoutOf, hfl] using hbd
  · exact geom.2.1
  · exact geom.2.2.1
  · exact geom.2.2.2

theorem floatActivateStep_invariants {g : Given} {st : State} {cmd : Command}
    {orig w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : orig ∈ st.windows)
    (sameId : w.id = orig.id) (samePanes : w.panes.map Pane.id = orig.panes.map Pane.id)
    (sameLayout : w.layout.root = orig.layout.root) (valid : w.Valid)
    (member : id ∈ w.panes.map Pane.id) (unzoomed : w.zoom = none)
    (before : FloatingOKState st) (zoomBefore : ZoomOKState g st) (tiledBefore : AllTiled st)
    (flNew : FloatingOK (floatWindowWith w l)) :
    Preserves st (floatActivateStep st cmd w l id).state ∧
      FloatingOKState (floatActivateStep st cmd w l id).state ∧
      ZoomOKState g (floatActivateStep st cmd w l id).state ∧
      AllTiled (floatActivateStep st cmd w l id).state := by
  have hpres := floatActivateStep_preserves cmd l id wf live sameId samePanes sameLayout.symm valid member
  refine ⟨hpres, ?_, ?_, ?_⟩
  · unfold floatActivateStep
    dsimp only
    let w0 := floatWindowWith w l
    have hflStep : ∀ (s : State) (u : Window),
        s.windows = st.windows → u.panes.map Pane.id = w0.panes.map Pane.id →
        u.floating = w0.floating → u.id = orig.id →
        FloatingOKState (replaceWindow s u) := by
      intro s u hws hp hfl hid out mem
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
      change (if old.id == u.id then u else old) = out at eq
      split at eq
      · subst out
        exact flNew.sameData hp hfl
      · subst out
        exact before old (hws ▸ oldMem)
    split
    · exact hflStep st w0 rfl rfl rfl sameId
    · exact hflStep (activate st w0 id).1 (activate st w0 id).2
        (activate_windows st w0 id) (activate_ids st w0 id)
        (activate_floating st w0 id) ((activate_id st w0 id).trans sameId)
  · unfold floatActivateStep
    dsimp only
    let w0 := floatWindowWith w l
    have hzStep : ∀ (s : State) (u : Window),
        s.windows = st.windows → s.options = st.options → u.zoom = none → u.id = orig.id →
        ZoomOKState g (replaceWindow s u) := by
      intro s u hws hop hzm hid out mem
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
      change (if old.id == u.id then u else old) = out at eq
      split at eq
      · subst out
        intro cache hit
        rw [hzm] at hit
        cases hit
      · subst out
        exact zoomOK_options_frame rfl (by simp [replaceWindow, hop]) (zoomBefore old (hws ▸ oldMem))
    split
    · exact hzStep st w0 rfl rfl unzoomed sameId
    · exact hzStep (activate st w0 id).1 (activate st w0 id).2
        (activate_windows st w0 id) (activate_options st w0 id)
        ((activate_zoom st w0 id).trans unzoomed) ((activate_id st w0 id).trans sameId)
  · unfold floatActivateStep
    dsimp only
    let w0 := floatWindowWith w l
    have htStep : ∀ (s : State) (u : Window),
        s.windows = st.windows → u.layout.root = orig.layout.root → u.id = orig.id →
        AllTiled (replaceWindow s u) := by
      intro s u hws hroot hid out mem
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
      change (if old.id == u.id then u else old) = out at eq
      split at eq
      · subst out
        rw [hroot]
        exact tiledBefore orig live
      · subst out
        exact tiledBefore old (hws ▸ oldMem)
    split
    · exact htStep st w0 rfl sameLayout sameId
    · exact htStep (activate st w0 id).1 (activate st w0 id).2
        (activate_windows st w0 id)
        ((congrArg Layout.root (activate_layout st w0 id)).trans sameLayout)
        ((activate_id st w0 id).trans sameId)

theorem convertToFloat_invariants (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) (before : FloatingOKState st) (zoomBefore : ZoomOKState g st)
    (tiledBefore : AllTiled st) :
    Preserves st (convertToFloat g st inv cmd).state ∧
      FloatingOKState (convertToFloat g st inv cmd).state ∧
      ZoomOKState g (convertToFloat g st inv cmd).state ∧
      AllTiled (convertToFloat g st inv cmd).state := by
  let P : State → Prop := fun out =>
    Preserves st out ∧ FloatingOKState out ∧ ZoomOKState g out ∧ AllTiled out
  have clean : P st := ⟨Preserves.refl st, before, zoomBefore, tiledBefore⟩
  change P (convertToFloat g st inv cmd).state
  unfold convertToFloat
  apply withTarget_prop clean _
  intro source
  apply withTarget_prop clean _
  intro target
  simp only [Id.run, Pure.pure]
  split
  · rename_i w existsWindow
    have live := targetWindow_mem existsWindow
    have valid := wf.windowsValid w live
    have hfl0 := floatLayoutOf_floatingOK (g := g) wf live before (tiledBefore w live)
    have cascadeInv (pos : Int × Int) : P (replaceWindow st { w with floatCascade := pos }) := by
      have hv : ({ w with floatCascade := pos } : Window).Valid :=
        ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩
      refine ⟨replace_metadata_of_mem wf live rfl hv rfl rfl, ?_, ?_, ?_⟩
      · intro out mem
        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
        change (if old.id == w.id then { w with floatCascade := pos } else old) = out at eq
        split at eq
        · subst out
          exact (before w live).sameData rfl rfl
        · subst out
          exact before old oldMem
      · intro out mem
        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
        change (if old.id == w.id then { w with floatCascade := pos } else old) = out at eq
        split at eq
        · subst out
          intro cache hit
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, unfitted, status, bars, kept, h8, h9, h10⟩ := zoomBefore w live cache hit
          exact ⟨h1, h2, h3, h4, h5, h6, h7, unfitted, status, bars, kept, h8, h9, h10⟩
        · subst out
          exact zoomOK_options_frame rfl rfl (zoomBefore old oldMem)
      · intro out mem
        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
        change (if old.id == w.id then { w with floatCascade := pos } else old) = out at eq
        split at eq
        · subst out; exact tiledBefore w live
        · subst out; exact tiledBefore old oldMem
    cases hid : source.pane with
    | none => exact clean
    | some id =>
      dsimp only
      split
      · exact clean
      · split
        · exact clean
        · split
          · exact clean
          · rename_i hnotZoom
            have hunz : w.zoom = none := by
              cases hz : w.zoom with
              | none => rfl
              | some _ => simp [hz] at hnotZoom
            cases hrect : newFloatRect g st inv source cmd (floatLayoutOf g st w) w.floatCascade
                (if number g st (.window w.id) "pane-border-lines" == 6 then 0 else 1)
                ((floatLayoutOf g st w).memory.lookup id) with
            | none => exact clean
            | some pair =>
              obtain ⟨res, cascade⟩ := pair
              dsimp only
              cases res with
              | error err => exact cascadeInv cascade
              | ok geometry =>
                dsimp only
                have hsize : Floating.FloatSize geometry := floatRect_within hrect
                cases hfl : (floatLayoutOf g st w).root.floatPane id geometry with
                | none => exact clean
                | some root =>
                  dsimp only
                  let l := floatLayoutOf g st w
                  have hfits : l.root.geometryFits = true := hfl0.fits l rfl
                  have hpos : l.root.TiledPos := Floating.Tree.wf_tiles_pos l.root (hfl0.tiled l rfl)
                  have hbd : l.root.Bounded := hfl0.geometry l rfl
                  have hnd : l.root.owned.Nodup := by
                    rw [Floating.Tree.owned_eq_classes]
                    exact hfl0.unique l rfl
                  obtain ⟨hown, _, hfit', _, hbd', htiled', hkeepFl⟩ :=
                    Floating.Tree.floatPane_spec hfl hfits hpos hbd hnd hsize
                  have hidOwn : id ∈ l.root.owned := Floating.Tree.floatPane_has_pane hfl
                  have hmemPanes : id ∈ w.panes.map Pane.id := by
                    have hm := hfl0.members l rfl
                    rw [← Floating.Tree.owned_eq_classes] at hm
                    exact hm.mem_iff.mp hidOwn
                  have hidStack : id ∈ l.zOrder := (hfl0.stack l rfl).mem_iff.mpr hmemPanes
                  have hstack' : (id :: l.zOrder.erase id).Perm (w.panes.map Pane.id) :=
                    (List.perm_cons_erase hidStack).symm.trans (hfl0.stack l rfl)
                  let next : Floating.Layout := { l with root, zOrder := id :: l.zOrder.erase id }
                  let finalL := rememberFloat (next.fixStatus (Formats.paneStatus (zoomContext g) st w)) id geometry
                  have hflNew : FloatingOK (floatWindowWith { w with floatCascade := cascade } finalL) := by
                    constructor <;> intro stored same <;> cases same
                    · rw [← Floating.Tree.owned_eq_classes]
                      change root.owned.Perm (w.panes.map Pane.id)
                      rw [hown]
                      have hm := hfl0.members l rfl
                      rwa [← Floating.Tree.owned_eq_classes] at hm
                    · rw [← Floating.Tree.owned_eq_classes]
                      change root.owned.Nodup
                      rw [hown]; exact hnd
                    · exact hstack'
                    · exact hbd'
                    · intro tree present
                      have hprev := hfl0.liveGeometry l rfl tree present
                      exact ⟨hprev.1, fun p hp hpf => hkeepFl p.1 (hprev.2 p hp hpf)⟩
                    · exact htiled'
                    · exact hfit'
                    · exact hfl0.dimensions l rfl
                  have hv : ({ w with floatCascade := cascade } : Window).Valid :=
                    ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩
                  exact floatActivateStep_invariants (orig := w) (w := { w with floatCascade := cascade })
                    wf live rfl rfl rfl hv hmemPanes hunz before zoomBefore tiledBefore hflNew
  · exact clean

theorem runFloating_convertToFloat_invariants {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {step : Step}
    (name : textOf (entryName cmd) = "break-pane") (flagW : has cmd 'W' = true)
    (wf : WellFormed st) (before : FloatingOKState st) (zoomBefore : ZoomOKState g st)
    (tiledBefore : AllTiled st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧ ZoomOKState g step.state ∧ AllTiled step.state := by
  unfold runFloatingUnchecked at ran
  have dispatch : floatTransition g st inv cmd =
      some (convertToFloat (floatingTargetGiven g st cmd) st inv cmd) := by
    simp [floatTransition, name, flagW]
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property (P := fun out => WellFormed out ∧ FloatingOKState out ∧ ZoomOKState g out ∧ AllTiled out)
    ⟨wf, before, zoomBefore, tiledBefore⟩
  have h := convertToFloat_invariants (floatingTargetGiven g st cmd) inv cmd wf before
    (fun x hx => zoomOK_options_frame rfl rfl (zoomBefore x hx)) tiledBefore
  exact ⟨h.1.wf wf, h.2.1, fun x hx => zoomOK_options_frame rfl rfl (h.2.2.1 x hx), h.2.2.2⟩

end Tmuxspec.Server.Panes
