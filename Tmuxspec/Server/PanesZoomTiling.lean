import Tmuxspec.Server.PanesWfThm
import Tmuxspec.Layout.StrThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

def AllTiled (st : State) : Prop :=
  ∀ w ∈ st.windows, WF w.layout.root

theorem TilingKept.allTiled {st out : State} (kept : TilingKept st out)
    (before : AllTiled st) : AllTiled out := by
  intro w live
  obtain ⟨old, prior, _, tiles⟩ := kept w live
  exact tiles (before old prior)

def TilingOrigins (st out : State) (freshSource : Option Window) : Prop :=
  ∀ new ∈ out.windows, ∃ old ∈ st.windows,
    (old.id = new.id ∨ (freshSource = some old ∧ new.id = st.nextWindow)) ∧
    (WF old.layout.root → WF new.layout.root)

theorem TilingKept.origins {st out : State} (kept : TilingKept st out) (source : Option Window) :
    TilingOrigins st out source := by
  intro w live
  obtain ⟨old, ho, key, tiled⟩ := kept w live
  exact ⟨old, ho, .inl key, tiled⟩

theorem TilingOrigins.allTiled {st out : State} {source : Option Window}
    (origins : TilingOrigins st out source) (before : AllTiled st) : AllTiled out := by
  intro w live
  obtain ⟨old, prior, _, tiles⟩ := origins w live
  exact tiles (before old prior)

def breakTilingSource (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Option Window :=
  (zoomTarget g st inv cmd 's' .pane).map Prod.snd

def paneTilingSource (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Option Window :=
  if textOf (entryName cmd) = "break-pane" then breakTilingSource g st inv cmd else none

theorem breakNew_allTiled (g : Given) (original st : State) (inv : Invocation)
    (cmd : Command) (dst : Session) (index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes) (same : st.windows = original.windows) (mem : w ∈ original.windows)
    (before : AllTiled original) :
    AllTiled (breakNew g original st inv cmd dst index w p name).state := by
  have originalRoot := before w mem
  have sizes := LayoutV1.wf_sizes originalRoot
  have unchanged : AllTiled st := by
    intro x hx
    exact before x (same ▸ hx)
  have altered (remaining : Window) (h : removeTiledPane w p.id = some remaining)
      (new : Window) (root : new.layout.root = .pane p.id w.layout.root.sx w.layout.root.sy) :
      AllTiled (insertWindow (replaceWindow (clearPaneMark (freshWindow st).2 p.id) remaining) new) := by
    intro out hm
    have perm := insertOrdered_perm (fun a b : Window => a.id < b.id) new
      (replaceWindow (clearPaneMark (freshWindow st).2 p.id) remaining).windows
    rcases List.mem_cons.mp (perm.mem_iff.mp hm) with rfl | held
    · rw [root]
      exact WF.pane sizes.1 sizes.2
    · obtain ⟨old, live, eq⟩ := List.mem_map.mp held
      change old ∈ st.windows at live
      change (if old.id == remaining.id then remaining else old) = out at eq
      split at eq
      · rw [← eq]
        exact removed_tiled_root originalRoot h
      · rw [← eq]
        exact unchanged old live
  unfold breakNew
  simp only [Id.run, Pure.pure]
  split
  · exact unchanged
  · split
    next remaining h =>
      apply printResult_property (P := AllTiled) before
      rw [setCurrent_state]
      unfold AllTiled
      simp only [success, synchronizeGroup_windows]
      split <;> exact altered remaining h _ rfl
    next => exact before

theorem breakNew_tilingOrigins (g : Given) (original st : State) (inv : Invocation)
    (cmd : Command) (dst : Session) (index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes) (same : st.windows = original.windows) (mem : w ∈ original.windows)
    (counter : st.nextWindow = original.nextWindow) :
    TilingOrigins original (breakNew g original st inv cmd dst index w p name).state (some w) := by
  have unchanged : TilingOrigins original st (some w) := by
    intro x hx
    exact ⟨x, same ▸ hx, .inl rfl, id⟩
  have altered (remaining : Window) (h : removeTiledPane w p.id = some remaining)
      (new : Window) (fresh : new.id = original.nextWindow)
      (root : new.layout.root = .pane p.id w.layout.root.sx w.layout.root.sy) :
      TilingOrigins original
        (insertWindow (replaceWindow (clearPaneMark (freshWindow st).2 p.id) remaining) new) (some w) := by
    intro out hm
    have perm := insertOrdered_perm (fun a b : Window => a.id < b.id) new
      (replaceWindow (clearPaneMark (freshWindow st).2 p.id) remaining).windows
    rcases List.mem_cons.mp (perm.mem_iff.mp hm) with rfl | held
    · refine ⟨w, mem, .inr ⟨rfl, fresh⟩, ?_⟩
      intro tiled
      rw [root]
      have sizes := LayoutV1.wf_sizes tiled
      exact WF.pane sizes.1 sizes.2
    · obtain ⟨old, live, eq⟩ := List.mem_map.mp held
      change old ∈ st.windows at live
      change (if old.id == remaining.id then remaining else old) = out at eq
      split at eq
      · rw [← eq]
        exact ⟨w, mem, .inl (removeTiledPane_key h).symm, fun tiled => removed_tiled_root tiled h⟩
      · rw [← eq]
        exact unchanged old live
  unfold breakNew
  simp only [Id.run, Pure.pure]
  split
  · exact unchanged
  · split
    next remaining h =>
      apply printResult_property (P := fun out => TilingOrigins original out (some w))
        ((Preserves.refl original).geometry.origins _)
      rw [setCurrent_state]
      unfold TilingOrigins
      simp only [success, synchronizeGroup_windows]
      split <;> exact altered remaining h _ counter rfl
    next => exact (Preserves.refl original).geometry.origins _

theorem breakPane_tilingOrigins (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (wf : WellFormed st) :
    TilingOrigins st (breakPane g st inv cmd).state (breakTilingSource g st inv cmd) := by
  have before := (Preserves.refl st).geometry.origins (breakTilingSource g st inv cmd)
  unfold breakPane withTarget
  split
  next src srcFound =>
    split
    next dst dstFound =>
      simp only [Id.run, Pure.pure]
      split
      · exact before
      split
      next w hw =>
        split
        next p hp =>
          split
          next source hs =>
            split
            next target ht =>
              split
              · exact before
              · split
                next mid dst' old i indexEq =>
                  have windows := breakIndex_windows indexEq
                  have mem := targetWindow_mem hw
                  split
                  · exact (breakExisting_tiling _ _ _ _ _ _ _ _ _ _ _ _ windows mem wf).origins _
                  · have source : breakTilingSource g st inv cmd = some w := by
                      simp [breakTilingSource, zoomTarget, srcFound, hw]
                    rw [source]
                    exact breakNew_tilingOrigins _ _ _ _ _ _ _ _ _ _ windows mem (breakIndex_counter indexEq)
                next => exact before
            next => exact before
          next => exact before
        next => exact before
      next => exact before
    next => unfold failedTarget; split <;> exact before
    next => exact before
  next => unfold failedTarget; split <;> exact before
  next => exact before

theorem run_tiling_origins_raw {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (step : runPlain g st inv cmd = some r) (safe : PaneStepSafe_raw g st inv cmd) :
    TilingOrigins st r.state (paneTilingSource g st inv cmd) := by
  have before := (Preserves.refl st).geometry.origins (paneTilingSource g st inv cmd)
  obtain ⟨exec, entry, _⟩ := run_finish step
  rcases executorName_cases entry with kept | split | kill | arrange | breaking | swap | join | move
  · exact (run_keeps_panes_preserves wf step kept).geometry.origins _
  · have ordinary := (split_stepSafe_iff (Layout.init 1 1) cmd 0 none).mp
      (safe.1 (.inl split) _ _ _)
    exact ((run_split_effect wf step split).geometry ordinary).origins _
  · cases a : has cmd 'a' with
    | false =>
      exact (run_local_tiles wf step (.inr (.inl ⟨kill, a⟩))).origins _
    | true =>
      rcases run_kill_a_result wf step kill a with same | ⟨_, _, _, _, effect⟩
      · rw [same]; exact before
      · exact effect.geometry.origins _
  · exact (run_arrangement_geometry wf step (safe.2 arrange)).origins _
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [breaking] at he
    cases he
    apply finish_property (P := fun out => TilingOrigins st out (paneTilingSource g st inv cmd)) before
    simpa only [paneTilingSource, breaking, ite_true] using breakPane_tilingOrigins g inv cmd wf
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [swap] at he
    cases he
    exact (finish_property (P := TilingKept st) (Preserves.refl _).geometry
      (swapPane_geometry _ _ _ wf)).origins _
  · have fits := safe.1 (.inr (.inl join))
    obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [join] at he
    cases he
    exact (finish_property (P := TilingKept st) (Preserves.refl _).geometry
      ((joinOrMove_effect false _ _ _ wf).2 fits)).origins _
  · have fits := safe.1 (.inr (.inr move))
    obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [move] at he
    cases he
    exact (finish_property (P := TilingKept st) (Preserves.refl _).geometry
      ((joinOrMove_effect true _ _ _ wf).2 fits)).origins _

theorem breakPane_allTiled (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (wf : WellFormed st) (before : AllTiled st) :
    AllTiled (breakPane g st inv cmd).state :=
  (breakPane_tilingOrigins g inv cmd wf).allTiled before

theorem run_all_tilings_raw {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (before : AllTiled st)
    (step : runPlain g st inv cmd = some r) (safe : PaneStepSafe_raw g st inv cmd) :
    AllTiled r.state :=
  (run_tiling_origins_raw wf step safe).allTiled before

end Tmuxspec.Server.Panes
