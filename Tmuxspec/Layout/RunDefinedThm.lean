import Tmuxspec.Layout.IdsThm

namespace Tmuxspec

open Cell

namespace Layout

def StepArithmeticSafe (l : Layout) : Cmd → Prop
  | .preset p => p = .tiled ∨ l.paneIds.length ≤ 1 ∨
      l.root.sx ≤ windowMaximum ∧ l.root.sy ≤ windowMaximum ∧ l.paneIds.length ≤ windowMaximum
  | .spread _ => l.root.sx ≤ windowMaximum ∧ l.root.sy ≤ windowMaximum
  | .selectLayout input =>
      ∀ parsed, LayoutV1.construct input.toList = some parsed →
        0 < l.paneIds.length → l.paneIds.length ≤ LayoutV1.paneCount parsed →
        LayoutV1.RemovalsPossible (LayoutV1.paneCount parsed - l.paneIds.length) parsed.shape
  | _ => True

theorem selectLayout_exec_undefined_iff (l : Layout) (input : String) :
    l.exec (.selectLayout input) = .undefined ↔ ¬l.StepArithmeticSafe (.selectLayout input) := by
  classical
  have outcome : l.exec (.selectLayout input) = .undefined ↔
      LayoutV1.select input l.paneIds = .undefined := by
    simp only [exec]
    cases LayoutV1.select input l.paneIds <;> simp
  rw [outcome, LayoutV1.select_undefined_iff]
  constructor
  · rintro ⟨parsed, constructed, positive, within, failed⟩ safe
    exact failed (safe parsed constructed positive within)
  · intro notSafe
    apply Classical.byContradiction
    intro noFailure
    apply notSafe
    intro parsed constructed positive within
    exact Classical.byContradiction fun failed =>
      noFailure ⟨parsed, constructed, positive, within, failed⟩

theorem classic_undefined_runSafe :
    let l := init 80 24
    let command := Cmd.selectLayout LayoutV1.emptyBranchInput
    l.RunSafe [command] ∧ l.exec command = .undefined := by
  have selected : LayoutV1.select LayoutV1.emptyBranchInput [0] = .undefined :=
    LayoutV1.select_undefined_iff.mpr
      ⟨LayoutV1.emptyBranchRoot, LayoutV1.construct_empty_branch, by decide, by decide, LayoutV1.trim_none_iff.mp rfl⟩
  change (init 80 24).RunSafe [.selectLayout LayoutV1.emptyBranchInput] ∧
    (init 80 24).exec (.selectLayout LayoutV1.emptyBranchInput) = .undefined
  constructor
  · refine ⟨?_, trivial⟩
    change LayoutV1.tilingInputFor LayoutV1.emptyBranchInput 1 = true
    rw [LayoutV1.tilingInputFor, LayoutV1.construct_empty_branch]
    rfl
  · simp only [exec, show (init 80 24).paneIds = [0] by rfl, selected]

private theorem preset_tiled_defined (root : Cell) (ids : List Nat) (options : Preset.Options)
    (safe : Preset.tiled.Fits root ids options) :
    (Preset.tiled.select root ids options).isSome = true := by
  cases ids with
  | nil => rfl
  | cons first ids =>
    cases ids with
    | nil => rfl
    | cons second rest =>
      obtain ⟨_, _, fits⟩ := safe
      unfold Preset.GridFits at fits
      cases shape : Preset.shape (first :: second :: rest) options with
      | mk rows columns =>
        rw [shape] at fits
        obtain ⟨_, _, _, _, width, height, _⟩ := fits
        have horizontal : columns - 1 ≤ root.sx := by omega
        simp [Preset.select, shape, horizontal, height]

private theorem preset_small_defined (p : Preset) (root : Cell) (ids : List Nat)
    (options : Preset.Options) (small : ids.length ≤ 1) :
    (p.select root ids options).isSome = true := by
  cases ids with
  | nil => rfl
  | cons first ids =>
    cases ids with
    | nil => rfl
    | cons second rest => simp at small

theorem exec_defined_of_stepSafe (l : Layout) (cmd : Cmd) (wf : WF l.root)
    (safe : l.StepSafe cmd) (arithmetic : l.StepArithmeticSafe cmd) :
    l.exec cmd ≠ .undefined := by
  cases cmd with
  | split _ _ _ _ | kill _ => simp [exec, ofOption] <;> split <;> simp
  | resize _ _ _ | resizeTo _ _ _ | window _ _ | swap _ _ => simp [exec] <;> split <;> simp
  | rotate _ => simp [exec]
  | splitFull _ _ _ => simp [StepSafe, Cmd.mayBreakTiling] at safe
  | selectLayout input =>
    exact fun h => ((selectLayout_exec_undefined_iff l input).mp h) arithmetic
  | spread target =>
    have defined := spread_defined_in_window (extra := 0) target l.root wf arithmetic.1 arithmetic.2
    cases result : spreadOut target l.root <;> simp_all [exec]
  | preset p =>
    unfold StepArithmeticSafe at arithmetic
    have selected : (p.select l.root l.paneIds l.presetOptions).isSome = true := by
      rcases arithmetic with rfl | small | ⟨width, height, count⟩
      · exact preset_tiled_defined _ _ _ safe
      · exact preset_small_defined _ _ _ _ small
      · by_cases small : l.paneIds.length ≤ 1
        · exact preset_small_defined _ _ _ _ small
        · exact p.select_isSome _ _ _ wf width height (by omega) count safe
    cases result : p.select l.root l.paneIds l.presetOptions <;> simp_all [exec]

theorem runSafe_before (l : Layout) (prior later : List Cmd) (cmd : Cmd)
    (wf : WF l.root) (safe : l.RunSafe (prior ++ cmd :: later)) :
    WF (l.run prior).root ∧ (l.run prior).StepSafe cmd := by
  induction prior generalizing l with
  | nil => exact ⟨wf, safe.1⟩
  | cons head tail ih =>
    exact ih (l.step head) (step_wf_of_safe l head wf safe.1) safe.2

theorem full_split_not_runSafe (l : Layout) (prior later : List Cmd) (d : Dir)
    (before : Bool) (size : Option Size) (wf : WF l.root) :
    ¬ l.RunSafe (prior ++ .splitFull d before size :: later) := by
  intro safe
  have stepSafe := (runSafe_before l prior later (.splitFull d before size) wf safe).2
  simp [StepSafe, Cmd.mayBreakTiling] at stepSafe

theorem init_runSafe_exec_defined {sx sy : Nat} (width : 1 ≤ sx) (height : 1 ≤ sy)
    (prior later : List Cmd) (cmd : Cmd)
    (safe : (init sx sy).RunSafe (prior ++ cmd :: later))
    (arithmetic : ((init sx sy).run prior).StepArithmeticSafe cmd) :
    ((init sx sy).run prior).exec cmd ≠ .undefined := by
  obtain ⟨wf, stepSafe⟩ := runSafe_before _ prior later cmd (init_wf width height) safe
  exact exec_defined_of_stepSafe _ _ wf stepSafe arithmetic

end Layout

end Tmuxspec
