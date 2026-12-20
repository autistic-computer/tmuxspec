import Tmuxspec.Layout.IdsThm
import Tmuxspec.Layout.PresetWf
import Tmuxspec.Layout.Shape

namespace Tmuxspec.Layout.Witness

set_option maxRecDepth 4096

def startWindow : Layout := Layout.init 80 24

def splits : List Cmd :=
  [.split 0 .lr false (some (.cells 20)), .split 0 .lr false (some (.cells 25))]

def splitWindow : Layout := startWindow.run splits

def paneResize : Cmd := .resize 0 .lr 5

def paneRun : List Cmd := splits ++ [paneResize]

def resizedWindow : Layout := startWindow.run paneRun

theorem resized_window_geometry :
    resizedWindow.root.panes 0 0 =
      [(0, ⟨0, 0, 38, 24⟩), (2, ⟨39, 0, 20, 24⟩), (1, ⟨60, 0, 20, 24⟩)] := by
  decide

theorem pane_resize_changes_geometry :
    resizedWindow.root.rects ≠ splitWindow.root.rects := by decide

theorem window_keeps_size_hypotheses_hold :
    1 ≤ (80 : Nat) ∧ 1 ≤ (24 : Nat) ∧
      ∀ c ∈ paneRun, c.mayBreakTiling = false ∧ c.isWindow = false := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [paneRun, splits, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, forall_const, and_true]
  all_goals decide

theorem panes_tile_window_hypotheses_hold :
    1 ≤ (80 : Nat) ∧ 1 ≤ (24 : Nat) ∧ ∀ c ∈ paneRun, c.mayBreakTiling = false :=
  ⟨window_keeps_size_hypotheses_hold.1, window_keeps_size_hypotheses_hold.2.1,
    fun c hc => (window_keeps_size_hypotheses_hold.2.2 c hc).1⟩

theorem resized_window_tiles : Tiles resizedWindow.root :=
  panes_tile_window 80 24 panes_tile_window_hypotheses_hold.1
    panes_tile_window_hypotheses_hold.2.1 paneRun panes_tile_window_hypotheses_hold.2.2

example : Tiles resizedWindow.root := tiles_of_wf (by decide)

theorem resized_window_size : resizedWindow.root.window = ⟨0, 0, 80, 24⟩ :=
  window_keeps_size 80 24 window_keeps_size_hypotheses_hold.1
    window_keeps_size_hypotheses_hold.2.1 paneRun window_keeps_size_hypotheses_hold.2.2

example : resizedWindow.root.window = ⟨0, 0, 80, 24⟩ := by decide

def resizeCommands : List Cmd := [paneResize, .window 90 30]

theorem resize_keeps_shape_hypotheses_hold : ∀ c ∈ resizeCommands, c.isResize = true := by
  simp only [resizeCommands, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  all_goals decide

theorem resized_window_shape :
    (splitWindow.run resizeCommands).root.shape = .node .lr [.pane 0, .pane 2, .pane 1] :=
  resize_keeps_shape resizeCommands splitWindow resize_keeps_shape_hypotheses_hold

example : (splitWindow.run resizeCommands).root.shape = .node .lr [.pane 0, .pane 2, .pane 1] :=
  rfl

example : (splitWindow.run resizeCommands).root.window = ⟨0, 0, 90, 30⟩ := by decide

theorem spread_safe_on_resized_window : SpreadSafe 0 resizedWindow.root := by
  exact ⟨⟨trivial, trivial, trivial, trivial⟩, fun _ _ => by decide⟩

def spreadWindow : Layout := resizedWindow.step (.spread 0)

def presetRun : List Cmd := paneRun ++ [.spread 0, .preset .evenVertical]

def presetWindow : Layout := startWindow.run presetRun

theorem select_isSome_hypotheses_hold :
    WF spreadWindow.root ∧ spreadWindow.root.sx ≤ 10000 ∧ spreadWindow.root.sy ≤ 10000 ∧
    2 ≤ spreadWindow.paneIds.length ∧ spreadWindow.paneIds.length ≤ 10000 ∧
    Preset.Fits .evenVertical spreadWindow.root spreadWindow.paneIds spreadWindow.presetOptions := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  change spreadWindow.root.sy < 4294967296 ∧ 2 * spreadWindow.paneIds.length - 1 < 4294967296
  decide

theorem vertical_preset_defined :
    (Preset.select .evenVertical spreadWindow.root spreadWindow.paneIds
      spreadWindow.presetOptions).isSome = true := by
  obtain ⟨wf, width, height, count, upper, fits⟩ := select_isSome_hypotheses_hold
  exact Preset.select_isSome .evenVertical _ _ _ wf width height count upper fits

example :
    (Preset.select .evenVertical spreadWindow.root spreadWindow.paneIds
      spreadWindow.presetOptions).isSome = true := by decide

theorem panes_tile_window_with_presets_hypotheses_hold :
    1 ≤ (80 : Nat) ∧ 1 ≤ (24 : Nat) ∧ startWindow.RunSafe presetRun := by
  exact ⟨by decide, by decide, rfl, rfl, rfl, spread_safe_on_resized_window,
    select_isSome_hypotheses_hold.2.2.2.2.2, trivial⟩

theorem preset_window_tiles : Tiles presetWindow.root :=
  panes_tile_window_with_presets 80 24 panes_tile_window_with_presets_hypotheses_hold.1
    panes_tile_window_with_presets_hypotheses_hold.2.1 presetRun
    panes_tile_window_with_presets_hypotheses_hold.2.2

example : Tiles presetWindow.root := tiles_of_wf (by decide)

theorem spread_changes_geometry :
    spreadWindow.root.rects ≠ resizedWindow.root.rects := by decide

theorem preset_run_changes_geometry :
    presetWindow.root.rects ≠ startWindow.root.rects ∧
      presetWindow.root.rects ≠ spreadWindow.root.rects := by decide

theorem spread_defined_in_window_hypotheses_hold :
    WF resizedWindow.root ∧ resizedWindow.root.sx ≤ 10000 ∧ resizedWindow.root.sy ≤ 10000 :=
  ⟨by decide, by decide, by decide⟩

theorem resized_window_spread_defined : spreadOut 0 resizedWindow.root ≠ .undefined :=
  spread_defined_in_window 0 resizedWindow.root spread_defined_in_window_hypotheses_hold.1
    spread_defined_in_window_hypotheses_hold.2.1 spread_defined_in_window_hypotheses_hold.2.2

example : spreadOut 0 resizedWindow.root ≠ .undefined := by
  intro equal
  cases equal

theorem parse_print_hypotheses_hold :
    WF resizedWindow.root ∧ LayoutV1.Fits (LayoutV1.maxDepth + 1) 0 0 resizedWindow.root := by
  refine ⟨by decide, .node (by decide) (by decide) (by decide) (by decide) ?_⟩
  refine .cons (.pane (by decide) (by decide) (by decide) (by decide)) ?_
  refine .cons (.pane (by decide) (by decide) (by decide) (by decide)) ?_
  exact .cons (.pane (by decide) (by decide) (by decide) (by decide)) .nil

theorem resized_window_parse_print :
    LayoutV1.parse (LayoutV1.print resizedWindow.root) =
      some (.node .lr 80 24 [.pane 0 38 24, .pane 0 20 24, .pane 0 20 24]) :=
  LayoutV1.parse_print parse_print_hypotheses_hold.1 parse_print_hypotheses_hold.2

theorem select_print_self_hypotheses_hold :
    WF resizedWindow.root ∧ LayoutV1.Fits (LayoutV1.maxDepth + 1) 0 0 resizedWindow.root :=
  parse_print_hypotheses_hold

theorem resized_window_select_print :
    LayoutV1.select (LayoutV1.print resizedWindow.root) resizedWindow.root.paneIds =
      .done resizedWindow.root :=
  LayoutV1.select_print_self select_print_self_hypotheses_hold.1
    select_print_self_hypotheses_hold.2

theorem selectLayout_own_string_hypotheses_hold :
    WF resizedWindow.root ∧ LayoutV1.Fits (LayoutV1.maxDepth + 1) 0 0 resizedWindow.root ∧
    resizedWindow.paneIds = resizedWindow.root.paneIds :=
  ⟨parse_print_hypotheses_hold.1, parse_print_hypotheses_hold.2, by decide⟩

theorem resized_window_select_own_string :
    resizedWindow.exec (.selectLayout (LayoutV1.print resizedWindow.root)) =
      .done resizedWindow :=
  Layout.selectLayout_own_string resizedWindow selectLayout_own_string_hypotheses_hold.1
    selectLayout_own_string_hypotheses_hold.2.1
    selectLayout_own_string_hypotheses_hold.2.2

end Tmuxspec.Layout.Witness
