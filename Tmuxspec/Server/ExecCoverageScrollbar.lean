import Tmuxspec.Server.ExecCoverageForms

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def scrollbarExclRows : Array Options.Row := #[
  { name := bytes "pane-scrollbars", type := .choice,
    server := false, session := false, window := true, pane := false,
    isArray := false, isHook := false, isStyle := false, isColour := false,
    minimum := 0, maximum := 0, choices := [bytes "off", bytes "modal", bytes "on", bytes "auto-hide"],
    defaultStr := none, defaultNum := 0,
    defaultArr := none, separator := none,
    pattern := none, unit := none },
  { name := bytes "pane-scrollbars-style", type := .string,
    server := false, session := false, window := true, pane := true,
    isArray := false, isHook := false, isStyle := true, isColour := false,
    minimum := 0, maximum := 0, choices := [],
    defaultStr := some (bytes "bg=themedarkgrey,fg=themelightgrey,width=1,pad=0"), defaultNum := 0,
    defaultArr := none, separator := some (bytes ","),
    pattern := none, unit := none }
]

def scrollbarExclParams : Params :=
  { keyDefaults := {}
    catalog := { rows := scrollbarExclRows, renames := [] } }

def scrollbarStep (full : Full) (args : List String) : Full :=
  match dispatch scrollbarExclParams full {} (args.map bytes) with
  | .step result => result.full
  | .outside _ | .rejected _ => full

def scrollbarStyled : Full :=
  let styled := scrollbarStep (initial scrollbarExclParams)
    ["set-option", "-gw", "pane-scrollbars-style", "#{?#{pid},width=2,width=1}"]
  scrollbarStep styled ["new-session", "-d", "-s", "main"]

def scrollbarMissingOneFull : Full :=
  scrollbarStep scrollbarStyled ["set-option", "-gw", "pane-scrollbars", "on"]

def scrollbarMissingTwoFull : Full :=
  let split := scrollbarStep scrollbarStyled ["split-window", "-h", "-E"]
  scrollbarStep split ["set-option", "-gw", "pane-scrollbars", "on"]

def scrollbarMissingArgv : String → List String
  | "join-pane" => ["join-pane", "-h", "-s", "%0", "-t", "%1"]
  | "move-pane" => ["move-pane", "-h", "-s", "%0", "-t", "%1"]
  | "next-layout" => ["next-layout"]
  | "previous-layout" => ["previous-layout"]
  | "resize-pane" => ["resize-pane", "-L", "1"]
  | "resize-window" => ["resize-window", "-x", "3"]
  | "select-layout" => ["select-layout", "even-horizontal"]
  | "split-window" => ["split-window", "-h", "-E"]
  | _ => []

def scrollbarCheckAt (full : Full) (name : String) : Bool :=
  let argv := (scrollbarMissingArgv name).map bytes
  (match prepare full argv with
  | .ok cmd => Sessions.entryName cmd == bytes name &&
      exclusionForm scrollbarExclParams full {} cmd name "unavailable scrollbar style dimensions"
  | .error _ => false) &&
  (match dispatch scrollbarExclParams full {} argv with
  | .outside reason => reason == bytes ScrollbarGeometry.missingReason
  | .step _ | .rejected _ => false)

private theorem sb_check_join : scrollbarCheckAt scrollbarMissingTwoFull "join-pane" = true := by
  decide +kernel

private theorem sb_check_move : scrollbarCheckAt scrollbarMissingTwoFull "move-pane" = true := by
  decide +kernel

private theorem sb_check_next_layout : scrollbarCheckAt scrollbarMissingOneFull "next-layout" = true := by
  decide +kernel

private theorem sb_check_prev_layout : scrollbarCheckAt scrollbarMissingOneFull "previous-layout" = true := by
  decide +kernel

private theorem sb_check_resize_pane : scrollbarCheckAt scrollbarMissingOneFull "resize-pane" = true := by
  decide +kernel

private theorem sb_check_resize_window : scrollbarCheckAt scrollbarMissingOneFull "resize-window" = true := by
  decide +kernel

private theorem sb_check_select_layout : scrollbarCheckAt scrollbarMissingOneFull "select-layout" = true := by
  decide +kernel

private theorem sb_check_split_window : scrollbarCheckAt scrollbarMissingOneFull "split-window" = true := by
  decide +kernel

theorem scrollbar_style_dims_check (name : String)
    (command : name ∈ ["join-pane", "move-pane", "next-layout", "previous-layout",
      "resize-pane", "resize-window", "select-layout", "split-window"]) :
    scrollbarCheckAt
      (if name == "join-pane" || name == "move-pane" then scrollbarMissingTwoFull else scrollbarMissingOneFull)
      name = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at command
  rcases command with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sb_check_join
  · exact sb_check_move
  · exact sb_check_next_layout
  · exact sb_check_prev_layout
  · exact sb_check_resize_pane
  · exact sb_check_resize_window
  · exact sb_check_select_layout
  · exact sb_check_split_window

end Tmuxspec.Server.Exec
