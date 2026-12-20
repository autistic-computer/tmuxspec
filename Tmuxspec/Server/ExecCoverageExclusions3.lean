import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem excl_paste_buffer_pane_input :
    ExclusionWitness "paste-buffer" "unavailable pane input" :=
  queued_of_check qMonitor_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["paste-buffer", "-b", "sample"].map bytes)
    (by decide +kernel)

theorem previous_layout_with_bad_saved_layout :
    (match dispatch exclParams exclBadSavedZoom {} (["previous-layout", "-t", "@1"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem excl_previous_window_active :
    ExclusionWitness "previous-window" "active target without a session" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["previous-window", "-t", "@"].map bytes)
    (by decide +kernel)

theorem excl_refresh_client_terminal :
    ExclusionWitness "refresh-client" "terminal clients" :=
  direct_of_check exclTermClient_reach
    (inv := { client := some 0 })
    (argv := ["refresh-client"].map bytes)
    (by decide +kernel)

theorem excl_refresh_client_clipboard :
    ExclusionWitness "refresh-client" "terminal clipboard" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["refresh-client", "-l"].map bytes)
    (by decide +kernel)

theorem excl_rename_session_formats :
    ExclusionWitness "rename-session" "unavailable format observations or evaluator limits" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["rename-session", "#{pid}"].map bytes)
    (by decide +kernel)

theorem excl_rename_window_formats :
    ExclusionWitness "rename-window" "unavailable format observations or evaluator limits" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["rename-window", "#{pid}"].map bytes)
    (by decide +kernel)

theorem excl_resize_pane_M :
    ExclusionWitness "resize-pane" "-M" :=
  direct_of_check exclSplit_reach
    (inv := {})
    (argv := ["resize-pane", "-M"].map bytes)
    (by decide +kernel)

theorem resize_pane_with_bad_saved_layout :
    (match dispatch exclParams exclBadSavedZoom {} (["resize-pane", "-t", "@1", "-L", "1"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem resize_window_with_bad_saved_layout :
    (match dispatch exclParams exclBadSavedZoom {} (["resize-window", "-t", "@1", "-x", "40"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem rotate_window_with_bad_saved_layout :
    (match dispatch exclParams exclBadSavedZoom {} (["rotate-window", "-t", "@1"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

private def narrowLayout (last : String) : Full :=
  let selected := stepWith exclParams exclSingle ["select-layout", last]
  let split := ["split-window", "-hdE", "-t", "%0"]
  let wide := (List.replicate 4 split).foldl (stepWith exclParams) selected
  stepWith exclParams wide ["resize-window", "-y", "1"]

private theorem narrowLayout_reach (last : String) : Reachable exclParams (narrowLayout last) := by
  unfold narrowLayout
  apply stepWith_reachable
  simp only [List.replicate_succ, List.replicate_zero, List.foldl_cons, List.foldl_nil]
  iterate 5 apply stepWith_reachable
  exact exclSingle_reach

theorem excl_next_layout_undefined :
    ExclusionWitness "next-layout" "layout selection undefined in the model" :=
  direct_of_check (narrowLayout_reach "main-vertical-mirrored")
    (inv := {})
    (argv := ["next-layout"].map bytes)
    (by decide +kernel)

theorem excl_previous_layout_undefined :
    ExclusionWitness "previous-layout" "layout selection undefined in the model" :=
  direct_of_check (narrowLayout_reach "even-horizontal")
    (inv := {})
    (argv := ["previous-layout"].map bytes)
    (by decide +kernel)

theorem excl_select_layout_undefined :
    ExclusionWitness "select-layout" "layout selection undefined in the model" :=
  direct_of_check (narrowLayout_reach "even-horizontal")
    (inv := {})
    (argv := ["select-layout", "tiled"].map bytes)
    (by decide +kernel)

private def withoutFloats : Full :=
  let floating := stepWith exclParams exclSingle ["new-pane", "-dE"]
  let saved := stepWith exclParams floating ["next-layout"]
  stepWith exclParams saved ["respawn-window", "-k"]

private theorem withoutFloats_reach : Reachable exclParams withoutFloats :=
  stepWith_reachable (stepWith_reachable (stepWith_reachable exclSingle_reach _) _) _

theorem excl_select_layout_saved_floating_json :
    ExclusionWitness "select-layout" "saved floating JSON on a tiled window" :=
  direct_of_check withoutFloats_reach
    (inv := {})
    (argv := ["select-layout", "-o"].map bytes)
    (by decide +kernel)

private def modalLayout : Full :=
  stepWith exclParams exclSingle ["new-pane", "-OdE"]

private theorem modalLayout_reach : Reachable exclParams modalLayout :=
  stepWith_reachable exclSingle_reach _

theorem excl_select_layout_floating_json_target :
    ExclusionWitness "select-layout" "floating JSON with a target found only by the tiled resolver" :=
  direct_of_check modalLayout_reach
    (inv := {})
    (argv := ["select-layout", "-t", "main:0.top-left",
      "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[" ++
      "{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"i\":0}," ++
      "{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"i\":1,\"z\":0}]}}"].map bytes)
    (by decide +kernel)

theorem excl_run_shell_outcome :
    ExclusionWitness "run-shell" "unavailable shell outcome" :=
  queued_of_check qSingle_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["run-shell", "echo hi"].map bytes)
    (by decide +kernel)

theorem excl_run_shell_formats :
    ExclusionWitness "run-shell" "unavailable format expansion" :=
  queued_of_check qSingle_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["run-shell", "-c", "#{pid}", "echo hi"].map bytes)
    (by decide +kernel)

theorem excl_run_shell_delay :
    ExclusionWitness "run-shell" "delay outside the supported decimal range" :=
  queued_of_check qSingle_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["run-shell", "-d", "1e0"].map bytes)
    (by decide +kernel)

theorem excl_run_shell_missing_command :
    ExclusionWitness "run-shell" "delayed -C without a command" :=
  queued_of_check qSingle_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["run-shell", "-Cd", "1"].map bytes)
    (by decide +kernel)

theorem excl_save_buffer_file :
    ExclusionWitness "save-buffer" "unavailable file output" :=
  direct_of_check exclNoBufIO_reach
    (inv := {})
    (argv := ["save-buffer", "-b", "sample", "/fixture"].map bytes)
    (by decide +kernel)

theorem excl_save_buffer_path :
    ExclusionWitness "save-buffer" "unsupported path formats" :=
  direct_of_check exclBuffered_reach
    (inv := {})
    (argv := ["save-buffer", "-b", "sample", "#{client_pid}"].map bytes)
    (by decide +kernel)

theorem excl_select_pane_formats :
    ExclusionWitness "select-pane" "unavailable format observations or evaluator limits" :=
  direct_of_check exclSplit_reach
    (inv := {})
    (argv := ["select-pane", "-T", "#{pid}"].map bytes)
    (by decide +kernel)

theorem excl_select_window_active :
    ExclusionWitness "select-window" "active target without a session" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["select-window", "-t", "@"].map bytes)
    (by decide +kernel)

theorem excl_send_keys_K :
    ExclusionWitness "send-keys" "-K timed or terminal client input" :=
  queued_of_check qClientOnlyMain_reach
    (inputs := baseQInputs)
    (client := some 0)
    (argv := ["send-keys", "-K", "MouseDown1Pane"].map bytes)
    (by decide +kernel)

theorem excl_send_keys_M :
    ExclusionWitness "send-keys" "-M" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["send-keys", "-M"].map bytes)
    (by decide +kernel)

theorem excl_send_keys_R :
    ExclusionWitness "send-keys" "-R screen reset" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["send-keys", "-R"].map bytes)
    (by decide +kernel)

theorem excl_send_keys_X :
    ExclusionWitness "send-keys" "-X in an interactive mode" :=
  direct_of_check exclModePane_reach
    (inv := {})
    (argv := ["send-keys", "-X", "cancel"].map bytes)
    (by decide +kernel)

theorem excl_send_keys_repeat_fmt :
    ExclusionWitness "send-keys" "repeat formats" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["send-keys", "-N", "#{client_pid}", "a"].map bytes)
    (by decide +kernel)

theorem excl_send_keys_spelling :
    ExclusionWitness "send-keys" "four-byte key spellings" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["send-keys", "🚀"].map bytes)
    (by decide +kernel)

theorem excl_send_keys_mode :
    ExclusionWitness "send-keys" "interactive pane input" :=
  direct_of_check exclModePane_reach
    (inv := {})
    (argv := ["send-keys", "a"].map bytes)
    (by decide +kernel)

theorem excl_send_keys_encoding :
    ExclusionWitness "send-keys" "pane key encoding or screen mode" :=
  direct_of_check exclExtKeys_reach
    (inv := {})
    (argv := ["send-keys", "C-a"].map bytes)
    (by decide +kernel)

theorem excl_send_keys_oversized_repeats :
    ExclusionWitness "send-keys" "oversized repeated writes" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["send-keys", "-N", "1048577", "a"].map bytes)
    (by decide +kernel)

private def qWriteHookMonitor : QueueState :=
  qStep exclParams baseQInputs qSingle none ["set-hook", "-gB", "@queued-write:%*:#{pane_id}", "ls"]

private theorem qWriteHookMonitor_reach : Reachable exclParams (noteState qWriteHookMonitor) :=
  qStep_reachable qSingle_reach rfl

theorem configured_pane_activity_guards_queued_writes :
    let st := qSingle.state
    let g := given exclParams (noteState qSingle)
    let hook : Options.Entry := ⟨bytes "pane-activity", .array [(.index 0, .command (bytes "list-sessions"))]⟩
    let configured := { st with options := Options.options_replace st.options .globalWindow hook }
    (sentTriggersAlert g configured [(0, bytes "a")] true &&
      !sentTriggersAlert g st [(0, bytes "a")] true) = true := by
  decide +kernel

theorem excl_send_keys_queued :
    ExclusionWitness "send-keys" "queued pane writes" :=
  queued_of_check qWriteHookMonitor_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["send-keys", "a"].map bytes)
    (by decide +kernel)

theorem excl_send_prefix_mode :
    ExclusionWitness "send-prefix" "interactive pane input" :=
  direct_of_check exclModePane_reach
    (inv := {})
    (argv := ["send-prefix"].map bytes)
    (by decide +kernel)

theorem excl_send_prefix_encoding :
    ExclusionWitness "send-prefix" "pane key encoding or screen mode" :=
  direct_of_check exclExtKeys_reach
    (inv := {})
    (argv := ["send-prefix"].map bytes)
    (by decide +kernel)

theorem excl_send_prefix_queued :
    ExclusionWitness "send-prefix" "queued pane writes" :=
  queued_of_check qWriteHookMonitor_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["send-prefix"].map bytes)
    (by decide +kernel)

theorem excl_server_access_formats :
    ExclusionWitness "server-access" "unavailable format observations or evaluator limits" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["server-access", "-a", "#{pid}"].map bytes)
    (by decide +kernel)

theorem excl_set_buffer_clipboard :
    ExclusionWitness "set-buffer" "-w clipboard" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["set-buffer", "-w", "data"].map bytes)
    (by decide +kernel)

end Tmuxspec.Server.Exec
