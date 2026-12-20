import Tmuxspec.Server.ExecCoverageExclusions1
import Tmuxspec.Server.ExecCoverageExclusions2
import Tmuxspec.Server.ExecCoverageExclusions3
import Tmuxspec.Server.ExecCoverageHookQueue
import Tmuxspec.Server.ExecCoverageWaiterName
import Tmuxspec.Server.ExecCoverageMaintenance
import Tmuxspec.Server.ExecCoverageSweepWalk
import Tmuxspec.Server.ExecCoverageVisitWalk
import Tmuxspec.Server.ExecCoverageScrollbar
import Tmuxspec.Server.ExecCoverageExclusions5
import Tmuxspec.Server.ExecCoverageJobOrder
import Tmuxspec.Server.ExecCoverageAccessRetirement

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem excl_set_environment_formats :
    ExclusionWitness "set-environment" "-F needs unavailable observations or exceeds evaluator limits" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["set-environment", "-gF", "X", "#{pid}"].map bytes)
    (by decide +kernel)

theorem excl_set_hook_formats :
    ExclusionWitness "set-hook" "unavailable format observations, evaluator limits or command values changing parser environment" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["set-hook", "-g", "#{pid}", ""].map bytes)
    (by decide +kernel)

theorem excl_set_hook_effects :
    ExclusionWitness "set-hook" "terminal/screen/mode/process/focus hooks" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["set-hook", "-g", "pane-focus-in", "display-message -p hi"].map bytes)
    (by decide +kernel)

theorem excl_set_option_formats :
    ExclusionWitness "set-option" "unavailable format observations or evaluator limits" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["set-option", "-gF", "@x", "#{pid}"].map bytes)
    (by decide +kernel)

theorem excl_set_window_option_formats :
    ExclusionWitness "set-window-option" "unavailable format observations or evaluator limits" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["set-window-option", "-F", "@x", "#{pid}"].map bytes)
    (by decide +kernel)

private def runtimeOptionParams : Params :=
  { exclParams with catalog := { exclParams.catalog with
      rows := exclParams.catalog.rows ++ Options.catalog.rows.filter
        (fun row => row.name == bytes "input-buffer-size") } }

private def runtimeOptionSession : Full :=
  stepWith runtimeOptionParams (initial runtimeOptionParams) ["new-session", "-d", "-s", "main"]

private theorem runtimeOptionSession_reach : Reachable runtimeOptionParams runtimeOptionSession :=
  stepWith_reachable .initial _

theorem excl_set_option_runtime :
    ExclusionWitness "set-option" "option runtime effects" :=
  direct_of_check runtimeOptionSession_reach
    (inv := {})
    (argv := ["set-option", "input-buffer-size", "1048576"].map bytes)
    (by decide +kernel)

theorem excl_set_window_option_runtime :
    ExclusionWitness "set-window-option" "option runtime effects" :=
  direct_of_check runtimeOptionSession_reach
    (inv := {})
    (argv := ["set-window-option", "input-buffer-size", "1048576"].map bytes)
    (by decide +kernel)

private def keyOptionParams : Params :=
  { exclParams with catalog := { exclParams.catalog with
      rows := exclParams.catalog.rows.push Options.catalog.rows[74]! } }

private def keyOptionSession : Full :=
  stepWith keyOptionParams (initial keyOptionParams) ["new-session", "-d", "-s", "main"]

private theorem keyOptionSession_reach : Reachable keyOptionParams keyOptionSession :=
  stepWith_reachable .initial _

theorem excl_set_option_key_spelling :
    ExclusionWitness "set-option" "four-byte or locale-sensitive key spellings" :=
  direct_of_check keyOptionSession_reach
    (inv := {})
    (argv := ["set-option", "-g", "prefix", "🚀"].map bytes)
    (by decide +kernel)

theorem excl_set_window_option_key_spelling :
    ExclusionWitness "set-window-option" "four-byte or locale-sensitive key spellings" :=
  direct_of_check keyOptionSession_reach
    (inv := {})
    (argv := ["set-window-option", "-g", "prefix", "🚀"].map bytes)
    (by decide +kernel)

theorem excl_show_buffer_missing_client :
    ExclusionWitness "show-buffer" "missing registered client" :=
  direct_of_check exclBuffered_reach
    (inv := { client := some 0 })
    (argv := ["show-buffer", "-b", "sample"].map bytes)
    (by decide +kernel)

theorem excl_show_buffer_non_control :
    ExclusionWitness "show-buffer" "attached non-control output" :=
  direct_of_check exclBufferedTerm_reach
    (inv := { client := some 0 })
    (argv := ["show-buffer", "-b", "sample"].map bytes)
    (by decide +kernel)

theorem excl_show_buffer_widths :
    ExclusionWitness "show-buffer" "unavailable character widths" :=
  direct_of_check exclWideNonUtf8_reach
    (inv := { client := some 0 })
    (argv := ["show-buffer", "-b", "wide"].map bytes)
    (by decide +kernel)

theorem excl_show_hooks_fire_time :
    ExclusionWitness "show-hooks" "hook fire wall-clock time" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["show-hooks", "-g", "-F", "#{hook_fire_time}", "after-rename-session"].map bytes)
    (by decide +kernel)

theorem excl_show_hooks_formats :
    ExclusionWitness "show-hooks" "unavailable format observations or evaluator limits" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["show-hooks", "-g", "-F", "#{pid}", "after-rename-session"].map bytes)
    (by decide +kernel)

theorem excl_show_messages_J :
    ExclusionWitness "show-messages" "-J" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["show-messages", "-J"].map bytes)
    (by decide +kernel)

theorem excl_show_messages_no_T :
    ExclusionWitness "show-messages" "without -T" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["show-messages"].map bytes)
    (by decide +kernel)

theorem excl_show_messages_non_control :
    ExclusionWitness "show-messages" "non-control terminals" :=
  direct_of_check exclTermClient_reach
    (inv := { client := some 0 })
    (argv := ["show-messages", "-T"].map bytes)
    (by decide +kernel)

theorem excl_show_options_formats :
    ExclusionWitness "show-options" "unavailable format observations or evaluator limits" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["show-options", "-g", "-F", "#{pid}"].map bytes)
    (by decide +kernel)

theorem excl_show_window_options_formats :
    ExclusionWitness "show-window-options" "unavailable format observations or evaluator limits" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["show-window-options", "-g", "-F", "#{pid}"].map bytes)
    (by decide +kernel)

theorem excl_source_file_glob_non_ascii :
    ExclusionWitness "source-file" "locale-dependent character classes" :=
  queued_of_check qSingle_reach
    (inputs := globNonAsciiQInputs)
    (client := none)
    (argv := ["source-file", "/[[:alpha:]]*"].map bytes)
    (by decide +kernel)

theorem excl_source_file_cwd :
    ExclusionWitness "source-file" "unavailable relative cwd or formats" :=
  queued_of_check qSingle_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["source-file", "rel.conf"].map bytes)
    (by decide +kernel)

theorem excl_split_window_I :
    ExclusionWitness "split-window" "-I" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["split-window", "-I"].map bytes)
    (by decide +kernel)

theorem excl_split_window_W :
    ExclusionWitness "split-window" "-W outside a command queue" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["split-window", "-W"].map bytes)
    (by decide +kernel)

theorem excl_split_window_caller_dir :
    ExclusionWitness "split-window" "unavailable caller directory" :=
  queued_of_check qEmptyCwd_reach
    (inputs := reqDirQInputs)
    (client := none)
    (argv := ["split-window", "-h", "-E"].map bytes)
    (by decide +kernel)

theorem excl_split_window_formats :
    ExclusionWitness "split-window" "unsupported formats or layout result undefined in the model" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["split-window", "-l", "#{client_pid}"].map bytes)
    (by decide +kernel)

theorem swap_pane_with_bad_saved_layout :
    (match dispatch exclParams exclBadSavedZoom {} (["swap-pane", "-s", "@1", "-t", "@1"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem excl_swap_window_active :
    ExclusionWitness "swap-window" "active target without a session" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["swap-window", "-s", "@", "-t", "main:0"].map bytes)
    (by decide +kernel)

theorem excl_switch_client_terminal :
    ExclusionWitness "switch-client" "terminal clients" :=
  direct_of_check exclTermClient_reach
    (inv := { client := some 0 })
    (argv := ["switch-client", "-t", "other"].map bytes)
    (by decide +kernel)

theorem switch_client_unrecognized_size_mode_steps :
    (match dispatch badResizeParams exclBadResize { client := some 0 } (["switch-client", "-t", "other"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem excl_unbind_key_spelling :
    ExclusionWitness "unbind-key" "four-byte key spellings" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["unbind-key", "🚀"].map bytes)
    (by decide +kernel)

theorem excl_wait_for_event_filter :
    ExclusionWitness "wait-for" "unavailable event filter observations" :=
  eventFilter_of_check qClientOnlyMain_reach
    (inputs := baseQInputs)
    (client := some 0)
    (argv := ["wait-for", "-EF", "#{?#{==:#{event},@ev},#{pid},0}", "@ev"].map bytes)
    (event := ⟨bytes "@ev", {}, [], none⟩)
    (by decide +kernel)

theorem coverage_rejections_witnessed (name form : String) (check : InvariantCheck)
    (row : (name, form, check) ∈ coverageRejections) : RejectionWitness name form check := by
  simp only [coverageRejections, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at row
  rcases row with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact excl_move_window_aliased
  · exact excl_new_window_dangling

example : RejectionWitness "move-window" "aliased renumbering history" .family :=
  coverage_rejections_witnessed _ _ _ (by decide +kernel)

private def pendingSweepParams : Params := { exclParams with deferWindowSizes := true }

private def pendingSweepDetach : Full :=
  let main := stepWith pendingSweepParams (initial pendingSweepParams) ["new-session", "-d", "-s", "main"]
  let other := stepWith pendingSweepParams main ["new-session", "-d", "-s", "other"]
  let spare := stepWith pendingSweepParams other ["new-session", "-d", "-s", "spare"]
  let moved := stepWith pendingSweepParams spare ["set-option", "-t", "other", "detach-on-destroy", "previous"]
  let live := addClientWith (addClientWith (addClientWith moved "keeper" (some 0))
    "mover" (some 1)) "departing" (some 2)
  let exiting := stepWith pendingSweepParams live ["detach-client", "-t", "departing"]
  stepWith pendingSweepParams exiting ["set-option", "-t", "spare", "destroy-unattached", "on"]

private theorem pendingSweepDetach_reachable : Reachable pendingSweepParams pendingSweepDetach := by
  unfold pendingSweepDetach
  apply stepWith_reachable
  apply stepWith_reachable
  apply addClientWith_reachable
  apply addClientWith_reachable
  apply addClientWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  exact .initial

private def pendingSweepArgs : String → List String
  | "break-pane" => ["-d", "-s", "other:0.0", "-t", "main:1"]
  | "join-pane" | "move-pane" => ["-d", "-s", "other:0.0", "-t", "main:0.0"]
  | "kill-pane" => ["-t", "other:0.0"]
  | "kill-window" => ["-t", "other:0"]
  | "move-window" => ["-d", "-s", "other:0", "-t", "main:1"]
  | "unlink-window" => ["-k", "-t", "other:0"]
  | _ => []

private def sweepClose : List Bytes :=
  ["client-session-changed", "session-closed", "window-unlinked", "window-closed"].map bytes

private def pendingSweepSettled : Outcome → Bool
  | .step result =>
    result.full.state.sessions.map (fun s => (s.name, s.attached)) == [(bytes "main", 2)] &&
      result.full.state.clients.map (fun c => (c.name, c.session, c.accessExit.isSome)) ==
        [(bytes "keeper", some 0, false), (bytes "mover", some 0, false), (bytes "departing", none, true)] &&
      (List.range result.events.length).any fun i => (result.events.drop i).take 4 == sweepClose
  | _ => false

theorem pendingSweepDetach_steps (name : String)
    (command : name ∈ ["break-pane", "join-pane", "kill-pane", "kill-window", "move-pane",
      "move-window", "unlink-window"]) :
    pendingSweepSettled (dispatch pendingSweepParams pendingSweepDetach { client := some 0 }
      ((name :: pendingSweepArgs name).map bytes)) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at command
  rcases command with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def reentrySweep : Full :=
  let alpha := stepWith pendingSweepParams (initial pendingSweepParams) ["new-session", "-d", "-s", "alpha"]
  let main := stepWith pendingSweepParams alpha ["new-session", "-d", "-s", "main"]
  let other := stepWith pendingSweepParams main ["new-session", "-d", "-s", "other"]
  let moved := stepWith pendingSweepParams other ["set-option", "-t", "other", "detach-on-destroy", "previous"]
  let live := addClientWith (addClientWith (addClientWith (addClientWith moved "keeper" (some 1))
    "mover" (some 2)) "lagging" (some 2)) "stray" (some 0)
  let lagging := stepWith pendingSweepParams live ["detach-client", "-t", "lagging"]
  let stray := stepWith pendingSweepParams lagging ["detach-client", "-t", "stray"]
  let sweptAlpha := stepWith pendingSweepParams stray ["set-option", "-t", "alpha", "destroy-unattached", "on"]
  stepWith pendingSweepParams sweptAlpha ["set-option", "-t", "other", "destroy-unattached", "on"]

private theorem reentrySweep_reachable : Reachable pendingSweepParams reentrySweep := by
  unfold reentrySweep
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply addClientWith_reachable
  apply addClientWith_reachable
  apply addClientWith_reachable
  apply addClientWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  exact .initial

theorem excl_unattached_sweep_reentry (name : String)
    (command : name ∈ ["break-pane", "join-pane", "kill-pane", "kill-window", "move-pane",
      "move-window", "unlink-window"]) : ExclusionWitness name "unattached sweep reentry" := by
  refine direct_of_check reentrySweep_reachable (inv := { client := some 0 })
    (argv := (name :: pendingSweepArgs name).map bytes) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at command
  rcases command with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def sweptDestinationArgs : String → List String
  | "break-pane" => ["-d", "-s", "other:0.0", "-t", "spare:1"]
  | _ => ["-d", "-s", "other:0.0", "-t", "spare:0.0"]

theorem excl_unattached_sweep_destination (name : String)
    (command : name ∈ ["break-pane", "join-pane", "move-pane"]) :
    ExclusionWitness name "unattached sweep closed destination" := by
  refine direct_of_check pendingSweepDetach_reachable (inv := { client := some 0 })
    (argv := (name :: sweptDestinationArgs name).map bytes) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at command
  rcases command with rfl | rfl | rfl <;> decide +kernel

private def walkSkipSweep : Full :=
  let alpha := stepWith exclParams (initial exclParams) ["new-session", "-d", "-s", "alpha"]
  let bravo := stepWith exclParams alpha ["new-session", "-d", "-s", "bravo"]
  let charlie := stepWith exclParams bravo ["new-session", "-d", "-s", "charlie"]
  let live := addClientWith charlie "walker" (some 1)
  let bravoSwept := stepWith exclParams live ["set-option", "-t", "bravo", "destroy-unattached", "on"]
  stepWith exclParams bravoSwept ["set-option", "-t", "charlie", "destroy-unattached", "on"]

private theorem walkSkipSweep_reachable : Reachable exclParams walkSkipSweep := by
  unfold walkSkipSweep
  apply stepWith_reachable
  apply stepWith_reachable
  apply addClientWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  exact .initial

private def walkSkipArgs : String → List String
  | "detach-client" => []
  | "new-session" => ["-A", "-s", "alpha"]
  | _ => ["-t", "alpha"]

theorem excl_unattached_sweep_walk_skip (name : String)
    (command : name ∈ ["attach-session", "detach-client", "new-session", "switch-client"]) :
    ExclusionWitness name "unattached sweep walk skips a session" := by
  refine direct_of_check walkSkipSweep_reachable (inv := { client := some 0 })
    (argv := (name :: walkSkipArgs name).map bytes) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at command
  rcases command with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem scrollbarStyled_reach :
    Reachable scrollbarExclParams scrollbarStyled :=
  stepWith_reachable (stepWith_reachable .initial _) _

theorem excl_scrollbar_style_dims (name : String)
    (command : name ∈ ["join-pane", "move-pane", "next-layout", "previous-layout",
      "resize-pane", "resize-window", "select-layout", "split-window"]) :
    ExclusionWitness name "unavailable scrollbar style dimensions" := by
  have hReach : Reachable scrollbarExclParams
      (if name == "join-pane" || name == "move-pane" then scrollbarMissingTwoFull else scrollbarMissingOneFull) := by
    split
    · exact stepWith_reachable (stepWith_reachable scrollbarStyled_reach _) _
    · exact stepWith_reachable scrollbarStyled_reach _
  have hDirect : checkDirect scrollbarExclParams
      (if name == "join-pane" || name == "move-pane" then scrollbarMissingTwoFull else scrollbarMissingOneFull)
      {} ((scrollbarMissingArgv name).map bytes) name "unavailable scrollbar style dimensions" = true := by
    have hChk := scrollbar_style_dims_check name command
    unfold scrollbarCheckAt at hChk
    dsimp only at hChk
    unfold checkDirect
    rw [show exclusionReason name "unavailable scrollbar style dimensions" = bytes ScrollbarGeometry.missingReason from rfl]
    generalize dispatch scrollbarExclParams
      (if name == "join-pane" || name == "move-pane" then scrollbarMissingTwoFull else scrollbarMissingOneFull)
      {} ((scrollbarMissingArgv name).map bytes) = d at hChk ⊢
    cases d <;> exact hChk
  exact direct_of_check hReach hDirect

theorem coverage_partly_exclusions_outside {name : String} {forms : List String}
    (row : (name, .partly forms) ∈ coverage) {form : String} (listed : form ∈ forms) :
    ExclusionWitness name form := by
  simp only [coverage, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    Coverage.partly.injEq, reduceCtorEq, and_false, or_false, false_or] at row
  rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact excl_attach_session_x
    · exact excl_attach_session_terminal
    · exact excl_attach_session_formats
    · exact excl_unattached_sweep_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_bind_key_spelling
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact excl_break_pane_formats
    · exact excl_break_pane_retirement_order
    · exact excl_break_pane_lost_source
    · exact excl_unattached_sweep_reentry _ (by decide)
    · exact excl_unattached_sweep_destination _ (by decide)
    · exact excl_unattached_sweep_visit_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_clear_history_H
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl
    · exact excl_detach_client_E
    · exact excl_detach_client_P
    · exact excl_detach_client_retirement_order
    · exact excl_detach_client_lost_source
    · exact excl_unattached_sweep_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact excl_display_message_terminal
    · exact excl_display_message_a
    · exact excl_display_message_I
    · exact excl_display_message_v
    · exact excl_display_message_clock
    · exact excl_display_message_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact excl_if_shell_outcome
    · exact excl_if_shell_formats
    · exact excl_if_shell_loss_job
    · exact excl_if_shell_exit_job
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact excl_join_pane_formats
    · exact excl_scrollbar_style_dims _ (by decide)
    · exact excl_join_pane_retirement_order
    · exact excl_join_pane_lost_source
    · exact excl_unattached_sweep_reentry _ (by decide)
    · exact excl_unattached_sweep_destination _ (by decide)
    · exact excl_unattached_sweep_saved_next _ (by decide)
    · exact excl_unattached_sweep_visit_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact excl_kill_pane_filters
    · exact excl_kill_pane_retirement_order
    · exact excl_kill_pane_lost_source
    · exact excl_unattached_sweep_reentry _ (by decide)
    · exact excl_unattached_sweep_saved_next _ (by decide)
    · exact excl_unattached_sweep_visit_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_kill_server_pending
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact excl_kill_session_filters
    · exact excl_kill_session_retirement_order
    · exact excl_kill_session_lost_source
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact excl_kill_window_filters
    · exact excl_kill_window_retirement_order
    · exact excl_kill_window_lost_source
    · exact excl_unattached_sweep_reentry _ (by decide)
    · exact excl_unattached_sweep_saved_next _ (by decide)
    · exact excl_unattached_sweep_visit_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_last_window_active
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_link_window_active
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_list_buffers_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_list_clients_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_list_commands_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_list_keys_missing_notes_tables
    · exact excl_list_keys_status
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_list_panes_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_list_sessions_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_list_windows_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact excl_load_buffer_path
    · exact excl_load_buffer_stdin
    · exact excl_load_buffer_clipboard
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_lock_session_no_session
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact excl_move_pane_M
    · exact excl_move_pane_formats
    · exact excl_scrollbar_style_dims _ (by decide)
    · exact excl_move_pane_retirement_order
    · exact excl_move_pane_lost_source
    · exact excl_unattached_sweep_reentry _ (by decide)
    · exact excl_unattached_sweep_destination _ (by decide)
    · exact excl_unattached_sweep_saved_next _ (by decide)
    · exact excl_unattached_sweep_visit_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact excl_move_window_retirement_order
    · exact excl_move_window_lost_source
    · exact excl_unattached_sweep_reentry _ (by decide)
    · exact excl_unattached_sweep_visit_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_new_pane_caller_dir
    · exact excl_new_pane_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl
    · exact excl_new_session_terminal_attach
    · exact excl_new_session_destroy_unattached
    · exact excl_new_session_caller_dir
    · exact excl_new_session_formats
    · exact excl_unattached_sweep_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_new_window_caller_dir
    · exact excl_new_window_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_next_layout_undefined
    · exact excl_scrollbar_style_dims _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_next_window_active
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_paste_buffer_screen
    · exact excl_paste_buffer_pane_input
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_previous_layout_undefined
    · exact excl_scrollbar_style_dims _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_previous_window_active
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_refresh_client_terminal
    · exact excl_refresh_client_clipboard
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_rename_session_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_rename_window_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_resize_pane_M
    · exact excl_scrollbar_style_dims _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_scrollbar_style_dims _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_respawn_pane_format
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_respawn_window_format
    · exact excl_respawn_window_layout
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact excl_run_shell_outcome
    · exact excl_run_shell_formats
    · exact excl_run_shell_delay
    · exact excl_run_shell_missing_command
    · exact excl_run_shell_loss_job
    · exact excl_run_shell_exit_job
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_save_buffer_file
    · exact excl_save_buffer_path
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact excl_select_layout_undefined
    · exact excl_select_layout_saved_floating_json
    · exact excl_select_layout_floating_json_target
    · exact excl_scrollbar_style_dims _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_select_pane_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_select_window_active
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact excl_send_keys_K
    · exact excl_send_keys_M
    · exact excl_send_keys_R
    · exact excl_send_keys_X
    · exact excl_send_keys_repeat_fmt
    · exact excl_send_keys_spelling
    · exact excl_send_keys_mode
    · exact excl_send_keys_encoding
    · exact excl_send_keys_oversized_repeats
    · exact excl_send_keys_queued
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact excl_send_prefix_mode
    · exact excl_send_prefix_encoding
    · exact excl_send_prefix_queued
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact excl_server_access_formats
    · exact excl_server_access_lost_source
    · exact excl_server_access_retirement_order
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_set_buffer_clipboard
    · exact excl_set_buffer_exhaustion
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_set_environment_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_set_hook_formats
    · exact excl_set_hook_effects
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact excl_set_option_formats
    · exact excl_set_option_runtime
    · exact excl_set_option_key_spelling
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact excl_set_window_option_formats
    · exact excl_set_window_option_runtime
    · exact excl_set_window_option_key_spelling
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact excl_show_buffer_missing_client
    · exact excl_show_buffer_non_control
    · exact excl_show_buffer_widths
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_show_hooks_fire_time
    · exact excl_show_hooks_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact excl_show_messages_J
    · exact excl_show_messages_no_T
    · exact excl_show_messages_non_control
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_show_options_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_show_prompt_history_terminal
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_show_window_options_formats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact excl_source_file_glob_non_ascii
    · exact excl_source_file_cwd
    · exact excl_source_file_behind_job
    · exact excl_source_file_hook_home
    · exact excl_source_file_loss_job
    · exact excl_source_file_exit_job
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl
    · exact excl_split_window_I
    · exact excl_split_window_W
    · exact excl_split_window_caller_dir
    · exact excl_split_window_formats
    · exact excl_scrollbar_style_dims _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_suspend_client_signal
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_swap_window_active
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact excl_switch_client_terminal
    · exact excl_unattached_sweep_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact excl_unbind_key_spelling
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact excl_unlink_window_retirement_order
    · exact excl_unlink_window_lost_source
    · exact excl_unattached_sweep_reentry _ (by decide)
    · exact excl_unattached_sweep_visit_walk_skip _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact excl_wait_for_event_filter
    · exact excl_wait_for_behind_hook
    · exact excl_wait_for_cli_waiter_name

@[simp] theorem scheduleSessionExits_unchanged (g : Given) (name : Parse.Bytes) (st : State) :
    Clients.scheduleSessionExits g name ({ change := Clients.unchanged st } : Clients.Result st) =
      { change := Clients.unchanged st } :=
  Clients.scheduleSessionExits_sameClientCount g name _ rfl

example : ExclusionWitness "display-message" "-a process and terminal format enumeration" :=
  coverage_partly_exclusions_outside
    (forms := ["terminal status message",
      "-a process and terminal format enumeration", "-I stdin to an empty pane", "-v hash expansion trace",
      "wall-clock format", "unavailable format observations or evaluator limits"])
    (by decide +kernel) (by decide +kernel)

end Tmuxspec.Server.Exec
