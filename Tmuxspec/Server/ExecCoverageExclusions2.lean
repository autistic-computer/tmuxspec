import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem excl_list_commands_formats :
    ExclusionWitness "list-commands" "unavailable format observations or evaluator limits" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["list-commands", "-F", "#{pid}", "list-commands"].map bytes)
    (by decide +kernel)

theorem excl_list_keys_missing_notes_tables :
    ExclusionWitness "list-keys" "missing notes tables" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["list-keys", "-N"].map bytes)
    (by decide +kernel)

theorem excl_list_keys_status :
    ExclusionWitness "list-keys" "-1 terminal status" :=
  direct_of_check exclBoundKeyTerm_reach
    (inv := { client := some 0 })
    (argv := ["list-keys", "-1", "-T", "root", "x"].map bytes)
    (by decide +kernel)

theorem excl_list_panes_formats :
    ExclusionWitness "list-panes" "unavailable listing observations" :=
  direct_of_check exclSplit_reach
    (inv := {})
    (argv := ["list-panes", "-F", "#{pane_current_command}"].map bytes)
    (by decide +kernel)

theorem excl_list_sessions_formats :
    ExclusionWitness "list-sessions" "unavailable listing observations, including wall-clock default" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["list-sessions"].map bytes)
    (by decide +kernel)

theorem excl_list_windows_formats :
    ExclusionWitness "list-windows" "unavailable listing observations" :=
  direct_of_check exclPair_reach
    (inv := {})
    (argv := ["list-windows", "-t", "main", "-F",
      "#{?#{==:#{window_name},first},#{pid},ok}"].map bytes)
    (by decide +kernel)

theorem excl_load_buffer_path :
    ExclusionWitness "load-buffer" "unsupported path formats" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["load-buffer", "#{client_pid}"].map bytes)
    (by decide +kernel)

theorem excl_load_buffer_stdin :
    ExclusionWitness "load-buffer" "unavailable CLI stdin" :=
  direct_of_check exclNoBufIO_reach
    (inv := {})
    (argv := ["load-buffer", "-"].map bytes)
    (by decide +kernel)

theorem excl_load_buffer_clipboard :
    ExclusionWitness "load-buffer" "-w clipboard" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["load-buffer", "-w", "/fixture"].map bytes)
    (by decide +kernel)

theorem lock_client_unrecognized_size_mode_steps :
    (match dispatch badResizeParams exclBadResize { client := some 0 } (["lock-client"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem lock_server_unrecognized_size_mode_steps :
    (match dispatch badResizeParams exclBadResize {} (["lock-server"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem excl_lock_session_no_session :
    ExclusionWitness "lock-session" "terminal lock without session" :=
  direct_of_check exclTermLockSess_reach
    (inv := { client := some 0 })
    (argv := ["lock-session", "-t", "@"].map bytes)
    (by decide +kernel)

theorem lock_session_unrecognized_size_mode_steps :
    (match dispatch badResizeParams exclBadResize {} (["lock-session", "-t", "main"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem excl_move_pane_M :
    ExclusionWitness "move-pane" "-M" :=
  direct_of_check exclSplit_reach
    (inv := {})
    (argv := ["move-pane", "-M"].map bytes)
    (by decide +kernel)

theorem excl_move_pane_formats :
    ExclusionWitness "move-pane" "unsupported size formats, layout result undefined in the model, or grouped renumber collision" :=
  direct_of_check exclSpread_reach
    (inv := {})
    (argv := ["move-pane", "-d", "-l", "#{client_pid}", "-s", "%1", "-t", "%2"].map bytes)
    (by decide +kernel)

theorem excl_move_window_aliased :
    RejectionWitness "move-window" "aliased renumbering history" .family :=
  rejection_of_check exclAliased_reach
    (inv := {})
    (argv := ["move-window", "-r", "-t", "main"].map bytes)
    (by decide +kernel)

theorem excl_new_pane_caller_dir :
    ExclusionWitness "new-pane" "unavailable caller directory" :=
  queued_of_check qEmptyCwd_reach
    (inputs := reqDirQInputs)
    (client := none)
    (argv := ["new-pane", "-d", "-E"].map bytes)
    (by decide +kernel)

theorem excl_new_pane_formats :
    ExclusionWitness "new-pane" "unsupported formats or layout result undefined in the model" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["new-pane", "-x", "#{client_pid}", "-E"].map bytes)
    (by decide +kernel)

theorem excl_new_session_terminal_attach :
    ExclusionWitness "new-session" "terminal attachment" :=
  direct_of_check exclTermClient_reach
    (inv := { client := some 0 })
    (argv := ["new-session", "-A", "-s", "other"].map bytes)
    (by decide +kernel)

theorem new_session_attaches_existing_client :
    (match dispatch exclParams exclClients { client := some 0 } (["new-session", "-s", "extra"].map bytes) with
    | .step result => result.status == .ok &&
        (result.full.state.clients[0]?).any (fun c => c.session == some 2 && c.lastSession == some 0)
    | _ => false) = true := by
  decide +kernel

theorem excl_new_session_destroy_unattached :
    ExclusionWitness "new-session" "destroy-unattached sweep on fresh attachment" :=
  direct_of_check (stepWith_reachable exclClients_reach ["set-option", "-t", "main", "destroy-unattached", "on"])
    (inv := { client := some 0 })
    (argv := ["new-session", "-s", "extra"].map bytes)
    (by decide +kernel)

theorem excl_new_session_caller_dir :
    ExclusionWitness "new-session" "unavailable caller directory" :=
  queued_of_check qEmpty_reach
    (inputs := reqDirQInputs)
    (client := none)
    (argv := ["new-session", "-d", "-s", "dirtest"].map bytes)
    (by decide +kernel)

theorem excl_new_session_formats :
    ExclusionWitness "new-session" "unsupported formats" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["new-session", "-d", "-s", "#{client_pid}"].map bytes)
    (by decide +kernel)

theorem excl_new_window_caller_dir :
    ExclusionWitness "new-window" "unavailable caller directory" :=
  queued_of_check qEmptyCwd_reach
    (inputs := reqDirQInputs)
    (client := none)
    (argv := ["new-window", "-n", "dirtest"].map bytes)
    (by decide +kernel)

theorem excl_new_window_formats :
    ExclusionWitness "new-window" "unsupported formats" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["new-window", "-n", "#{client_pid}"].map bytes)
    (by decide +kernel)

theorem excl_new_window_dangling :
    RejectionWitness "new-window" "dangling current link after a failed replacement" .family :=
  rejection_of_check exclFailFork_reach
    (inv := {})
    (argv := ["new-window", "-k", "-t", "main:0"].map bytes)
    (by decide +kernel)

theorem next_layout_with_bad_saved_layout :
    (match dispatch exclParams exclBadSavedZoom {} (["next-layout", "-t", "@1"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem excl_next_window_active :
    ExclusionWitness "next-window" "active target without a session" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["next-window", "-t", "@"].map bytes)
    (by decide +kernel)

theorem excl_paste_buffer_screen :
    ExclusionWitness "paste-buffer" "unavailable screen for -p" :=
  direct_of_check exclBuffered_reach
    (inv := {})
    (argv := ["paste-buffer", "-p", "-b", "sample"].map bytes)
    (by decide +kernel)

end Tmuxspec.Server.Exec
