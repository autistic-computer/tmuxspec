import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem excl_attach_session_x :
    ExclusionWitness "attach-session" "-x parent signal" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["attach-session", "-x", "-t", "other"].map bytes)
    (by decide +kernel)

theorem excl_attach_session_terminal :
    ExclusionWitness "attach-session" "terminal clients" :=
  direct_of_check exclTermClient_reach
    (inv := { client := some 0 })
    (argv := ["attach-session", "-t", "other"].map bytes)
    (by decide +kernel)

theorem excl_attach_session_formats :
    ExclusionWitness "attach-session" "unsupported formats" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["attach-session", "-c", "#{client_pid}", "-t", "other"].map bytes)
    (by decide +kernel)

theorem excl_bind_key_spelling :
    ExclusionWitness "bind-key" "four-byte key spellings" :=
  direct_of_check exclEmpty_reach
    (inv := {})
    (argv := ["bind-key", "🚀", "display-message", "-p", "yes"].map bytes)
    (by decide +kernel)

theorem excl_break_pane_formats :
    ExclusionWitness "break-pane" "unsupported formats" :=
  direct_of_check exclSplit_reach
    (inv := {})
    (argv := ["break-pane", "-d", "-s", "%1", "-P", "-F", "#{client_pid}"].map bytes)
    (by decide +kernel)

theorem excl_detach_client_E :
    ExclusionWitness "detach-client" "-E needs a shell process" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["detach-client", "-E", "sh"].map bytes)
    (by decide +kernel)

theorem excl_detach_client_P :
    ExclusionWitness "detach-client" "-P terminal parent signal" :=
  direct_of_check exclTermClient_reach
    (inv := { client := some 0 })
    (argv := ["detach-client", "-P"].map bytes)
    (by decide +kernel)

theorem detach_client_releases_pending_wait :
    (match runArgv exclParams baseQInputs qPending none
        (["detach-client", "-t", "client-40001"].map bytes) with
    | .done next => next.state.clients.isEmpty && next.state.sessions.length == 1
    | _ => false) = true := by
  decide +kernel

theorem excl_display_message_terminal :
    ExclusionWitness "display-message" "terminal status message" :=
  direct_of_check exclTermClient_reach
    (inv := { client := some 0 })
    (argv := ["display-message", "-l", "hi"].map bytes)
    (by decide +kernel)

theorem excl_display_message_a :
    ExclusionWitness "display-message" "-a process and terminal format enumeration" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["display-message", "-p", "-a"].map bytes)
    (by decide +kernel)

theorem excl_display_message_I :
    ExclusionWitness "display-message" "-I stdin to an empty pane" :=
  direct_of_check (stepWith_reachable exclSingle_reach ["new-window", "-d", "-n", "empty", ""])
    (inv := {})
    (argv := ["display-message", "-pI", "-t", "%1"].map bytes)
    (by decide +kernel)

theorem excl_display_message_clock :
    ExclusionWitness "display-message" "wall-clock format" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["display-message", "-p", "%H:%M"].map bytes)
    (by decide +kernel)

theorem excl_display_message_v :
    ExclusionWitness "display-message" "-v hash expansion trace" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["display-message", "-p", "-v", "#{?session_name,here,away}"].map bytes)
    (by decide +kernel)

theorem excl_display_message_formats :
    ExclusionWitness "display-message" "unavailable format observations or evaluator limits" :=
  direct_of_check exclSingle_reach
    (inv := {})
    (argv := ["display-message", "-p", "#{pid}"].map bytes)
    (by decide +kernel)

theorem excl_if_shell_outcome :
    ExclusionWitness "if-shell" "unavailable shell outcome" :=
  queued_of_check qSingle_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["if-shell", "echo hi", "display-message -p yes"].map bytes)
    (by decide +kernel)

theorem excl_if_shell_formats :
    ExclusionWitness "if-shell" "unavailable format expansion" :=
  queued_of_check qSingle_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["if-shell", "-F", "#{pid}", "display-message -p yes"].map bytes)
    (by decide +kernel)

theorem excl_join_pane_formats :
    ExclusionWitness "join-pane" "unsupported size formats, layout result undefined in the model, or grouped renumber collision" :=
  direct_of_check exclSpread_reach
    (inv := {})
    (argv := ["join-pane", "-d", "-l", "#{client_pid}", "-s", "%1", "-t", "%2"].map bytes)
    (by decide +kernel)

theorem excl_kill_pane_disposition_publishes_exit :
    let argv := ["kill-pane", "-t", "other:0.0"].map bytes
    (match dispatch exclParams exclClientOnOther {} argv with
    | .step result =>
      result.status == .ok && result.full.state.sessions.map Session.id == [0] &&
        result.full.state.clients.isEmpty && result.events.contains (bytes "client-closed") &&
        result.controlOutput == [(0, bytes "%exit")]
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem excl_kill_pane_filters :
    ExclusionWitness "kill-pane" "unavailable pane filter observations or grouped renumber collision" :=
  direct_of_check exclSplit_reach
    (inv := {})
    (argv := ["kill-pane", "-a", "-f", "#{pid}"].map bytes)
    (by decide +kernel)

theorem excl_kill_server_pending :
    ExclusionWitness "kill-server" "server restart and pending client work" :=
  queued_of_check qPending_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["kill-server"].map bytes)
    (by decide +kernel)

theorem excl_kill_session_filters :
    ExclusionWitness "kill-session" "unavailable session filter observations" :=
  direct_of_check exclSessions_reach
    (inv := {})
    (argv := ["kill-session", "-a", "-f",
      "#{?#{==:#{session_name},other},#{pid},0}", "-t", "main"].map bytes)
    (by decide +kernel)

theorem kill_session_releases_pending_wait :
    (match runArgv exclParams baseQInputs qPending none
        (["kill-session", "-t", "main"].map bytes) with
    | .done next => next.state.clients.isEmpty && next.state.sessions.isEmpty
    | _ => false) = true := by
  decide +kernel

theorem kill_window_unattached_mode_with_exiting_client :
    let before := stepWith exclParams exclClientOnOther
      ["set-option", "-t", "other", "destroy-unattached", "on"]
    (match dispatch exclParams before {} (["kill-window", "-t", "other:0"].map bytes) with
    | .step result => result.status == .ok &&
        result.full.state.sessions.map Session.id == [0] && result.full.state.clients.isEmpty
    | _ => false) = true := by
  decide +kernel

theorem excl_kill_window_filters :
    ExclusionWitness "kill-window" "unavailable window filter observations" :=
  direct_of_check exclPair_reach
    (inv := {})
    (argv := ["kill-window", "-a", "-f",
      "#{?#{==:#{window_name},first},#{pid},0}", "-t", "main:1"].map bytes)
    (by decide +kernel)

theorem last_pane_with_bad_saved_layout :
    (match dispatch exclParams exclBadSavedZoom {} (["last-pane", "-t", "@1"].map bytes) with
    | .step _ => true
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem excl_last_window_active :
    ExclusionWitness "last-window" "active target without a session" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["last-window", "-t", "@"].map bytes)
    (by decide +kernel)

theorem excl_link_window_active :
    ExclusionWitness "link-window" "active target without a session" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["link-window", "-s", "@", "-t", "other:1"].map bytes)
    (by decide +kernel)

theorem excl_list_buffers_formats :
    ExclusionWitness "list-buffers" "unavailable listing observations" :=
  direct_of_check exclBuffered_reach
    (inv := {})
    (argv := ["list-buffers", "-F", "#{?#{==:#{buffer_name},sample},#{pid},ok}"].map bytes)
    (by decide +kernel)

theorem excl_list_clients_formats :
    ExclusionWitness "list-clients" "unavailable listing observations" :=
  direct_of_check exclClients_reach
    (inv := { client := some 0 })
    (argv := ["list-clients", "-F", "#{client_pid}"].map bytes)
    (by decide +kernel)

theorem excl_detach_client_retirement_order :
    ExclusionWitness "detach-client" "client retirement order" :=
  queued_of_check qRetiringPair_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["detach-client", "-s", "main"].map bytes)
    (by decide +kernel)

theorem excl_break_pane_retirement_order :
    ExclusionWitness "break-pane" "client retirement order" :=
  queued_of_check qRetiringPair_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["break-pane", "-d", "-s", "main:0.0", "-t", "other:1"].map bytes)
    (by decide +kernel)

theorem excl_join_pane_retirement_order :
    ExclusionWitness "join-pane" "client retirement order" :=
  queued_of_check qRetiringPair_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["join-pane", "-d", "-s", "main:0.0", "-t", "other:0.0"].map bytes)
    (by decide +kernel)

theorem excl_kill_pane_retirement_order :
    ExclusionWitness "kill-pane" "client retirement order" :=
  queued_of_check qRetiringPair_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["kill-pane", "-t", "main:0.0"].map bytes)
    (by decide +kernel)

theorem excl_kill_session_retirement_order :
    ExclusionWitness "kill-session" "client retirement order" :=
  queued_of_check qRetiringPair_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["kill-session", "-t", "main"].map bytes)
    (by decide +kernel)

theorem excl_kill_window_retirement_order :
    ExclusionWitness "kill-window" "client retirement order" :=
  queued_of_check qRetiringPair_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["kill-window", "-t", "main:0"].map bytes)
    (by decide +kernel)

theorem excl_move_pane_retirement_order :
    ExclusionWitness "move-pane" "client retirement order" :=
  queued_of_check qRetiringPair_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["move-pane", "-d", "-s", "main:0.0", "-t", "other:0.0"].map bytes)
    (by decide +kernel)

theorem excl_move_window_retirement_order :
    ExclusionWitness "move-window" "client retirement order" :=
  queued_of_check qRetiringPair_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["move-window", "-d", "-s", "main:0", "-t", "other:1"].map bytes)
    (by decide +kernel)

theorem excl_unlink_window_retirement_order :
    ExclusionWitness "unlink-window" "client retirement order" :=
  queued_of_check qRetiringPair_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["unlink-window", "-k", "-t", "main:0"].map bytes)
    (by decide +kernel)

end Tmuxspec.Server.Exec
