import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem excl_clear_history_H : ExclusionWitness "clear-history" "-H screen hyperlinks" :=
  direct_of_check exclSingle_reach (inv := {})
    (argv := ["clear-history", "-H", "-t", "%0"].map bytes) (by decide +kernel)

theorem excl_respawn_pane_format : ExclusionWitness "respawn-pane" "unsupported directory format" :=
  direct_of_check exclSingle_reach (inv := {})
    (argv := ["respawn-pane", "-k", "-c", "#{pane_pid}", "-t", "%0"].map bytes) (by decide +kernel)

theorem excl_respawn_window_format : ExclusionWitness "respawn-window" "unsupported directory format" :=
  direct_of_check exclSingle_reach (inv := {})
    (argv := ["respawn-window", "-k", "-c", "#{pane_pid}", "-t", "@0"].map bytes) (by decide +kernel)

theorem excl_respawn_window_layout : ExclusionWitness "respawn-window" "zoomed or floating layout with modal pane" :=
  direct_of_check (stepWith_reachable exclSplit_reach ["resize-pane", "-Z", "-t", "%0"]) (inv := {})
    (argv := ["respawn-window", "-k", "-t", "@0"].map bytes) (by decide +kernel)

theorem excl_show_prompt_history_terminal : ExclusionWitness "show-prompt-history" "attached non-control output" :=
  direct_of_check exclTermClient_reach (inv := { client := some 0 })
    (argv := ["show-prompt-history"].map bytes) (by decide +kernel)

theorem excl_suspend_client_signal : ExclusionWitness "suspend-client" "live client signal" :=
  direct_of_check exclClients_reach (inv := { client := some 0 })
    (argv := ["suspend-client"].map bytes) (by decide +kernel)

end Tmuxspec.Server.Exec
