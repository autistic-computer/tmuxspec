import Tmuxspec.Server.ExecAuditCases

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384

def sweepStart : Exe :=
  let rows := Options.catalog.rows.filter fun row =>
    row.name == bytes "destroy-unattached" || row.name == bytes "detach-on-destroy"
  let params := { auditStart.params with catalog := { auditStart.params.catalog with
    rows := auditStart.params.catalog.rows ++ rows } }
  { auditStart with params, queue := queued (initial params) }

def sweepPair : Exe :=
  commands (auditCaller sweepStart) [session "main" "w0", session "spare" "w1"]

end Tmuxspec.Server.Exec.ServerDiffCases
