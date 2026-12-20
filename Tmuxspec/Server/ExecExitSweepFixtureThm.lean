import Tmuxspec.Server.ExecExitSweepCases
import Tmuxspec.Server.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def sweepOption (row : Options.Row) : Bool :=
  row.name == bytes "destroy-unattached" || row.name == bytes "detach-on-destroy"

def sweepRows : Array Options.Row :=
  serverDiffRows ++ #[Options.catalog.rows[60]!, Options.catalog.rows[61]!]

def sweepParams : Params := { catalog := { rows := sweepRows, renames := [] } }

private theorem params_checked : params = { catalog := { rows := serverDiffRows, renames := [] } } :=
  (rfl : params = { catalog := { rows := Options.catalog.rows.filter serverDiffOption, renames := [] } }).trans
    (congrArg (fun rows => ({ catalog := { rows, renames := [] } } : Params)) serverDiffRows_checked)

private theorem sweepExtra_checked :
    Options.catalog.rows.filter sweepOption = #[Options.catalog.rows[60]!, Options.catalog.rows[61]!] :=
  catalog_filter_indices Options.catalog.rows sweepOption [60, 61] (by decide +kernel)

private def withSweepRows (p : Params) : Params :=
  { catalog := { rows := p.catalog.rows ++ Options.catalog.rows.filter sweepOption, renames := [] } }

private theorem sweepStart_params : sweepStart.params = sweepParams :=
  (rfl : sweepStart.params = withSweepRows params).trans ((congrArg withSweepRows params_checked).trans
    (congrArg (fun rows => ({ catalog := { rows := serverDiffRows ++ rows, renames := [] } } : Params))
      sweepExtra_checked))

private def envNames : List String :=
  ["DISPLAY", "KRB5CCNAME", "MSYSTEM", "SSH_ASKPASS", "SSH_AUTH_SOCK", "SSH_AGENT_PID",
    "SSH_CONNECTION", "WAYLAND_DISPLAY", "WINDOWID", "XAUTHORITY", "XDG_CURRENT_DESKTOP",
    "XDG_SESSION_DESKTOP", "XDG_SESSION_TYPE"]

def sweepRootOptions : Options.World :=
  ⟨⟨[]⟩, ⟨[
    ⟨bytes "after-new-window", .array []⟩,
    ⟨bytes "default-shell", .scalar (.string (bytes "/bin/sh"))⟩,
    ⟨bytes "default-size", .scalar (.string (bytes "80x24"))⟩,
    ⟨bytes "destroy-unattached", .scalar (.number 0)⟩,
    ⟨bytes "detach-on-destroy", .scalar (.number 1)⟩,
    ⟨bytes "update-environment", .array (envNames.zipIdx.map fun (name, i) =>
      (.index i, .string (bytes name)))⟩]⟩,
    ⟨[⟨bytes "automatic-rename", .scalar (.number 1)⟩,
      ⟨bytes "window-size", .scalar (.number 3)⟩]⟩, [], [], []⟩

private theorem sweepRootOptions_checked :
    Options.initial (conversion sweepParams { global := sweepParams.globalEnvironment })
      sweepParams.catalog sweepParams.startup = sweepRootOptions := by
  decide +kernel

private def sweepInputs : QueueInputs := { build := Queue.Cases.fixtureBuilder, requireCallerDirectory := true }

private def seedSweep (params : Params) (options : Options.World) : Exe :=
  let full := initial params
  { params
    queue := queued { full with state := { full.state with
      options := { options with sessions := [], windows := [], panes := [] } } }
    inputs := sweepInputs }

private theorem seedSweep_eq (p : Params) :
    { boot p with inputs := sweepInputs } =
      seedSweep p (Options.initial (conversion p { global := p.globalEnvironment }) p.catalog p.startup) := rfl

def checkedSweepStart : Exe := seedSweep sweepParams sweepRootOptions

theorem sweepStart_checked : sweepStart = checkedSweepStart := by
  have booted : sweepStart = { boot sweepStart.params with inputs := sweepInputs } := rfl
  rw [sweepStart_params, seedSweep_eq, sweepRootOptions_checked] at booted
  exact booted

theorem sweepPair_checked :
    sweepPair = commands (auditCaller checkedSweepStart) [session "main" "w0", session "spare" "w1"] :=
  congrArg (fun exe => commands (auditCaller exe) [session "main" "w0", session "spare" "w1"]) sweepStart_checked

end Tmuxspec.Server.Exec.ServerDiffCases
