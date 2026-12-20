import Tmuxspec.Server.FixtureCatalogThm
import Tmuxspec.Server.ExecExe
import Tmuxspec.Server.QueueThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def diffParams : Params := { catalog := { rows := serverDiffRows, renames := [] } }

private def envNames : List String :=
  ["DISPLAY", "KRB5CCNAME", "MSYSTEM", "SSH_ASKPASS", "SSH_AUTH_SOCK", "SSH_AGENT_PID",
    "SSH_CONNECTION", "WAYLAND_DISPLAY", "WINDOWID", "XAUTHORITY", "XDG_CURRENT_DESKTOP",
    "XDG_SESSION_DESKTOP", "XDG_SESSION_TYPE"]

private def diffRootOptions : Options.World :=
  ⟨⟨[]⟩, ⟨[
    ⟨bytes "after-new-window", .array []⟩,
    ⟨bytes "default-shell", .scalar (.string (bytes "/bin/sh"))⟩,
    ⟨bytes "default-size", .scalar (.string (bytes "80x24"))⟩,
    ⟨bytes "update-environment", .array (envNames.zipIdx.map fun (name, i) =>
      (.index i, .string (bytes name)))⟩]⟩,
    ⟨[⟨bytes "automatic-rename", .scalar (.number 1)⟩,
      ⟨bytes "window-size", .scalar (.number 3)⟩]⟩, [], [], []⟩

private theorem diffRootOptions_checked :
    Options.initial (conversion diffParams { global := diffParams.globalEnvironment })
      diffParams.catalog diffParams.startup = diffRootOptions := by
  decide +kernel

private def seedDiffBoot (params : Params) (options : Options.World) : Exe :=
  let full := initial params
  { params
    queue := queued { full with state := { full.state with
      options := { options with sessions := [], windows := [], panes := [] } } }
    inputs := { build := Queue.Cases.fixtureBuilder } }

private theorem seedDiffBoot_eq (p : Params) :
    { boot p with inputs := { build := Queue.Cases.fixtureBuilder } } =
      seedDiffBoot p (Options.initial (conversion p { global := p.globalEnvironment }) p.catalog p.startup) := rfl

def checkedServerDiffBoot : Exe := seedDiffBoot diffParams diffRootOptions

theorem boot_eq_checkedServerDiff {p : Params}
    (checked : p = { catalog := { rows := serverDiffRows, renames := [] } }) :
    { boot p with inputs := { build := Queue.Cases.fixtureBuilder } } = checkedServerDiffBoot := by
  subst p
  exact (seedDiffBoot_eq diffParams).trans (congrArg (seedDiffBoot diffParams) diffRootOptions_checked)

theorem serverDiffBoot_checked :
    { boot { catalog := { rows := Options.catalog.rows.filter serverDiffOption, renames := [] } } with
      inputs := { build := Queue.Cases.fixtureBuilder } } = checkedServerDiffBoot :=
  boot_eq_checkedServerDiff
    (congrArg (fun rows => ({ catalog := { rows, renames := [] } } : Params)) serverDiffRows_checked)

end Tmuxspec.Server.Exec
