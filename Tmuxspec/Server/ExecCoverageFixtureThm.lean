import Tmuxspec.Server.FixtureCatalogThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def coverageOption (row : Options.Row) : Bool :=
  (["after-rename-session", "default-shell", "default-size", "key-table"].map bytes).contains row.name

def coverageRows : Array Options.Row :=
  #[Options.catalog.rows[58]!, Options.catalog.rows[59]!,
    Options.catalog.rows[66]!, Options.catalog.rows[202]!]

theorem coverageRows_checked :
    Options.catalog.rows.filter coverageOption = coverageRows :=
  catalog_filter_indices Options.catalog.rows coverageOption [58, 59, 66, 202] (by decide +kernel)

def coverageParamsWith (rows : Array Options.Row) : Params :=
  { catalog := { rows, renames := [] }
    keyDefaults := {}
    readBufferFile := fun _ => some (.ok (bytes "data"))
    writeBufferFile := fun _ => some (.ok ()) }

def coverageParams : Params := coverageParamsWith coverageRows

theorem coverageParams_rows :
    coverageParamsWith (Options.catalog.rows.filter coverageOption) = coverageParams :=
  congrArg coverageParamsWith coverageRows_checked

def coverageRootOptions : Options.World :=
  ⟨⟨[]⟩,
    ⟨[⟨bytes "after-rename-session", .array []⟩,
      ⟨bytes "default-shell", .scalar (.string (bytes "/bin/sh"))⟩,
      ⟨bytes "default-size", .scalar (.string (bytes "80x24"))⟩,
      ⟨bytes "key-table", .scalar (.string (bytes "root"))⟩]⟩,
    ⟨[]⟩, [], [], []⟩

private theorem coverageRootOptions_checked :
    Options.initial (conversion coverageParams { global := coverageParams.globalEnvironment })
      coverageParams.catalog coverageParams.startup = coverageRootOptions := by
  decide +kernel

private def seedCoverage (p : Params) (options : Options.World) : Full :=
  let environment : Env.Store := { global := p.globalEnvironment }
  ⟨Access.initializeAcl
      { Server.initial (givenWith p (fun _ => environment) environment) p.startup with
        promptHistory := p.initialPromptHistory
        options := { options with sessions := [], windows := [], panes := [] } } p.serverUid,
    environment, {}, p.keyDefaults⟩

def coverageBoot : Full := seedCoverage coverageParams coverageRootOptions

theorem coverageBoot_checked : initial coverageParams = coverageBoot := by
  have seeded : initial coverageParams = seedCoverage coverageParams
      (Options.initial (conversion coverageParams { global := coverageParams.globalEnvironment })
        coverageParams.catalog coverageParams.startup) := rfl
  rw [seeded, coverageRootOptions_checked]
  rfl

end Tmuxspec.Server.Exec
