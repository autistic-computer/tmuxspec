import Tmuxspec.Server.ExecExe
import Tmuxspec.Server.QueueThm

namespace Tmuxspec.Server.Exec

def syncFixtureRows : Array Options.Row := #[Options.catalog.rows[55]!, Options.catalog.rows[58]!,
  Options.catalog.rows[59]!, Options.catalog.rows[66]!, Options.catalog.rows[76]!]

def syncFixtureRowsParams : Params :=
  { catalog := { rows := syncFixtureRows, renames := [] }
    keyDefaults := {} }

def syncFixtureRowsBoot : Exe :=
  { boot syncFixtureRowsParams with
    inputs := { (boot syncFixtureRowsParams).inputs with build := Queue.Cases.fixtureBuilder } }

end Tmuxspec.Server.Exec
