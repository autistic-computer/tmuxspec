import Tmuxspec.Server.ExecGroupsSyncThm
import Tmuxspec.Server.ExecSyncFixtureRows

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private def syncFixtureKeep (row : Options.Row) : Bool :=
  (["base-index", "default-shell", "default-size", "key-table", "renumber-windows"].map bytes).contains row.name

theorem syncFixtureParams_eq : syncFixtureParams = syncFixtureRowsParams := by
  have first : (Options.catalog.rows.toList.take 68).filter syncFixtureKeep =
      [Options.catalog.rows[55]!, Options.catalog.rows[58]!, Options.catalog.rows[59]!,
        Options.catalog.rows[66]!] := by decide +kernel
  have second : ((Options.catalog.rows.toList.drop 68).take 68).filter syncFixtureKeep =
      [Options.catalog.rows[76]!] := by decide +kernel
  have third : (((Options.catalog.rows.toList.drop 68).drop 68).take 68).filter syncFixtureKeep = [] := by
    decide +kernel
  have fourth : (((Options.catalog.rows.toList.drop 68).drop 68).drop 68).filter syncFixtureKeep = [] := by
    decide +kernel
  have rows : Options.catalog.rows.filter syncFixtureKeep = syncFixtureRows := by
    apply Array.toList_inj.mp
    rw [Array.toList_filter, ← List.take_append_drop 68 Options.catalog.rows.toList, List.filter_append, first,
      ← List.take_append_drop 68 (Options.catalog.rows.toList.drop 68), List.filter_append, second,
      ← List.take_append_drop 68 ((Options.catalog.rows.toList.drop 68).drop 68), List.filter_append, third,
      fourth]
    rfl
  unfold syncFixtureParams syncFixtureRowsParams
  dsimp only
  show ({ catalog := { rows := Options.catalog.rows.filter syncFixtureKeep, renames := [] }, keyDefaults := {} } :
    Params) = _
  rw [rows]

theorem syncFixtureBoot_eq : syncFixtureBoot = syncFixtureRowsBoot := by
  unfold syncFixtureBoot syncFixtureRowsBoot
  rw [syncFixtureParams_eq]

end Tmuxspec.Server.Exec
