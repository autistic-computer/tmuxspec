import Tmuxspec.Options.Table
import Tmuxspec.Options.ColourNames
import Tmuxspec.Options.KeyNames

namespace Tmuxspec.Options

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def types : List OptType :=
  [.string, .number, .key, .colour, .flag, .choice, .command]

private def scopeMask (row : Row) : Nat :=
  row.server.toNat + 2 * row.session.toNat + 4 * row.window.toNat + 8 * row.pane.toNat

private def flagMask (row : Row) : Nat :=
  row.isArray.toNat + 2 * row.isHook.toNat + 4 * row.isStyle.toNat + 8 * row.isColour.toNat

private def namesDistinct : List Bytes → Bool
  | [] => true
  | name :: rest => !rest.contains name && namesDistinct rest

private theorem namesDistinct_iff (names : List Bytes) :
    namesDistinct names = true ↔ names.Nodup := by
  induction names with
  | nil => simp [namesDistinct]
  | cons name rest ih => simp [namesDistinct, List.nodup_cons, ih]

theorem catalogRowCount : catalog.rows.size = 272 := by decide

theorem catalogRenameCount : catalog.renames.length = 7 := by decide

theorem catalogTypeCounts :
    types.map (fun type => catalog.rows.toList.countP (·.type == type)) =
      [101, 21, 3, 3, 20, 34, 90] := by decide

theorem catalogScopeCounts :
    [1, 2, 4, 12].map (fun mask => catalog.rows.toList.countP (fun row => scopeMask row == mask)) =
      [47, 114, 70, 41] := by decide

theorem catalogTypeScopeCounts :
    types.map (fun type => [1, 2, 4, 12].map (fun mask =>
      catalog.rows.toList.countP (fun row => row.type == type && scopeMask row == mask))) =
      [[29, 19, 42, 11], [6, 10, 5, 0], [1, 2, 0, 0], [0, 2, 0, 1],
       [5, 4, 6, 5], [5, 15, 9, 5], [1, 62, 8, 19]] := by decide

theorem catalogFlagCounts :
    [Row.isArray, Row.isHook, Row.isStyle, Row.isColour].map
      (fun flag => catalog.rows.toList.countP flag) = [97, 89, 38, 26] := by decide

theorem catalogFlagMaskCounts :
    [0, 1, 3, 4, 8].map (fun mask => catalog.rows.toList.countP (fun row => flagMask row == mask)) =
      [111, 8, 89, 38, 26] := by decide

theorem catalogNamesDistinct : (catalog.rows.toList.map Row.name).Nodup :=
  (namesDistinct_iff _).mp (by decide +kernel)

theorem catalogChoiceDefaults :
    (catalog.rows.toList.filter (·.type == .choice)).all (fun row =>
      !row.choices.isEmpty && decide (0 ≤ row.defaultNum ∧ row.defaultNum < row.choices.length)) =
      true := by decide

theorem catalogNumberDefaults :
    (catalog.rows.toList.filter (·.type == .number)).all (fun row =>
      decide (row.minimum ≤ row.maximum ∧
        (row.minimum : Int) ≤ row.defaultNum ∧ row.defaultNum ≤ (row.maximum : Int))) =
      true := by decide

theorem colourNameCount : colourNames.length = 578 := by decide

theorem keyNameCount : keyNames.length = 1379 := by decide

end Tmuxspec.Options
