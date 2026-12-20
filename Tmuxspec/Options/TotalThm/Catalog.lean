import Tmuxspec.Options.TotalThm.RowNames
import Tmuxspec.Options.Table

namespace Tmuxspec.Options

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem catalog_fixed_names : FixedRowNames catalog := by
  have checked : catalog.rows.toList.all
      (fun row => options_map_name catalog row.name == row.name) = true := by decide +kernel
  intro row member
  simpa using List.all_eq_true.mp checked row member

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem catalog_builtin_names : BuiltinRowNames catalog := by
  have checked : catalog.rows.toList.all (fun row => !isUser row.name) = true := by decide +kernel
  intro row member
  simpa using List.all_eq_true.mp checked row member

end Tmuxspec.Options
