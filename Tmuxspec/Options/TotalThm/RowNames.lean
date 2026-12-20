import Tmuxspec.Options.Commands

namespace Tmuxspec.Options

def FixedRowNames (cat : Catalog) : Prop :=
  ∀ row ∈ cat.rows.toList, options_map_name cat row.name = row.name

def BuiltinRowNames (cat : Catalog) : Prop :=
  ∀ row ∈ cat.rows.toList, isUser row.name = false

end Tmuxspec.Options
