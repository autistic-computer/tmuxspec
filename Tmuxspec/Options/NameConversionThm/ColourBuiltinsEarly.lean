import Tmuxspec.Options.NameConversionThm.ColourLabels

namespace Tmuxspec.Options

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem colour_read_builtin_take :
    (colourNames.take 330).all colourBuiltinAgreement = true := by
  decide +kernel

end Tmuxspec.Options
