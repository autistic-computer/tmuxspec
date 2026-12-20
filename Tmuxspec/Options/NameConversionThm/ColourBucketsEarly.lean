import Tmuxspec.Options.NameConversionThm.ColourLabels

namespace Tmuxspec.Options

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem colour_buckets_a_m : ∀ i : Fin 13,
    (foldedColourLabels.filter (fun name => name.head? == some (UInt8.ofNat (97 + i.val)))).Nodup := by
  decide +kernel

end Tmuxspec.Options
