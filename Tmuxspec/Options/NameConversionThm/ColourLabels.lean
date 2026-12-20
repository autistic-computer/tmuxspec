import Tmuxspec.Options.ColourThm
import Tmuxspec.Options.ColourNames

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)

def foldedColourLabels : List Bytes := colourNames.map (fun p => p.1.map Colour.asciiLower)

def colourNameShadows : List (Bytes × Int) :=
  [("black", 0), ("red", 1), ("green", 2), ("yellow", 3),
   ("blue", 4), ("magenta", 5), ("cyan", 6), ("white", 7)].map (fun (n, i) => (bytes n, i))

def catalogColourValue (name : Bytes) (rgb : Nat) : Int :=
  ((colourNameShadows.find? (·.1 == name)).map Prod.snd).getD (Colour.rgbFlag + Int.ofNat rgb)

def colourBuiltinAgreement (row : Bytes × Nat) : Bool :=
  (Colour.readBuiltin row.1 == ((colourNameShadows.find? (·.1 == row.1)).map (some ∘ Prod.snd))) &&
    (Colour.stripPrefix (bytes "grey") row.1).isNone &&
    (Colour.stripPrefix (bytes "gray") row.1).isNone

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem colour_labels_lower_heads : foldedColourLabels.all (fun name =>
    name.head?.any (fun b => decide (97 ≤ b.toNat ∧ b.toNat ≤ 122))) = true := by
  decide +kernel

end Tmuxspec.Options
