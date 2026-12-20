import Tmuxspec.Options.KeyThm
import Tmuxspec.Options.KeyNames

namespace Tmuxspec.Options

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem key_ctrl_letter_catalog (b : UInt8) (lo : 97 ≤ b.toNat) (hi : b.toNat ≤ 122) :
    keyFromString keyNames [67, 45, b] = .key (KeyCode.ctrl ||| b.toNat) ∧
    keyToString keyNames (KeyCode.ctrl ||| b.toNat) = .text [67, 45, b] := by
  have checked : ∀ i : Fin 26, KeyConversion.firstName keyNames (97 + i.val) = none := by
    decide +kernel
  have absent := checked ⟨b.toNat - 97, by omega⟩
  change KeyConversion.firstName keyNames (97 + (b.toNat - 97)) = none at absent
  rw [show 97 + (b.toNat - 97) = b.toNat by omega] at absent
  obtain ⟨parsed, printed⟩ := key_ctrl_letter keyNames b lo hi
  exact ⟨parsed, printed.mpr (.inl absent)⟩

end Tmuxspec.Options
