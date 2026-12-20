import Tmuxspec.Parse.Types

namespace Tmuxspec.Server.Exec

theorem bytes_eq_iff (a b : String) : Parse.bytes a = Parse.bytes b ↔ a = b := by
  simp only [Parse.bytes, String.toUTF8_eq_toByteArray, Array.toList_inj]
  constructor
  · intro same
    apply String.toByteArray_inj.mp
    exact ByteArray.ext same
  · intro same
    rw [same]

theorem bytes_beq (a b : String) : (Parse.bytes a == Parse.bytes b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, bytes_eq_iff]

end Tmuxspec.Server.Exec
