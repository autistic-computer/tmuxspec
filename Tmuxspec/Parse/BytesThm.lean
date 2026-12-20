import Tmuxspec.Parse.Types

namespace Tmuxspec.Parse

unseal bytes in
theorem bytes_eq_utf8_array (s : String) : bytes s = s.toByteArray.data.toList := rfl

end Tmuxspec.Parse
