import Tmuxspec.Server.KeysDefaults1.Early
import Tmuxspec.Server.KeysDefaults1.Late

namespace Tmuxspec.Server.Keys

open Tmuxspec.Parse

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

theorem defaultChecks1 :
    (List.range' 0 111).all defaultBindingCheck = true := by
  have indices : List.range' 0 111 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] := by decide +kernel
  simp only [indices, List.all_cons, List.all_nil, Bool.true_and,
    defaultCheck0, defaultCheck1, defaultCheck2, defaultCheck3, defaultCheck4,
    defaultCheck5, defaultCheck6, defaultCheck7, defaultCheck8, defaultCheck9,
    defaultCheck10, defaultCheck11, defaultCheck12, defaultCheck13, defaultCheck14,
    defaultCheck15, defaultCheck16, defaultCheck17, defaultCheck18, defaultCheck19,
    defaultCheck20, defaultCheck21, defaultCheck22, defaultCheck23, defaultCheck24,
    defaultCheck25, defaultCheck26, defaultCheck27, defaultCheck28, defaultCheck29,
    defaultCheck30, defaultCheck31, defaultCheck32, defaultCheck33, defaultCheck34,
    defaultCheck35, defaultCheck36, defaultCheck37, defaultCheck38, defaultCheck39,
    defaultCheck40, defaultCheck41, defaultCheck42, defaultCheck43, defaultCheck44,
    defaultCheck45, defaultCheck46, defaultCheck47, defaultCheck48, defaultCheck49,
    defaultCheck50, defaultCheck51, defaultCheck52, defaultCheck53, defaultCheck54,
    defaultCheck55, defaultCheck56, defaultCheck57, defaultCheck58, defaultCheck59,
    defaultCheck60, defaultCheck61, defaultCheck62, defaultCheck63, defaultCheck64,
    defaultCheck65, defaultCheck66, defaultCheck67, defaultCheck68, defaultCheck69,
    defaultCheck70, defaultCheck71, defaultCheck72, defaultCheck73, defaultCheck74,
    defaultCheck75, defaultCheck76, defaultCheck77, defaultCheck78, defaultCheck79,
    defaultCheck80, defaultCheck81, defaultCheck82, defaultCheck83, defaultCheck84,
    defaultCheck85, defaultCheck86, defaultCheck87, defaultCheck88, defaultCheck89,
    defaultCheck90, defaultCheck91, defaultCheck92, defaultCheck93, defaultCheck94,
    defaultCheck95, defaultCheck96, defaultCheck97, defaultCheck98, defaultCheck99,
    defaultCheck100, defaultCheck101, defaultCheck102, defaultCheck103, defaultCheck104,
    defaultCheck105, defaultCheck106, defaultCheck107, defaultCheck108, defaultCheck109,
    defaultCheck110]

end Tmuxspec.Server.Keys
