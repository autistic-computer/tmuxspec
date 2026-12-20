import Tmuxspec.Server.KeysDefaultsSupport

namespace Tmuxspec.Server.Keys

open Tmuxspec.Parse

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

check_key_default defaultCheck194 194 79 85 "bind -Tcopy-mode M-4 { command-prompt -P -Np'(repeat)' -I4 { send -N '%%' } }"
check_key_default defaultCheck195 195 79 85 "bind -Tcopy-mode M-5 { command-prompt -P -Np'(repeat)' -I5 { send -N '%%' } }"
check_key_default defaultCheck196 196 79 85 "bind -Tcopy-mode M-6 { command-prompt -P -Np'(repeat)' -I6 { send -N '%%' } }"
check_key_default defaultCheck197 197 79 85 "bind -Tcopy-mode M-7 { command-prompt -P -Np'(repeat)' -I7 { send -N '%%' } }"
check_key_default defaultCheck198 198 79 85 "bind -Tcopy-mode M-8 { command-prompt -P -Np'(repeat)' -I8 { send -N '%%' } }"
check_key_default defaultCheck199 199 79 85 "bind -Tcopy-mode M-9 { command-prompt -P -Np'(repeat)' -I9 { send -N '%%' } }"
check_key_default defaultCheck200 200 46 52 "bind -Tcopy-mode M-< { send -X history-top }"
check_key_default defaultCheck201 201 49 55 "bind -Tcopy-mode M-> { send -X history-bottom }"
check_key_default defaultCheck202 202 43 49 "bind -Tcopy-mode M-R { send -X top-line }"
check_key_default defaultCheck203 203 48 54 "bind -Tcopy-mode M-b { send -X previous-word }"
check_key_default defaultCheck204 204 62 68 "bind -Tcopy-mode C-M-b { send -X previous-matching-bracket }"
check_key_default defaultCheck205 205 48 54 "bind -Tcopy-mode M-f { send -X next-word-end }"
check_key_default defaultCheck206 206 58 64 "bind -Tcopy-mode C-M-f { send -X next-matching-bracket }"
check_key_default defaultCheck207 207 54 60 "bind -Tcopy-mode M-m { send -X back-to-indentation }"
check_key_default defaultCheck208 208 46 52 "bind -Tcopy-mode M-r { send -X middle-line }"
check_key_default defaultCheck209 209 42 48 "bind -Tcopy-mode M-v { send -X page-up }"
check_key_default defaultCheck210 210 55 61 "bind -Tcopy-mode M-w { send -X copy-pipe-and-cancel }"
check_key_default defaultCheck211 211 47 53 "bind -Tcopy-mode M-x { send -X jump-to-mark }"
check_key_default defaultCheck212 212 55 61 "bind -Tcopy-mode 'M-{' { send -X previous-paragraph }"
check_key_default defaultCheck213 213 51 57 "bind -Tcopy-mode 'M-}' { send -X next-paragraph }"
check_key_default defaultCheck214 214 47 53 "bind -Tcopy-mode M-Up { send -X halfpage-up }"
check_key_default defaultCheck215 215 51 57 "bind -Tcopy-mode M-Down { send -X halfpage-down }"
check_key_default defaultCheck216 216 45 51 "bind -Tcopy-mode C-Up { send -X scroll-up }"
check_key_default defaultCheck217 217 49 55 "bind -Tcopy-mode C-Down { send -X scroll-down }"
check_key_default defaultCheck218 218 53 59 "bind -Tcopy-mode M-C-Up { send -X previous-prompt }"
check_key_default defaultCheck219 219 51 57 "bind -Tcopy-mode M-C-Down { send -X next-prompt }"
check_key_default defaultCheck220 220 79 85 "bind -Tcopy-mode-vi '#' { send -FX search-backward -- '#{copy_cursor_word}' }"
check_key_default defaultCheck221 221 76 82 "bind -Tcopy-mode-vi * { send -FX search-forward -- '#{copy_cursor_word}' }"
check_key_default defaultCheck222 222 44 50 "bind -Tcopy-mode-vi C-c { send -X cancel }"
check_key_default defaultCheck223 223 51 57 "bind -Tcopy-mode-vi C-d { send -X halfpage-down }"
check_key_default defaultCheck224 224 49 55 "bind -Tcopy-mode-vi C-e { send -X scroll-down }"
check_key_default defaultCheck225 225 45 51 "bind -Tcopy-mode-vi C-b { send -X page-up }"
check_key_default defaultCheck226 226 47 53 "bind -Tcopy-mode-vi C-f { send -X page-down }"
check_key_default defaultCheck227 227 49 55 "bind -Tcopy-mode-vi C-h { send -X cursor-left }"
check_key_default defaultCheck228 228 58 64 "bind -Tcopy-mode-vi C-j { send -X copy-pipe-and-cancel }"
check_key_default defaultCheck229 229 60 66 "bind -Tcopy-mode-vi Enter { send -X copy-pipe-and-cancel }"
check_key_default defaultCheck230 230 49 55 "bind -Tcopy-mode-vi C-u { send -X halfpage-up }"
check_key_default defaultCheck231 231 54 60 "bind -Tcopy-mode-vi C-v { send -X rectangle-toggle }"
check_key_default defaultCheck232 232 47 53 "bind -Tcopy-mode-vi C-y { send -X scroll-up }"
check_key_default defaultCheck233 233 56 62 "bind -Tcopy-mode-vi Escape { send -X clear-selection }"
check_key_default defaultCheck234 234 53 59 "bind -Tcopy-mode-vi C-[ { send -X clear-selection }"
check_key_default defaultCheck235 235 55 61 "bind -Tcopy-mode-vi Space { send -X begin-selection }"
check_key_default defaultCheck236 236 49 55 "bind -Tcopy-mode-vi '$' { send -X end-of-line }"
check_key_default defaultCheck237 237 48 54 "bind -Tcopy-mode-vi , { send -X jump-reverse }"
check_key_default defaultCheck238 238 108 114 "bind -Tcopy-mode-vi / { command-prompt -P -T search -p'(search down)' { send -X search-forward -- '%%' } }"
check_key_default defaultCheck239 239 49 55 "bind -Tcopy-mode-vi 0 { send -X start-of-line }"
check_key_default defaultCheck240 240 80 86 "bind -Tcopy-mode-vi 1 { command-prompt -P -Np'(repeat)' -I1 { send -N '%%' } }"
check_key_default defaultCheck241 241 80 86 "bind -Tcopy-mode-vi 2 { command-prompt -P -Np'(repeat)' -I2 { send -N '%%' } }"
check_key_default defaultCheck242 242 80 86 "bind -Tcopy-mode-vi 3 { command-prompt -P -Np'(repeat)' -I3 { send -N '%%' } }"
check_key_default defaultCheck243 243 80 86 "bind -Tcopy-mode-vi 4 { command-prompt -P -Np'(repeat)' -I4 { send -N '%%' } }"
check_key_default defaultCheck244 244 80 86 "bind -Tcopy-mode-vi 5 { command-prompt -P -Np'(repeat)' -I5 { send -N '%%' } }"
check_key_default defaultCheck245 245 80 86 "bind -Tcopy-mode-vi 6 { command-prompt -P -Np'(repeat)' -I6 { send -N '%%' } }"
check_key_default defaultCheck246 246 80 86 "bind -Tcopy-mode-vi 7 { command-prompt -P -Np'(repeat)' -I7 { send -N '%%' } }"
check_key_default defaultCheck247 247 80 86 "bind -Tcopy-mode-vi 8 { command-prompt -P -Np'(repeat)' -I8 { send -N '%%' } }"
check_key_default defaultCheck248 248 80 86 "bind -Tcopy-mode-vi 9 { command-prompt -P -Np'(repeat)' -I9 { send -N '%%' } }"
check_key_default defaultCheck249 249 91 97 "bind -Tcopy-mode-vi : { command-prompt -P -p'(goto line)' { send -X goto-line -- '%%' } }"
check_key_default defaultCheck250 250 47 53 "bind -Tcopy-mode-vi \\; { send -X jump-again }"

theorem defaultChecks4 :
    (List.range' 194 57).all defaultBindingCheck = true := by
  have indices : List.range' 194 57 = [194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250] := by decide +kernel
  simp only [indices, List.all_cons, List.all_nil, Bool.true_and,
    defaultCheck194, defaultCheck195, defaultCheck196, defaultCheck197, defaultCheck198,
    defaultCheck199, defaultCheck200, defaultCheck201, defaultCheck202, defaultCheck203,
    defaultCheck204, defaultCheck205, defaultCheck206, defaultCheck207, defaultCheck208,
    defaultCheck209, defaultCheck210, defaultCheck211, defaultCheck212, defaultCheck213,
    defaultCheck214, defaultCheck215, defaultCheck216, defaultCheck217, defaultCheck218,
    defaultCheck219, defaultCheck220, defaultCheck221, defaultCheck222, defaultCheck223,
    defaultCheck224, defaultCheck225, defaultCheck226, defaultCheck227, defaultCheck228,
    defaultCheck229, defaultCheck230, defaultCheck231, defaultCheck232, defaultCheck233,
    defaultCheck234, defaultCheck235, defaultCheck236, defaultCheck237, defaultCheck238,
    defaultCheck239, defaultCheck240, defaultCheck241, defaultCheck242, defaultCheck243,
    defaultCheck244, defaultCheck245, defaultCheck246, defaultCheck247, defaultCheck248,
    defaultCheck249, defaultCheck250]

end Tmuxspec.Server.Keys
