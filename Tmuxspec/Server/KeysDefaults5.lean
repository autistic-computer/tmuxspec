import Tmuxspec.Server.KeysDefaultsSupport

namespace Tmuxspec.Server.Keys

open Tmuxspec.Parse

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

check_key_default defaultCheck251 251 107 113 "bind -Tcopy-mode-vi ? { command-prompt -P -T search -p'(search up)' { send -X search-backward -- '%%' } }"
check_key_default defaultCheck252 252 63 69 "bind -Tcopy-mode-vi A { send -X append-selection-and-cancel }"
check_key_default defaultCheck253 253 50 56 "bind -Tcopy-mode-vi B { send -X previous-space }"
check_key_default defaultCheck254 254 68 74 "bind -Tcopy-mode-vi D { send -X copy-pipe-end-of-line-and-cancel }"
check_key_default defaultCheck255 255 50 56 "bind -Tcopy-mode-vi E { send -X next-space-end }"
check_key_default defaultCheck256 256 100 106 "bind -Tcopy-mode-vi F { command-prompt -P -1p'(jump backward)' { send -X jump-backward -- '%%' } }"
check_key_default defaultCheck257 257 50 56 "bind -Tcopy-mode-vi G { send -X history-bottom }"
check_key_default defaultCheck258 258 44 50 "bind -Tcopy-mode-vi H { send -X top-line }"
check_key_default defaultCheck259 259 47 53 "bind -Tcopy-mode-vi J { send -X scroll-down }"
check_key_default defaultCheck260 260 45 51 "bind -Tcopy-mode-vi K { send -X scroll-up }"
check_key_default defaultCheck261 261 47 53 "bind -Tcopy-mode-vi L { send -X bottom-line }"
check_key_default defaultCheck262 262 47 53 "bind -Tcopy-mode-vi M { send -X middle-line }"
check_key_default defaultCheck263 263 50 56 "bind -Tcopy-mode-vi N { send -X search-reverse }"
check_key_default defaultCheck264 264 51 57 "bind -Tcopy-mode-vi P { send -X toggle-position }"
check_key_default defaultCheck265 265 106 112 "bind -Tcopy-mode-vi T { command-prompt -P -1p'(jump to backward)' { send -X jump-to-backward -- '%%' } }"
check_key_default defaultCheck266 266 47 53 "bind -Tcopy-mode-vi V { send -X select-line }"
check_key_default defaultCheck267 267 46 52 "bind -Tcopy-mode-vi W { send -X next-space }"
check_key_default defaultCheck268 268 44 50 "bind -Tcopy-mode-vi X { send -X set-mark }"
check_key_default defaultCheck269 269 55 61 "bind -Tcopy-mode-vi ^ { send -X back-to-indentation }"
check_key_default defaultCheck270 270 49 55 "bind -Tcopy-mode-vi b { send -X previous-word }"
check_key_default defaultCheck271 271 49 55 "bind -Tcopy-mode-vi e { send -X next-word-end }"
check_key_default defaultCheck272 272 98 104 "bind -Tcopy-mode-vi f { command-prompt -P -1p'(jump forward)' { send -X jump-forward -- '%%' } }"
check_key_default defaultCheck273 273 47 53 "bind -Tcopy-mode-vi g { send -X history-top }"
check_key_default defaultCheck274 274 47 53 "bind -Tcopy-mode-vi h { send -X cursor-left }"
check_key_default defaultCheck275 275 47 53 "bind -Tcopy-mode-vi j { send -X cursor-down }"
check_key_default defaultCheck276 276 45 51 "bind -Tcopy-mode-vi k { send -X cursor-up }"
check_key_default defaultCheck277 277 49 55 "bind -Tcopy-mode-vi z { send -X scroll-middle }"
check_key_default defaultCheck278 278 48 54 "bind -Tcopy-mode-vi l { send -X cursor-right }"
check_key_default defaultCheck279 279 48 54 "bind -Tcopy-mode-vi n { send -X search-again }"
check_key_default defaultCheck280 280 45 51 "bind -Tcopy-mode-vi o { send -X other-end }"
check_key_default defaultCheck281 281 42 48 "bind -Tcopy-mode-vi q { send -X cancel }"
check_key_default defaultCheck282 282 47 53 "bind -Tcopy-mode-vi r { send -X refresh-now }"
check_key_default defaultCheck283 283 104 110 "bind -Tcopy-mode-vi t { command-prompt -P -1p'(jump to forward)' { send -X jump-to-forward -- '%%' } }"
check_key_default defaultCheck284 284 52 58 "bind -Tcopy-mode-vi v { send -X rectangle-toggle }"
check_key_default defaultCheck285 285 45 51 "bind -Tcopy-mode-vi w { send -X next-word }"
check_key_default defaultCheck286 286 56 62 "bind -Tcopy-mode-vi '{' { send -X previous-paragraph }"
check_key_default defaultCheck287 287 52 58 "bind -Tcopy-mode-vi '}' { send -X next-paragraph }"
check_key_default defaultCheck288 288 57 63 "bind -Tcopy-mode-vi % { send -X next-matching-bracket }"
check_key_default defaultCheck289 289 52 58 "bind -Tcopy-mode-vi Home { send -X start-of-line }"
check_key_default defaultCheck290 290 49 55 "bind -Tcopy-mode-vi End { send -X end-of-line }"
check_key_default defaultCheck291 291 52 58 "bind -Tcopy-mode-vi MouseDown1Pane { select-pane }"
check_key_default defaultCheck292 292 77 83 "bind -Tcopy-mode-vi MouseDrag1Pane { select-pane; send -X begin-selection }"
check_key_default defaultCheck293 293 72 78 "bind -Tcopy-mode-vi MouseDragEnd1Pane { send -X copy-pipe-and-cancel }"
check_key_default defaultCheck294 294 72 78 "bind -Tcopy-mode-vi WheelUpPane { select-pane; send -N5 -X scroll-up }"
check_key_default defaultCheck295 295 76 82 "bind -Tcopy-mode-vi WheelDownPane { select-pane; send -N5 -X scroll-down }"
check_key_default defaultCheck296 296 116 122 "bind -Tcopy-mode-vi DoubleClick1Pane { select-pane; send -X select-word; run -d0.3; send -X copy-pipe-and-cancel }"
check_key_default defaultCheck297 297 116 122 "bind -Tcopy-mode-vi TripleClick1Pane { select-pane; send -X select-line; run -d0.3; send -X copy-pipe-and-cancel }"
check_key_default defaultCheck298 298 52 58 "bind -Tcopy-mode-vi BSpace { send -X cursor-left }"
check_key_default defaultCheck299 299 49 55 "bind -Tcopy-mode-vi NPage { send -X page-down }"
check_key_default defaultCheck300 300 47 53 "bind -Tcopy-mode-vi PPage { send -X page-up }"
check_key_default defaultCheck301 301 46 52 "bind -Tcopy-mode-vi Up { send -X cursor-up }"
check_key_default defaultCheck302 302 50 56 "bind -Tcopy-mode-vi Down { send -X cursor-down }"
check_key_default defaultCheck303 303 50 56 "bind -Tcopy-mode-vi Left { send -X cursor-left }"
check_key_default defaultCheck304 304 52 58 "bind -Tcopy-mode-vi Right { send -X cursor-right }"
check_key_default defaultCheck305 305 50 56 "bind -Tcopy-mode-vi M-x { send -X jump-to-mark }"
check_key_default defaultCheck306 306 48 54 "bind -Tcopy-mode-vi C-Up { send -X scroll-up }"
check_key_default defaultCheck307 307 52 58 "bind -Tcopy-mode-vi C-Down { send -X scroll-down }"

theorem defaultChecks5 :
    (List.range' 251 57).all defaultBindingCheck = true := by
  have indices : List.range' 251 57 = [251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307] := by decide +kernel
  simp only [indices, List.all_cons, List.all_nil, Bool.true_and,
    defaultCheck251, defaultCheck252, defaultCheck253, defaultCheck254, defaultCheck255,
    defaultCheck256, defaultCheck257, defaultCheck258, defaultCheck259, defaultCheck260,
    defaultCheck261, defaultCheck262, defaultCheck263, defaultCheck264, defaultCheck265,
    defaultCheck266, defaultCheck267, defaultCheck268, defaultCheck269, defaultCheck270,
    defaultCheck271, defaultCheck272, defaultCheck273, defaultCheck274, defaultCheck275,
    defaultCheck276, defaultCheck277, defaultCheck278, defaultCheck279, defaultCheck280,
    defaultCheck281, defaultCheck282, defaultCheck283, defaultCheck284, defaultCheck285,
    defaultCheck286, defaultCheck287, defaultCheck288, defaultCheck289, defaultCheck290,
    defaultCheck291, defaultCheck292, defaultCheck293, defaultCheck294, defaultCheck295,
    defaultCheck296, defaultCheck297, defaultCheck298, defaultCheck299, defaultCheck300,
    defaultCheck301, defaultCheck302, defaultCheck303, defaultCheck304, defaultCheck305,
    defaultCheck306, defaultCheck307]

end Tmuxspec.Server.Keys
