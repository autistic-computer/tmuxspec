import Tmuxspec.Server.KeysDefaultsSupport

namespace Tmuxspec.Server.Keys

open Tmuxspec.Parse

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

check_key_default defaultCheck137 137 173 179 "bind -n MouseDown3Empty { display-menu -t= -xM -yM -T '#[align=centre]#{window_index}:#{window_name}'  'New Pane' 'p' {new-pane; join-pane} 'New Window' 'w' {new-window} }"
check_key_default defaultCheck138 138 175 181 "bind -n M-MouseDown3Empty { display-menu -t= -xM -yM -T '#[align=centre]#{window_index}:#{window_name}'  'New Pane' 'p' {new-pane; join-pane} 'New Window' 'w' {new-window} }"
check_key_default defaultCheck139 139 97 103 "bind -n MouseDown1ScrollbarUp { if -Ft= '#{pane_in_mode}' { send -X page-up } {copy-mode -u } }"
check_key_default defaultCheck140 140 101 107 "bind -n MouseDown1ScrollbarDown { if -Ft= '#{pane_in_mode}' { send -X page-down } {copy-mode -d } }"
check_key_default defaultCheck141 141 110 116 "bind -n MouseDrag1ScrollbarSlider { if -Ft= '#{pane_in_mode}' { send -X scroll-to-mouse } { copy-mode -S } }"
check_key_default defaultCheck142 142 54 60 "bind -Tcopy-mode C-Space { send -X begin-selection }"
check_key_default defaultCheck143 143 48 54 "bind -Tcopy-mode C-a { send -X start-of-line }"
check_key_default defaultCheck144 144 41 47 "bind -Tcopy-mode C-c { send -X cancel }"
check_key_default defaultCheck145 145 46 52 "bind -Tcopy-mode C-e { send -X end-of-line }"
check_key_default defaultCheck146 146 47 53 "bind -Tcopy-mode C-f { send -X cursor-right }"
check_key_default defaultCheck147 147 46 52 "bind -Tcopy-mode C-b { send -X cursor-left }"
check_key_default defaultCheck148 148 50 56 "bind -Tcopy-mode C-g { send -X clear-selection }"
check_key_default defaultCheck149 149 67 73 "bind -Tcopy-mode C-k { send -X copy-pipe-end-of-line-and-cancel }"
check_key_default defaultCheck150 150 54 60 "bind -Tcopy-mode C-l { send -X recentre-top-bottom }"
check_key_default defaultCheck151 151 59 65 "bind -Tcopy-mode M-l { send -X cursor-centre-horizontal }"
check_key_default defaultCheck152 152 46 52 "bind -Tcopy-mode C-n { send -X cursor-down }"
check_key_default defaultCheck153 153 44 50 "bind -Tcopy-mode C-p { send -X cursor-up }"
check_key_default defaultCheck154 154 145 151 "bind -Tcopy-mode C-r { command-prompt -P -T search -ip'(search up)' -I'#{pane_search_string}' { send -X search-backward-incremental -- '%%' } }"
check_key_default defaultCheck155 155 146 152 "bind -Tcopy-mode C-s { command-prompt -P -T search -ip'(search down)' -I'#{pane_search_string}' { send -X search-forward-incremental -- '%%' } }"
check_key_default defaultCheck156 156 44 50 "bind -Tcopy-mode C-v { send -X page-down }"
check_key_default defaultCheck157 157 55 61 "bind -Tcopy-mode C-w { send -X copy-pipe-and-cancel }"
check_key_default defaultCheck158 158 44 50 "bind -Tcopy-mode Escape { send -X cancel }"
check_key_default defaultCheck159 159 41 47 "bind -Tcopy-mode C-[ { send -X cancel }"
check_key_default defaultCheck160 160 46 52 "bind -Tcopy-mode Space { send -X page-down }"
check_key_default defaultCheck161 161 45 51 "bind -Tcopy-mode , { send -X jump-reverse }"
check_key_default defaultCheck162 162 44 50 "bind -Tcopy-mode \\; { send -X jump-again }"
check_key_default defaultCheck163 163 97 103 "bind -Tcopy-mode F { command-prompt -P -1p'(jump backward)' { send -X jump-backward -- '%%' } }"
check_key_default defaultCheck164 164 52 58 "bind -Tcopy-mode L { send -X line-numbers-toggle }"
check_key_default defaultCheck165 165 47 53 "bind -Tcopy-mode N { send -X search-reverse }"
check_key_default defaultCheck166 166 48 54 "bind -Tcopy-mode P { send -X toggle-position }"
check_key_default defaultCheck167 167 49 55 "bind -Tcopy-mode R { send -X rectangle-toggle }"
check_key_default defaultCheck168 168 103 109 "bind -Tcopy-mode T { command-prompt -P -1p'(jump to backward)' { send -X jump-to-backward -- '%%' } }"
check_key_default defaultCheck169 169 41 47 "bind -Tcopy-mode X { send -X set-mark }"
check_key_default defaultCheck170 170 95 101 "bind -Tcopy-mode f { command-prompt -P -1p'(jump forward)' { send -X jump-forward -- '%%' } }"
check_key_default defaultCheck171 171 88 94 "bind -Tcopy-mode g { command-prompt -P -p'(goto line)' { send -X goto-line -- '%%' } }"
check_key_default defaultCheck172 172 45 51 "bind -Tcopy-mode n { send -X search-again }"
check_key_default defaultCheck173 173 39 45 "bind -Tcopy-mode q { send -X cancel }"
check_key_default defaultCheck174 174 44 50 "bind -Tcopy-mode r { send -X refresh-now }"
check_key_default defaultCheck175 175 101 107 "bind -Tcopy-mode t { command-prompt -P -1p'(jump to forward)' { send -X jump-to-forward -- '%%' } }"
check_key_default defaultCheck176 176 49 55 "bind -Tcopy-mode Home { send -X start-of-line }"
check_key_default defaultCheck177 177 46 52 "bind -Tcopy-mode End { send -X end-of-line }"
check_key_default defaultCheck178 178 45 51 "bind -Tcopy-mode MouseDown1Pane select-pane"
check_key_default defaultCheck179 179 74 80 "bind -Tcopy-mode MouseDrag1Pane { select-pane; send -X begin-selection }"
check_key_default defaultCheck180 180 69 75 "bind -Tcopy-mode MouseDragEnd1Pane { send -X copy-pipe-and-cancel }"
check_key_default defaultCheck181 181 69 75 "bind -Tcopy-mode WheelUpPane { select-pane; send -N5 -X scroll-up }"
check_key_default defaultCheck182 182 73 79 "bind -Tcopy-mode WheelDownPane { select-pane; send -N5 -X scroll-down }"
check_key_default defaultCheck183 183 113 119 "bind -Tcopy-mode DoubleClick1Pane { select-pane; send -X select-word; run -d0.3; send -X copy-pipe-and-cancel }"
check_key_default defaultCheck184 184 113 119 "bind -Tcopy-mode TripleClick1Pane { select-pane; send -X select-line; run -d0.3; send -X copy-pipe-and-cancel }"
check_key_default defaultCheck185 185 46 52 "bind -Tcopy-mode NPage { send -X page-down }"
check_key_default defaultCheck186 186 44 50 "bind -Tcopy-mode PPage { send -X page-up }"
check_key_default defaultCheck187 187 43 49 "bind -Tcopy-mode Up { send -X cursor-up }"
check_key_default defaultCheck188 188 47 53 "bind -Tcopy-mode Down { send -X cursor-down }"
check_key_default defaultCheck189 189 47 53 "bind -Tcopy-mode Left { send -X cursor-left }"
check_key_default defaultCheck190 190 49 55 "bind -Tcopy-mode Right { send -X cursor-right }"
check_key_default defaultCheck191 191 79 85 "bind -Tcopy-mode M-1 { command-prompt -P -Np'(repeat)' -I1 { send -N '%%' } }"
check_key_default defaultCheck192 192 79 85 "bind -Tcopy-mode M-2 { command-prompt -P -Np'(repeat)' -I2 { send -N '%%' } }"
check_key_default defaultCheck193 193 79 85 "bind -Tcopy-mode M-3 { command-prompt -P -Np'(repeat)' -I3 { send -N '%%' } }"

theorem defaultChecks3 :
    (List.range' 137 57).all defaultBindingCheck = true := by
  have indices : List.range' 137 57 = [137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193] := by decide +kernel
  simp only [indices, List.all_cons, List.all_nil, Bool.true_and,
    defaultCheck137, defaultCheck138, defaultCheck139, defaultCheck140, defaultCheck141,
    defaultCheck142, defaultCheck143, defaultCheck144, defaultCheck145, defaultCheck146,
    defaultCheck147, defaultCheck148, defaultCheck149, defaultCheck150, defaultCheck151,
    defaultCheck152, defaultCheck153, defaultCheck154, defaultCheck155, defaultCheck156,
    defaultCheck157, defaultCheck158, defaultCheck159, defaultCheck160, defaultCheck161,
    defaultCheck162, defaultCheck163, defaultCheck164, defaultCheck165, defaultCheck166,
    defaultCheck167, defaultCheck168, defaultCheck169, defaultCheck170, defaultCheck171,
    defaultCheck172, defaultCheck173, defaultCheck174, defaultCheck175, defaultCheck176,
    defaultCheck177, defaultCheck178, defaultCheck179, defaultCheck180, defaultCheck181,
    defaultCheck182, defaultCheck183, defaultCheck184, defaultCheck185, defaultCheck186,
    defaultCheck187, defaultCheck188, defaultCheck189, defaultCheck190, defaultCheck191,
    defaultCheck192, defaultCheck193]

end Tmuxspec.Server.Keys
