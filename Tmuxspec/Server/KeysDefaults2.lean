import Tmuxspec.Server.KeysDefaultsSupport

namespace Tmuxspec.Server.Keys

open Tmuxspec.Parse

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

check_key_default defaultCheck112 112 53 59 "bind -n MouseDown1Pane { select-pane -t=; send -M }"
check_key_default defaultCheck113 113 105 111 "bind -n MouseDrag1Pane { if -F '#{||:#{pane_in_mode},#{mouse_any_flag}}' { send -M } { copy-mode -M } }"
check_key_default defaultCheck114 114 42 48 "bind -n C-MouseDrag1Pane { new-pane -M }"
check_key_default defaultCheck115 115 43 49 "bind -n C-MouseDrag1Empty { new-pane -M }"
check_key_default defaultCheck116 116 43 49 "bind -n M-MouseDrag1Pane { move-pane -M }"
check_key_default defaultCheck117 117 118 124 "bind -n WheelUpPane { if -F '#{||:#{alternate_on},#{pane_in_mode},#{mouse_any_flag}}' { send -M } { copy-mode -e } }"
check_key_default defaultCheck118 118 118 124 "bind -n MouseDown2Pane { select-pane -t=; if -F '#{||:#{pane_in_mode},#{mouse_any_flag}}' { send -M } { paste -p } }"
check_key_default defaultCheck119 119 186 192 "bind -n DoubleClick1Pane { select-pane -t=; if -F '#{||:#{pane_in_mode},#{mouse_any_flag}}' { send -M } { copy-mode -H; send -X select-word; run -d0.3; send -X copy-pipe-and-cancel } }"
check_key_default defaultCheck120 120 186 192 "bind -n TripleClick1Pane { select-pane -t=; if -F '#{||:#{pane_in_mode},#{mouse_any_flag}}' { send -M } { copy-mode -H; send -X select-line; run -d0.3; send -X copy-pipe-and-cancel } }"
check_key_default defaultCheck121 121 46 52 "bind -n MouseDown1Border { select-pane -t= }"
check_key_default defaultCheck122 122 45 51 "bind -n MouseDrag1Border { resize-pane -M }"
check_key_default defaultCheck123 123 45 51 "bind -n M-MouseDrag1Border { move-pane -M }"
check_key_default defaultCheck124 124 48 54 "bind -n MouseDown1Status { switch-client -t= }"
check_key_default defaultCheck125 125 48 54 "bind -n C-MouseDown1Status { swap-window -t@ }"
check_key_default defaultCheck126 126 129 135 "bind -n MouseDown1Control9 { display-menu -t= -xM -yM -O -T 'Kill pane #{pane_index}?' 'Yes' 'y' { kill-pane -t= } 'No' 'n' {}}"
check_key_default defaultCheck127 127 47 53 "bind -n MouseDown1Control8 { resize-pane -Z }"
check_key_default defaultCheck128 128 96 102 "bind -n MouseDown1Control7 { if -Ft= '#{pane_floating_flag}' { join-pane } { break-pane -W } }"
check_key_default defaultCheck129 129 41 47 "bind -n WheelDownStatus { next-window }"
check_key_default defaultCheck130 130 43 49 "bind -n WheelUpStatus { previous-window }"
check_key_default defaultCheck131 131 438 256 "bind -n MouseDown3StatusLeft { run -C \"display-menu -t= -xM -yW -T '#[align=centre]#{session_name}'  #{S/t:#{?#{&&:#{<:#{loop_index},6},#{!:#{session_active}}},'Switch To #[underscore]#{session_name}' '' {switch-client -t=#{session_id}#} ,}} '' 'Renumber' 'N' {move-window -r} 'Rename' 'r' {command-prompt -I '#S' {rename-session -- '%%'}} 'Detach' 'd' {detach-client} '' 'New Session' 's' {new-session} 'New Window' 'w' {new-window}\" }"
check_key_default defaultCheck132 132 440 256 "bind -n M-MouseDown3StatusLeft { run -C \"display-menu -t= -xM -yW -T '#[align=centre]#{session_name}'  #{S/t:#{?#{&&:#{<:#{loop_index},6},#{!:#{session_active}}},'Switch To #[underscore]#{session_name}' '' {switch-client -t=#{session_id}#} ,}} '' 'Renumber' 'N' {move-window -r} 'Rename' 'r' {command-prompt -I '#S' {rename-session -- '%%'}} 'Detach' 'd' {detach-client} '' 'New Session' 's' {new-session} 'New Window' 'w' {new-window}\" }"
check_key_default defaultCheck133 133 556 256 "bind -n MouseDown3Status { display-menu -t= -xW -yW -T '#[align=centre]#{window_index}:#{window_name}'  '#{?#{>:#{session_windows},1},,-}Swap Left' 'l' {swap-window -t:-1} '#{?#{>:#{session_windows},1},,-}Swap Right' 'r' {swap-window -t:+1} '#{?pane_marked_set,,-}Swap Marked' 's' {swap-window} '' 'Kill' 'X' {kill-window} 'Respawn' 'R' {respawn-window -k} '#{?pane_marked,Unmark,Mark}' 'm' {select-pane -m} 'Rename' 'n' {command-prompt -FI \"#W\" {rename-window -t '#{window_id}' -- '%%'}} '' 'New After' 'w' {new-window -a} 'New At End' 'W' {new-window}}"
check_key_default defaultCheck134 134 558 256 "bind -n M-MouseDown3Status { display-menu -t= -xW -yW -T '#[align=centre]#{window_index}:#{window_name}'  '#{?#{>:#{session_windows},1},,-}Swap Left' 'l' {swap-window -t:-1} '#{?#{>:#{session_windows},1},,-}Swap Right' 'r' {swap-window -t:+1} '#{?pane_marked_set,,-}Swap Marked' 's' {swap-window} '' 'Kill' 'X' {kill-window} 'Respawn' 'R' {respawn-window -k} '#{?pane_marked,Unmark,Mark}' 'm' {select-pane -m} 'Rename' 'n' {command-prompt -FI \"#W\" {rename-window -t '#{window_id}' -- '%%'}} '' 'New After' 'w' {new-window -a} 'New At End' 'W' {new-window}}"

theorem defaultChecks2 :
    (List.range' 112 23).all defaultBindingCheck = true := by
  have indices : List.range' 112 23 = [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] := by decide +kernel
  simp only [indices, List.all_cons, List.all_nil, Bool.true_and,
    defaultCheck112, defaultCheck113, defaultCheck114, defaultCheck115, defaultCheck116,
    defaultCheck117, defaultCheck118, defaultCheck119, defaultCheck120, defaultCheck121,
    defaultCheck122, defaultCheck123, defaultCheck124, defaultCheck125, defaultCheck126,
    defaultCheck127, defaultCheck128, defaultCheck129, defaultCheck130, defaultCheck131,
    defaultCheck132, defaultCheck133, defaultCheck134]

end Tmuxspec.Server.Keys
