import Tmuxspec.Server.ExecExamples

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

example : sees [] ["new", "-s", "a", "-n", "A0", "-P"]
    ["a:"] := by decide +kernel

example : sees [] ["new", "-d", "-s", "a", "-n", "A0", "-P", "-F", "#{session_id}:#{window_id}:#{pane_id}"]
    ["$0:@0:%0"] := by decide +kernel

example : sees [["new", "-d", "-s", "1", "-n", "A0"], ["new", "-d", "-n", "B0"]] ["ls", "-F", "#{session_id}:#{session_name}"]
    ["$0:1", "$2:2"] := by decide +kernel

example : sees [["new", "-d", "-s", "", "-n", ""]] ["lsw", "-a", "-F", "#{session_id}:#{session_name}:#{window_name}"]
    ["$0::"] := by decide +kernel

example : sees [["new", "-d", "-s", "a", "-n", "A0", "-x", "65535", "-y", "-"]] ["show", "-v", "-t", "a", "default-size"]
    ["65535x24"] := by decide +kernel

example : sees [["new", "-d", "-s", "a", "-n", "A0", "-x", "65535", "-y", "-"]] (showPane "#{window_width}x#{window_height}")
    ["10000x24"] := by decide +kernel

example : sees [["new", "-d", "-s", "a", "-n", "A0", "-e", "A=one", "-e", "A=two", "-e", "ignored"]] ["showenv", "-t", "a"]
    ["A=two", "-DISPLAY", "-KRB5CCNAME", "-MSYSTEM", "-SSH_AGENT_PID", "-SSH_ASKPASS",
      "-SSH_AUTH_SOCK", "-SSH_CONNECTION", "-WAYLAND_DISPLAY", "-WINDOWID", "-XAUTHORITY",
      "-XDG_CURRENT_DESKTOP", "-XDG_SESSION_DESKTOP", "-XDG_SESSION_TYPE"] := by decide +kernel

example : sees [] ["new", "-d", "-s", "a", "-n", "A0", "-e", "A=one", "-P", "-F", "#{A}"]
    ["one"] := by decide +kernel

example : sees (a ++ [["has", "-t", "a"]]) (windows)
    ["0:A0:1"] := by decide +kernel

example : sees (h ++ [["neww", "-k", "-d", "-t", "a:2", "-n", "N"]]) (windows)
    ["0:A0:0", "2:N:1", "5:A5:0"] := by decide +kernel

example : sees h ["neww", "-d", "-t", "a:", "-n", "N", "-P"]
    ["a:1.0"] := by decide +kernel

example : sees (h ++ [["neww", "-b", "-t", "a:2", "-n", "N"]]) (windows)
    ["0:A0:0", "2:N:1", "3:A2:0", "5:A5:0"] := by decide +kernel

example : sees (h ++ [["neww", "-a", "-t", "a:2", "-n", "N"]]) (windows)
    ["0:A0:0", "2:A2:0", "3:N:1", "5:A5:0"] := by decide +kernel

example : sees (h ++ [["neww", "-a", "-b", "-d", "-t", "a:2", "-n", "N"]]) (windows)
    ["0:A0:0", "2:N:0", "3:A2:1", "5:A5:0"] := by decide +kernel

example : sees (h ++ [["neww", "-S", "-t", "a:1", "-n", "A5"]]) (windows)
    ["0:A0:0", "1:A5:1", "2:A2:0", "5:A5:0"] := by decide +kernel

example : sees (h ++ [["selectw", "-T", "-t", "a:2"]]) (windows)
    ["0:A0:0", "2:A2:0", "5:A5:1"] := by decide +kernel

end Tmuxspec.Server.Exec
