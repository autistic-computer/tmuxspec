import Tmuxspec.Server.ExecSessionFirstCases

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

example : sees (h ++ [["selectw", "-t", "a:5"], ["next", "-t", "a"]]) (windows)
    ["0:A0:1", "2:A2:0", "5:A5:0"] := by decide +kernel

example : sees (h ++ [["selectw", "-t", "a:0"], ["prev", "-t", "a"]]) (windows)
    ["0:A0:0", "2:A2:0", "5:A5:1"] := by decide +kernel

example : sees (h ++ [["killw", "-t", "a:2"]]) (windows)
    ["0:A0:0", "5:A5:1"] := by decide +kernel

example : sees (h ++ [["killw", "-a", "-t", "a:0"]]) (windows)
    ["0:A0:1"] := by decide +kernel

example : sees (d ++ [["killw", "-a", "-t", "a:0"]]) ["ls", "-F", "#{session_name}"]
    [] := by decide +kernel

example : sees (a ++ [["unlinkw", "-k", "-t", "a:0"]]) ["ls", "-F", "#{session_name}"]
    [] := by decide +kernel

example : sees (d ++ [["unlinkw", "-t", "a:0"]]) (windows)
    ["3:A0:0", "5:A5:1"] := by decide +kernel

example : sees (j ++ [["linkw", "-d", "-k", "-s", "a:2", "-t", "b:0"]]) (windows "b")
    ["0:A2:1"] := by decide +kernel

example : sees (h ++ [["movew", "-s", "a:2", "-t", "a:4"]]) (windows)
    ["0:A0:0", "4:A2:1", "5:A5:0"] := by decide +kernel

example : sees (a ++ [["linkw", "-b", "-s", "a:0", "-t", "a:0"]]) (windows)
    ["0:A0:1", "1:A0:0"] := by decide +kernel

example : sees (ab ++ [["movew", "-d", "-s", "a:0", "-t", "b:4"]]) (windows "b")
    ["0:B0:1", "4:A0:0"] := by decide +kernel

example : sees (j ++ [["linkw", "-s", "a:2", "-t", "b:4"], ["renamew", "-t", "b:4", "N"]]) (windows)
    ["0:A0:0", "2:N:1", "5:A5:0"] := by decide +kernel

example : sees (h ++ [["swapw", "-d", "-s", "a:0", "-t", "a:5"]]) (windows)
    ["0:A5:0", "2:A2:0", "5:A0:1"] := by decide +kernel

example : sees (h ++ [["set", "-t", "a", "base-index", "4"], ["movew", "-r", "-t", "a"]]) (windows)
    ["4:A0:0", "5:A2:1", "6:A5:0"] := by decide +kernel

example : sees (h ++ [["set", "-t", "a", "base-index", "4"], ["set", "-t", "a", "renumber-windows", "on"], ["killw", "-t", "a:2"]]) (windows)
    ["4:A0:0", "5:A5:1"] := by decide +kernel

example : sees ab ["ls", "-r", "-F", "#{line}:#{session_name}"]
    ["0:a", "1:b"] := by decide +kernel

end Tmuxspec.Server.Exec
