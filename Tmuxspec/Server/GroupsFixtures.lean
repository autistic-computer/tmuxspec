import Tmuxspec.Server.GroupsCases

namespace Tmuxspec.Server.Groups.Replay

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def setup0 : List (List String) := []

def setup1 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"]]

def setup2 : List (List String) := [["new-session", "-d", "-s", "a", "-t", "team"]]

def setup3 : List (List String) := [["new-session", "-d", "-t", "g\\x"]]

def setup4 : List (List String) := [["new-session", "-d", "-s", "a", "-t", "g"], ["new-session", "-d", "-s", "g", "-n", "G0"]]

def setup5 : List (List String) := [["new-session", "-d", "-s", "a", "-t", "g"], ["new-session", "-d", "-s", "g", "-n", "G0"], ["new-session", "-d", "-s", "b", "-t", "g"]]

def setup6 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "a-2"]]

def setup7 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:2", "-n", "A2"], ["new-window", "-dE", "-t", "a:5", "-n", "A5"]]

def setup8 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:2", "-n", "A2"], ["new-window", "-dE", "-t", "a:5", "-n", "A5"], ["select-window", "-t", "a:2"], ["select-window", "-t", "b:5"]]

def setup9 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:2", "-n", "A2"], ["new-window", "-dE", "-t", "a:5", "-n", "A5"], ["select-window", "-t", "b:2"]]

def setup10 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:2", "-n", "A2"], ["new-window", "-dE", "-t", "a:5", "-n", "A5"], ["new-session", "-d", "-s", "x", "-n", "X0"]]

def setup11 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:2", "-n", "A2"], ["new-window", "-dE", "-t", "a:5", "-n", "A5"], ["new-session", "-d", "-s", "x", "-n", "X0"], ["new-session", "-d", "-s", "y", "-t", "x"]]

def setup12 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:2", "-n", "A2"], ["new-window", "-dE", "-t", "a:5", "-n", "A5"], ["select-window", "-t", "b:2"], ["select-window", "-t", "b:5"]]

def setup13 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:2", "-n", "A2"], ["new-window", "-dE", "-t", "a:5", "-n", "A5"], ["select-window", "-t", "a:2"]]

def setup14 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["link-window", "-d", "-s", "a:0", "-t", "a:4"]]

def setup15 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:2", "-n", "A2"], ["new-window", "-dE", "-t", "a:5", "-n", "A5"], ["set-option", "-t", "a", "renumber-windows", "on"], ["set-option", "-t", "b", "base-index", "4"]]

def setup16 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"]]

def setup17 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:2", "-n", "A2"], ["new-window", "-dE", "-t", "a:5", "-n", "A5"], ["move-window", "-r", "-t", "b"]]

def setup18 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:5"], ["new-window", "-dE", "-t", "a:9"], ["select-window", "-t", "a:9"], ["select-window", "-t", "b:9"], ["select-window", "-t", "b:5"], ["move-window", "-r", "-t", "b"]]

def setup19 : List (List String) := [["new-session", "-d", "-s", "a", "-n", "A0"], ["new-window", "-dE", "-t", "a:2"], ["set-option", "-g", "base-index", "2"]]

def setup20 : List (List String) := [["new-session", "-d", "-s", "x", "-n", "X0"], ["new-session", "-d", "-s", "a", "-n", "A0"], ["new-session", "-d", "-s", "b", "-t", "a"], ["new-window", "-dE", "-t", "a:2", "-n", "A2"], ["new-window", "-dE", "-t", "a:5", "-n", "A5"], ["set-option", "-t", "b", "renumber-windows", "on"]]

def scene1 : Case :=
  ⟨1, setup0, ["new-session", "-d", "-t", "g"],
   result 0 [] [],
   [result 0 ["g-0:g:1:1:0"] [],
    result 0 ["g-0:0:@0:1"] [],
    result 0 ["g-0:1:g:1:g-0:0:0:"] [],
    result 0 ["g-0:0:0:*:1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "session-created", "after-new-session"]⟩

def scene2 : Case :=
  ⟨2, setup0, ["new-session", "-d", "-t", ""],
   result 0 [] [],
   [result 0 ["-0::1:1:0"] [],
    result 0 ["-0:0:@0:1"] [],
    result 0 ["-0:1::1:-0:0:0:"] [],
    result 0 ["-0:0:0:*:1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "session-created", "after-new-session"]⟩

def scene3 : Case :=
  ⟨3, setup1, ["new-session", "-d", "-t", "a"],
   result 0 [] [],
   [result 0 ["a:a:2:1:0", "a-1:a:2:1:0"] [],
    result 0 ["a:0:@0:1", "a-1:0:@0:1"] [],
    result 0 ["a:1:a:2:a,a-1:0:0:", "a-1:1:a:2:a,a-1:0:0:"] [],
    result 0 ["a:0:0:*:1", "a-1:0:0:*:1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "session-added-to-group", "window-linked", "window-unlinked", "window-closed", "session-created", "after-new-session"]⟩

def scene4 : Case :=
  ⟨4, setup1, ["new-session", "-d", "-s", "b", "-t", "a:missing"],
   result 0 [] [],
   [result 0 ["a:a:2:1:0", "b:a:2:1:0"] [],
    result 0 ["a:0:@0:1", "b:0:@0:1"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "b:0:0:*:1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "session-added-to-group", "window-linked", "window-unlinked", "window-closed", "session-created", "after-new-session"]⟩

def scene5 : Case :=
  ⟨5, setup0, ["new-session", "-d", "-s", "b", "-t", "q.r"],
   result 0 [] [],
   [result 0 ["b:q.r:1:1:0"] [],
    result 0 ["b:0:@0:1"] [],
    result 0 ["b:1:q.r:1:b:0:0:"] [],
    result 0 ["b:0:0:*:1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "session-created", "after-new-session"]⟩

def scene6 : Case :=
  ⟨6, setup2, ["new-session", "-d", "-s", "b", "-t", "team"],
   result 0 [] [],
   [result 0 ["a:team:2:1:0", "b:team:2:1:0"] [],
    result 0 ["a:0:@0:1", "b:0:@0:1"] [],
    result 0 ["a:1:team:2:a,b:0:0:", "b:1:team:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "b:0:0:*:1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "window-linked", "window-unlinked", "window-closed", "session-created", "after-new-session"]⟩

def scene7 : Case :=
  ⟨7, setup3, ["new-session", "-d", "-t", "g\\x"],
   result 0 [] [],
   [result 0 ["g\\\\x-0:g\\x:2:1:0", "g\\x-1:g\\x:2:1:0"] [],
    result 0 ["g\\\\x-0:0:@0:1", "g\\x-1:0:@0:1"] [],
    result 0 ["g\\\\x-0:1:g\\x:2:g\\\\x-0,g\\x-1:0:0:", "g\\x-1:1:g\\x:2:g\\\\x-0,g\\x-1:0:0:"] [],
    result 0 ["g\\\\x-0:0:0:*:1", "g\\x-1:0:0:*:1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "window-linked", "window-unlinked", "window-closed", "session-created", "after-new-session"]⟩

def scene8 : Case :=
  ⟨8, setup4, ["new-session", "-d", "-s", "b", "-t", "g"],
   result 0 [] [],
   [result 0 ["a:g:3:1:0", "b:g:3:1:0", "g:g:3:1:0"] [],
    result 0 ["a:0:@0:1", "b:0:@0:1", "g:0:@1:1"] [],
    result 0 ["a:1:g:3:a,g,b:0:0:", "b:1:g:3:a,g,b:0:0:", "g:1:g:3:a,g,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "b:0:0:*:1", "g:0:0:*:0"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "session-added-to-group", "window-linked", "window-unlinked", "window-closed", "session-created", "after-new-session"]⟩

def scene9 : Case :=
  ⟨9, setup5, ["new-window", "-dE", "-t", "g:2"],
   result 0 [] [],
   [result 0 ["a:g:3:2:0", "b:g:3:2:0", "g:g:3:2:0"] [],
    result 0 ["a:0:@1:1", "a:2:@3:0", "b:0:@1:1", "b:2:@3:0", "g:0:@1:1", "g:2:@3:0"] [],
    result 0 ["a:1:g:3:a,g,b:0:0:", "b:1:g:3:a,g,b:0:0:", "g:1:g:3:a,g,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "b:0:0:*:1", "b:2:0::1", "g:0:0:*:1", "g:2:0::1"] []],
   ["pane-created", "window-created", "window-linked", "window-linked", "window-linked", "window-unlinked", "window-linked", "window-linked", "window-unlinked", "window-closed", "after-new-window"]⟩

def scene10 : Case :=
  ⟨10, setup6, ["new-session", "-d", "-t", "a"],
   result 0 [] [],
   [result 0 ["a:a:2:1:0", "a-2:::1:0", "a-3:a:2:1:0"] [],
    result 0 ["a:0:@0:1", "a-2:0:@1:1", "a-3:0:@0:1"] [],
    result 0 ["a:1:a:2:a,a-3:0:0:", "a-2:0::::::", "a-3:1:a:2:a,a-3:0:0:"] [],
    result 0 ["a:0:0:*:1", "a-2:0:0:*:1", "a-3:0:0:*:1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "session-added-to-group", "window-linked", "window-unlinked", "window-closed", "session-created", "after-new-session"]⟩

def scene11 : Case :=
  ⟨11, setup1, ["new-session", "-d", "-n", "invalid", "-t", "a"],
   result 1 [] ["command or window name given with target"],
   [result 0 ["a:::1:0"] [],
    result 0 ["a:0:@0:1"] [],
    result 0 ["a:0::::::"] [],
    result 0 ["a:0:0:*:1"] []],
   ["command-error"]⟩

def scene12 : Case :=
  ⟨12, setup7, ["select-window", "-t", "b:2"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:2"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:0", "b:2:@2:1", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:1:-:1", "b:2:0:*:1", "b:5:0::1"] []],
   ["session-window-changed", "after-select-window"]⟩

def scene13 : Case :=
  ⟨13, setup8, ["last-window", "-t", "b"],
   result 0 [] [],
   [result 0 ["a:a:2:3:2", "b:a:2:3:0"] [],
    result 0 ["a:0:@0:0", "a:2:@2:1", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:1:-:1", "a:2:0:*:1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:1:-:1"] []],
   ["session-window-changed", "after-select-window"]⟩

def scene14 : Case :=
  ⟨14, setup7, ["previous-window", "-t", "b"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:5"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:0", "b:2:@2:0", "b:5:@3:1"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:1:-:1", "b:2:0::1", "b:5:0:*:1"] []],
   ["session-window-changed", "after-select-window"]⟩

def scene15 : Case :=
  ⟨15, setup7, ["new-window", "-S", "-t", "b:2"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:2"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:0", "b:2:@2:1", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:1:-:1", "b:2:0:*:1", "b:5:0::1"] []],
   ["session-window-changed"]⟩

def scene16 : Case :=
  ⟨16, setup7, ["new-window", "-Sd", "-t", "b:2"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   []⟩

def scene17 : Case :=
  ⟨17, setup7, ["new-window", "-dE", "-t", "b:2"],
   result 1 [] ["create window failed: index 2 in use"],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["command-error"]⟩

def scene18 : Case :=
  ⟨18, setup8, ["new-window", "-E", "-t", "b:4"],
   result 0 [] [],
   [result 0 ["a:a:2:4:2", "b:a:2:4:4"] [],
    result 0 ["a:0:@0:0", "a:2:@2:1", "a:4:@4:0", "a:5:@3:0", "b:0:@0:0", "b:2:@2:0", "b:4:@4:1", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:1:-:1", "a:2:0:*:1", "a:4:0::1", "a:5:0::1", "b:0:2::1", "b:2:0::1", "b:4:0:*:1", "b:5:1:-:1"] []],
   ["pane-created", "session-window-changed", "window-created", "window-linked", "window-linked", "window-linked", "window-linked", "window-linked", "after-new-window"]⟩

def scene19 : Case :=
  ⟨19, setup9, ["new-window", "-bdE", "-t", "a:2"],
   result 0 [] [],
   [result 0 ["a:a:2:4:0", "b:a:2:4:2"] [],
    result 0 ["a:0:@0:1", "a:2:@4:0", "a:3:@2:0", "a:5:@3:0", "b:0:@0:0", "b:2:@4:1", "b:3:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:3:0::1", "a:5:0::1", "b:0:1:-:1", "b:2:0:*:1", "b:3:0::1", "b:5:0::1"] []],
   ["pane-created", "window-created", "window-linked", "window-linked", "window-linked", "window-linked", "window-linked", "after-new-window"]⟩

def scene20 : Case :=
  ⟨20, setup7, ["new-window", "-adE", "-t", "a:2"],
   result 0 [] [],
   [result 0 ["a:a:2:4:0", "b:a:2:4:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:3:@4:0", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:3:@4:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:3:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:3:0::1", "b:5:0::1"] []],
   ["pane-created", "window-created", "window-linked", "window-linked", "window-linked", "window-linked", "window-linked", "after-new-window"]⟩

def scene21 : Case :=
  ⟨21, setup7, ["new-window", "-dkE", "-t", "b:0"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@4:1", "a:2:@2:0", "a:5:@3:0", "b:0:@4:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["window-unlinked", "pane-created", "window-created", "window-linked", "window-linked", "window-linked", "window-linked", "window-unlinked", "window-closed", "after-new-window"]⟩

def scene23 : Case :=
  ⟨23, setup7, ["link-window", "-s", "a:2", "-t", "b:6"],
   result 1 [] ["sessions are grouped"],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["command-error"]⟩

def scene24 : Case :=
  ⟨24, setup7, ["move-window", "-b", "-s", "a:2", "-t", "b:2"],
   result 1 [] ["sessions are grouped"],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:3:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:3:0::1", "b:5:0::1"] []],
   ["command-error"]⟩

def scene25 : Case :=
  ⟨25, setup7, ["swap-window", "-s", "a:2", "-t", "b:2"],
   result 1 [] ["can't move window, sessions are grouped"],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["command-error"]⟩

def scene26 : Case :=
  ⟨26, setup10, ["link-window", "-d", "-s", "x:0", "-t", "a:6"],
   result 0 [] [],
   [result 0 ["a:a:2:4:0", "b:a:2:4:0", "x:::1:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "a:6:@4:0", "b:0:@0:1", "b:2:@2:0", "b:5:@3:0", "b:6:@4:0", "x:0:@4:1"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:", "x:0::::::"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "a:6:0::2", "b:0:0:*:1", "b:2:0::1", "b:5:0::1", "b:6:0::2", "x:0:0:*:2"] []],
   ["window-linked", "window-linked", "window-linked", "window-linked", "window-linked"]⟩

def scene27 : Case :=
  ⟨27, setup10, ["link-window", "-dk", "-s", "x:0", "-t", "a:0"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0", "x:::1:0"] [],
    result 0 ["a:0:@4:1", "a:2:@2:0", "a:5:@3:0", "b:0:@4:1", "b:2:@2:0", "b:5:@3:0", "x:0:@4:1"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:", "x:0::::::"] [],
    result 0 ["a:0:0:*:2", "a:2:0::1", "a:5:0::1", "b:0:0:*:2", "b:2:0::1", "b:5:0::1", "x:0:0:*:2"] []],
   ["window-unlinked", "window-linked", "window-linked", "window-linked", "window-linked", "window-unlinked", "window-closed", "session-window-changed"]⟩

def scene28 : Case :=
  ⟨28, setup10, ["move-window", "-d", "-s", "a:2", "-t", "x:3"],
   result 0 [] [],
   [result 0 ["a:a:2:2:0", "b:a:2:2:0", "x:::2:0"] [],
    result 0 ["a:0:@0:1", "a:5:@3:0", "b:0:@0:1", "b:5:@3:0", "x:0:@4:1", "x:3:@2:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:", "x:0::::::"] [],
    result 0 ["a:0:0:*:1", "a:5:0::1", "b:0:0:*:1", "b:5:0::1", "x:0:0:*:1", "x:3:0::1"] []],
   ["window-linked", "window-unlinked", "window-linked", "window-linked", "window-unlinked"]⟩

def scene29 : Case :=
  ⟨29, setup10, ["move-window", "-d", "-s", "x:0", "-t", "b:4"],
   result 0 [] [],
   [result 0 ["a:a:2:4:0", "b:a:2:4:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:4:@4:0", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:4:@4:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:4:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:4:0::1", "b:5:0::1"] []],
   ["window-linked", "window-linked", "window-linked", "window-linked", "window-linked", "session-closed", "window-unlinked"]⟩

def scene30 : Case :=
  ⟨30, setup7, ["swap-window", "-s", "a:0", "-t", "a:5"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@3:1", "a:2:@2:0", "a:5:@0:0", "b:0:@3:1", "b:2:@2:0", "b:5:@0:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["window-linked", "window-linked", "window-linked", "after-swap-window"]⟩

def scene31 : Case :=
  ⟨31, setup7, ["swap-window", "-d", "-s", "a:0", "-t", "a:5"],
   result 0 [] [],
   [result 0 ["a:a:2:3:5", "b:a:2:3:0"] [],
    result 0 ["a:0:@3:0", "a:2:@2:0", "a:5:@0:1", "b:0:@3:1", "b:2:@2:0", "b:5:@0:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:1:-:1", "a:2:0::1", "a:5:0:*:1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["session-window-changed", "window-linked", "window-linked", "window-linked", "after-swap-window"]⟩

def scene32 : Case :=
  ⟨32, setup11, ["swap-window", "-d", "-s", "a:2", "-t", "x:0"],
   result 0 [] [],
   [result 0 ["a:a:2:3:2", "b:a:2:3:0", "x:x:2:1:0", "y:x:2:1:0"] [],
    result 0 ["a:0:@0:0", "a:2:@4:1", "a:5:@3:0", "b:0:@0:1", "b:2:@4:0", "b:5:@3:0", "x:0:@2:1", "y:0:@2:1"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:", "x:1:x:2:x,y:0:0:", "y:1:x:2:x,y:0:0:"] [],
    result 0 ["a:0:1:-:1", "a:2:0:*:1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1", "x:0:0:*:1", "y:0:0:*:1"] []],
   ["session-window-changed", "window-linked", "window-linked", "window-linked", "window-unlinked", "window-linked", "window-unlinked", "after-swap-window"]⟩

def scene33 : Case :=
  ⟨33, setup7, ["unlink-window", "-t", "a:2"],
   result 1 [] ["window only linked to one session"],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["command-error"]⟩

def scene34 : Case :=
  ⟨34, setup12, ["unlink-window", "-k", "-t", "a:5"],
   result 0 [] [],
   [result 0 ["a:a:2:2:0", "b:a:2:2:2"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "b:0:@0:0", "b:2:@2:1"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "b:0:1:-:1", "b:2:0:*:1"] []],
   ["window-unlinked", "session-window-changed", "window-linked", "window-linked", "window-unlinked", "window-closed"]⟩

def scene35 : Case :=
  ⟨35, setup13, ["unlink-window", "-k", "-t", "a:0"],
   result 0 [] [],
   [result 0 ["a:a:2:2:2", "b:a:2:2:5"] [],
    result 0 ["a:2:@2:1", "a:5:@3:0", "b:2:@2:0", "b:5:@3:1"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:2:0:*:1", "a:5:0::1", "b:2:0::1", "b:5:0:*:1"] []],
   ["window-unlinked", "session-window-changed", "window-linked", "window-linked", "window-unlinked", "window-closed"]⟩

def scene36 : Case :=
  ⟨36, setup14, ["unlink-window", "-t", "b:4"],
   result 0 [] [],
   [result 0 ["a:a:2:1:0", "b:a:2:1:0"] [],
    result 0 ["a:0:@0:1", "b:0:@0:1"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "b:0:0:*:1"] []],
   ["window-unlinked", "window-linked"]⟩

def scene37 : Case :=
  ⟨37, setup15, ["kill-window", "-t", "b:2"],
   result 0 [] [],
   [result 0 ["a:a:2:2:0", "b:a:2:2:4"] [],
    result 0 ["a:0:@0:1", "a:1:@3:0", "b:4:@0:1", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:1:0::1", "b:4:0:*:1", "b:5:0::1"] []],
   ["window-unlinked", "window-linked", "window-linked", "window-unlinked", "window-closed"]⟩

def scene38 : Case :=
  ⟨38, setup7, ["kill-window", "-a", "-t", "a:2"],
   result 0 [] [],
   [result 0 ["a:a:2:1:2", "b:a:2:1:2"] [],
    result 0 ["a:2:@2:1", "b:2:@2:1"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:2:0:*:1", "b:2:0:*:1"] []],
   ["session-window-changed", "window-unlinked", "session-window-changed", "window-linked", "window-linked", "window-unlinked", "window-closed", "session-window-changed", "window-unlinked", "session-window-changed", "window-linked", "window-unlinked", "window-closed"]⟩

def scene39 : Case :=
  ⟨39, setup10, ["kill-session", "-g", "-t", "b"],
   result 0 [] [],
   [result 0 ["x:::1:0"] [],
    result 0 ["x:0:@4:1"] [],
    result 0 ["x:0::::::"] [],
    result 0 ["x:0:0:*:1"] []],
   ["session-closed", "session-removed-from-group", "window-unlinked", "window-unlinked", "window-unlinked", "session-closed", "session-removed-from-group", "window-unlinked", "window-closed", "window-unlinked", "window-closed", "window-unlinked", "window-closed"]⟩

def scene40 : Case :=
  ⟨40, setup7, ["kill-session", "-t", "a"],
   result 0 [] [],
   [result 0 ["b:a:1:3:0"] [],
    result 0 ["b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["b:1:a:1:b:0:0:"] [],
    result 0 ["b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["session-closed", "session-removed-from-group", "window-unlinked", "window-unlinked", "window-unlinked"]⟩

def scene41 : Case :=
  ⟨41, setup11, ["kill-session", "-a", "-g", "-t", "b"],
   result 0 [] [],
   [result 0 ["b:a:1:3:0"] [],
    result 0 ["b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["b:1:a:1:b:0:0:"] [],
    result 0 ["b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["session-closed", "session-removed-from-group", "window-unlinked", "window-unlinked", "window-unlinked", "session-closed", "session-removed-from-group", "window-unlinked", "session-closed", "session-removed-from-group", "window-unlinked", "window-closed"]⟩

def scene42 : Case :=
  ⟨42, setup7, ["kill-session", "-Cg", "-t", "b"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   []⟩

def scene43 : Case :=
  ⟨43, setup16, ["unlink-window", "-k", "-t", "a:0"],
   result 0 [] [],
   [result 0 [] [],
    result 1 [] ["no current target"],
    result 0 [] [],
    result 1 [] ["no current target"]],
   ["session-closed", "session-removed-from-group", "window-unlinked", "session-closed", "session-removed-from-group", "window-unlinked", "window-closed"]⟩

def scene44 : Case :=
  ⟨44, setup16, ["kill-session", "-t", "b"],
   result 0 [] [],
   [result 0 ["a:a:1:1:0"] [],
    result 0 ["a:0:@0:1"] [],
    result 0 ["a:1:a:1:a:0:0:"] [],
    result 0 ["a:0:0:*:1"] []],
   ["session-closed", "session-removed-from-group", "window-unlinked"]⟩

def scene45 : Case :=
  ⟨45, setup7, ["rename-session", "-t", "a", "z"],
   result 0 [] [],
   [result 0 ["b:a:2:3:0", "z:a:2:3:0"] [],
    result 0 ["b:0:@0:1", "b:2:@2:0", "b:5:@3:0", "z:0:@0:1", "z:2:@2:0", "z:5:@3:0"] [],
    result 0 ["b:1:a:2:z,b:0:0:", "z:1:a:2:z,b:0:0:"] [],
    result 0 ["b:0:0:*:1", "b:2:0::1", "b:5:0::1", "z:0:0:*:1", "z:2:0::1", "z:5:0::1"] []],
   ["session-renamed", "after-rename-session"]⟩

def scene46 : Case :=
  ⟨46, setup7, ["move-window", "-r", "-t", "b"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:1:@2:0", "b:2:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:1:0::1", "b:2:0::1"] []],
   []⟩

def scene47 : Case :=
  ⟨47, setup17, ["new-session", "-d", "-s", "c", "-t", "b"],
   result 0 [] [],
   [result 0 ["a:a:3:3:0", "b:a:3:3:0", "c:a:3:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:1:@2:0", "b:2:@3:0", "c:0:@0:1", "c:2:@2:0", "c:5:@3:0"] [],
    result 0 ["a:1:a:3:a,b,c:0:0:", "b:1:a:3:a,b,c:0:0:", "c:1:a:3:a,b,c:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:1:0::1", "b:2:0::1", "c:0:0:*:1", "c:2:0::1", "c:5:0::1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "window-linked", "window-linked", "window-linked", "window-unlinked", "window-closed", "session-created", "after-new-session"]⟩

def scene48 : Case :=
  ⟨48, setup18, ["new-window", "-dE", "-t", "a:6"],
   result 0 [] [],
   [result 0 ["a:a:2:4:9", "b:a:2:4:0"] [],
    result 0 ["a:0:@0:0", "a:5:@2:0", "a:6:@4:0", "a:9:@3:1", "b:0:@0:1", "b:5:@2:0", "b:6:@4:0", "b:9:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:1:-:1", "a:5:0::1", "a:6:0::1", "a:9:0:*:1", "b:0:1:*-:1", "b:5:0::1", "b:6:0::1", "b:9:0::1"] []],
   ["pane-created", "window-created", "window-linked", "session-window-changed", "window-linked", "window-linked", "window-linked", "window-linked", "after-new-window"]⟩

def scene54 : Case :=
  ⟨54, setup19, ["new-session", "-d", "-s", "b", "-t", "a"],
   result 0 [] [],
   [result 0 ["a:a:2:2:0", "b:a:2:2:0"] [],
    result 0 ["a:0:@0:1", "a:2:@1:0", "b:0:@0:1", "b:2:@1:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "b:0:0:*:1", "b:2:1:-:1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "session-added-to-group", "window-linked", "window-linked", "window-unlinked", "window-closed", "session-window-changed", "session-created", "after-new-session"]⟩

def scene55 : Case :=
  ⟨55, setup7, ["rename-window", "-t", "b:2", "shared"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["window-renamed", "after-rename-window"]⟩

def scene56 : Case :=
  ⟨56, setup7, ["new-session", "-d", "-x", "121", "-y", "41", "-t", "a", "-s", "c"],
   result 0 [] [],
   [result 0 ["a:a:3:3:0", "b:a:3:3:0", "c:a:3:3:0"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:1", "b:2:@2:0", "b:5:@3:0", "c:0:@0:1", "c:2:@2:0", "c:5:@3:0"] [],
    result 0 ["a:1:a:3:a,b,c:0:0:", "b:1:a:3:a,b,c:0:0:", "c:1:a:3:a,b,c:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:0:*:1", "b:2:0::1", "b:5:0::1", "c:0:0:*:1", "c:2:0::1", "c:5:0::1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "window-linked", "window-linked", "window-linked", "window-unlinked", "window-closed", "session-created", "after-new-session"]⟩

def scene57 : Case :=
  ⟨57, setup2, ["new-session", "-Ad", "-s", "b", "-t", "team"],
   result 0 [] [],
   [result 0 ["a:team:2:1:0", "b:team:2:1:0"] [],
    result 0 ["a:0:@0:1", "b:0:@0:1"] [],
    result 0 ["a:1:team:2:a,b:0:0:", "b:1:team:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "b:0:0:*:1"] []],
   ["pane-created", "window-created", "window-linked", "session-added-to-group", "window-linked", "window-unlinked", "window-closed", "session-created", "after-new-session"]⟩

def scene58 : Case :=
  ⟨58, setup11, ["kill-session", "-a", "-t", "b", "-f", "#{session_grouped}"],
   result 0 [] [],
   [result 0 ["b:a:1:3:0"] [],
    result 0 ["b:0:@0:1", "b:2:@2:0", "b:5:@3:0"] [],
    result 0 ["b:1:a:1:b:0:0:"] [],
    result 0 ["b:0:0:*:1", "b:2:0::1", "b:5:0::1"] []],
   ["session-closed", "session-removed-from-group", "window-unlinked", "window-unlinked", "window-unlinked", "session-closed", "session-removed-from-group", "window-unlinked", "session-closed", "session-removed-from-group", "window-unlinked", "window-closed"]⟩

def scene59 : Case :=
  ⟨59, setup7, ["next-window", "-t", "b"],
   result 0 [] [],
   [result 0 ["a:a:2:3:0", "b:a:2:3:2"] [],
    result 0 ["a:0:@0:1", "a:2:@2:0", "a:5:@3:0", "b:0:@0:0", "b:2:@2:1", "b:5:@3:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "a:2:0::1", "a:5:0::1", "b:0:1:-:1", "b:2:0:*:1", "b:5:0::1"] []],
   ["session-window-changed", "after-select-window"]⟩

def scene60 : Case :=
  ⟨60, setup16, ["new-session", "-d", "-s", "c", "-t", "a", "cat"],
   result 1 [] ["command or window name given with target"],
   [result 0 ["a:a:2:1:0", "b:a:2:1:0"] [],
    result 0 ["a:0:@0:1", "b:0:@0:1"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:"] [],
    result 0 ["a:0:0:*:1", "b:0:0:*:1"] []],
   ["command-error"]⟩

def scene61 : Case :=
  ⟨61, setup20, ["move-window", "-d", "-t", "x:3"],
   result 0 [] [],
   [result 0 ["a:a:2:2:5", "b:a:2:2:1", "x:::2:0"] [],
    result 0 ["a:2:@3:0", "a:5:@4:1", "b:0:@3:0", "b:1:@4:1", "x:0:@0:1", "x:3:@1:0"] [],
    result 0 ["a:1:a:2:a,b:0:0:", "b:1:a:2:a,b:0:0:", "x:0::::::"] [],
    result 0 ["a:2:0::1", "a:5:0:*:1", "b:0:0::1", "b:1:0:*:1", "x:0:0:*:1", "x:3:0::1"] []],
   ["window-linked", "session-window-changed", "window-unlinked", "session-window-changed", "window-linked", "window-linked", "window-unlinked"]⟩

def scenes : List Case := [scene1, scene2, scene3, scene4, scene5, scene6, scene7, scene8, scene9, scene10, scene11, scene12, scene13, scene14, scene15, scene16, scene17, scene18, scene19, scene20, scene21, scene23, scene24, scene25, scene26, scene27, scene28, scene29, scene30, scene31, scene32, scene33, scene34, scene35, scene36, scene37, scene38, scene39, scene40, scene41, scene42, scene43, scene44, scene45, scene46, scene47, scene48, scene54, scene55, scene56, scene57, scene58, scene59, scene60, scene61]

end Tmuxspec.Server.Groups.Replay
