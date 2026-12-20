import Tmuxspec.Server.ExecServerDiffFirstCases

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def withSizedClient : Exe :=
  let sizing := { params with keyDefaults := {} }
  let exe := commands { boot sizing with inputs := start.inputs } [session "a" "a", session "b" "b"]
  let exe := (step exe (.client (bytes "client-40001") (some 0))).1
  (run exe ["refresh-client", "-C", "120x36"] (some 0)).1

example :
    let exe := (run withSizedClient ["link-window", "-d", "-s", "b:0", "-t", "a:1"]).1
    replyView (run exe ["list-windows", "-t", "a", "-F",
      "#{window_id}:#{window_width}x#{window_height}"]).2 =
      some (.ok, [bytes "@0:120x36", bytes "@1:80x24"], none) := by decide +kernel

example :
    let exe := (run withSizedClient ["link-window", "-s", "b:0", "-t", "a:1"]).1
    replyView (run exe ["list-windows", "-t", "a", "-F",
      "#{window_id}:#{window_width}x#{window_height}"]).2 =
      some (.ok, [bytes "@0:120x36", bytes "@1:120x36"], none) := by decide +kernel

def zoomedWindow : Exe :=
  commands withSizedClient [["split-window", "-t", "a:0", "-h", "cat", "-"],
    ["resize-pane", "-Z", "-t", "%0"]]

example :
    let exe := (run zoomedWindow ["switch-client", "-Z", "-t", "%2"] (some 0)).1
    replyView (run exe ["display-message", "-p", "-t", "a:0",
      "#{window_zoomed_flag}:#{pane_id}:#{pane_width}"]).2 =
      some (.ok, [bytes "1:%2:120"], none) := by decide +kernel

example :
    let exe := (run zoomedWindow ["refresh-client", "-C", "100x30"] (some 0)).1
    replyView (run exe ["display-message", "-p", "-t", "a:0",
      "#{window_zoomed_flag}:#{pane_id}:#{pane_width}"]).2 =
      some (.ok, [bytes "1:%0:100"], none) := by decide +kernel

example :
    let exe := (step zoomedWindow (.notes true)).1
    let notes := match (run exe ["switch-client", "-Z", "-t", "%2"] (some 0)).2 with
      | .command _ notices => notices.map Prod.snd
      | _ => []
    notes.drop 2 =
      [bytes "%layout-change @0 d6b4,120x36,0,0{60x36,0,0,0,59x36,61,0,2} d6b4,120x36,0,0{60x36,0,0,0,59x36,61,0,2} *",
       bytes "%window-pane-changed @0 %2",
       bytes "%layout-change @0 d6b4,120x36,0,0{60x36,0,0,0,59x36,61,0,2} c0ff,120x36,0,0,2 *Z",
       bytes "%session-changed $0 a"] := by decide +kernel

example :
    let exe := commands withSizedClient
      [["resize-window", "-t", "a:0", "-x", "90", "-y", "28"],
       ["set-window-option", "-t", "a:0", "window-size", "largest"],
       ["split-window", "-t", "a:0", "-v", "-d", "cat", "-"]]
    let (exe, reply) := run (step exe (.notes true)).1 ["rotate-window", "-Z", "-t", "@0"]
    let notices := match reply with
      | .command _ notices => notices
      | _ => []
    notices = [(0, bytes "%window-pane-changed @0 %2")] ∧
      replyView (run exe ["display-message", "-p", "-t", "a:0",
        "#{pane_id}:#{window_width}x#{window_height}"]).2 =
        some (.ok, [bytes "%2:120x36"], none) := by decide +kernel

theorem triageCase_item2_movePane_floatFlags :
    (let withFloat := (run withSizedClient ["new-pane", "-E", "-t", "%0"]).1
     let notedFloat := (step withFloat (.notes true)).1
     let (notedFloat, repP) := run notedFloat ["move-pane", "-P", "back", "-t", "%2"]
     let (_, repZ) := run notedFloat ["move-pane", "-z", "0", "-t", "%2"]
     let notesOf := fun r : Reply => match r with
       | .command _ notices => notices.map Prod.snd
       | _ => []
     let notedZoom := (step zoomedWindow (.notes true)).1
     let (afterErr, repErr) := run notedZoom ["move-pane", "-P", "forward", "-t", "%0"]
     ((notesOf repP).length == 1) &&
       ((notesOf repP).all (fun line => line.take 17 == bytes "%layout-change @0")) &&
       ((notesOf repZ).length == 1) &&
       ((notesOf repZ).all (fun line => line.take 17 == bytes "%layout-change @0")) &&
       (replyView repErr == some (.error, [], some (bytes "pane is not floating"))) &&
       ((notesOf repErr).isEmpty) &&
       (replyView (run afterErr ["display-message", "-p", "-t", "a:0", "#{window_zoomed_flag}"]).2 ==
         some (.ok, [bytes "1"], none))) = true := by decide +kernel

theorem triageCase_item4_manualRestore_deferred :
    (let exe := commands withSizedClient
       [["set-window-option", "-g", "window-size", "smallest"],
        ["move-window", "-d", "-s", "b:0", "-t", "a:1"]]
     let noted := (step exe (.notes true)).1
     let (_, reply) := run noted ["set-window-option", "-g", "window-size", "manual"]
     let notices := match reply with
       | .command _ notices => notices.map Prod.snd
       | _ => []
     (notices.any (fun line => line.take 17 == bytes "%layout-change @1")) &&
       (notices.any (fun line => line.take 17 == bytes "%layout-change @0"))) = true := by decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
