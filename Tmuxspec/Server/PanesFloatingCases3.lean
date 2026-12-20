import Tmuxspec.Server.PanesFloatingExample

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["resize-pane", "-x", "20", "-y", "10", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":18,\"h\":8,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:18x8:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":18,\"h\":8,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["resize-pane", "-x", "1", "-y", "2", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":1,\"h\":2,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:1x2:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":1,\"h\":2,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["resize-pane", "-L-4", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":36,\"h\":6,\"x\":8,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:8,2:36x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":36,\"h\":6,\"x\":8,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:8,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["resize-pane", "-U2", "-D3", "-L4", "-R5", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":49,\"h\":11,\"x\":-5,\"y\":-3,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:-5,-3:49x11:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":49,\"h\":11,\"x\":-5,\"y\":-3,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:-5,-3:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["resize-pane", "-x", "20", "-y", "0", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "size size is too big or too small")),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":18,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":18,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["move-pane", "-X-5", "-Y50%", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":-4,\"y\":13,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:-4,13:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":-4,\"y\":13,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:-4,13:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["move-pane", "-P", "bottom-right", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":39,\"y\":17,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:39,17:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":39,\"y\":17,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:39,17:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["move-pane", "-D2", "-L3", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":1,\"y\":4,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:1,4:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":1,\"y\":4,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:1,4:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["move-pane", "-P", "front", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "pane is not floating")),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

end Tmuxspec.Server.Panes
