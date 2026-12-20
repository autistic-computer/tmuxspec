import Tmuxspec.Server.PanesFloatingExample

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["kill-pane", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}:0:0,0:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["select-layout", "-t", "%0", "even-vertical"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["select-layout", "-t", "%0", "b25d,80x24,0,0,0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["select-layout", "-t", "%0", "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":1},{\"t\":\"p\",\"w\":10,\"h\":5,\"x\":2,\"y\":3,\"a\":true,\"i\":0,\"z\":0}]}}"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:2,3:10x5:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"},{\"t\":\"p\",\"w\":10,\"h\":5,\"x\":2,\"y\":3,\"a\":true,\"i\":0,\"z\":0,\"I\":\"%0\"}]}}:1:2,3:0:0",
        bytes "%1:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"},{\"t\":\"p\",\"w\":10,\"h\":5,\"x\":2,\"y\":3,\"a\":true,\"i\":0,\"z\":0,\"I\":\"%0\"}]}}:0:0,0:2:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["resize-window", "-x", "30", "-y", "8", "-t", "z:0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:30x8:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":30,\"h\":8,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":30,\"h\":8,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":28,\"h\":6,\"x\":1,\"y\":1,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:1,1:28x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":30,\"h\":8,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":30,\"h\":8,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":28,\"h\":6,\"x\":1,\"y\":1,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:1,1:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["resize-pane", "-Z", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:1:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:1:0",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["resize-pane", "-Z", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:1:0",
        bytes "%1:4,2:40x6:0:1:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:4,2:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["resize-pane", "-Z", "-t", "%0"],
     ["resize-pane", "-x", "20", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":18,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:18x6:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":18,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["resize-pane", "-Z", "-t", "%0"],
     ["join-pane", "-s", "%1", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x11:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":12,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}:0:0,0:1:0",
        bytes "%1:0,12:80x12:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":12,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}:0:0,12:1:0"], none)]

end Tmuxspec.Server.Panes
