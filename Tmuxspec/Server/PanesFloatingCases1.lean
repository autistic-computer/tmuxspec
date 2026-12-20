import Tmuxspec.Server.PanesFloatingExample

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["new-pane", "-E", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":1,\"I\":\"%1\"}]}}:0:0,0:3:0",
        bytes "%1:4,2:40x6:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":1,\"I\":\"%1\"}]}}:1:4,2:1:0",
        bytes "%2:8,4:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":1,\"I\":\"%1\"}]}}:1:8,4:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-b", "-E", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":0,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0",
        bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":0,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-x", "50%", "-y", "50%", "-X", "50%", "-Y", "25%", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":38,\"h\":10,\"x\":41,\"y\":7,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:41,7:38x10:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":38,\"h\":10,\"x\":41,\"y\":7,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:41,7:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-B", "none", "-E", "-x", "20", "-y", "10", "-X", "0", "-Y", "0", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":20,\"h\":10,\"x\":0,\"y\":0,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:0,0:20x10:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":20,\"h\":10,\"x\":0,\"y\":0,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:0,0:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-x", "2", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.error, [], some (bytes "invalid width")),
      (.ok, [bytes "%0:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}:0:0,0:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-L", "-E", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x12:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}:0:0,0:1:0",
        bytes "%1:0,13:80x11:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}:0:0,13:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-L", "-O", "-E", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.error, [], some (bytes "modal pane must be floating")),
      (.ok, [bytes "%0:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}:0:0,0:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["new-pane", "-L", "-E", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "can't split a floating pane")),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

end Tmuxspec.Server.Panes
