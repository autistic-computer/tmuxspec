import Tmuxspec.Server.PanesFloatingExample

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["split-window", "-h", "-E", "-t", "%0"],
     ["break-pane", "-W", "-s", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":0,\"z\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}:1:4,2:0:0",
        bytes "%1:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":0,\"z\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}:0:0,0:2:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["break-pane", "-W", "-s", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "pane is already floating")),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["move-pane", "-P", "center", "-t", "%1"],
     ["join-pane", "-s", "%1", "-t", "%1"],
     ["break-pane", "-W", "-s", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":20,\"y\":9,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:20,9:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":20,\"y\":9,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:20,9:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["break-pane", "-d", "-s", "%1", "-t", "z:1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"],
     ["list-panes", "-t", "z:1", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}:0:0,0:1:0"], none),
      (.ok, [bytes "%1:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"}}:0:0,0:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["break-pane", "-W", "-s", "%0"],
     ["break-pane", "-d", "-s", "%0", "-t", "z:1"],
     ["list-panes", "-t", "z:1", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":0,\"z\":0,\"I\":\"%0\"}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["join-pane", "-s", "%1", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x11:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":12,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}:0:0,0:1:0",
        bytes "%1:0,12:80x12:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":12,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}:0:0,12:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["break-pane", "-W", "-s", "%0"],
     ["join-pane", "-s", "%0", "-t", "%0"],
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
     ["join-pane", "-s", "%1", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x12:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}:0:0,0:1:0",
        bytes "%1:0,13:80x11:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}:0:0,13:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["join-pane", "-s", "%0", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "size or position can't split a floating pane")),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

end Tmuxspec.Server.Panes
