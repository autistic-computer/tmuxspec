import Tmuxspec.Server.PanesFloatingExample

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["new-pane", "-E", "-t", "%0"],
     ["move-pane", "-P", "back", "-t", "%2"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:3:0",
        bytes "%1:4,2:40x6:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0",
        bytes "%2:8,4:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:8,4:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["new-pane", "-E", "-t", "%0"],
     ["move-pane", "-z", "0", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:3:0",
        bytes "%1:4,2:40x6:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0",
        bytes "%2:8,4:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:8,4:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["new-pane", "-E", "-t", "%0"],
     ["select-pane", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"l\":0,\"i\":2,\"z\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:3:0",
        bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"l\":0,\"i\":2,\"z\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0",
        bytes "%2:8,4:40x6:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"l\":0,\"i\":2,\"z\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:8,4:1:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-d", "-E", "-x", "20", "-y", "10", "-X", "0", "-Y", "0", "-t", "%0"],
     ["select-pane", "-t", "z:0.{top-left}"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":18,\"h\":8,\"x\":1,\"y\":1,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:1,1:18x8:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":18,\"h\":8,\"x\":1,\"y\":1,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:1,1:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["split-window", "-h", "-d", "-E", "-t", "%0"],
     ["new-pane", "-E", "-d", "-B", "none", "-x", "12", "-y", "4", "-X", "41", "-Y", "3", "-t", "%0"],
     ["select-pane", "-t", "%2"],
     ["select-pane", "-t", "%0"],
     ["select-pane", "-t", "z:0.{right-of}"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":12,\"h\":4,\"x\":41,\"y\":3,\"a\":true,\"i\":2,\"z\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"i\":1,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:41,0:39x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":12,\"h\":4,\"x\":41,\"y\":3,\"a\":true,\"i\":2,\"z\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"i\":1,\"I\":\"%1\"}]}}:0:41,0:2:0",
        bytes "%2:41,3:12x4:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":12,\"h\":4,\"x\":41,\"y\":3,\"a\":true,\"i\":2,\"z\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"i\":1,\"I\":\"%1\"}]}}:1:41,3:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["swap-pane", "-s", "%1", "-t", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%1:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%0\"}]}}:0:0,0:2:0",
        bytes "%0:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%0\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["swap-pane", "-D", "-t", "%1"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "cannot swap down on floating pane")),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
        bytes "%1:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["rotate-window", "-D", "-t", "z:0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%1:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%0\"}]}}:0:0,0:1:0",
        bytes "%0:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%0\"}]}}:1:4,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [
     ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["break-pane", "-W", "-s", "%0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:4,2:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"a\":true,\"i\":0,\"z\":0,\"I\":\"%0\"}}:1:4,2:0:0"], none)]

end Tmuxspec.Server.Panes
