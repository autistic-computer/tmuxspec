import Tmuxspec.Server.PanesZoomMutationExamples
import Tmuxspec.Server.PanesZoomObservationThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)
open ZoomObservation

set_option maxRecDepth 8192

theorem zoomCase_A40 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["resize-window", "-t", "z:0", "-x", "83", "-y", "26"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:42x26:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":83,\"h\":26,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":42,\"h\":26,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":26,\"x\":43,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:83x26:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":83,\"h\":26,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":42,\"h\":26,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":26,\"x\":43,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A41 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["resize-window", "-t", "z:0", "-x", "80", "-y", "24"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A42 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["new-window", "-d", "-E", "-t", "z:1"],
     ["select-window", "-t", "z:1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A43 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-pane", "-m", "-t", "%0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_formats : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["list-panes", "-F", "#{window_flags}|#{window_raw_flags}|#{pane_flags}|#{pane_zoomed_flag}|#{pane_unzoomed_width}x#{pane_unzoomed_height}|#{window_visible_layout}"]] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "*Z|*Z|-|0|40x24|{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}}",
        bytes "*Z|*Z|*Z|1|39x24|{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}}"], none)] := by
  decide +kernel

theorem zoomCase_previous : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["previous-layout", "-t", "z:0"],
     ["list-panes", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}"]] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x11:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":12,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,12:80x12:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":12,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_move : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["move-pane", "-s", "%1", "-t", "%0"],
     ["list-panes", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}"]] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x12:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,13:80x11:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_empty_split : zoomTranscript zoomFixture
    [zoomStart,
     ["split-window", "-hEZ", "-P", "-F", "#{window_zoomed_flag}:#{pane_width}"],
     ["list-panes", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}"]] =
    some [(.ok, [], none),
      (.ok, [bytes "1:80"], none),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A33 : zoomTranscript zoomFixture
    [zoomStart, zoomHorizontal, zoomOnRight,
     ["break-pane", "-W", "-s", "%1"], observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "can't float a pane while window is zoomed")),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_classic :
    (do
      let setup ← harnessPaneStep zoomFixture [zoomStart, zoomHorizontal, zoomOnRight]
      let state := { setup.state with clients := [{ name := bytes "ctrl0", session := some 0 }] }
      let r ← harnessPaneStep state [["list-panes", "-F", "#{window_layout}|#{window_visible_layout}"]] { client := some 0 }
      return r.lines) = some [bytes "8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1}|b25e,80x24,0,0,1", bytes "8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1}|b25e,80x24,0,0,1"] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem zoomCase_direction_refits : zoomTranscript zoomFixture
    [zoomStart, zoomHorizontal, ["split-window", "-dZE", "-t", "%0"],
     ["select-pane", "-U", "-t", "%1"], observeZoom "z:0"] =
    some [(.ok, [], none), (.ok, [], none), (.ok, [], none), (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x12:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":2,\"I\":\"%1\"}]}}",
        bytes "%2:0,13:40x11:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":2,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":2,\"I\":\"%1\"}]}}"], none)] := by
  let setup := [
    zoomStart,
    zoomHorizontal,
    ["split-window", "-dZE", "-t", "%0"],
    ["select-pane", "-U", "-t", "%1"]]
  let observe := observeZoom "z:0"
  let st := ((zoomPrefix zoomFixture setup).map Prod.fst).getD default
  refine zoomTranscript_observe zoomFixture setup observe
    (List.replicate setup.length (.ok, [], none)) _ (by decide +kernel) ?_
  refine zoomRun_observe st observe [0, 2, 1] _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  · intro cmd g result target pair
    let row := Sessions.withListLine {} 3
    let find := fun id => linkTarget pair.1 pair.2 id
    let json := "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":2,\"I\":\"%1\"}]}}"
    let layout := bytes json
    have layoutAt := zoomLayoutForRows st pair.1 pair.2 3 json
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
    have line0 := expandPaneZoomFields st row (find 0)
      (bytes "%0") (bytes "0") (bytes "0") (bytes "40") (bytes "12") (bytes "0") (bytes "1") layout
      (by decide +kernel) (layoutAt 0 (by decide +kernel))
    have line2 := expandPaneZoomFields st row (find 2)
      (bytes "%2") (bytes "0") (bytes "13") (bytes "40") (bytes "11") (bytes "0") (bytes "1") layout
      (by decide +kernel) (layoutAt 2 (by decide +kernel))
    have line1 := expandPaneZoomFields st row (find 1)
      (bytes "%1") (bytes "0") (bytes "0") (bytes "80") (bytes "24") (bytes "1") (bytes "1") layout
      (by decide +kernel) (layoutAt 1 (by decide +kernel))
    change [0, 2, 1].mapM (fun id => harnessPaneGiven.expand st row (find id) zoomFormat) = _
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, line0, line2, line1,
      Option.bind_some, Option.pure_def]
    simp only [zoomFields]
    decide +kernel

end Tmuxspec.Server.Panes
