import Tmuxspec.Server.PanesZoomObservationThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)
open ZoomObservation

set_option maxRecDepth 8192

theorem zoomCase_A14 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-pane", "-U", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A15 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-pane", "-t", "z:0.{left}"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A16 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-pane", "-Z", "-t", "z:0.{right-of}"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A17 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-pane", "-t", "z:0.{left-of}"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "can't find pane: {left-of}")),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A18 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["last-pane", "-t", "z:0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A19 : zoomTranscript zoomFixture
    [zoomStart,
     ["split-window", "-h", "-d", "-E", "-t", "%0"],
     zoomOnLeft,
     ["last-pane", "-Z", "-t", "z:0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A20 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["last-pane", "-d", "-Z", "-t", "z:0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem zoomCase_A21 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["split-window", "-E", "-t", "%0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x12:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}",
        bytes "%2:0,13:40x11:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}"], none)] := by
  let setup := [
    zoomStart,
    zoomHorizontal,
    zoomOnRight,
    ["split-window", "-E", "-t", "%0"]]
  let observe := observeZoom "z:0"
  let st := ((zoomPrefix zoomFixture setup).map Prod.fst).getD default
  refine zoomTranscript_observe zoomFixture setup observe
    (List.replicate setup.length (.ok, [], none)) _ (by decide +kernel) ?_
  refine zoomRun_observe st observe [0, 2, 1] _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  · intro cmd g result target pair
    let row := Sessions.withListLine {} 3
    let find := fun id => linkTarget pair.1 pair.2 id
    let json := "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}"
    let layout := bytes json
    have layoutAt := zoomLayoutForRows st pair.1 pair.2 3 json
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
    have line0 := expandPaneZoomFields st row (find 0)
      (bytes "%0") (bytes "0") (bytes "0") (bytes "40") (bytes "12") (bytes "0") (bytes "0") layout
      (by decide +kernel) (layoutAt 0 (by decide +kernel))
    have line2 := expandPaneZoomFields st row (find 2)
      (bytes "%2") (bytes "0") (bytes "13") (bytes "40") (bytes "11") (bytes "1") (bytes "0") layout
      (by decide +kernel) (layoutAt 2 (by decide +kernel))
    have line1 := expandPaneZoomFields st row (find 1)
      (bytes "%1") (bytes "41") (bytes "0") (bytes "39") (bytes "24") (bytes "0") (bytes "0") layout
      (by decide +kernel) (layoutAt 1 (by decide +kernel))
    change [0, 2, 1].mapM (fun id => harnessPaneGiven.expand st row (find id) zoomFormat) = _
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, line0, line2, line1,
      Option.bind_some, Option.pure_def]
    simp only [zoomFields]
    decide +kernel

set_option maxHeartbeats 4000000 in
theorem zoomCase_A22 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["split-window", "-Z", "-E", "-t", "%0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x12:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}",
        bytes "%2:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}"], none)] := by
  let setup := [
    zoomStart,
    zoomHorizontal,
    zoomOnRight,
    ["split-window", "-Z", "-E", "-t", "%0"]]
  let observe := observeZoom "z:0"
  let st := ((zoomPrefix zoomFixture setup).map Prod.fst).getD default
  refine zoomTranscript_observe zoomFixture setup observe
    (List.replicate setup.length (.ok, [], none)) _ (by decide +kernel) ?_
  refine zoomRun_observe st observe [0, 2, 1] _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  · intro cmd g result target pair
    let row := Sessions.withListLine {} 3
    let find := fun id => linkTarget pair.1 pair.2 id
    let json := "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}"
    let layout := bytes json
    have layoutAt := zoomLayoutForRows st pair.1 pair.2 3 json
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
    have line0 := expandPaneZoomFields st row (find 0)
      (bytes "%0") (bytes "0") (bytes "0") (bytes "40") (bytes "12") (bytes "0") (bytes "1") layout
      (by decide +kernel) (layoutAt 0 (by decide +kernel))
    have line2 := expandPaneZoomFields st row (find 2)
      (bytes "%2") (bytes "0") (bytes "0") (bytes "80") (bytes "24") (bytes "1") (bytes "1") layout
      (by decide +kernel) (layoutAt 2 (by decide +kernel))
    have line1 := expandPaneZoomFields st row (find 1)
      (bytes "%1") (bytes "41") (bytes "0") (bytes "39") (bytes "24") (bytes "0") (bytes "1") layout
      (by decide +kernel) (layoutAt 1 (by decide +kernel))
    change [0, 2, 1].mapM (fun id => harnessPaneGiven.expand st row (find id) zoomFormat) = _
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, line0, line2, line1,
      Option.bind_some, Option.pure_def]
    simp only [zoomFields]
    decide +kernel

set_option maxHeartbeats 4000000 in
theorem zoomCase_A23 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     ["split-window", "-d", "-Z", "-E", "-t", "%0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x12:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":2,\"I\":\"%1\"}]}}",
        bytes "%2:0,0:80x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":2,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":11,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":2,\"I\":\"%1\"}]}}"], none)] := by
  let setup := [
    zoomStart,
    zoomHorizontal,
    ["split-window", "-d", "-Z", "-E", "-t", "%0"]]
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
      (bytes "%2") (bytes "0") (bytes "0") (bytes "80") (bytes "24") (bytes "0") (bytes "1") layout
      (by decide +kernel) (layoutAt 2 (by decide +kernel))
    have line1 := expandPaneZoomFields st row (find 1)
      (bytes "%1") (bytes "0") (bytes "0") (bytes "80") (bytes "24") (bytes "1") (bytes "1") layout
      (by decide +kernel) (layoutAt 1 (by decide +kernel))
    change [0, 2, 1].mapM (fun id => harnessPaneGiven.expand st row (find id) zoomFormat) = _
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, line0, line2, line1,
      Option.bind_some, Option.pure_def]
    simp only [zoomFields]
    decide +kernel

theorem zoomCase_A25 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["swap-pane", "-s", "%0", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%1:0,0:40x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%0\"}]}}",
        bytes "%0:41,0:39x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%0\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A26 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["swap-pane", "-Z", "-s", "%0", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%0\"}]}}",
        bytes "%0:41,0:39x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%0\"}]}}"], none)] := by
  decide +kernel

end Tmuxspec.Server.Panes
