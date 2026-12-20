import Tmuxspec.Server.PanesZoomSelectionExamples

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

theorem zoomCase_A27 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["swap-pane", "-Z", "-d", "-s", "%0", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%1:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%0\"}]}}",
        bytes "%0:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%0\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A28 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     ["rotate-window", "-D", "-Z", "-t", "z:0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%1:0,0:40x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%0\"}]}}",
        bytes "%0:41,0:39x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%0\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A29 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["rotate-window", "-D", "-Z", "-t", "z:0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%1:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%0\"}]}}",
        bytes "%0:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%0\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A30 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["join-pane", "-s", "%1", "-t", "%0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x12:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,13:80x11:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A31 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["join-pane", "-s", "%1", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "source and target panes must be different")),
      (.ok, [bytes "%0:0,0:40x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A32 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["break-pane", "-d", "-s", "%1", "-t", "z:1"],
     observeZoom "z:0",
     observeZoom "z:1"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}"], none),
      (.ok, [bytes "%1:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"}}"], none)] := by
  decide +kernel

theorem zoomCase_A34 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["kill-pane", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}"], none)] := by
  decide +kernel

theorem zoomCase_A35 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["kill-pane", "-a", "-t", "%0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}"], none)] := by
  decide +kernel

theorem zoomCase_A36 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["kill-pane", "-a", "-f", "0", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A37 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-layout", "-t", "%1", "even-vertical"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x12:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,13:80x11:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":80,\"h\":11,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A38 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-layout", "-t", "%1", "nonsense"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "malformed layout header: nonsense")),
      (.ok, [bytes "%0:0,0:40x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A39 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["next-layout", "-t", "z:0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

end Tmuxspec.Server.Panes
