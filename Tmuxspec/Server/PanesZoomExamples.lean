import Tmuxspec.Server.PanesExample

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

def zoomTranscript (st : State) (commands : List (List String)) :
    Option (List (Status × List Bytes × Option Bytes)) :=
  match commands with
  | [] => some []
  | argv :: rest => do
    let [cmd] ← (directArgv argv).toOption | none
    let step ← (Sessions.run harnessPaneGiven st {} cmd).orElse fun _ =>
      run harnessPaneGiven st {} cmd
    let following ← zoomTranscript step.state rest
    return (step.status, step.lines, step.error) :: following

def zoomFixture : State := initial fixtureGiven workedStartup

def zoomStart : List String :=
  ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"]

def zoomHorizontal : List String := ["split-window", "-h", "-E", "-t", "%0"]

def zoomOnRight : List String := ["resize-pane", "-Z", "-t", "%1"]

def zoomOnLeft : List String := ["resize-pane", "-Z", "-t", "%0"]

def observeZoom (window : String) : List String :=
  ["list-panes", "-t", window, "-F",
    "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}"]

theorem zoomCase_A01 : zoomTranscript zoomFixture
    [zoomStart,
     zoomOnLeft,
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}"], none)] := by
  decide +kernel

theorem zoomCase_A02 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A03 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnLeft,
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A04 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     zoomOnLeft,
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A06 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["resize-pane", "-x", "23", "-t", "%0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:23x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":23,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":56,\"h\":24,\"x\":24,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:24,0:56x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":23,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":56,\"h\":24,\"x\":24,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A07 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["resize-pane", "-x", "nope", "-t", "%0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.error, [], some (bytes "width invalid")),
      (.ok, [bytes "%0:0,0:40x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A08 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-pane", "-t", "%0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A09 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-pane", "-Z", "-t", "%0"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A10 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-pane", "-Z", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A11 : zoomTranscript zoomFixture
    [zoomStart,
     ["split-window", "-h", "-d", "-E", "-t", "%0"],
     ["select-pane", "-Z", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A12 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-pane", "-R", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:40x24:1:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:0:0:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

theorem zoomCase_A13 : zoomTranscript zoomFixture
    [zoomStart,
     zoomHorizontal,
     zoomOnRight,
     ["select-pane", "-R", "-Z", "-t", "%1"],
     observeZoom "z:0"] =
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:1:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}",
        bytes "%1:41,0:39x24:0:1:{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}"], none)] := by
  decide +kernel

end Tmuxspec.Server.Panes
