import Tmuxspec.Server.PanesFloatingExample
import Tmuxspec.Server.PanesFloatingRectThm
import Tmuxspec.Server.FixtureCatalogThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def reviewCatalog : Options.Catalog :=
  let names := [
    "automatic-rename", "default-shell", "default-size",
    "main-pane-height", "main-pane-width",
    "other-pane-height", "other-pane-width",
    "pane-base-index", "pane-border-lines", "pane-border-status",
    "pane-floating-border", "window-size"
  ].map bytes
  { rows := Options.catalog.rows.filter (fun row => names.contains row.name), renames := [] }

def reviewFormats : Formats.Context :=
  { catalog := reviewCatalog, convert := workedGiven.convert, environment := {} }

def reviewGiven : Given :=
  { workedGiven with catalog := reviewCatalog, expand := Formats.expandFor reviewFormats }

def reviewFixture : State := initial reviewGiven workedStartup

def reviewStep (st : State) (argv : List String) : Option Step :=
  match floatingFixtureCommand argv with
  | none => none
  | some cmd =>
    match Sessions.run reviewGiven st {} cmd with
    | some r => some r
    | none => runWithFloating reviewGiven st {} cmd

def reviewRun (st : State) : List (List String) → Option State
  | [] => some st
  | argv :: rest =>
    match reviewStep st argv with
    | some r => if r.status == Status.ok then reviewRun r.state rest else none
    | none => none

def reviewAfter (commands : List (List String)) : Option State :=
  reviewRun reviewFixture commands

private theorem reviewCatalog_checked :
    reviewCatalog = { rows := Exec.paneNotesRows, renames := [] } :=
  congrArg (fun rows => ({ rows, renames := [] } : Options.Catalog)) Exec.paneNotesRows_checked

theorem reviewCase_item1_newPane_L_and_zoomed :
    (match reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
        ["new-pane", "-E", "-t", "%0"],
        ["new-pane", "-L", "-E", "-t", "%0"],
        ["resize-pane", "-Z", "-t", "%2"],
        ["new-pane", "-A", "-E", "-t", "%2"]] with
      | some st =>
        match windowById st 0 with
        | some w =>
          match w.floating with
          | some l =>
            match l.live with
            | some live =>
              w.zoom.isSome &&
                (w.panes.map Pane.id == [0, 2, 1, 3]) &&
                !l.root.isFloat 0 && l.root.isFloat 1 &&
                !l.root.isFloat 2 && l.root.isFloat 3 &&
                l.overZoom.contains 3 && (live.1 == 2) && live.2.isFloat 3
            | none => false
          | none => false
        | none => false
      | none => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_item2_move_resize_zoomed :
    (match reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
        ["split-window", "-h", "-E", "-t", "%0"],
        ["new-pane", "-A", "-E", "-t", "%1"],
        ["resize-pane", "-R", "5", "-t", "%0"],
        ["resize-pane", "-Z", "-t", "%1"],
        ["move-pane", "-X", "10", "-t", "%2"]] with
      | some st1 =>
        match windowById st1 0, reviewStep st1 ["resize-pane", "-x", "30", "-t", "%2"],
            reviewStep st1 ["resize-pane", "-x", "30", "-t", "%1"] with
        | some w1, some ovResize, some tileResize =>
          match w1.floating, windowById tileResize.state 0 with
          | some l1, some w2 =>
            match w2.floating with
            | some l2 =>
              ((l1.root.lookup 0).map (fun (p : Rect × Bool) => p.1.w) == some 45) &&
                ((Formats.floatingWindowRoot w1 l1 true).lookup 2 ==
                  some ({ x := 11, y := 2, w := 40, h := 6 }, true)) &&
                (ovResize.status == Status.ok) &&
                ((windowById ovResize.state 0).any fun over =>
                  over.zoom.isSome && (over.floating.any fun lay =>
                    (lay.root.lookup 2 == l1.root.lookup 2) &&
                    ((Formats.floatingWindowRoot over lay true).lookup 2 ==
                      some ({ x := 11, y := 2, w := 28, h := 6 }, true)))) &&
                (tileResize.status == Status.ok) && !w2.zoom.isSome &&
                ((l2.root.lookup 1).map (fun (p : Rect × Bool) => p.1.w) == some 30)
            | none => false
          | _, _ => false
        | _, _, _ => false
      | none => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_item3_zoom_unzoom_roundtrip :
    (match reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
        ["split-window", "-h", "-E", "-t", "%0"],
        ["new-pane", "-A", "-E", "-t", "%1"],
        ["resize-pane", "-Z", "-t", "%1"],
        ["move-pane", "-X", "10", "-t", "%2"],
        ["resize-pane", "-Z", "-t", "%1"]] with
      | some st =>
        match windowById st 0 with
        | some w =>
          match w.floating with
          | some l =>
            w.zoom.isNone && l.live.isNone &&
              (l.root.lookup 0 == some ({ x := 0, y := 0, w := 40, h := 24 }, false)) &&
              (l.root.lookup 1 == some ({ x := 41, y := 0, w := 39, h := 24 }, false)) &&
              (l.root.lookup 2 == some ({ x := 11, y := 2, w := 40, h := 6 }, true))
          | none => false
        | none => false
      | none => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_item4_convertToFloat :
    (match reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
        ["split-window", "-h", "-E", "-t", "%0"],
        ["break-pane", "-W", "-s", "%1"]] with
      | some st =>
        match windowById st 0 with
        | some w =>
          match w.floating with
          | some l =>
            w.zoom.isNone && !l.root.isFloat 0 && l.root.isFloat 1 &&
              (l.root.tiles.map LayoutV1.print == some "b25d,80x24,0,0,0")
          | none => false
        | none => false
      | none => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_item5_move_keeps_rects_and_rank :
    (match reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
        ["split-window", "-h", "-E", "-t", "%0"],
        ["new-pane", "-E", "-t", "%0"],
        ["new-pane", "-E", "-t", "%0"]] with
      | some st0 =>
        match windowById st0 0, reviewRun st0 [
            ["move-pane", "-X", "10", "-Y", "5", "-t", "%3"],
            ["move-pane", "-P", "back", "-t", "%3"]] with
        | some w0, some st1 =>
          match w0.floating, windowById st1 0 with
          | some l0, some w1 =>
            match w1.floating with
            | some l1 =>
              (l1.root.lookup 0 == l0.root.lookup 0) &&
                (l1.root.lookup 1 == l0.root.lookup 1) &&
                (l1.root.lookup 2 == l0.root.lookup 2) &&
                (l1.root.lookup 3 == some ({ x := 11, y := 6, w := 40, h := 6 }, true)) &&
                (Formats.floatingPaneRank w0 3 == 0) &&
                (Formats.floatingPaneRank w1 3 == 1) &&
                (Formats.floatingPaneRank w1 2 == 0) &&
                (l1.zOrder == [2, 3, 0, 1]) &&
                (w1.panes.map Pane.id == [0, 1, 2, 3])
            | none => false
          | _, _ => false
        | _, _ => false
      | none => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_item6_retile_narrow_and_rotate_listPanes :
    (match reviewAfter [
        ["new-session", "-d", "-x", "3", "-y", "5", "-s", "r", "exec sleep 3600"],
        ["new-pane", "-E", "-t", "%0"],
        ["split-window", "-h", "-E", "-t", "%0"],
        ["split-window", "-v", "-E", "-t", "%0"]],
      reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "rot", "exec sleep 3600"],
        ["new-pane", "-E", "-t", "%0"],
        ["new-pane", "-E", "-t", "%0"],
        ["rotate-window", "-D", "-t", "rot:0"]] with
      | some stBefore, some stRot =>
        match windowById stBefore 0, reviewStep stBefore ["join-pane", "-s", "%1", "-t", "%1"],
            windowById stRot 0, reviewStep stRot ["list-panes", "-t", "rot:0", "-F",
              "#{pane_id}:#{pane_floating_flag}:#{pane_z}"] with
        | some wBefore, some stepJoin, some wRot, some stepList =>
          match wBefore.floating, windowById stepJoin.state 0, wRot.floating with
          | some lBefore, some wAfter, some lRot =>
            match wAfter.floating with
            | some lAfter =>
              !lBefore.root.retileFits (fun _ => 0) 0 1 &&
                (stepJoin.status == Status.ok) &&
                (lAfter.root.tiles.map Cell.wfb == some false) &&
                (lRot.zOrder == [2, 1, 0]) &&
                (!lRot.root.isFloat 2 && lRot.root.isFloat 1 && lRot.root.isFloat 0) &&
                (Formats.floatingPaneRank wRot 1 == 0) &&
                (Formats.floatingPaneRank wRot 2 == 1) &&
                (Formats.floatingPaneRank wRot 0 == 1) &&
                (stepList.lines == [bytes "%2:0:1", bytes "%0:1:1", bytes "%1:1:0"])
            | none => false
          | _, _, _ => false
        | _, _, _, _ => false
      | _, _ => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_item7_classic_and_json_layouts :
    (match reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
        ["new-pane", "-E", "-t", "%0"],
        ["new-pane", "-E", "-t", "%0"]],
      reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
        ["break-pane", "-W", "-s", "%0"]] with
      | some st, some stAll =>
        match windowById st 0, windowById stAll 0 with
        | some w, some wAll =>
          match w.floating, wAll.floating with
          | some l, some lAll =>
            let classicScope : Formats.Scope :=
              { creator := some { name := bytes "c", session := some 0, control := true } }
            (Formats.renderFloatingWindow reviewFormats st classicScope w l false ==
                Format.Value.text (bytes "b25d,80x24,0,0,0")) &&
              (Formats.renderFloatingWindow reviewFormats st {} w l false ==
                Format.Value.text (bytes "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":1,\"I\":\"%1\"}]}}")) &&
              (Formats.renderFloatingWindow reviewFormats stAll classicScope wAll lAll false ==
                Format.Value.text (bytes "0000,"))
          | _, _ => false
        | _, _ => false
      | _, _ => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_triage1_paneZ_stacking :
    (match reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "a", "exec sleep 3600"],
        ["split-window", "-d", "-v", "-E", "-t", "%0"],
        ["new-pane", "-O", "-x", "20", "-y", "10", "-X", "4", "-Y", "6", "-E", "-t", "%0"],
        ["resize-pane", "-Z", "-t", "%2"],
        ["split-window", "-h", "-d", "-E", "-t", "%2"]],
      reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "b", "exec sleep 3600"],
        ["split-window", "-d", "-v", "-E", "-t", "%0"],
        ["split-window", "-d", "-h", "-E", "-t", "%0"],
        ["break-pane", "-W", "-s", "%0"],
        ["resize-pane", "-Z", "-t", "%0"],
        ["break-pane", "-d", "-s", "%2"]] with
      | some stA, some stB =>
        match windowById stA 0, windowById stB 0 with
        | some wA, some wB =>
          match wA.floating, wB.floating with
          | some lA, some lB =>
            wA.zoom.isNone && (lA.zOrder == [2, 3, 0, 1]) &&
              (Formats.floatingPaneRank wA 0 == 3) && (Formats.floatingPaneRank wA 1 == 3) &&
              wB.zoom.isNone && (lB.zOrder == [0, 1]) &&
              (Formats.floatingPaneRank wB 1 == 2)
          | _, _ => false
        | _, _ => false
      | _, _ => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_triage3_floatOnlyNode_resize :
    (match reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "f", "exec sleep 3600"],
        ["break-pane", "-W", "-s", "%0"],
        ["split-window", "-h", "-E", "-t", "%0"],
        ["resize-window", "-t", "f:0", "-x", "90", "-y", "28"]] with
      | some st1 =>
        match windowById st1 0, reviewRun st1 [["resize-window", "-t", "f:0", "-x", "50", "-y", "15"]] with
        | some w1, some st2 =>
          match w1.floating, windowById st2 0 with
          | some l1, some w2 =>
            match w2.floating with
            | some l2 =>
              (l1.width == 90) && (l1.height == 28) &&
                (l1.root.geometry == { x := 0, y := 0, w := 90, h := 28 }) &&
                (l2.width == 90) && (l2.height == 28) &&
                (l2.root.geometry == { x := 0, y := 0, w := 90, h := 28 }) &&
                (l2.root.leaves.all fun (_, r, _) => r.x + r.w + 1 ≤ 50 && r.y + r.h + 1 ≤ 15)
            | none => false
          | _, _ => false
        | _, _ => false
      | none => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_triage5_tiledBorderStatus_mixed :
    (match reviewAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "s", "exec sleep 3600"]] with
      | some st0 =>
        let st1 := setNumber st0 (.window 0) "pane-border-status" 1
        match reviewRun st1 [["new-pane", "-O", "-Z", "-X", "50%", "-Y", "20%", "-E", "-t", "%0"]] with
        | some st2 =>
          match windowById st2 0, reviewStep st2 ["list-panes", "-t", "s:0", "-F",
              "#{pane_id}:#{pane_top}:#{pane_y}:#{pane_height}:#{pane_at_top}"] with
          | some w2, some stepList =>
            match w2.floating with
            | some l2 =>
              (l2.actual.lookup 0 == some { x := 0, y := 1, w := 80, h := 23 }) &&
                (stepList.lines.head? == some (bytes "%0:1:1:23:1"))
            | none => false
          | _, _ => false
        | none => false
      | none => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_triage5b_floatEdgeFlags_borderDouble :
    (let fmt := "#{pane_id}:#{pane_at_top}#{pane_at_bottom}#{pane_at_left}#{pane_at_right}"
     let listOf := fun st => (reviewStep st ["list-panes", "-t", "s:0", "-F", fmt]).map Step.lines
     match reviewAfter [
         ["new-session", "-d", "-x", "80", "-y", "24", "-s", "s", "exec sleep 3600"]] with
       | some st0 =>
         let topSt := reviewRun (setNumber st0 (.window 0) "pane-border-status" 1)
           [["new-pane", "-O", "-Z", "-X", "50%", "-Y", "20%", "-B", "double", "-E", "-t", "%0"]]
         let botSt := reviewRun (setNumber st0 (.window 0) "pane-border-status" 2)
           [["new-pane", "-O", "-Z", "-X", "50%", "-Y", "20%", "-B", "double", "-E", "-t", "%0"]]
         let topFlFull := reviewRun (setNumber st0 (.window 0) "pane-border-status" 3)
           [["new-pane", "-O", "-Z", "-B", "double", "-E", "-t", "%0"]]
         let topFlCorner := reviewRun (setNumber st0 (.window 0) "pane-border-status" 3)
           [["new-pane", "-d", "-E", "-x", "20", "-y", "10", "-X", "0", "-Y", "0", "-B", "double", "-t", "%0"]]
         let botFlSt := reviewRun (setNumber st0 (.window 0) "pane-border-status" 4)
           [["new-pane", "-O", "-Z", "-B", "double", "-E", "-t", "%0"]]
         let paneOv := (reviewRun st0 [["new-pane", "-O", "-Z", "-B", "double", "-E", "-t", "%0"]]).map
           fun st => setNumber st (.pane 1) "pane-border-status" 1
         (topSt.bind listOf == some [bytes "%0:1111", bytes "%1:0111"]) &&
           (botSt.bind listOf == some [bytes "%0:1111", bytes "%1:1011"]) &&
           (topFlFull.bind listOf == some [bytes "%0:1111", bytes "%1:0111"]) &&
           (topFlCorner.bind listOf == some [bytes "%0:1111", bytes "%1:1000"]) &&
           (botFlSt.bind listOf == some [bytes "%0:1111", bytes "%1:1011"]) &&
           (paneOv.bind listOf == some [bytes "%0:1111", bytes "%1:0111"])
       | none => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

theorem reviewCase_triage5b_floatEdgeFlags_borderNone :
    (let fmt := "#{pane_id}:#{pane_at_top}#{pane_at_bottom}#{pane_at_left}#{pane_at_right}"
     let listOf := fun st => (reviewStep st ["list-panes", "-t", "s:0", "-F", fmt]).map Step.lines
     match reviewAfter [
         ["new-session", "-d", "-x", "80", "-y", "24", "-s", "s", "exec sleep 3600"]] with
       | some st0 =>
         let topSt := reviewRun (setNumber st0 (.window 0) "pane-border-status" 1)
           [["new-pane", "-O", "-Z", "-X", "50%", "-Y", "20%", "-B", "none", "-E", "-t", "%0"]]
         let botSt := reviewRun (setNumber st0 (.window 0) "pane-border-status" 2)
           [["new-pane", "-O", "-Z", "-X", "50%", "-Y", "20%", "-B", "none", "-E", "-t", "%0"]]
         let topFlCorner := reviewRun (setNumber st0 (.window 0) "pane-border-status" 3)
           [["new-pane", "-d", "-E", "-x", "20", "-y", "10", "-X", "0", "-Y", "0", "-B", "none", "-t", "%0"]]
         let botFlSt := reviewRun (setNumber st0 (.window 0) "pane-border-status" 4)
           [["new-pane", "-O", "-Z", "-B", "none", "-E", "-t", "%0"]]
         let paneOv := (reviewRun st0 [["new-pane", "-O", "-Z", "-B", "none", "-E", "-t", "%0"]]).map
           fun st => setNumber st (.pane 1) "pane-border-status" 1
         (topSt.bind listOf == some [bytes "%0:1111", bytes "%1:1111"]) &&
           (botSt.bind listOf == some [bytes "%0:1111", bytes "%1:1111"]) &&
           (topFlCorner.bind listOf == some [bytes "%0:1111", bytes "%1:1010"]) &&
           (botFlSt.bind listOf == some [bytes "%0:1111", bytes "%1:1111"]) &&
           (paneOv.bind listOf == some [bytes "%0:1111", bytes "%1:1111"])
       | none => false) = true := by
  simp only [reviewAfter, reviewFixture, reviewRun, reviewStep, reviewGiven, reviewFormats, reviewCatalog_checked]
  decide +kernel

end Tmuxspec.Server.Panes
