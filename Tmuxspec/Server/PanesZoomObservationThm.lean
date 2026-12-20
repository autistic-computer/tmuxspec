import Tmuxspec.Format.ExpandThm
import Tmuxspec.Server.PanesZoomExamples

namespace Tmuxspec.Server.Panes.ZoomObservation

open Tmuxspec.Parse (bytes)
open Tmuxspec.Format (Reason Flags scan scanStep hashStep braces seek)

set_option maxRecDepth 8192

private theorem scan_value (replacement : Bytes → Except Reason (Option Bytes))
    (flags : Flags) (name output rest : Bytes)
    (close : seek [125] 0 (braces name ++ rest) = some (name.length + 2))
    (provided : replacement name = .ok (some output)) :
    scan replacement flags (braces name ++ rest) =
      (scan replacement flags rest).map (output ++ ·) := by
  have front : braces name ++ rest = 35 :: 123 :: (name ++ 125 :: rest) := by
    simp [braces, List.append_assoc]
  have drop : (123 :: (name ++ 125 :: rest)).drop (name.length + 2) = rest := by
    change (name ++ 125 :: rest).drop (name.length + 1) = rest
    simp [List.drop_append]
  rw [front] at close ⊢
  rw [scan.eq_def]
  simp [scanStep, hashStep, close, drop, provided]

private theorem scan_delimiter (replacement : Bytes → Except Reason (Option Bytes))
    (flags : Flags) (byte : UInt8) (rest : Bytes) (literal : (byte == 35) = false) :
    scan replacement flags (byte :: rest) = (scan replacement flags rest).map (byte :: ·) := by
  rw [scan.eq_def]
  simp [scanStep, literal]

def zoomFields (id left top width height active zoomed layout : Bytes) : Bytes :=
  id ++ 58 :: left ++ 44 :: top ++ 58 :: width ++ 120 :: height ++ 58 ::
    active ++ 58 :: zoomed ++ 58 :: layout

def zoomFormat : Bytes :=
  bytes "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}"

private theorem scan_zoom_format (replacement : Bytes → Except Reason (Option Bytes))
    (flags : Flags) {id left top width height active zoomed layout : Bytes}
    (hid : replacement (bytes "pane_id") = .ok (some id))
    (hleft : replacement (bytes "pane_left") = .ok (some left))
    (htop : replacement (bytes "pane_top") = .ok (some top))
    (hwidth : replacement (bytes "pane_width") = .ok (some width))
    (hheight : replacement (bytes "pane_height") = .ok (some height))
    (hactive : replacement (bytes "pane_active") = .ok (some active))
    (hzoomed : replacement (bytes "window_zoomed_flag") = .ok (some zoomed))
    (hlayout : replacement (bytes "window_layout") = .ok (some layout)) :
    scan replacement flags zoomFormat = .ok (zoomFields id left top width height active zoomed layout) := by
  rw [show zoomFormat = (braces (bytes "pane_id") ++ 58 ::
    (braces (bytes "pane_left") ++ 44 :: (braces (bytes "pane_top") ++ 58 ::
    (braces (bytes "pane_width") ++ 120 :: (braces (bytes "pane_height") ++ 58 ::
    (braces (bytes "pane_active") ++ 58 :: (braces (bytes "window_zoomed_flag") ++ 58 ::
    (braces (bytes "window_layout") ++ [])))))))) from by decide +kernel]
  rw [scan_value _ _ _ _ _ ?_ hid, scan_delimiter _ _ _ _ ?_,
    scan_value _ _ _ _ _ ?_ hleft, scan_delimiter _ _ _ _ ?_,
    scan_value _ _ _ _ _ ?_ htop, scan_delimiter _ _ _ _ ?_,
    scan_value _ _ _ _ _ ?_ hwidth, scan_delimiter _ _ _ _ ?_,
    scan_value _ _ _ _ _ ?_ hheight, scan_delimiter _ _ _ _ ?_,
    scan_value _ _ _ _ _ ?_ hactive, scan_delimiter _ _ _ _ ?_,
    scan_value _ _ _ _ _ ?_ hzoomed, scan_delimiter _ _ _ _ ?_,
    scan_value _ _ _ _ _ ?_ hlayout, scan.eq_def]
  all_goals first | decide +kernel | simp [zoomFields, Except.map]

private theorem expand_zoom_format (sources : Format.Given σ) (scope : σ)
    {id left top width height active zoomed layout : Bytes}
    (hid : Format.renderedValue (sources.lookup scope .ordinary [] (bytes "pane_id")) = .ok id)
    (hleft : Format.renderedValue (sources.lookup scope .ordinary [] (bytes "pane_left")) = .ok left)
    (htop : Format.renderedValue (sources.lookup scope .ordinary [] (bytes "pane_top")) = .ok top)
    (hwidth : Format.renderedValue (sources.lookup scope .ordinary [] (bytes "pane_width")) = .ok width)
    (hheight : Format.renderedValue (sources.lookup scope .ordinary [] (bytes "pane_height")) = .ok height)
    (hactive : Format.renderedValue (sources.lookup scope .ordinary [] (bytes "pane_active")) = .ok active)
    (hzoomed : Format.renderedValue (sources.lookup scope .ordinary [] (bytes "window_zoomed_flag")) = .ok zoomed)
    (hlayout : Format.renderedValue (sources.lookup scope .ordinary [] (bytes "window_layout")) = .ok layout) :
    Format.expand sources scope {} zoomFormat = .ok (zoomFields id left top width height active zoomed layout) := by
  apply Format.expand_of_core_ok
  rw [Format.expandWithoutScratch, Format.depthLimit, Format.expandAt_admitted _ _ _ _ _ _ _ (by rfl),
    show Format.cString zoomFormat = zoomFormat from by decide +kernel]
  apply scan_zoom_format
  all_goals
    rw [Format.replace_lookup _ _ _ _ _ _ _ (by decide +kernel)]
    simp only [hid, hleft, htop, hwidth, hheight, hactive, hzoomed, hlayout, Except.map]

private def zoomRun (st : State) (argv : List String) : Option Step := do
  let [cmd] ← (directArgv argv).toOption | none
  (Sessions.run harnessPaneGiven st {} cmd).orElse fun _ => run harnessPaneGiven st {} cmd

private abbrev ZoomRecord := Status × List Bytes × Option Bytes

private def zoomRecord (step : Step) : ZoomRecord := (step.status, step.lines, step.error)

private theorem zoomTranscript_cons (st : State) (argv : List String) (rest : List (List String)) :
    zoomTranscript st (argv :: rest) = (zoomRun st argv).bind fun step =>
      (zoomTranscript step.state rest).map (zoomRecord step :: ·) := by
  rw [zoomTranscript]
  unfold zoomRun
  cases parsed : (directArgv argv).toOption with
  | none => rfl
  | some commands =>
    cases commands with
    | nil => rfl
    | cons first following =>
      cases following with
      | cons _ _ => rfl
      | nil =>
        simp only [Bind.bind, Option.bind]
        cases step : (Sessions.run harnessPaneGiven st {} first).orElse (fun _ =>
            run harnessPaneGiven st {} first) with
        | none => rfl
        | some next =>
          cases tailResult : zoomTranscript next.state rest <;>
            simp [tailResult, zoomRecord, Pure.pure]

def zoomPrefix (st : State) : List (List String) → Option (State × List ZoomRecord)
  | [] => some (st, [])
  | argv :: rest => do
    let step ← zoomRun st argv
    let (last, out) ← zoomPrefix step.state rest
    return (last, zoomRecord step :: out)

private theorem zoomTranscript_append (st : State) (setup rest : List (List String)) :
    zoomTranscript st (setup ++ rest) = (zoomPrefix st setup).bind fun (last, out) =>
      (zoomTranscript last rest).map (out ++ ·) := by
  induction setup generalizing st with
  | nil => simp [zoomPrefix]
  | cons argv setup ih =>
    rw [List.cons_append, zoomTranscript_cons, zoomPrefix]
    cases h : zoomRun st argv with
    | none => rfl
    | some step =>
      simp only [Bind.bind, Option.bind_some]
      rw [ih]
      cases r : zoomPrefix step.state setup with
      | none => rfl
      | some value =>
        rcases value with ⟨last, out⟩
        cases lastResult : zoomTranscript last rest <;>
          simp [lastResult, Option.bind, Pure.pure]

private theorem zoomPrefix_record {result : Option (State × List ZoomRecord)} {records : List ZoomRecord}
    (h : result.map Prod.snd = some records) :
    result = some ((result.map Prod.fst).getD default, records) := by
  cases result with
  | none => simp at h
  | some value =>
    rcases value with ⟨state, out⟩
    simp at h
    simp [h]

theorem zoomTranscript_observe (initial : State) (setup : List (List String))
    (observe : List String) (out : List ZoomRecord) (record : ZoomRecord)
    (before : (zoomPrefix initial setup).map Prod.snd = some out)
    (after : (zoomRun ((zoomPrefix initial setup).map Prod.fst |>.getD default) observe).map zoomRecord =
      some record) :
    zoomTranscript initial (setup ++ [observe]) = some (out ++ [record]) := by
  rw [zoomTranscript_append, zoomPrefix_record before, Option.bind_some]
  let st := ((zoomPrefix initial setup).map Prod.fst).getD default
  change (zoomTranscript st [observe]).map (out ++ ·) = _
  rw [zoomTranscript_cons]
  change (zoomRun st observe).map zoomRecord = some record at after
  cases h : zoomRun st observe with
  | none => simp [h] at after
  | some step =>
    have outEq : zoomRecord step = record := by simpa [h] using after
    simp [zoomTranscript, outEq]

private theorem collect_lines {α β : Type} (rows : List α) (render : α → Option Bytes)
    (step : α → β × List Bytes → Id (ForInStep (β × List Bytes)))
    (seed : β) (acc : List Bytes) (lines : List Bytes)
    (checked : rows.mapM render = some lines)
    (agrees : ∀ row line seen, render row = some line →
      step row (seed, seen) = .yield (seed, line :: seen)) :
    (forIn rows (seed, acc) step : Id (β × List Bytes)) = (seed, lines.reverse ++ acc) := by
  induction rows generalizing acc lines with
  | nil =>
    have same : lines = [] := by simpa using checked.symm
    subst lines
    rfl
  | cons row rows ih =>
    cases h : render row with
    | none => simp [List.mapM_cons, Bind.bind, Option.bind, h] at checked
    | some line =>
      cases t : rows.mapM render with
      | none => simp [List.mapM_cons, Bind.bind, Option.bind, h, t] at checked
      | some rest =>
        have eq : line :: rest = lines := by
          simpa [List.mapM_cons, Bind.bind, Option.bind, h, t] using checked
        subst lines
        rw [List.forIn_cons, agrees _ _ _ h]
        change (forIn rows (seed, line :: acc) step : Id (β × List Bytes)) = _
        rw [ih _ _ t]
        simp [List.reverse_cons, List.append_assoc]

private def unfilteredPaneLines (expand : State → Invocation → Find.FindState → Bytes → Option Bytes)
    (st : State) (inv : Invocation) (s : Session) (l : Winlink) (format : Bytes)
    (ids : List Nat) : Option (List Bytes) :=
  ids.mapM fun id =>
    expand st (Sessions.withListLine inv ids.length) (linkTarget s l id) format

private theorem listPanes_single_unfiltered (g : Tmuxspec.Server.Given) (st : State) (inv : Invocation)
    (cmd : Command) (t : Find.FindState) (s : Session) (l : Winlink) (w : Window)
    (format : Bytes) (lines : List Bytes)
    (resolved : resolveTarget g st inv (flag cmd 't') .window {} = .found t)
    (target : targetWindow st t = some w)
    (links : listLinks st cmd t = [(s, l)])
    (window : windowById st l.window = some w)
    (noSort : has cmd 'O' = false) (sort : flag cmd 'O' = none)
    (defaultExpand : g.listFormat = none) (noFilter : flag cmd 'f' = none)
    (specified : flag cmd 'F' = some format)
    (output : unfilteredPaneLines g.expand st inv s l format (w.panes.map Pane.id) = some lines) :
    listPanes g st inv cmd = { success st ["after-list-panes"] with lines } := by
  let render := fun (p : Pane) =>
    g.expand st (Sessions.withListLine inv w.panes.length)
      (linkTarget s l p.id) format
  have rendered : w.panes.mapM render = some lines := by
    simpa only [unfilteredPaneLines, List.length_map, List.mapM_map, Function.comp_def, render] using output
  unfold listPanes withWindow withTarget
  simp only [resolved, target, noSort, Bool.false_and, Bool.false_eq_true, ite_false,
    defaultExpand, specified, Option.getD_some, links, window, sort, Option.bind_none, sortedPanes,
    List.forIn_cons (as := []), List.forIn_nil, Bind.bind, Pure.pure, Id.run, noFilter]
  rw [collect_lines w.panes render _ none [] lines rendered]
  · simp
  · intro pane line seen found
    dsimp [render] at found
    simp only [ite_true, found]

private theorem parsed_single {x : Option (List Command)} (h : x.map List.length = some 1) :
    x = some [x.toList.flatten.headD default] := by
  cases x with
  | none => simp at h
  | some cmds =>
    obtain ⟨cmd, rfl⟩ := List.length_eq_one_iff.mp (Option.some.inj h)
    rfl

private theorem zoomRun_listPanes (st : State) (argv : List String) (cmd : Command)
    (lines : List Bytes) (parsed : (directArgv argv).toOption = some [cmd])
    (name : textOf (entryName cmd) = "list-panes")
    (session : Sessions.command (Sessions.entryName cmd) = none)
    (output : listPanes (paneRunArgs harnessPaneGiven st {} cmd).1 st {} cmd =
      { success st ["after-list-panes"] with lines }) :
    (zoomRun st argv).map zoomRecord = some (.ok, lines, none) := by
  have readonly : zoomReadOnly cmd = true := by simp [zoomReadOnly, name]
  have noToggle : isZoomToggle cmd = false := by simp [isZoomToggle, name]
  have raw : zoomRun st argv = run harnessPaneGiven st {} cmd := by
    simp [zoomRun, parsed, Sessions.run, session, Bind.bind, Option.bind, Option.orElse]
  have executorCase : executor (textOf (entryName cmd)) = some listPanes := by
    rw [name]
    rfl
  rw [raw]
  simp only [run, executorCase, Option.map_some, paneTransition, noToggle, Bool.false_eq_true,
    ite_false, completePaneStep, decoratePaneStep, readonly, Bool.or_true, ite_true]
  by_cases fast : zoomFastPath st cmd = true
  · simp only [paneRunArgs, fast, ite_true] at output ⊢
    rw [output]
    rfl
  · simp only [paneRunArgs, fast, Bool.false_eq_true, ite_false, readonly, ite_true] at output ⊢
    rw [output]
    rfl

private theorem readOnlyPaneFields (g : Tmuxspec.Server.Given) (st : State) (inv : Invocation)
    (cmd : Command) (readonly : zoomReadOnly cmd = true) :
    (paneRunArgs g st inv cmd).1.expand = g.expand ∧
      (paneRunArgs g st inv cmd).1.listFormat = g.listFormat := by
  unfold paneRunArgs
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private def foundValue (result : Find.Outcome) : Find.FindState :=
  match result with
  | .found t => t
  | _ => {}

private theorem found_target {result : Find.Outcome}
    (h : (match result with | .found _ => true | _ => false) = true) :
    result = .found (foundValue result) := by
  cases result with
  | found _ => rfl
  | failed _ _ _ | fatal =>
    change false = true at h
    cases h

private theorem list_one {α : Type} [Inhabited α] {xs : List α} (h : xs.length = 1) :
    xs = [xs.headD default] := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h
  rfl

theorem zoomRun_observe (st : State) (argv : List String)
    (ids : List Nat) (want : List Bytes)
    (parsed : ((directArgv argv).toOption.map List.length) = some 1)
    (named : textOf (entryName ((directArgv argv).toOption.toList.flatten.headD default)) = "list-panes")
    (session : (Sessions.command (Sessions.entryName ((directArgv argv).toOption.toList.flatten.headD default))).isNone = true)
    (checked : let cmd := (directArgv argv).toOption.toList.flatten.headD default
      let g := (paneRunArgs harnessPaneGiven st {} cmd).1
      let result := resolveTarget g st {} (flag cmd 't') .window {}
      let t := foundValue result
      let w := (targetWindow st t).getD default
      let pair := (listLinks st cmd t).headD default
      (match result with | .found _ => true | _ => false) = true ∧
        (targetWindow st t).isSome = true ∧ (listLinks st cmd t).length = 1 ∧
        t.window = some pair.2.window ∧ has cmd 'O' = false ∧
        (flag cmd 'O').isSome = false ∧ (flag cmd 'f').isSome = false ∧
        flag cmd 'F' = some zoomFormat ∧ w.panes.map Pane.id = ids)
    (output : let cmd := (directArgv argv).toOption.toList.flatten.headD default
      let g := (paneRunArgs harnessPaneGiven st {} cmd).1
      let result := resolveTarget g st {} (flag cmd 't') .window {}
      let t := foundValue result
      let pair := (listLinks st cmd t).headD default
      unfilteredPaneLines harnessPaneGiven.expand st {} pair.1 pair.2 zoomFormat ids = some want) :
    (zoomRun st argv).map zoomRecord = some (.ok, want, none) := by
  let cmd := (directArgv argv).toOption.toList.flatten.headD default
  let g := (paneRunArgs harnessPaneGiven st {} cmd).1
  let result := resolveTarget g st {} (flag cmd 't') .window {}
  let t := foundValue result
  let w := (targetWindow st t).getD default
  let pair := (listLinks st cmd t).headD default
  obtain ⟨resolved, target, links, wid, noSort, sort, filter, template, ordered⟩ := checked
  change textOf (entryName cmd) = "list-panes" at named
  change t.window = some pair.2.window at wid
  change w.panes.map Pane.id = ids at ordered
  have dispatch : result = .found t := found_target resolved
  have target_eq : targetWindow st t = some w :=
    (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp target) default).symm
  have window : windowById st pair.2.window = some w := by
    simpa only [targetWindow, wid, Option.bind_some] using target_eq
  have no_order : flag cmd 'O' = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp sort)
  have no_filter : flag cmd 'f' = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp filter)
  have ro : zoomReadOnly cmd = true := by simp [zoomReadOnly, named]
  obtain ⟨expansion, render⟩ := readOnlyPaneFields harnessPaneGiven st {} cmd ro
  have lines : unfilteredPaneLines g.expand st {} pair.1 pair.2 zoomFormat (w.panes.map Pane.id) = some want := by
    rw [ordered, expansion]
    exact output
  apply zoomRun_listPanes st argv cmd want (parsed_single parsed) named (Option.isNone_iff_eq_none.mp session)
  exact listPanes_single_unfiltered g st {} cmd t pair.1 pair.2 w zoomFormat want dispatch target_eq
    (list_one links) window noSort no_order render no_filter template lines

private def paneField (st : State) (inv : Invocation) (target : Find.FindState) (name : String) :
    Format.Result :=
  let ctx : Formats.Context := { catalog := Options.catalog, convert := fixtureGiven.convert, environment := {} }
  let scope := { Formats.scopeOf st inv target with names := inv.formatLocals.reverse }
  Format.renderedValue (Formats.lookup ctx st scope .ordinary [] (bytes name))

theorem expandPaneZoomFields (st : State) (inv : Invocation) (target : Find.FindState)
    (id left top width height active zoomed layout : Bytes)
    (fields : paneField st inv target "pane_id" = .ok id ∧
      paneField st inv target "pane_left" = .ok left ∧
      paneField st inv target "pane_top" = .ok top ∧
      paneField st inv target "pane_width" = .ok width ∧
      paneField st inv target "pane_height" = .ok height ∧
      paneField st inv target "pane_active" = .ok active ∧
      paneField st inv target "window_zoomed_flag" = .ok zoomed)
    (hlayout : paneField st inv target "window_layout" = .ok layout) :
    harnessPaneGiven.expand st inv target zoomFormat = some (zoomFields id left top width height active zoomed layout) := by
  obtain ⟨hid, hleft, htop, hwidth, hheight, hactive, hzoomed⟩ := fields
  let ctx : Formats.Context := { catalog := Options.catalog, convert := fixtureGiven.convert, environment := {} }
  let scope := { Formats.scopeOf st inv target with names := inv.formatLocals.reverse }
  change (Format.expand (Formats.given ctx st) scope {} zoomFormat).toOption = _
  rw [expand_zoom_format (Formats.given ctx st) scope
    hid hleft htop hwidth hheight hactive hzoomed hlayout]
  rfl

private theorem layout_of_builtin_window (ctx : Formats.Context) (st : State) (scope : Formats.Scope)
    (w : Window) (json : String)
    (unshadowed : Formats.optionValue ctx st scope (bytes "window_layout") = none)
    (window : scope.window = some w) (creator : scope.creator = none)
    (tiled : w.floating = none)
    (printed : Formats.windowRootJson ctx st w w.layout.root = some json)
    (noNul : Format.cString (bytes json) = bytes json) :
    Format.renderedValue (Formats.lookup ctx st scope .ordinary [] (bytes "window_layout")) =
      .ok (bytes json) := by
  have builtin : Formats.builtin ctx st scope (bytes "window_layout") =
      some (Formats.fromObject scope.window (Formats.windowLayout ctx st scope)) := by
    with_unfolding_all rfl
  simp [Formats.lookup, unshadowed, builtin, Formats.fromObject, window, Formats.windowLayout,
    tiled, Formats.renderWindowRoot, Formats.windowRootJsonBytes_eq, creator, printed, Formats.text,
    Format.renderedValue, Format.valueText, noNul]

private theorem scope_link_window (st : State) (inv : Invocation) (t : Find.FindState)
    (link : Session × Winlink) (w : Window)
    (located : t.link.bind (Formats.resolveLink st) = some link)
    (found : windowById st link.2.window = some w) :
    (Formats.scopeOf st inv t).window = some w := by
  simp [Formats.scopeOf, Formats.defaults, located, found]

private def zoomLayoutContext : Formats.Context :=
  { catalog := Options.catalog, convert := fixtureGiven.convert, environment := {} }

private def zoomRowLink (st : State) (s : Session) (l : Winlink) : Option (Session × Winlink) :=
  (linkTarget s l 0).link.bind (Formats.resolveLink st)

private def zoomRowWindow (st : State) (s : Session) (l : Winlink) : Option Window :=
  (zoomRowLink st s l).bind fun link => windowById st link.2.window

theorem zoomLayoutForRows (st : State) (s : Session) (l : Winlink) (count : Nat) (json : String)
    (present : (zoomRowLink st s l).isSome = true ∧ (zoomRowWindow st s l).isSome = true ∧
      ((zoomRowWindow st s l).getD default).floating.isNone = true)
    (printed : let w := (zoomRowWindow st s l).getD default
      Formats.windowRootJson zoomLayoutContext st w w.layout.root = some json)
    (noNul : Format.cString (bytes json) = bytes json)
    (id : Nat)
    (unshadowed : (Formats.optionValue zoomLayoutContext st (Formats.scopeOf st {} (linkTarget s l id))
      (bytes "window_layout")).isNone = true) :
    paneField st (Sessions.withListLine {} count) (linkTarget s l id)
      "window_layout" = .ok (bytes json) := by
  let link := (zoomRowLink st s l).getD default
  let w := (zoomRowWindow st s l).getD default
  have linked : zoomRowLink st s l = some link :=
    (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp present.1) default).symm
  have found : zoomRowWindow st s l = some w :=
    (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp present.2.1) default).symm
  have window : windowById st link.2.window = some w := by
    simpa only [zoomRowWindow, linked, Option.bind_some] using found
  have paneWindow : (Formats.scopeOf st {} (linkTarget s l id)).window = some w :=
    scope_link_window _ _ _ link w linked window
  exact layout_of_builtin_window _ _ _ w json (Option.isNone_iff_eq_none.mp unshadowed)
    paneWindow rfl (Option.isNone_iff_eq_none.mp present.2.2) printed noNul

end Tmuxspec.Server.Panes.ZoomObservation
