import Tmuxspec.Server.FormatsScope
import Tmuxspec.Server.Groups
import Tmuxspec.Server.LayoutBytes
import Tmuxspec.Server.PaneHistory
import Tmuxspec.Server.ScrollbarGeometry

namespace Tmuxspec.Server.Formats

open Tmuxspec.Parse (bytes)

abbrev Variable := Context → State → Scope → Format.Value

def recordedPath (path : Bytes) : Format.Value :=
  if path == [47] then .outside .observation else .text path

def flagBytes (flag : UInt8) (present : Bool) : Bytes :=
  if present then [flag] else []

def linkAlertMask (s : Session) (link : Winlink) : Nat :=
  (s.linkAlerts.lookup link.index).getD 0 &&& 7

def hasAlert (mask bit : Nat) : Bool :=
  (mask &&& bit) != 0

def alertLetters (mask : Nat) (escaped : Bool) : Bytes :=
  (if hasAlert mask 2 then List.replicate (if escaped then 2 else 1) 35 else []) ++
    flagBytes 33 (hasAlert mask 1) ++ flagBytes 126 (hasAlert mask 4)

def sessionAlert (s : Session) : Bytes :=
  (s.links.foldl (fun (seen, output) link =>
    let mask := linkAlertMask s link
    (seen ||| mask, output ++ alertLetters (mask &&& (7 ^^^ seen)) false)) (0, [])).2

def sessionAlerts (s : Session) : Bytes :=
  let entries := s.links.filterMap fun link =>
    let mask := linkAlertMask s link
    if mask == 0 then none
    else some (natText (link.index % 4294967296) ++ alertLetters mask false)
  ((List.intercalate [44] entries).take 1023)

def sessionHasAlert (s : Session) (bit : Nat) : Bool :=
  s.links.any (fun link => hasAlert (linkAlertMask s link) bit)

def sessionVariables : List (String × (State → Session → Format.Value)) :=
  [ ("active_window_index", fun _ s => if (linkAt s s.current).isSome then number s.current else .outside .observation)
  , ("last_window_index", fun _ s => fromObject s.links.getLast? (fun l => number l.index))
  , ("session_activity_flag", fun _ s => bool (sessionHasAlert s 2))
  , ("session_alert", fun _ s => .text (sessionAlert s))
  , ("session_alerts", fun _ s => .text (sessionAlerts s))
  , ("session_attached", fun _ s => number s.attached)
  , ("session_attached_list", fun st s => nameList ((st.clients.filter (·.session == some s.id)).map Client.name))
  , ("session_bell_flag", fun _ s => bool (sessionHasAlert s 1))
  , ("session_group", fun _ s => text s.group)
  , ("session_group_attached", fun st s => fromObject s.group fun g =>
      number ((Groups.members st g).foldl (fun n member => n + member.attached) 0))
  , ("session_group_attached_list", fun st s => fromObject s.group fun g =>
      nameList (st.clients.filterMap fun c =>
        if c.session.any (fun sid => Groups.groupOf st sid == some g) then some c.name else none))
  , ("session_group_list", fun st s => fromObject s.group fun g =>
      nameList ((Groups.members st g).map Session.name))
  , ("session_group_many_attached", fun st s => fromObject s.group fun g =>
      bool (1 < (Groups.members st g).foldl (fun n member => n + member.attached) 0))
  , ("session_group_size", fun st s => fromObject s.group fun g => number (Groups.members st g).length)
  , ("session_grouped", fun _ s => bool s.group.isSome)
  , ("session_id", fun _ s => .text (objectId 36 s.id))
  , ("session_many_attached", fun _ s => bool (s.attached > 1))
  , ("session_marked", fun st s => bool ((validMark st).any (·.session == s.id)))
  , ("session_name", fun _ s => .text s.name)
  , ("session_path", fun _ s => recordedPath s.cwd)
  , ("session_silence_flag", fun _ s => bool (sessionHasAlert s 4))
  , ("session_stack", fun _ s =>
      if (linkAt s s.current).isNone then .outside .observation else
        .text ((List.intercalate [44] ((s.current :: s.lastWindows).map natText)).take 1023))
  , ("session_windows", fun _ s => number s.links.length) ]

def linkedSessionCount (st : State) (window : Nat) : Format.Value :=
  number (Groups.windowLinkedSessions st window)

def windowFlags (escaped : Bool) (st : State) (s : Session) (link : Winlink) : Format.Value :=
  .text (alertLetters (linkAlertMask s link) escaped ++
    flagBytes 42 (link.index == s.current) ++
    flagBytes 45 (s.lastWindows.head? == some link.index) ++
    flagBytes 77 (markedLink st s link) ++
    flagBytes 79 ((windowById st link.window).any (fun w => w.floating.any (·.modal.isSome))) ++
    flagBytes 90 ((windowById st link.window).any (·.zoom.isSome)))

def linkVariables : List (String × (State → Session → Winlink → Format.Value)) :=
  [ ("window_active", fun _ s l => bool (l.index == s.current))
  , ("window_active_clients", fun st _ l =>
      (activeClients st l.window).map (fun cs => number cs.length) |>.getD (.outside .observation))
  , ("window_active_clients_list", fun st _ l =>
      (activeClients st l.window).map (fun cs => nameList (cs.map Client.name)) |>.getD (.outside .observation))
  , ("window_active_sessions", fun st _ l =>
      number ((linkedRows st l.window).filter (fun (s, row) => row.index == s.current)).length)
  , ("window_active_sessions_list", fun st _ l =>
      unorderedNameList ((linkedRows st l.window).filterMap fun (s, row) =>
        if row.index == s.current then some s.name else none))
  , ("window_activity_flag", fun _ s l => bool (hasAlert (linkAlertMask s l) 2))
  , ("window_bell_flag", fun _ s l => bool (hasAlert (linkAlertMask s l) 1))
  , ("window_end_flag", fun _ s l => bool ((s.links.getLast?.map Winlink.index) == some l.index))
  , ("window_flags", windowFlags true)
  , ("window_index", fun _ _ l => number l.index)
  , ("window_last_flag", fun _ s l => bool (s.lastWindows.head? == some l.index))
  , ("window_linked", fun st _ l => bool (1 < (linkedRows st l.window).length))
  , ("window_linked_sessions", fun st _ l => linkedSessionCount st l.window)
  , ("window_linked_sessions_list", fun st _ l =>
      unorderedNameList ((linkedRows st l.window).map (fun (s, _) => s.name)))
  , ("window_marked_flag", fun st s l => bool (markedLink st s l))
  , ("window_raw_flags", windowFlags false)
  , ("window_silence_flag", fun _ s l => bool (hasAlert (linkAlertMask s l) 4))
  , ("window_stack_index", fun _ s l => number (((s.lastWindows.idxOf? l.index).map (· + 1)).getD 0))
  , ("window_start_flag", fun _ s l => bool ((s.links.head?.map Winlink.index) == some l.index)) ]

def visibleRoot (w : Window) : Cell :=
  if w.zoom.isSome then .pane w.focus.active w.layout.root.sx w.layout.root.sy else w.layout.root

def windowRootJson (ctx : Context) (st : State) (w : Window) (root : Cell) : Option String :=
  let layout := { w.layout with root, paneOrder := some (w.panes.map Pane.id) }
  printV2 layout w.focus (paneBaseIndex ctx st w)

def windowRootJsonBytes (ctx : Context) (st : State) (w : Window) (root : Cell) : Option Bytes :=
  let layout := { w.layout with root, paneOrder := some (w.panes.map Pane.id) }
  layoutV2Bytes layout w.focus (paneBaseIndex ctx st w)

theorem windowRootJsonBytes_eq (ctx : Context) (st : State) (w : Window) (root : Cell) :
    windowRootJsonBytes ctx st w root = (windowRootJson ctx st w root).map bytes :=
  layoutV2Bytes_eq { w.layout with root, paneOrder := some (w.panes.map Pane.id) } w.focus (paneBaseIndex ctx st w)

def renderWindowRoot (ctx : Context) (st : State) (scope : Scope) (w : Window)
    (root : Cell) : Format.Value :=
  if scope.creator.any (fun c => c.control && !ctx.newLayouts c) then
    .text (layoutV1Bytes root)
  else
    text (windowRootJsonBytes ctx st w root)

def floatingWindowSize (w : Window) : Nat × Nat :=
  w.floating.elim (w.layout.root.sx, w.layout.root.sy) (fun l => (l.width, l.height))

def floatingWindowRoot (w : Window) (l : Floating.Layout) (visible : Bool) : Floating.Tree :=
  if visible && w.zoom.isSome then
    (l.live.map Prod.snd).getD (.pane w.focus.active ⟨0, 0, l.width, l.height⟩ false)
  else l.root

def floatingWindowJson (ctx : Context) (st : State) (w : Window)
    (l : Floating.Layout) (visible : Bool) : Option String :=
  let zOrder := if !visible && w.zoom.isSome && l.root.isFloat w.focus.active &&
      (l.live.map Prod.fst).getD w.focus.active == w.focus.active then
    w.focus.active :: l.zOrder.erase w.focus.active
  else l.zOrder
  (floatingWindowRoot w l visible).printV2 (w.panes.map Pane.id) zOrder w.focus (paneBaseIndex ctx st w)

def floatingWindowJsonBytes (ctx : Context) (st : State) (w : Window)
    (l : Floating.Layout) (visible : Bool) : Option Bytes :=
  let zOrder := if !visible && w.zoom.isSome && l.root.isFloat w.focus.active &&
      (l.live.map Prod.fst).getD w.focus.active == w.focus.active then
    w.focus.active :: l.zOrder.erase w.focus.active
  else l.zOrder
  floatingV2Bytes (floatingWindowRoot w l visible) (w.panes.map Pane.id) zOrder w.focus (paneBaseIndex ctx st w)

theorem floatingWindowJsonBytes_eq (ctx : Context) (st : State) (w : Window)
    (l : Floating.Layout) (visible : Bool) :
    floatingWindowJsonBytes ctx st w l visible = (floatingWindowJson ctx st w l visible).map bytes :=
  floatingV2Bytes_eq _ _ _ _ _

def renderFloatingWindow (ctx : Context) (st : State) (scope : Scope) (w : Window)
    (l : Floating.Layout) (visible : Bool) : Format.Value :=
  if scope.creator.any (fun c => c.control && !ctx.newLayouts c) then
    .text (floatingV1Bytes (floatingWindowRoot w l visible))
  else
    text (floatingWindowJsonBytes ctx st w l visible)

def windowLayout (ctx : Context) (st : State) (scope : Scope) (w : Window) : Format.Value :=
  w.floating.elim (renderWindowRoot ctx st scope w w.layout.root)
    (fun l => renderFloatingWindow ctx st scope w l false)

def windowVisibleLayout (ctx : Context) (st : State) (scope : Scope) (w : Window) : Format.Value :=
  w.floating.elim (renderWindowRoot ctx st scope w (visibleRoot w))
    (fun l => renderFloatingWindow ctx st scope w l true)

def manualSize (ctx : Context) (st : State) (w : Window) (vertical : Bool) : Format.Value :=
  if optionNumber ctx st (.window w.id) "window-size" != 2 then .text []
  else
    let value := w.layout.manual.map (fun (width, height) => if vertical then height else width)
    match value with
    | none => .outside .observation
    | some value => if value == 1 || value == 10000 then .outside .observation else number value

def windowVariables : List (String × (Context → State → Scope → Window → Format.Value)) :=
  [ ("window_cell_height", fun _ _ _ _ => number 32)
  , ("window_cell_width", fun _ _ _ _ => number 16)
  , ("window_height", fun _ _ _ w => number (floatingWindowSize w).2)
  , ("window_id", fun _ _ _ w => .text (objectId 64 w.id))
  , ("window_layout", windowLayout)
  , ("window_manual_height", fun ctx st _ w => manualSize ctx st w true)
  , ("window_manual_width", fun ctx st _ w => manualSize ctx st w false)
  , ("window_modal_pane", fun _ _ _ w => text ((w.floating.bind (·.modal)).map (objectId 37)))
  , ("window_name", fun _ _ _ w => .text w.name)
  , ("window_panes", fun _ _ _ w => number w.panes.length)
  , ("window_visible_layout", windowVisibleLayout)
  , ("window_width", fun _ _ _ w => number (floatingWindowSize w).1)
  , ("window_zoomed_flag", fun _ _ _ w => bool w.zoom.isSome) ]

mutual
def horizontalEdgePanes (top : Bool) : Cell → List Nat
  | .pane id _ _ => [id]
  | .node dir _ _ children => horizontalEdgeChildren top dir children
def horizontalEdgeChildren (top : Bool) (dir : Dir) : List Cell → List Nat
  | [] => []
  | child :: rest =>
    if dir == .lr then horizontalEdgePanes top child ++ horizontalEdgeChildren top dir rest
    else if top then
      let panes := horizontalEdgePanes top child
      if panes.isEmpty then horizontalEdgeChildren top dir rest else panes
    else
      let panes := horizontalEdgeChildren top dir rest
      if panes.isEmpty then horizontalEdgePanes top child else panes
end

def paneStatus (ctx : Context) (st : State) (window : Window) : Int :=
  optionNumber ctx st (.window window.id) "pane-border-status"

def normalizePaneStatus (status : Int) : Int :=
  if status == 1 || status == 2 then status else 0

def paneRectInStatus (status : Int) (root : Cell) (pane : Pane) : Option Rect := do
  let (_, rect) ← (root.panes 0 0).find? (fun (id, _) => id == pane.id)
  if (status == 1 || status == 2) &&
      (horizontalEdgePanes (status == 1) root).contains pane.id then
    return { rect with
      y := rect.y + (if status == 1 then 1 else 0)
      h := if rect.h > 1 then rect.h - 1 else rect.h }
  return rect

def paneRectIn (ctx : Context) (st : State) (window : Window) (root : Cell) (pane : Pane) : Option Rect :=
  paneRectInStatus (paneStatus ctx st window) root pane

def unzoomedPaneRectAt (status : Int) (w : Window) (p : Pane) : Option Rect :=
  (w.floating.bind fun l =>
    match l.root.lookup p.id with
    | some (r, true) => some r
    | some (r, false) => (l.root.tiles.bind fun root => paneRectInStatus status root p).or (some r)
    | none => l.actual.lookup p.id).orElse fun _ =>
    paneRectInStatus status w.layout.root p

def unzoomedPaneRect (ctx : Context) (st : State) (w : Window) (p : Pane) : Option Rect :=
  unzoomedPaneRectAt (paneStatus ctx st w) w p

def paneRect (ctx : Context) (st : State) (w : Window) (p : Pane) : Option Rect :=
  match w.floating with
  | none =>
    let cached := if p.id == w.focus.active then none else w.zoom.bind (fun rects => rects.lookup p.id)
    cached.orElse fun _ => paneRectIn ctx st w (visibleRoot w) p
  | some l =>
    let live := if w.zoom.isSome then
        if l.live.isSome then l.live.bind fun (_, tree) =>
          (tree.lookup p.id).map fun (r, _) => (l.liveApplied.lookup p.id).getD r
        else if p.id == w.focus.active then some ⟨0, 0, l.width, l.height⟩ else none
      else none
    live.orElse fun _ => (w.zoom.bind fun rects => rects.lookup p.id).orElse fun _ =>
      (l.actual.lookup p.id).orElse fun _ => paneRectIn ctx st w w.layout.root p

def paneIsFloating (w : Window) (id : Nat) : Bool :=
  w.floating.any fun l => (floatingWindowRoot w l true).isFloat id

def paneIsZoomTarget (w : Window) (id : Nat) : Bool :=
  w.zoom.isSome && (w.floating.bind fun l => l.live.map Prod.fst).getD w.focus.active == id

def floatingPaneRank (w : Window) (id : Nat) : Nat :=
  w.floating.elim 1 fun l =>
    let root := floatingWindowRoot w l true
    ((l.zOrder.takeWhile (· != id)).filter root.isFloat).length +
      if root.isFloat id then 0 else 1

def keptRect (st : State) (w : Window) (p : Pane) : Option Rect :=
  if w.zoom.isSome then none else st.keptRects.lookup p.id

def paneFormatRect (ctx : Context) (st : State) (w : Window) (p : Pane) : Option Rect :=
  (keptRect st w p).orElse fun _ =>
  let actual := paneRect ctx st w p
  if normalizePaneStatus (paneStatus ctx st w) == 0 then actual
  else
    let styled := w.floating.bind fun layout => do
      let root := floatingWindowRoot w layout true
      let (_, false) ← root.lookup p.id | none
      let tiles ← root.tiles
      paneRectIn ctx st w tiles p
    match styled with
    | some rect => some rect
    | none => actual

def withPaneRect (ctx : Context) (st : State) (window : Window) (pane : Pane)
    (render : Rect → Format.Value) : Format.Value :=
  (paneFormatRect ctx st window pane).map render |>.getD (.outside .observation)

def zoomHidden (w : Window) (p : Pane) : Bool :=
  (w.floating.bind (·.live)).elim (p.id != w.focus.active) (fun (_, tree) => (tree.lookup p.id).isNone) &&
    (w.zoom.bind fun rects => rects.lookup p.id).isSome

def paneSizeRect (ctx : Context) (st : State) (window : Window) (pane : Pane) : Option Rect :=
  if zoomHidden window pane || (keptRect st window pane).isSome then paneFormatRect ctx st window pane
  else (paneFormatRect ctx st window pane).bind (ScrollbarGeometry.project ctx st window pane)

def withPaneWidth (ctx : Context) (st : State) (window : Window) (pane : Pane)
    (render : Rect → Format.Value) : Format.Value :=
  (paneSizeRect ctx st window pane).map render |>.getD (.outside .observation)

def signed (value : Int) : Format.Value := .text (Format.decimal value)

def paneIsModal (w : Window) (id : Nat) : Bool :=
  w.floating.any (fun l => l.modal == some id)

def paneFlags (st : State) (window : Window) (pane : Pane) : Format.Value :=
  .text (flagBytes 42 (window.focus.active == pane.id) ++
    flagBytes 45 (window.focus.last.head? == some pane.id) ++
    flagBytes 90 (paneIsZoomTarget window pane.id) ++
    flagBytes 70 (paneIsFloating window pane.id) ++
    flagBytes 65 (st.floatOverZoom.contains pane.id || window.floating.any fun l => l.overZoom.contains pane.id) ++
    flagBytes 79 (paneIsModal window pane.id))

def paneOptionNumber (ctx : Context) (st : State) (w : Window) (p : Pane) (name : String) : Int :=
  (Options.options_get_number ctx.catalog st.options (.pane p.id) (bytes name)).toOption.getD
    (optionNumber ctx st (.window w.id) name)

def paneEdgeStatus (ctx : Context) (st : State) (w : Window) (p : Pane) : Int :=
  if !paneIsFloating w p.id then
    let status := paneStatus ctx st w
    if status == 3 || status == 4 then 0 else status
  else if paneOptionNumber ctx st w p "pane-border-lines" == 6 then 0
  else
    let status := paneOptionNumber ctx st w p "pane-border-status"
    if status == 3 then 1
    else if status == 4 then 2
    else status

def paneCommandList (command : Bytes) : Format.Value := Id.run do
  let (tokens, _) := Parse.lexAll {} .empty command 0
  let words := tokens.takeWhile (· != .newline)
  let some argv := words.mapM (fun
    | .word value | .equals value | .format value => some value
    | _ => none) | return .outside .observation
  if (bytes " ").intercalate (argv.map Parse.escape) != command then return .outside .observation
  return .text ((bytes " ").intercalate (argv.map Format.quoteSingle))

def paneVariables : List (String × (Context → State → Window → Pane → Format.Value)) :=
  [ ("history_collected", fun ctx st w p => number (PaneHistory.current ctx.catalog st w p).collected)
  , ("history_limit", fun ctx st w p => number (PaneHistory.current ctx.catalog st w p).limit)
  , ("history_size", fun ctx st w p => number (PaneHistory.current ctx.catalog st w p).size)
  , ("pane_active", fun _ _ w p => bool (w.focus.active == p.id))
  , ("pane_at_bottom", fun ctx st w p => withPaneRect ctx st w p fun r =>
      bool ((signedOffset32 r.y + (r.h : Int)) ==
        ((floatingWindowSize w).2 : Int) - (if paneEdgeStatus ctx st w p == 2 then 1 else 0)))
  , ("pane_at_left", fun ctx st w p => withPaneWidth ctx st w p fun r =>
      bool (signedOffset32 r.x == 0))
  , ("pane_at_right", fun ctx st w p => withPaneWidth ctx st w p fun r =>
      bool (signedOffset32 r.x + (r.w : Int) == ((floatingWindowSize w).1 : Int)))
  , ("pane_at_top", fun ctx st w p => withPaneRect ctx st w p fun r =>
      bool (signedOffset32 r.y == (if paneEdgeStatus ctx st w p == 1 then 1 else 0)))
  , ("pane_bottom", fun ctx st w p => withPaneRect ctx st w p fun r =>
      signed (signedOffset32 r.y + (r.h : Int) - 1))
  , ("pane_current_path", fun _ _ _ p => if p.pid == 0 || p.dead then .missing else recordedPath p.startPath)
  , ("pane_flags", fun _ st => paneFlags st)
  , ("pane_floating_flag", fun _ _ w p => bool (paneIsFloating w p.id))
  , ("pane_height", fun ctx st w p => withPaneRect ctx st w p fun r => number r.h)
  , ("pane_id", fun _ _ _ p => .text (objectId 37 p.id))
  , ("pane_index", fun ctx st w p => fromObject (panePosition ctx st w p) number)
  , ("pane_input_off", fun _ _ _ p => bool p.inputOff)
  , ("pane_last", fun _ _ w p => bool (w.focus.last.head? == some p.id))
  , ("pane_left", fun ctx st w p => withPaneWidth ctx st w p fun r => signed (signedOffset32 r.x))
  , ("pane_marked", fun _ st _ p => bool ((validMark st).any (·.pane == p.id)))
  , ("pane_marked_set", fun _ st _ _ => bool (validMark st).isSome)
  , ("pane_modal_flag", fun _ _ w p => bool (paneIsModal w p.id))
  , ("pane_pipe", fun _ _ _ _ => bool false)
  , ("pane_right", fun ctx st w p => withPaneWidth ctx st w p fun r =>
      signed (signedOffset32 r.x + (r.w : Int) - 1))
  , ("pane_start_command", fun _ _ _ p => .text p.startCommand)
  , ("pane_start_path", fun _ _ _ p => recordedPath p.startPath)
  , ("pane_synchronized", fun ctx st _ p => bool (optionNumber ctx st (.pane p.id) "synchronize-panes" != 0))
  , ("pane_top", fun ctx st w p => withPaneRect ctx st w p fun r => signed (signedOffset32 r.y))
  , ("pane_unzoomed_height", fun ctx st w p =>
      (unzoomedPaneRect ctx st w p).map (fun r => number r.h) |>.getD (.outside .observation))
  , ("pane_unzoomed_width", fun ctx st w p =>
      ((unzoomedPaneRect ctx st w p).bind (ScrollbarGeometry.project ctx st w p)).map (fun r => number r.w)
        |>.getD (.outside .observation))
  , ("pane_width", fun ctx st w p => withPaneWidth ctx st w p fun r => number r.w)
  , ("pane_x", fun ctx st w p => withPaneWidth ctx st w p fun r => signed (signedOffset32 r.x))
  , ("pane_y", fun ctx st w p => withPaneRect ctx st w p fun r => signed (signedOffset32 r.y))
  , ("pane_z", fun _ _ w p =>
      number (floatingPaneRank w p.id))
  , ("pane_zoomed_flag", fun _ _ w p => bool (paneIsZoomTarget w p.id)) ]

def sessionVariable (entry : String × (State → Session → Format.Value)) : String × Variable :=
  (entry.1, fun _ st scope => fromObject scope.session (entry.2 st))

def linkVariable (entry : String × (State → Session → Winlink → Format.Value)) : String × Variable :=
  (entry.1, fun _ st scope => fromObject scope.link (fun (s, l) => entry.2 st s l))

def windowVariable (entry : String × (Context → State → Scope → Window → Format.Value)) :
    String × Variable :=
  (entry.1, fun ctx st scope => fromObject scope.window (entry.2 ctx st scope))

def paneVariable (entry : String × (Context → State → Window → Pane → Format.Value)) :
    String × Variable :=
  (entry.1, fun ctx st scope => fromObject scope.pane (fun (w, p) => entry.2 ctx st w p))

def stateVariables : List (String × Variable) :=
  [ ("next_session_id", fun _ st _ => .text (objectId 36 st.nextSession))
  , ("server_sessions", fun _ st _ => number st.sessions.length)
  , ("session_format", fun _ _ scope => bool (scope.kind == .session))
  , ("window_format", fun _ _ scope => bool (scope.kind == .window))
  , ("pane_format", fun _ _ scope => bool (scope.kind == .pane)) ] ++
  sessionVariables.map sessionVariable ++ linkVariables.map linkVariable ++
  windowVariables.map windowVariable ++ paneVariables.map paneVariable

def controlClient (scope : Scope) (render : Client → Format.Value) : Format.Value :=
  fromObject scope.client fun client =>
    if client.control || (client.session.isNone && client.tty.isEmpty) then render client
    else .outside .observation

def clientVariables : List (String × Variable) :=
  [ ("client_control_mode", fun _ _ scope => fromObject scope.client (fun c => bool c.control))
  , ("client_height", fun _ _ scope => controlClient scope (fun _ => .missing))
  , ("client_width", fun _ _ scope => fromObject scope.client (fun c => number c.width))
  , ("client_session", fun _ st scope => fromObject scope.client fun c =>
      text ((c.session.bind (sessionById st)).map Session.name))
  , ("session_active", fun _ _ scope => fromObject scope.client fun c =>
      fromObject scope.session (fun s => bool (c.session == some s.id))) ]

end Tmuxspec.Server.Formats
