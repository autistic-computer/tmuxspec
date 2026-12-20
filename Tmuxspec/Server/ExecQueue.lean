import Tmuxspec.Server.Exec
import Tmuxspec.Server.AlertsQueue
import Tmuxspec.Server.Events

namespace Tmuxspec.Server.Exec

open Parse (bytes)

structure Caller where
  directory : Option Bytes := none
  home : Option Bytes := none
  environment : Env.ClientEnvironment := ∅

structure QueueInputs where
  files : List (Bytes × Bytes) := []
  shells : List (Bytes × (Nat × List Bytes)) := []
  notes : Bool := false
  fuel : Nat := 1000
  build : Queue.Builder := Queue.buildParsed
  callers : List (Option Bytes × Caller) := []
  requireCallerDirectory : Bool := false
  accounts : List (Bool × Nat × Bytes) := []
  clientOverlay : Client → Bool := fun _ => false

def lookupAccount (rows : List (Bool × Nat × Bytes)) (group : Bool) (name : Bytes) :
    Option (Nat × Bytes) :=
  rows.findSome? fun (kind, id, canonical) =>
    if kind == group && canonical == name then some (id, canonical) else none

def lookupAccountId (rows : List (Bool × Nat × Bytes)) (group : Bool) (id : Nat) : Option Bytes :=
  rows.findSome? fun (kind, key, name) => if kind == group && key == id then some name else none

def callerKey (st : State) (client : Option Nat) : Option Bytes :=
  (client.bind (st.clients[·]?)).map Client.name

def caller (inputs : QueueInputs) (st : State) (client : Option Nat) : Caller :=
  (Queue.get inputs.callers (callerKey st client)).getD {}

def callerInvocation (inputs : QueueInputs) (st : State) (inv : Invocation) : Invocation :=
  let src := caller inputs st inv.client
  { inv with callerDirectory := inv.callerDirectory.or src.directory, callerHome := inv.callerHome.or src.home }

def queueOnly (name : Bytes) : Bool :=
  (["if-shell", "run-shell", "source-file", "wait-for"].map bytes).contains name

structure QueuedClientKey where
  name : Bytes
  created : Nat
  key : Keys.Key
  remaining : List Keys.Key
  batch : Keys.ClientBatch

def QueuedClientKey.next (input : QueuedClientKey) : Option QueuedClientKey :=
  match input.remaining with
  | key :: remaining => some { input with key, remaining }
  | [] =>
    if input.batch.repetitions ≤ 1 then none else
    match input.batch.keys with
    | [] => none
    | key :: remaining =>
      some { input with key, remaining, batch.repetitions := input.batch.repetitions - 1 }

structure ClientKeyQueue where
  pending : List (Nat × QueuedClientKey) := []
  events : List (Nat × Keys.Key) := []

structure QueueState extends Queue.QState where
  keys : Keys.Store
  clientKeys : ClientKeyQueue := {}

inductive QueueResult where
  | done (state : QueueState)
  | blocked (state : QueueState)
  | outside (reason : Bytes)
  | rejected (check : InvariantCheck)
  | exhausted

def queueFull (st : State) (data : Queue.QueueData) (keys : Keys.Store) : Full :=
  let old := data.environment
  let parsed := Env.toParseEnv old.global
  let environment := if parsed.vars == data.env.vars then old
    else { old with global := Env.environ_copy (Env.fromParseEnv data.env) old.global }
  ⟨st, reconcileEnvironment st environment, data.buffers, keys⟩

def queued (full : Full) : QueueState :=
  { state := full.state
    queue := {
      environment := full.environment
      buffers := full.buffers
      env := Env.toParseEnv full.environment.global
      capture := true }
    keys := full.keys }

def asStep (r : Result) : Step :=
  { state := r.full.state, status := if r.status == .ok then .ok else .error
    lines := r.lines, error := r.error, current := r.current, events := r.events }

def bufferOccurrences (result : Result) : List Events.Occurrence :=
  result.bufferEvents.map fun event =>
    (result.full.state, match event with
      | .changed name => .pasteBufferChanged name
      | .deleted name => .pasteBufferDeleted name)

def clientOccurrences (before after : State) (events : List Bytes) (sameAttach : Option Nat) :
    List Events.Occurrence :=
  let changes := before.clients.zipIdx.filterMap fun (old, oldIndex) => do
    let (new, index) ← after.clients.zipIdx.find? (fun (c, _) => sameDispositionClient old c)
    let sid ← new.session
    if old.session == some sid && sameAttach != some oldIndex then none
    else some (after, Events.Event.clientSessionChanged index sid old.session)
  let exits := before.clients.filterMap fun old =>
    if old.session.isSome && !after.clients.any (sameDispositionClient old) then
      some (before, Events.Event.clientDetached old.name)
    else none
  if events.contains (bytes "client-session-changed") then changes ++ exits else exits

def visiblePaneSize (g : Given) (st : State) (w : Window) (id : Nat) : Option (Nat × Nat) := do
  let pane ← paneIn w id
  let ctx : Formats.Context := { catalog := g.catalog, convert := g.convert, environment := {} }
  let rect ← Formats.paneSizeRect ctx st w pane
  return (rect.w, rect.h)

def fixVisiblePanes (g : Given) (before after : State) (old new : Window) (order : List Nat) :
    List Events.Occurrence :=
  order.flatMap fun pane =>
    match visiblePaneSize g before old pane, visiblePaneSize g after new pane with
    | some oldSize, some newSize => Events.paneResize after new.id pane oldSize newSize
    | _, _ => []

def unzoomOccurrences (g : Given) (st : State) (w : Window) : List Events.Occurrence :=
  let plain := w.floating.elim (Panes.unzoom w) (Panes.mixedUnzoom w)
  let snap := replaceWindow st plain
  fixVisiblePanes g st snap w plain (plain.panes.map Pane.id) ++
    [(snap, .windowUnzoomed plain.id), Events.layoutChange snap plain]

def zoomInOccurrences (g : Given) (before after : State) (old new : Window) (unfitted : Option Nat := none) :
    List Events.Occurrence :=
  (new.panes.map Pane.id).flatMap (fun pane =>
    if some pane == unfitted then
      (visiblePaneSize g after new pane).elim [] (Events.paneResize after new.id pane (Events.rootSize new))
    else fixVisiblePanes g before after old new [pane]) ++
    [(after, .windowZoomed new.id), Events.layoutChange after new]

def resizeOccurrences (g : Given) (before after : State) (old new : Window) :
    List Events.Occurrence :=
  let unzoomed := if old.zoom.isSome then old.floating.elim (Panes.unzoom old) (Panes.mixedUnzoom old) else old
  let midBefore := if old.zoom.isSome then replaceWindow before unzoomed else before
  let midNew := if new.zoom.isSome then new.floating.elim (Panes.unzoom new) (Panes.mixedUnzoom new) else new
  let midAfter := if new.zoom.isSome then replaceWindow after midNew else after
  (if old.zoom.isSome then unzoomOccurrences g before old else []) ++
    fixVisiblePanes g midBefore midAfter unzoomed midNew (midNew.panes.map Pane.id) ++
    (if new.zoom.isSome then zoomInOccurrences g midAfter after midNew new else []) ++
    [Events.layoutChange after new,
      (after, .windowResized new.id (Events.rootSize old) (Events.rootSize new))]

def resizedOccurrences (g : Given) (before after : State) (applied : List Nat := []) :
    List Events.Occurrence :=
  after.windows.flatMap fun w =>
    match windowById before w.id with
    | none => []
    | some old =>
      if !applied.contains w.id && Events.rootSize old == Events.rootSize w then []
      else resizeOccurrences g before after old w

def killSessionResizeOccurrences (g : Given) (before after : State) (applied : List Nat) :
    List Events.Occurrence :=
  let resizeStart := { after with windows := before.windows }
  resizedOccurrences g resizeStart after applied

def zoomPaneChange (after : State) (old : Window) : List Events.Occurrence :=
  ((windowById after old.id).filter (fun w => w.focus.active != old.focus.active)).toList.map
    fun w => (after, .windowPaneChanged w.id w.focus.active (some old.focus.active))

def zoomOccurrences (g : Given) (before : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (lifecycle : List Events.Occurrence) : Option (List Events.Occurrence) := do
  if Panes.isZoomToggle cmd then
    let (_, old) ← Panes.zoomTarget g before inv cmd 't' .pane
    let w ← windowById step.state old.id
    return zoomPaneChange step.state old ++
      if old.zoom.isSome != w.zoom.isSome then
        if w.zoom.isSome then zoomInOccurrences g before step.state old w
        else fixVisiblePanes g before step.state old w (w.panes.map Pane.id) ++
          [(step.state, .windowUnzoomed w.id), Events.layoutChange step.state w]
      else []
  let hasZoom := step.events.contains (bytes "window-zoomed")
  let hasUnzoom := step.events.contains (bytes "window-unzoomed")
  if !hasZoom && !hasUnzoom then none
  else
    let plan := Panes.zoomPlan g before inv (Events.splitTraceCommand cmd)
    let cycled := (plan.cycle.filter (·.zoom.isSome)).flatMap fun w =>
      let plain := w.floating.elim (Panes.unzoom w) (Panes.mixedUnzoom w)
      let again := if w.floating.isSome then { w with zoom := (Panes.zoom g before plain).zoom }
        else Panes.zoom g before plain
      unzoomOccurrences g before w ++
        zoomInOccurrences g (replaceWindow before plain) (replaceWindow before again) plain again
    let leaving := plan.leave.filter (·.zoom.isSome)
    let entering := step.state.windows.filter (fun w =>
      w.zoom.isSome && plan.resume.contains w.id)
    let resizeWindow := Sessions.entryName cmd == bytes "resize-window"
    let unfitted := if Sessions.entryName cmd == bytes "split-window" && Sessions.has cmd 'Z' then
      some before.nextPane else none
    let plain := lifecycle.map fun (snapshot, event) =>
      (Panes.zoomState snapshot fun w =>
        let enters := entering.any (·.id == w.id)
        if (leaving.any (·.id == w.id) || enters) && !(resizeWindow && enters)
          then none else w.zoom, event)
    return cycled ++ leaving.flatMap (unzoomOccurrences g before) ++ plain ++
      entering.flatMap fun w =>
        let unzoomed := w.floating.elim (Panes.unzoom w) (Panes.mixedUnzoom w)
        zoomInOccurrences g (replaceWindow step.state unzoomed) step.state unzoomed w unfitted

def closingZoomedWindows (before after : State) (cmd : Parse.Cmd) : List Window :=
  if Sessions.entryName cmd != bytes "kill-window" then []
  else before.windows.filter fun w => w.zoom.isSome && (windowById after w.id).isNone

def killSessionOccurrences (before after : State) (events : List Events.Occurrence)
    (retiredByWindow : Bool := false) :
    List Events.Occurrence :=
  let (_, ordered) := events.foldl (fun (prior, ordered) (snapshot, event) =>
    match event with
    | .sessionClosed _ =>
      let changes := (clientOccurrences prior snapshot [bytes "client-session-changed"] none).filterMap
        fun (state, event) => match event with
          | .clientSessionChanged client sid old =>
            some (state, .clientSessionChanged client sid (if retiredByWindow then none else old))
          | _ => none
      (snapshot, ordered ++ changes ++ [(snapshot, event)])
    | .clientSessionChanged .. => (snapshot, ordered ++ [(snapshot, event)])
    | _ => (prior, ordered ++ [(snapshot, event)])) (before, [])
  ordered ++ clientOccurrences before after [] none

def layoutChangesFocus (cmd : Parse.Cmd) (step : Step) : Bool :=
  Sessions.entryName cmd == bytes "select-layout" && step.events.contains (bytes "window-pane-changed")

def mixedKillAllOccurrences (g : Given) (before : State) (old final : Window)
    (step : Step) : List Events.Occurrence :=
  let leaving := if old.zoom.isSome && step.events.contains (bytes "window-unzoomed") then
      unzoomOccurrences g before old else []
  let plain := old.floating.elim (Panes.unzoom old) (Panes.mixedUnzoom old)
  let killed := (old.panes.map Pane.id).filter fun id => !final.panes.any (·.id == id)
  let init := replaceWindow before plain
  let (_, notes) := killed.foldl (fun (acc : State × List Events.Occurrence) id =>
    let (cur, out) := acc
    match windowById cur old.id with
    | none => acc
    | some w =>
      match w.floating >>= fun l => Panes.removeFromMixed cur w l id
          (Formats.paneStatus (Panes.zoomContext g) cur w) with
      | none => acc
      | some (next, _) =>
        match windowById next old.id with
        | none => (next, out)
        | some w' =>
          let floating := w'.floating.map fun l => { l with modal := w.floating.bind (·.modal) }
          let closeW := { w' with focus := w.focus, panes := w.panes, floating, tiledZOrder := w.tiledZOrder, tiledOrderValid := w.tiledOrderValid }
          let closeSnap := replaceWindow cur closeW
          (next, out ++ fixVisiblePanes g cur closeSnap w closeW (w'.panes.map Pane.id) ++
            [Events.layoutChange closeSnap closeW] ++ zoomPaneChange next w)) (init, [])
  leaving ++ notes

def mixedResizePane (g : Given) (before after : State) (inv : Invocation) (step : Step)
    (cmd : Parse.Cmd) : Option (List Events.Occurrence) := do
  if Sessions.has cmd 'T' || Sessions.has cmd 'M' || Panes.isZoomToggle cmd then none
  let fg := Panes.floatingTargetGiven g before cmd
  let (target, old) ← Events.paneTargetWindow fg before inv cmd
  let some l := old.floating | none
  let pane ← target.pane
  if old.zoom.isSome && Formats.paneIsFloating old pane then
    if step.status == .error then return []
    let w ← windowById after old.id
    return fixVisiblePanes g before after old w (w.panes.map Pane.id) ++ [Events.layoutChange after w]
  let leaving := if old.zoom.isSome && step.events.contains (bytes "window-unzoomed") then
      unzoomOccurrences g before old else []
  let plain := if old.zoom.isSome then Panes.mixedUnzoom old l else old
  let l' := plain.floating.getD l
  let mut curW := plain
  let mut curSt := if old.zoom.isSome then replaceWindow before plain else before
  let mut out := []
  if !l'.root.isFloat pane then
    if let some tile := l'.root.tiles then
      let mut layout := { old.layout with root := tile, manual := none }
      let targetW := { old with layout }
      let extra := Panes.scrollbarExtra fg before old
      for argument in Panes.paneResizeArguments fg before targetW cmd pane do
        let .ok command := argument | return leaving ++ out
        let .done _ := layout.exec command extra | continue
        layout := Panes.resizeBorderStep (Panes.paneBorder fg before old) layout command extra
        let root := (l'.root.restoreTileSizes (layout.root.panes 0 0)).fixOffsets 0 0
        let snapW := { Panes.unzoom old with
          floating := some ({ l' with root }.fixStatus (Formats.paneStatus (Panes.zoomContext g) before old)) }
        let snapSt := replaceWindow before snapW
        out := out ++ fixVisiblePanes g curSt snapSt curW snapW (snapW.panes.map Pane.id) ++
          [Events.layoutChange snapSt snapW]
        curW := snapW
        curSt := snapSt
  if step.status == .error then return leaving ++ out
  let w ← windowById after old.id
  return leaving ++ out ++ fixVisiblePanes g curSt after curW w (w.panes.map Pane.id) ++
    [Events.layoutChange after w]

def mixedJoinWithin (g : Given) (before after : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Option (List Events.Occurrence) := do
  let fg := Panes.floatingTargetGiven g before cmd
  let (source, src) ← Panes.zoomTarget fg before inv cmd 's' .pane { defaultMarked := true }
  let (target, dst) ← Panes.zoomTarget fg before inv cmd 't' .pane
  let sid ← source.pane
  let tid ← target.pane
  if src.id != dst.id || sid == tid then none
  let layout ← dst.floating
  let w ← windowById after dst.id
  let old := Panes.mixedUnzoom dst layout
  let layout := old.floating.getD layout
  let plain := replaceWindow before old
  let reference := Panes.mixedSplitReference cmd layout
    (((layout.root.lookup tid).map (fun (r, _) => Floating.dimension r (Panes.axis cmd))).getD 0)
  let size ← (Panes.splitSize fg plain inv cmd target reference).bind Except.toOption
  let root ← Panes.reserveMixedTile fg plain old cmd layout.root tid before.nextPane size
  let closed ← Panes.removeFloatMetadata { layout with root } sid
  let vacant := { old with floating := some (closed.fixStatus (Formats.paneStatus (Panes.zoomContext g) plain old)) }
  let snap := replaceWindow plain vacant
  let leaving := if dst.zoom.isSome then unzoomOccurrences g before dst else []
  let selection := if Sessions.has cmd 'd' then [] else
    match target.session >>= sessionById before, target.link with
    | some s, some l => (Events.selected before s l.index).2
    | _, _ => []
  let assigned := { w with focus := old.focus }
  let filled := replaceWindow before assigned
  return leaving ++ fixVisiblePanes g plain snap old vacant (old.panes.map Pane.id) ++
    [(snap, .windowLayoutChanged w.id true (some before.nextPane))] ++
    fixVisiblePanes g snap filled vacant assigned (assigned.panes.map Pane.id) ++
    Events.paneChange after old w ++ selection ++ [Events.layoutChange after w, Events.layoutChange after w]

def swapOccurrences (g : Given) (before after : State) (inv : Invocation) (step : Step)
    (cmd : Parse.Cmd) : Option (List Events.Occurrence) := do
  let fg := Panes.floatingTargetGiven g before cmd
  let (source, origin) ← Panes.zoomTarget fg before inv cmd 's' .pane { defaultMarked := true }
  let (target, dst) ← Panes.zoomTarget fg before inv cmd 't' .pane
  let t ← target.pane
  let directional := Sessions.has cmd 'U' || Sessions.has cmd 'D'
  let src := if directional then dst else origin
  if [src, dst].all (fun w => w.zoom.isNone && w.floating.isNone) then none
  let s ← if directional then
      let tiles := dst.floating.elim dst.layout.paneIds fun l =>
        (dst.panes.map Pane.id).filter (!l.root.isFloat ·)
      some (Panes.adjacentId tiles t (Sessions.has cmd 'D'))
    else source.pane
  let windows := if src.id == dst.id then [src] else [src, dst]
  let plain := fun (w : Window) =>
    if w.zoom.isSome then w.floating.elim (Panes.unzoom w) (Panes.mixedUnzoom w) else w
  let leaving := if step.events.contains (bytes "window-unzoomed") then
      (windows.reverse.filter (·.zoom.isSome)).flatMap (unzoomOccurrences g before) else []
  let finals := windows.filterMap fun old => (windowById after old.id).map (old, ·)
  let entering := if step.events.contains (bytes "window-zoomed") then
      finals.flatMap fun (old, w) =>
        if old.zoom.isSome && w.zoom.isSome then
          zoomInOccurrences g (replaceWindow after (plain w)) after (plain w) w else []
    else []
  if step.status != .ok || s == t then return leaving ++ entering
  let mid := windows.foldl (fun st w => replaceWindow st (plain w)) before
  let fixed := finals.foldl (fun st (_, w) => replaceWindow st (plain w)) after
  let view := finals.foldl (fun st (old, w) => replaceWindow st { plain w with focus := old.focus }) after
  let fromSize ← visiblePaneSize g mid (plain src) s
  let toSize ← visiblePaneSize g mid (plain dst) t
  let twice : Option (List Events.Occurrence) := do
    if !Sessions.has cmd 'd' || src.id != dst.id ||
        (step.events.filter (· == bytes "window-pane-changed")).length != 2 then none
    let w ← windowById after dst.id
    let between := { w with focus := dst.focus.select t }
    return Events.paneChange (replaceWindow after between) dst between ++ Events.paneChange after between w
  let active := twice.getD (windows.flatMap (zoomPaneChange after))
  let fixes := finals.flatMap fun (old, w) =>
    let opened := plain w
    (opened.panes.map Pane.id).flatMap fun p =>
      let copy := if p == s then some toSize else if p == t then some fromSize
        else visiblePaneSize g mid (plain old) p
      match copy, visiblePaneSize g fixed opened p with
      | some oldSize, some newSize => Events.paneResize fixed w.id p oldSize newSize
      | _, _ => []
  let moved := if src.id == dst.id then [] else
    [(after, .paneMoved s src.id dst.id (source.link.map (·.index)) (target.link.map (·.index))),
     (after, .paneMoved t dst.id src.id (target.link.map (·.index)) (source.link.map (·.index)))]
  let layouts := finals.map fun (old, w) =>
    let base := if w.zoom.isSome && step.events.contains (bytes "window-zoomed") then
        let opened := plain w
        { opened with floating := opened.floating.map fun l =>
            (plain old).floating.elim l fun was => l.reorder (was.zOrder.map (Cell.swapId s t)) }
      else w
    Events.layoutChange (replaceWindow after base) base
  return leaving ++ Events.paneResize view dst.id s fromSize toSize ++
    Events.paneResize view src.id t toSize fromSize ++ active ++ fixes ++ moved ++ layouts ++ entering

def mixedOccurrences (g : Given) (before after : State) (inv : Invocation) (step : Step)
    (cmd : Parse.Cmd) : Option (List Events.Occurrence) := do
  let name := Sessions.entryName cmd
  if name == bytes "swap-pane" then
    if let some events := swapOccurrences g before after inv step cmd then return events
  if name == bytes "resize-pane" then
    if (Panes.zoomTarget (Panes.floatingTargetGiven g before cmd) before inv cmd 't' .pane).isNone then
      return []
    if let some evs := mixedResizePane g before after inv step cmd then return evs
  if name == bytes "move-pane" && !Sessions.has cmd 'M' && Panes.floatMoveFlags.any (Sessions.has cmd) then
    if step.status != .ok || !step.events.contains (bytes "window-layout-changed") then
      return []
    let fg := Panes.floatingTargetGiven g before cmd
    let some (_, old) := Panes.zoomTarget fg before inv cmd 't' .pane | return []
    let some w := windowById after old.id | return []
    return fixVisiblePanes g before after old w (w.panes.map Pane.id) ++ [Events.layoutChange after w]
  let isJoin := name == bytes "join-pane" || name == bytes "move-pane"
  if isJoin && step.status == .ok && !Sessions.has cmd 'M' then
    if let some events := mixedJoinWithin g before after inv cmd then return events
  if !["new-pane", "break-pane", "join-pane", "move-pane", "split-window", "resize-pane", "resize-window",
      "kill-pane", "swap-pane", "rotate-window", "select-pane", "last-pane", "select-layout",
      "next-layout", "previous-layout"].any (fun word => bytes word == name) then none
  else
    let signature := fun (st : State) (w : Window) =>
      w.floating.map fun l => (Events.floatingLayoutText st w l true false,
        Events.floatingLayoutText st w l true true)
    let windows := after.windows.filter fun w =>
      let prior := windowById before w.id
      (w.floating.isSome || prior.any (·.floating.isSome)) &&
        prior.all (fun old => old.focus.active != w.focus.active ||
          old.zoom.isSome != w.zoom.isSome || signature before old != signature after w)
    if windows.isEmpty then none
    else
    let isArrange := name == bytes "select-layout" || name == bytes "next-layout" ||
      name == bytes "previous-layout"
    let toggle := Panes.isZoomToggle cmd
    let leavingOf := fun (w : Window) =>
      (windowById before w.id).toList.flatMap fun old =>
        if !toggle && old.zoom.isSome && step.events.contains (bytes "window-unzoomed") then
          unzoomOccurrences g before old else []
    let focusOf := fun (w : Window) =>
      (windowById before w.id).toList.flatMap (zoomPaneChange after)
    let zoomSplit := name == bytes "split-window" && Sessions.has cmd 'Z' &&
      step.events.contains (bytes "window-zoomed")
    let enteringOf := fun (w : Window) =>
      if !toggle && w.zoom.isSome && step.events.contains (bytes "window-zoomed") then
        let unzoomed := w.floating.elim (Panes.unzoom w) (Panes.mixedUnzoom w)
        zoomInOccurrences g (replaceWindow after unzoomed) after unzoomed w
          (if zoomSplit then some before.nextPane else none)
      else []
    let birthOf := fun (w : Window) =>
      if (name == bytes "new-pane" || name == bytes "split-window") && before.nextPane < after.nextPane then
        match paneIn w before.nextPane with
        | none => []
        | some pane =>
          let prior := windowById before w.id
          let plainOld := prior.map fun old =>
            if old.zoom.isSome && step.events.contains (bytes "window-unzoomed") then
              old.floating.elim (Panes.unzoom old) (Panes.mixedUnzoom old)
            else old
          let midBefore := plainOld.elim before (replaceWindow before)
          let unfit := zoomSplit && w.zoom.isSome
          let fit := if unfit then w.floating.elim (Panes.unzoom w) (Panes.mixedUnzoom w) else w
          let fitState := if unfit then replaceWindow after fit else after
          let fitted := w.panes.flatMap fun p =>
            if p.id == pane.id then
              if unfit then [] else
              (visiblePaneSize g after w pane.id).elim []
                (Events.paneResize after w.id pane.id (Events.rootSize (prior.getD w)))
            else
              plainOld.toList.flatMap fun old => fixVisiblePanes g midBefore fitState old fit [p.id]
          let fg := Panes.floatingTargetGiven g before cmd
          let resolved := (Events.resolve fg before inv cmd 't' .pane).bind fun target => do
            let s ← target.session >>= sessionById after
            let link ← target.link >>= fun l => linkAt s l.index
            return (s, link)
          let owner := resolved.orElse fun _ =>
            after.sessions.findSome? fun s => (s.links.find? (·.window == w.id)).map (s, ·)
          fitted ++ owner.toList.map fun (s, link) =>
            Events.newPaneEvent after s link pane cmd (Sessions.defaultShell g before s)
      else []
    let resizedIn := fun (w : Window) (reversed : Bool) =>
      if name == bytes "new-pane" || name == bytes "split-window" || toggle then [] else
      match windowById before w.id with
      | none => []
      | some old =>
        let plainOld := if old.zoom.isSome && step.events.contains (bytes "window-unzoomed") then
            old.floating.elim (Panes.unzoom old) (Panes.mixedUnzoom old)
          else old
        let plainNew := if w.zoom.isSome && step.events.contains (bytes "window-zoomed") then
            w.floating.elim (Panes.unzoom w) (Panes.mixedUnzoom w)
          else w
        let ids := plainNew.panes.map Pane.id
        fixVisiblePanes g (replaceWindow before plainOld) (replaceWindow after plainNew)
          plainOld plainNew (if reversed then ids.reverse else ids)
    let resizedOf := fun (w : Window) => resizedIn w false
    let layoutCount := (step.events.filter (· == bytes "window-layout-changed")).length
    let zoomLayoutCount := (step.events.filter fun e =>
      e == bytes "window-unzoomed" || e == bytes "window-zoomed").length
    let hasOwnLayout := zoomLayoutCount < layoutCount
    let layoutOf := fun (w : Window) =>
      let prior := windowById before w.id
      let early := name == bytes "kill-pane" &&
        step.events.idxOf (bytes "window-layout-changed") < step.events.idxOf (bytes "window-pane-changed")
      let base := if !toggle && w.zoom.isSome && step.events.contains (bytes "window-zoomed") then
          w.floating.elim (Panes.unzoom w) (Panes.mixedUnzoom w)
        else w
      let base := if (name == bytes "new-pane" || name == bytes "split-window") &&
          before.nextPane < after.nextPane && w.zoom.isSome then
        let floating := base.floating.map fun layout =>
          match prior with
          | none => layout
          | some old =>
            let raw := Panes.floatLayoutOf g before old
            let plain := (Panes.mixedUnzoom old raw).floating.getD raw
            { layout with zOrder := Panes.floatSpawnStack plain (!layout.root.isFloat before.nextPane) before.nextPane }
        { base with floating }
        else base
      let base := if early then
          let paneState := if Sessions.has cmd 'a' then base else prior.getD base
          { base with
            focus := (prior.map Window.focus).getD base.focus
            panes := paneState.panes
            tiledZOrder := paneState.tiledZOrder, tiledOrderValid := paneState.tiledOrderValid
            floating := prior.elim base.floating fun old =>
              base.floating.map fun l => { l with modal := old.floating.bind (·.modal) } }
        else base
      if toggle then
        match prior with
        | some old =>
          if old.zoom.isSome != w.zoom.isSome then
            if w.zoom.isSome then zoomInOccurrences g before after old w
            else fixVisiblePanes g before after old w (w.panes.map Pane.id) ++
              [(after, .windowUnzoomed w.id), Events.layoutChange after w]
          else []
        | none => []
      else if hasOwnLayout then
        let snapshot := replaceWindow (if early then before else after) base
        let single := [Events.layoutChange snapshot base]
        if isArrange && prior.any (fun old => Events.extraArrangeLayout before cmd old w (Panes.textOf name)) then
          single ++ single
        else single
      else []
    if name == bytes "break-pane" && !Sessions.has cmd 'W' then
      let fg := Panes.floatingTargetGiven g before cmd
      let broken := (Events.breakTrace fg before inv cmd after).getD []
      let source := Panes.zoomTarget fg before inv cmd 's' .pane
      let adjusted := match source with
        | some (target, old) =>
          match old.floating with
          | none => broken
          | some layout =>
            let plain := Panes.mixedUnzoom old layout
            let plainState := replaceWindow before plain
            broken.flatMap fun (snap, ev) => match ev with
              | .paneResized .. => []
              | .windowLayoutChanged wid true _ =>
                match windowById snap wid, windowById after wid with
                | some previous, some w =>
                  let close := replaceWindow snap { previous with floating := w.floating, zoom := none }
                  fixVisiblePanes g plainState close plain w (w.panes.map Pane.id) ++ [(close, ev)]
                | _, _ => [(snap, ev)]
              | .windowCreated wid =>
                let resized : Option (List Events.Occurrence) := do
                  let id ← target.pane
                  let w ← windowById snap wid
                  let oldSize ← visiblePaneSize g plainState plain id
                  let newSize ← visiblePaneSize g snap w id
                  pure (Events.paneResize snap wid id oldSize newSize)
                resized.getD [] ++ [(snap, ev)]
              | _ => [(snap, ev)]
        | none => broken
      return windows.flatMap leavingOf ++ adjusted
    else if isJoin then
      let shrunk := windows.filter fun w => (windowById before w.id).any (fun old => w.panes.length < old.panes.length)
      let grown := windows.filter fun w => (windowById before w.id).any (fun old => old.panes.length < w.panes.length)
      let destroyed := before.windows.filter fun old => (windowById after old.id).isNone
      let fg := Panes.floatingTargetGiven g before cmd
      let (midSel, selection) := if Sessions.has cmd 'd' then (before, []) else
        match Events.resolve fg before inv cmd 't' .pane with
        | some target =>
          match target.session >>= sessionById before, target.link with
          | some s, some l => Events.selected before s l.index
          | _, _ => (before, [])
        | none => (before, [])
      if !shrunk.isEmpty && !grown.isEmpty then
        let closeOf := fun (w : Window) =>
          let prior := (windowById before w.id).getD w
          let base := { w with focus := prior.focus, panes := prior.panes, tiledZOrder := prior.tiledZOrder, tiledOrderValid := prior.tiledOrderValid }
          [Events.layoutChange (replaceWindow before base) base]
        return grown.flatMap leavingOf ++ shrunk.flatMap leavingOf ++
          shrunk.flatMap resizedOf ++ shrunk.flatMap closeOf ++ shrunk.flatMap focusOf ++
          grown.flatMap focusOf ++ selection ++ shrunk.flatMap layoutOf ++
          grown.flatMap resizedOf ++ grown.flatMap layoutOf
      else if !destroyed.isEmpty && !grown.isEmpty then
        let beforeClose := grown.foldl replaceWindow midSel
        let active := grown.flatMap fun w =>
          (windowById before w.id).toList.flatMap (zoomPaneChange beforeClose)
        let selection := selection.map fun (state, event) => (grown.foldl replaceWindow state, event)
        let (_, killed) := destroyed.foldl (fun (cur, evs) old =>
          match Events.killWindowTrace g cur old.id true with
          | some (next, more) => (next, evs ++ more)
          | none => (cur, evs)) (beforeClose, [])
        return grown.flatMap leavingOf ++ active ++
          selection ++ killed ++ grown.flatMap resizedOf ++ grown.flatMap layoutOf
      else
        return windows.flatMap fun w =>
          leavingOf w ++ focusOf w ++ resizedOf w ++ layoutOf w ++ enteringOf w
    else if name == bytes "resize-window" then
      return windows.flatMap fun w =>
        (windowById before w.id).toList.flatMap fun old => resizeOccurrences g before after old w
    else if name == bytes "kill-pane" && Sessions.has cmd 'a' then
      return windows.flatMap fun w =>
        (windowById before w.id).toList.flatMap fun old =>
          mixedKillAllOccurrences g before old w step
    else if name == bytes "rotate-window" then
      return windows.flatMap fun w =>
        leavingOf w ++ resizedIn w (!Sessions.has cmd 'D') ++ focusOf w ++ layoutOf w ++ enteringOf w
    else
      return windows.flatMap fun w =>
        let early := name == bytes "kill-pane" &&
          step.events.idxOf (bytes "window-layout-changed") < step.events.idxOf (bytes "window-pane-changed")
        leavingOf w ++ birthOf w ++
          (if early then resizedOf w ++ layoutOf w ++ focusOf w
           else focusOf w ++ resizedOf w ++ layoutOf w) ++ enteringOf w

def occurrenceGiven (g : Given) (before : State) (cmd : Parse.Cmd) : Given :=
  if before.windows.any (fun w => w.zoom.isSome || w.floating.isSome) then
    Panes.floatingTargetGiven g before (Events.splitTraceCommand cmd)
  else g

def killSessionLifecycleOccurrences (g : Given) (before : State) (inv : Invocation)
    (cmd : Parse.Cmd) (step : Step) : List Events.Occurrence :=
  (Events.sessionEvents (occurrenceGiven g before cmd) before inv cmd step).getD [] ++
    clientOccurrences before
      { step.state with clients := step.state.clients.filter (!Clients.pendingSessionExit ·) } [] none

def extraOccurrences (params : Params) (before : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (result : Result) : List Events.Occurrence :=
  let g := given params before
  let step := asStep result
  let name := Sessions.entryName cmd
  if name == bytes "kill-session" then
    killSessionResizeOccurrences g before.state step.state result.resizedWindows ++
      killSessionLifecycleOccurrences g before.state inv cmd step
  else
  let visits := if step.state.sessions.length < before.state.sessions.length &&
      (["attach-session", "switch-client", "detach-client", "new-session"].map bytes).contains name then
    ((Clients.runDetailed { g with deferWindowSizes := true } (clientSnapshot before params).state
      inv cmd (some (before.keys.tables.map Prod.fst))).map (·.removals)).getD []
    else []
  let beforeSweep := visits.head?.map Prod.fst |>.getD step.state
  let automatic := Events.unattachedCloseOccurrences g visits
  let mixed := mixedOccurrences g before.state step.state inv step cmd
  let traceGiven := occurrenceGiven g before.state cmd
  let freshAttach := name == bytes "new-session" && before.state.nextSession < step.state.nextSession &&
    step.events.contains (bytes "client-session-changed")
  let traceEvents := if freshAttach then step.events.filter (· != bytes "client-session-changed") else step.events
  let traceState := if freshAttach then { beforeSweep with clients := before.state.clients } else beforeSweep
  let lifecycle := (mixed.orElse fun _ =>
    Events.lifecycleEvents traceGiven before.state inv (Events.splitTraceCommand cmd)
      { step with state := traceState, events := traceEvents }).getD []
  let lifecycle := (if layoutChangesFocus cmd step then
      before.state.windows.flatMap (zoomPaneChange step.state) else []) ++ lifecycle
  if isClientCommand name || freshAttach then
    let sameAttach := if name == bytes "attach-session" then inv.client
      else if name == bytes "switch-client" then Clients.currentClient g before.state inv (Sessions.flag cmd 'c')
      else none
    let isSwitch := name == bytes "switch-client"
    let sessions := if isSwitch then Events.currentChanges before.state step.state else []
    let zoom := if !isSwitch && name != bytes "attach-session" then [] else
      let changed := before.state.windows.filterMap fun old => do
        let w ← windowById step.state old.id
        if old.zoom.isNone || visibleInZoom old w.focus.active then none else some (old, w)
      changed.flatMap fun (old, w) =>
        let plain := old.floating.elim (Panes.unzoom old) (Panes.mixedUnzoom old)
        let mid := replaceWindow before.state plain
        let selected := { plain with focus := w.focus }
        let focus := if isSwitch then replaceWindow mid selected else step.state
        unzoomOccurrences g before.state old ++ zoomPaneChange focus old ++
          (if w.zoom.isNone then [] else if isSwitch then
            zoomInOccurrences g focus (replaceWindow before.state w) selected w
          else zoomInOccurrences g mid step.state plain w)
    let clientState := if name == bytes "detach-client" then
      { beforeSweep with clients := beforeSweep.clients.filter (!Clients.pendingSessionExit ·) }
      else beforeSweep
    let clients := clientOccurrences before.state clientState step.events sameAttach
    lifecycle ++ zoom ++ sessions ++ clients ++ automatic ++
      resizedOccurrences g before.state step.state result.resizedWindows
  else
    let lifecycle := if mixed.isSome then lifecycle else (zoomOccurrences g before.state inv cmd step lifecycle).getD lifecycle
    let lifecycle := if windowDispositionCommand name &&
        (step.events.contains (bytes "client-session-changed") || step.events.contains (bytes "client-closed")) then
      let live := { step.state with clients := step.state.clients.filter (!Clients.pendingSessionExit ·) }
      (killSessionOccurrences before.state live lifecycle true).map fun (snapshot, event) =>
        match event with
        | .clientDetached _ => (step.state, event)
        | _ => (snapshot, event)
    else lifecycle
    (closingZoomedWindows before.state step.state cmd).flatMap (unzoomOccurrences g before.state) ++ lifecycle ++
      automatic ++
      bufferOccurrences result ++ result.optionResizes ++
      step.state.windows.flatMap (fun w =>
        if result.resizedWindows.contains w.id then
          (windowById before.state w.id).toList.flatMap (fun old =>
            resizeOccurrences g before.state step.state old w)
        else [])

def renderAdditionalClient (after : State) (client : Client) (json includeClosed : Bool)
    (events : List Events.Occurrence) : Option (List Bytes) :=
  let surviving := after.clients.any (fun c => sameDispositionClient client c && !Clients.pendingSessionExit c)
  if !client.control || !(surviving || includeClosed) then none
  else some (events.filterMap fun (snapshot, event) => do
    if (match event with
        | .clientDetached name => !surviving || after.clients.any (fun c => c.name == name && c.detachNoticePending)
        | _ => false) then none else
    let (_, index) ← snapshot.clients.zipIdx.find? (fun (row, _) => sameDispositionClient client row)
    Events.renderWith snapshot index json event)

def renderAdditional (before after : State) (layouts : List Nat) (events : List Events.Occurrence)
    (includeClosed : Bool := false) : List (Nat × List Bytes) :=
  before.clients.zipIdx.filterMap fun (client, i) =>
    (renderAdditionalClient after client (layouts.contains i) includeClosed events).map (i, ·)

def noteLines (params : Params) (before : Full) (data : Queue.QueueData) (inv : Invocation)
    (cmd : Parse.Cmd) (result : Result) : List (Nat × Bytes) :=
  let g := given params before
  let step := asStep result
  let layouts := before.state.clients.zipIdx.filterMap fun (client, idx) =>
    if params.newLayouts client || Clients.clientHas client "new-layouts" then some idx else none
  let control : Events.Control := { number := UInt32.ofNat (data.number - 1), newLayouts := layouts }
  let lifecycle := Events.transcript g before.state inv (Events.splitTraceCommand cmd) step 0 control
  let name := Sessions.entryName cmd
  let closed := step.events.contains (bytes "client-closed")
  let includeClosed := name == bytes "kill-session" || (windowDispositionCommand name && closed)
  let additional := fun _ =>
    renderAdditional before.state result.full.state layouts (extraOccurrences params before inv cmd result) includeClosed
  let rows : List (Nat × List Bytes) := if isClientCommand name then additional () else match lifecycle with
    | some (_, rows) =>
      if !step.events.contains (bytes "client-session-changed") && !closed &&
          result.bufferEvents.isEmpty &&
          result.resizedWindows.isEmpty && (closingZoomedWindows before.state step.state cmd).isEmpty &&
          !Panes.isZoomToggle cmd && !layoutChangesFocus cmd step && !(step.events.contains (bytes "window-zoomed")) &&
          !(step.events.contains (bytes "window-unzoomed")) &&
          (mixedOccurrences g before.state step.state inv step cmd).isNone then
        rows.map fun (i, lines) =>
          (i, if inv.client == some i then lines.drop (2 + step.lines.length + step.error.toList.length)
            else lines)
      else additional ()
    | none => additional ()
  let rows := rows.filter fun (i, _) => !(before.state.clients[i]?).any (·.accessExit.isSome)
  (rows.flatMap fun (i, lines) => lines.map (i, ·)) ++ result.controlOutput
    ++ (if Sessions.entryName cmd == bytes "new-session" && Sessions.has cmd 'd' &&
        !step.events.contains (bytes "client-session-changed") then
      inv.client.toList.filterMap (fun i => do
        let c ← before.state.clients[i]?
        if c.control && c.session.isNone then some (i, bytes "%exit") else none)
      else [])

private theorem renderAdditionalClient_append (after : State) (client : Client)
    (json includeClosed : Bool) (first second : List Events.Occurrence) :
    renderAdditionalClient after client json includeClosed (first ++ second) =
      (renderAdditionalClient after client json includeClosed first).map (fun lines =>
        lines ++ (renderAdditionalClient after client json includeClosed second).getD []) := by
  dsimp only [renderAdditionalClient]
  split <;> simp [List.filterMap_append]

theorem killSession_noteLines_resize_first (params : Params) (before : Full) (data : Queue.QueueData)
    (inv : Invocation) (cmd : Parse.Cmd) (result : Result)
    (name : Sessions.entryName cmd = bytes "kill-session") :
    let g := given params before
    let after := result.full.state
    let resizes := killSessionResizeOccurrences g before.state after result.resizedWindows
    let lifecycle := killSessionLifecycleOccurrences g before.state inv cmd (asStep result)
    let layouts := before.state.clients.zipIdx.filterMap fun (client, idx) =>
      if params.newLayouts client || Clients.clientHas client "new-layouts" then some idx else none
    noteLines params before data inv cmd result =
      ((before.state.clients.zipIdx.filterMap fun (client, i) =>
        let render := renderAdditionalClient after client (layouts.contains i) true
        (render resizes).map (fun lines => (i, lines ++ (render lifecycle).getD []))).filter
          (fun (i, _) => !(before.state.clients[i]?).any (·.accessExit.isSome))).flatMap
        (fun (i, lines) => lines.map (i, ·)) ++ result.controlOutput := by
  have clientCommand : isClientCommand (bytes "kill-session") = true := by decide +kernel
  have different : (bytes "kill-session" == bytes "new-session") = false := by decide +kernel
  simp [noteLines, extraOccurrences, name, clientCommand, different, asStep, renderAdditional,
    renderAdditionalClient_append, Option.map_map, Function.comp_def]

def parentDirectory (path : Bytes) : Bytes :=
  match path.reverse.dropWhile (· != 47) with
  | [] => []
  | [_] => [47]
  | _ :: parent => parent.reverse

def knownWritePath (inputs : QueueInputs) (st : State) (data : Queue.QueueData) (path : Bytes) : Bool :=
  let parent := parentDirectory path
  path == bytes "-" || parent == bytes "/" || parent == bytes "/tmp" ||
    (inputs.files ++ data.bufferFiles).any (fun file => parentDirectory file.1 == parent) ||
    st.sessions.any (fun s => !s.cwd.isEmpty && s.cwd == parent) ||
    inputs.callers.any (fun (_, c) => c.directory == some parent || c.home == some parent)

def queuedCommandParams (params : Params) (st : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (inputs : QueueInputs) : Params :=
  let locals := (Queue.contextAt data prep.parent.context).formats
  let cli := Queue.get inputs.callers none
  { params with
    deferWindowSizes := true
    latestWindowClient := fun id => data.latestWindowClients.lookup id
    aclUserByName := fun name => (lookupAccount inputs.accounts false name).orElse (fun _ => params.aclUserByName name)
    aclGroupByName := fun name => (lookupAccount inputs.accounts true name).orElse (fun _ => params.aclGroupByName name)
    aclUserById := fun id => (lookupAccountId inputs.accounts false id).orElse (fun _ => params.aclUserById id)
    aclGroupById := fun id => (lookupAccountId inputs.accounts true id).orElse (fun _ => params.aclGroupById id)
    formatLocals := [(bytes "command", prep.command.name)] ++ params.formatLocals ++ locals
    targetErrorsReported := true
    commandEnvironment := (cli.map Caller.environment).getD params.commandEnvironment
    savedWindowSize := fun id => (Queue.get data.savedWindowSizes id).or (params.savedWindowSize id)
    deferredWindowSize := fun id => (data.deferredSizes.lookup id).or (params.deferredWindowSize id)
    clientEnvironment := fun index =>
      ((Queue.get inputs.callers (callerKey st (some index))).map Caller.environment).getD (params.clientEnvironment index)
    readBufferFile := fun path =>
      (Queue.get data.bufferFiles path).map Except.ok |>.orElse (fun _ =>
        (Queue.get inputs.files path).map Except.ok |>.orElse (fun _ =>
          (params.readBufferFile path).orElse fun _ =>
            if inputs.requireCallerDirectory && path != bytes "-" then
              some (.error ⟨bytes "No such file or directory", path⟩) else none))
    writeBufferFile := fun write =>
      (params.writeBufferFile write).orElse fun _ =>
        if inputs.requireCallerDirectory && knownWritePath inputs st data write.path then some (.ok ()) else none
    hookMonitors := data.hookMonitors.map fun m => (m.owner, m.spec.name) }

def queuedPaneCommand (cmd : Parse.Cmd) : Parse.Cmd :=
  if Sessions.entryName cmd == bytes "split-window" then
    Panes.withoutFlags cmd [Parse.Args.ascii 'W']
  else cmd

def queuedCommandWith (publish : Outcome → Outcome) (params : Params) (st : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (inv : Invocation) (inputs : QueueInputs := {})
    (keys : Keys.Store := defaultKeys) (check : Bool := true) (omitProved : Bool := false) : Outcome :=
  let full := queueFull st data keys
  let inv := callerInvocation inputs st inv
  let params := queuedCommandParams params st data prep inputs
  match prep.command.parsed with
  | some cmd => publish (execute params full inv (queuedPaneCommand cmd) check omitProved)
  | none => publish (dispatchCandidate params full inv prep.command.argv check omitProved)

def queuedCommand (params : Params) (st : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (inv : Invocation) (inputs : QueueInputs := {})
    (keys : Keys.Store := defaultKeys) : Outcome :=
  queuedCommandWith validate params st data prep inv inputs keys

def sizeSchedule (params : Params) (before : State) (inv : Invocation) (cmd : Parse.Cmd)
    (result : Result) : Clients.ResizePlan × Clients.ResizePlan :=
  let name := Sessions.entryName cmd
  let st := result.full.state
  let g := given params result.full
  let all := ["link-window", "move-window", "unlink-window", "swap-window",
    "kill-window", "select-window", "next-window", "previous-window", "last-window",
    "select-layout", "next-layout", "previous-layout", "set-option",
    "set-window-option", "attach-session", "switch-client",
    "kill-session", "kill-server"]
  let eagerTarget := if name == bytes "resize-window" then
      ((Sessions.resolve g before inv (Sessions.flag cmd 't') .window {}).toOption.bind (·.window))
    else none
  let rearrangesPanes := name == bytes "rotate-window" || name == bytes "swap-pane"
  if result.status != .ok then ([], []) else
  if name == bytes "split-window" || rearrangesPanes then
    (st.windows.filterMap (fun w => do
      let old ← windowById before w.id
      if (rearrangesPanes || old.panes.length < w.panes.length) &&
          Events.rootSize old != Events.rootSize w then
        some (w.id, Events.rootSize old)
      else none), [])
  else
  let ids := if eagerTarget.isSome then eagerTarget.toList
    else if all.any (fun n => name == bytes n) ||
      (name == bytes "detach-client" && !Sessions.has cmd 'E' && result.events.contains (bytes "client-detached")) ||
      (name == bytes "new-session" && result.events.contains (bytes "client-session-changed")) ||
      (name == bytes "new-window" && Sessions.has cmd 'S' && !Sessions.has cmd 'd' &&
        st.nextWindow == before.nextWindow) ||
      (name == bytes "break-pane" && st.sessions.length < before.sessions.length) ||
      ((name == bytes "kill-pane" || name == bytes "join-pane" || name == bytes "move-pane") &&
        st.windows.length < before.windows.length)
      then st.windows.map Window.id
    else []
  let requested := (Sizes.planResize g st ids).toOption.getD []
  let (immediate, deferred) := requested.partition (fun (id, _) =>
    eagerTarget == some id || Sizes.manualSize g st id)
  (immediate.filter (fun (id, size) => eagerTarget == some id ||
    (windowById st id).any (fun w => Events.rootSize w != size)), deferred)

def planMissingScrollbar (g : Given) (st : State) (plan : Clients.ResizePlan) : Bool :=
  plan.any fun (id, _) =>
    (windowById st id).any fun w => (Panes.scrollbarExtraOption g st w).isNone

def resizeCommand (params : Params) (before : State) (inv : Invocation)
    (command : Option Parse.Cmd) (result : Result) : Result :=
  let (immediate, deferred) := (command.map fun cmd => sizeSchedule params before inv cmd result).getD ([], [])
  let g := given params result.full
  let change := (Sizes.applyResizePlan result.full.state immediate (some g)).1
  let name := command.map Sessions.entryName
  let layoutCommand :=
    ["split-window", "rotate-window", "swap-pane", "select-layout", "next-layout", "previous-layout"].any
      (fun n => name == some (bytes n))
  let resized := if layoutCommand || name == some (bytes "resize-window") then []
    else immediate.map Prod.fst
  { result with
    full := { result.full with state := change.state }
    resizedWindows := result.resizedWindows ++ resized
    deferredSizes := fun pending =>
      Sizes.recordDeferredSizes change.state (result.deferredSizes pending) deferred
        (result.resizedWindows ++ immediate.map Prod.fst) }

def missingCallerDirectory (inputs : QueueInputs) (st : State) (prep : Queue.Prepared)
    (inv : Invocation) (result : Result) : Bool :=
  let inv := callerInvocation inputs st inv
  let name := prep.command.name
  let attached := (inv.client.bind (st.clients[·]?)).bind Client.session
  let target := if name == bytes "new-session" then none else prep.target.session
  let absoluteSplit := name == bytes "split-window" &&
    (prep.command.flag 'c').any (fun path => path.head? == some 47)
  inputs.requireCallerDirectory && st.nextPane < result.full.state.nextPane &&
    [bytes "new-session", bytes "new-window", bytes "split-window", bytes "new-pane"].contains name &&
    !absoluteSplit && (attached.isSome || inv.callerDirectory.isNone) && inv.callerHome.isNone &&
    !(target.or attached).any (fun id => (sessionById st id).any (!·.cwd.isEmpty))

def activeWindowForClient (st : State) (client : Client) : Option Nat := do
  let s ← client.session.bind (sessionById st)
  return (← linkAt s s.current).window

def markLatest (st : State) (rows : List (Nat × Bytes)) (client : Client) : List (Nat × Bytes) :=
  (activeWindowForClient st client).elim rows (fun id => Queue.put rows id client.name)

def nextLatestClient (st : State) (wid : Nat) : Option (Client × Nat) :=
  let eligible := st.clients.zipIdx.filter fun (c, _) =>
    !Clients.pendingSessionExit c && activeWindowForClient st c == some wid
  eligible.foldl (fun best pair =>
    match best with
    | none => some pair
    | some cur => if cur.1.activity < pair.1.activity then some pair else some cur) none

def latestAfterRemoval (after : State) (rows : List (Nat × Bytes)) : List (Nat × Bytes) :=
  rows.filterMap fun (wid, name) =>
    if (windowById after wid).isNone then none
    else if after.clients.any (fun c =>
      c.name == name && !Clients.pendingSessionExit c && activeWindowForClient after c == some wid) then
      some (wid, name)
    else (nextLatestClient after wid).map fun (c, _) => (wid, c.name)

def clientActivePayloads (g : Given) (before after : State)
    (oldLatest newLatest : List (Nat × Bytes)) : List Hooks.Payload :=
  let removed := before.clients.filter fun old =>
    old.session.isSome && !after.clients.any (fun c => c.name == old.name && !Clients.pendingSessionExit c)
  if removed.isEmpty then [] else
  after.windows.filterMap fun w => do
    let oldName ← oldLatest.lookup w.id
    if !removed.any (·.name == oldName) then none else
    let newName ← newLatest.lookup w.id
    if newName == oldName then none else
    let (_, idx) ← after.clients.zipIdx.find? (fun (c, _) => c.name == newName)
    some (Hooks.forClient g after (bytes "client-active") idx)

def sessionClientRetiring (client : Client) : Bool :=
  Clients.pendingSessionExit client

def accessClientRetiring (client : Client) : Bool :=
  client.accessExit.isSome && !Clients.pendingSessionExit client

def retiringClientDetaches (client : Client) : Bool :=
  client.detachNoticePending || client.session.isSome

def retiringHookClient (client : Client) : Bool :=
  sessionClientRetiring client ||
    (accessClientRetiring client && (client.session.isSome || (client.control && !client.name.isEmpty)))

def extraClientPayloads (g : Given) (before after : State) (events : List Bytes)
    (oldLatest newLatest : List (Nat × Bytes)) : List Hooks.Payload :=
  let attached := if events.contains (bytes "client-attached") then
      after.clients.zipIdx.filterMap fun (client, idx) => do
        let (old, _) ← before.clients.zipIdx.find? (fun (c, _) => c.name == client.name)
        let _ ← client.session
        if old.session.isNone then some (Hooks.forClient g after (bytes "client-attached") idx)
        else none
    else []
  let active := clientActivePayloads g before after oldLatest newLatest
  let closed := if events.contains (bytes "client-closed") then
      before.clients.zipIdx.filterMap fun (old, idx) =>
        if !old.name.isEmpty && !Clients.pendingSessionExit old && !after.clients.any (fun c =>
          sameDispositionClient old c && !Clients.pendingSessionExit c) then
          match after.clients.zipIdx.find? (fun (c, _) => sameDispositionClient old c) with
          | some (client, i) =>
            if sessionClientRetiring client then none
            else some (Hooks.forClient g after (bytes "client-closed") i)
          | none => some (Hooks.forClient g before (bytes "client-closed") idx)
        else none
    else []
  attached ++ active ++ closed

def latestAfterCommand (before : Full) (prep : Queue.Prepared) (inv : Invocation)
    (result : Result) (rows : List (Nat × Bytes)) : List (Nat × Bytes) :=
  let after := result.full.state
  let name := prep.command.name
  let rows := rows.filter fun row => (windowById after row.1).isSome
  let updated := if result.status != .ok then rows else
    if result.events.contains (bytes "client-session-changed") then
      let same := if name == bytes "attach-session" ||
          (name == bytes "new-session" && prep.command.has 'A') then inv.client
        else if name == bytes "switch-client" then prep.targetClient else none
      after.clients.foldl (fun rows client =>
        let old := before.state.clients.zipIdx.find? (fun (c, _) => c.name == client.name)
        if old.any (fun (c, i) => c.session != client.session || same == some i) then
          markLatest after rows client
        else rows) rows
    else if ["select-window", "next-window", "previous-window", "last-window"].any
      (fun n => name == bytes n) ||
      (name == bytes "new-window" && prep.command.has 'S' && !prep.command.has 'd' &&
        after.nextWindow == before.state.nextWindow) then
      let calling := (inv.client.bind (after.clients[·]?)).filter (·.session.isSome)
      let targetSession := result.current.bind (·.session) |>.or prep.target.session
      let target := targetSession.bind (sessionById after)
      match calling, (target >>= fun s => linkAt s s.current) with
      | some c, some l => Queue.put rows l.window c.name
      | _, _ => rows
    else if (name == bytes "new-window" || name == bytes "break-pane") then
      match prep.targetClient.bind (before.state.clients[·]?) with
      | some c =>
        after.windows.foldl (fun rows w =>
          if w.id < before.state.nextWindow then rows else Queue.put rows w.id c.name) rows
      | none => rows
    else rows
  if after.clients.length < before.state.clients.length ||
      ((name == bytes "detach-client" || name == bytes "kill-session") &&
        after.clients.any Clients.pendingSessionExit) then
    latestAfterRemoval after updated
  else updated

def commandOutput (params : Params) (st : State) (inv : Invocation) (lines : List Bytes) :
    Option (List Bytes) :=
  if (inv.client.bind (st.clients[·]?)).any (fun c => c.control && !Clients.clientHas c "UTF-8") then
    lines.mapM fun line => Buffers.sanitizeControl (bufferWidths params line) (Parse.Lex.cString line)
  else some lines

def controlOutputs (params : Params) (st : State) (inv : Invocation) (result : Result) :
    Option (List Bytes × Option Bytes × List Bytes) := do
  let lines ← commandOutput params st inv result.lines
  let errorLines ← commandOutput params st inv result.error.toList
  let completion ← commandOutput params st inv result.completionError.toList
  return (lines, errorLines.head?, completion)

def queueMetadata (name : Bytes) : Queue.Metadata :=
  let metadata := Queue.pinnedMetadata name
  if queueOnly name || Keys.isSend name then metadata
  else { metadata with
    clientCanFail := true
    source := metadata.source.map (fun s => { s with flags := { s.flags with canFail := true } })
    target := metadata.target.map (fun t => { t with flags := { t.flags with canFail := true } }) }

def sourceTreeOf (files : List (Bytes × Bytes)) : Queue.SourceTree :=
  { files := files.map fun (path, contents) => (path, .ok contents) }

def queueExpand (params : Params) (keys : Keys.Store) (_ : Given) (st : State)
    (data : Queue.QueueData) (inv : Invocation) (target : Find.FindState)
    (locals : Format.Locals) (text : Bytes) : Option Bytes :=
  let context := formatContext params (queueFull st data keys).environment
  let engine := formatEngine context st
  let allLocals := inv.formatLocals ++ locals
  let fireTimeUnknown :=
    (locals.lookup (bytes "hook_fire_count")).any (fun v => !v.isEmpty && v != bytes "0") &&
    (locals.lookup (bytes "hook_fire_time")).isNone
  let fireCountUnknown :=
    locals.lookup (bytes "option_is_hook") == some (bytes "1") &&
    (locals.lookup (bytes "option_name")).any (fun name => !Options.isUser name && !queueHookName name)
  let clientUnknown := cliUserEventClientUnknown allLocals
  let allLocals := if fireCountUnknown then
      allLocals.filter (fun (k, _) => k != bytes "hook_fire_count")
    else allLocals
  let engine := if fireTimeUnknown || fireCountUnknown || clientUnknown then
    { engine with lookup := fun scope mode fl name =>
      if fireTimeUnknown && name == bytes "hook_fire_time" then Format.Value.outside .observation
      else if fireCountUnknown && name == bytes "hook_fire_count" then Format.Value.outside .observation
      else if clientUnknown && name == bytes "hook_client" then Format.Value.outside .observation
      else engine.lookup scope mode fl name }
    else engine
  let scope := { Formats.scopeOf st inv target with names := allLocals.reverse }
  (Format.expand engine scope {} text).toOption

def queueEventFilter (params : Params) (keys : Keys.Store) (st : State)
    (data : Queue.QueueData) (client : Option Nat) (locals : Hooks.Fields)
    (text : Bytes) : Option Bytes :=
  let context := formatContext params (queueFull st data keys).environment
  let allLocals := params.formatLocals ++ locals
  let clientUnknown :=
    (allLocals.lookup (bytes "event")).any Options.isUser &&
    (allLocals.lookup (bytes "value")).isNone &&
    (allLocals.lookup (bytes "client")).isNone
  let engine := formatEngine context st
  let engine := if clientUnknown then
    { engine with lookup := fun scope mode fl name =>
      if name == bytes "client" then Format.Value.outside .observation
      else engine.lookup scope mode fl name }
    else engine
  let scope : Formats.Scope :=
    { creator := (client.bind (st.clients[·]?)).orElse fun _ =>
        if client.isNone then some { name := [], control := false } else none,
      names := allLocals.reverse }
  (Format.expand engine scope { noJobs := true } text).toOption

def delegateParams (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    (st : State) (data : Queue.QueueData) : Queue.Params :=
  let full := queueFull st data keys
  let files := data.bufferFiles ++ inputs.files
  { given := given { params with
      deferWindowSizes := true
      latestWindowClient := fun id => data.latestWindowClients.lookup id } full
    literalCaller := true
    metadata := queueMetadata
    file := Queue.get files
    shell := Queue.get inputs.shells
    fuel := inputs.fuel, build := inputs.build
    sourceTree := some (sourceTreeOf files)
    eventFilter := some (queueEventFilter params keys)
    cwd := fun st client =>
      ((client.bind (st.clients[·]?)).bind Client.session >>= sessionById st |>.map Session.cwd).or
        ((caller inputs st client).directory.or (caller inputs st client).home)
    parseContext := fun st inv target =>
      let target := if Find.validState (toFind (given params full) st) target then target
        else (Find.fromClient (toFind (given params full) st) inv.client {}).getD {}
      { parserContext { full with state := st } with
        home := (caller inputs st inv.client).home
        expand := fun text =>
          (expandScoped (formatContext params full.environment) st inv target [] text { noJobs := true }).getD [] }
    parseFormat := some fun st data inv target locals text =>
      let context := formatContext params (queueFull st data keys).environment
      (expandScoped context st inv target locals text { noJobs := true }).getD []
    expand := queueExpand params keys }

def alertNavigateStep (base : Queue.Params) (st : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (inv : Invocation) : Option Step := do
  if !prep.command.has 'a' then none else
  let name := prep.command.name
  let isSelect := name == bytes "select-window"
  let next := name == bytes "next-window" || (isSelect && prep.command.has 'n')
  let previous := name == bytes "previous-window" || (isSelect && prep.command.has 'p')
  if !next && !previous then none else
  match Sessions.resolve base.given st inv (prep.command.flag 't') (if isSelect then .window else .session) with
  | .error errStep =>
    let errorReported := match data.replies.getLast? with
      | some (client, .error (some message)) => client == prep.client && errStep.error == some message
      | _ => false
    some { errStep with error := if errorReported then none else errStep.error }
  | .ok target =>
    match target.session with
    | none => some (Sessions.outside st "resolved target lacks required fields")
    | some _ => Queue.alertCommand base st { prep with target }

def sentTriggersAlert (g : Given) (st : State) (sent : List (Nat × Bytes))
    (configuredOnly : Bool) : Bool :=
  if sent.isEmpty then false else
  let armed := fun name => (st.options.server :: Events.optionTrees st.options).any fun tree =>
    tree.entries.any fun entry => entry.name == name && !(Options.options_array_items entry).isEmpty
  (["pane-activity", "pane-bell", "alert-activity", "alert-bell", "alert-silence"].any
      (fun name => if configuredOnly then armed (bytes name) else Hooks.registered Options.catalog st (bytes name)) ||
    sent.any fun (pane, payload) =>
      match paneById st pane with
      | none => false
      | some (w, _) =>
        (!payload.isEmpty && Alerts.monitored g st w.id .activity) ||
        (payload.contains 7 && Alerts.monitored g st w.id .bell) ||
        (!payload.isEmpty && Alerts.monitored g st w.id .silence))

structure ClientKeyPlan where
  session : Nat
  table : Option Bytes
  target : Find.FindState
  commands : Option (List Parse.Cmd)
  sent : List (Nat × Bytes)

def planClientKey (params : Params) (full : Full) (index : Nat) (key : Keys.Key)
    (overlay : Bool := false) : Except Bytes (Option ClientKeyPlan) := do
  let st := full.state
  let some client := st.clients[index]? | return none
  let some session := client.session.bind (sessionById st) | return none
  if client.countedExit || Clients.clientHas client "suspended" then return none
  if overlay then throw (bytes "client key overlay")
  let g := given params full
  let target := (Find.fromClient (toFind g st) (some index) {}).getD {}
  if target.pane.any params.paneHasMode then throw (bytes "client key pane mode")
  let keyCode := Keys.normalize key
  let paste := [Options.KeyCode.pasteStart, Options.KeyCode.pasteEnd].contains keyCode.toNat
  if !Keys.mouseKey key && !paste && target.pane.any (fun id =>
      ([3, 4] : List Int).contains (Sessions.optionNumber g st (.pane id) "remain-on-exit")) then
    throw (bytes "client key pane exit prompt")
  let root := Clients.defaultKeyTable g st session
  let node := Options.Node.session session.id
  let primary := keyOption params full node "prefix" Keys.prefixKey
  let prefix2 := keyOption params full node "prefix2" Keys.noneKey
  let action ← (Keys.dispatchClientKey full.keys client.keyTable root key primary prefix2
    (Sessions.optionNumber g st .server "prefix-timeout")
    (Sessions.optionNumber g st node "repeat-time")).mapError fun
      | .outside reason => reason
      | .error message => message.getD []
  let table := match action with
    | .enterPrefix => some (bytes "prefix")
    | .binding _ | .discard => some root
    | .forward => none
  let commands := match action with
    | .binding commands => some commands
    | _ => none
  let sent ← match action with
    | .forward =>
      if Clients.clientHas client "read-only" || target.pane.isNone then pure [] else
        (keyPaneWrites params full target { paneBatch := { items := [.key key] } }).mapError fun
          | .outside reason => reason
          | .error message => message.getD []
    | _ => pure []
  return some ⟨session.id, table, target, commands, sent⟩

def applyClientKey (g : Given) (st : State) (index : Nat) (plan : ClientKeyPlan) : Clients.Change st :=
  let touch := Clients.touchKeyClient st index plan.table
  touch.next (Locks.activity g touch.state plan.session touch.state.clock)

theorem applyClientKey_activity (g : Given) (st : State) (index : Nat) (plan : ClientKeyPlan) :
    (applyClientKey g st index plan).state.clock = st.clock + 1 ∧
    (applyClientKey g st index plan).state.clients = st.clients.modify index (fun c =>
      { c with activity := st.clock + 1, keyTable := plan.table.getD c.keyTable }) := by
  exact ⟨rfl, rfl⟩

theorem applyClientKey_session_activity (g : Given) (st : State) (index : Nat)
    (plan : ClientKeyPlan) :
    let touched := (Clients.touchKeyClient st index plan.table).state
    (applyClientKey g st index plan).state.sessions = touched.sessions.map fun s =>
      if s.id == plan.session then
        { s with activity := st.clock + 1, lockDeadline := Locks.deadline g touched s (st.clock + 1) }
      else s := rfl

def cliBufferStdout (data : Queue.QueueData) (prep : Queue.Prepared) (result : Result)
    (lines : List Bytes) : Option Bytes :=
  if prep.client.isNone && data.caller.isNone && data.capture &&
      (prep.command.name == bytes "show-buffer" ||
        result.fileWrite.any (fun write => write.path == bytes "-")) then lines.head?
  else none

def cliPrintAlreadyOpened (data : Queue.QueueData) : Bool :=
  data.replies.any fun
    | (none, .ok _) => true
    | _ => false

def cliStderrOpened (data : Queue.QueueData) : Bool :=
  data.replies.any fun
    | (none, .error (some _)) => true
    | _ => false

def cliStderrAfterRaw (data : Queue.QueueData) : Bool :=
  let rest := data.replies.dropWhile fun
    | (none, .ok _) => false
    | _ => true
  (rest.dropWhile fun
    | (none, .error (some _)) => false
    | _ => true).any fun
      | (none, .ok _) => true
      | _ => false

def clientRetirementHooks (st : State) : Bool :=
  (Events.optionTrees st.options).any fun tree =>
    tree.entries.any fun entry =>
      (entry.name == bytes "client-detached" || entry.name == bytes "client-closed") &&
        !(Queue.hookEntryValues entry).isEmpty

def clientRetirementOrderFor (before after : State) : Bool :=
  2 ≤ after.clients.countP (fun client =>
    retiringHookClient client &&
      !before.clients.any (fun old => sameDispositionClient old client && retiringHookClient old)) &&
    clientRetirementHooks after

def delegateOutsideReason (inputs : QueueInputs) (st : State) (prep : Queue.Prepared)
    (inv : Invocation) (result : Result) : Option Bytes :=
  if missingCallerDirectory inputs st prep inv result then some (bytes "caller directory unavailable")
  else if clientRetirementOrderFor st result.full.state then some (bytes "client retirement order")
  else none

def commandRecount (st : State) (prep : Queue.Prepared) (result : Result) : Option Bool :=
  let cmd := prep.command
  let after := result.full.state
  let named := fun (names : List String) => (names.map bytes).contains cmd.name
  if result.status != .ok then some false
  else if named ["select-window", "next-window", "previous-window", "last-window", "next-layout",
      "previous-layout", "link-window", "move-window", "unlink-window", "lock-server", "lock-session",
      "lock-client"] then some true
  else if named ["kill-window", "kill-pane"] then some (after.windows.length < st.windows.length)
  else if named ["kill-session", "break-pane"] then some (after.sessions.length < st.sessions.length)
  else if named ["attach-session", "switch-client", "new-session"] then
    some (result.events.contains (bytes "client-session-changed"))
  else if named ["new-window"] then
    some (cmd.has 'S' && !cmd.has 'd' && after.nextWindow == st.nextWindow)
  else if named ["swap-window"] then
    some (after.sessions.map Session.links != st.sessions.map Session.links)
  else if named ["refresh-client"] then
    some (cmd.has 'C' && !['c', 'L', 'R', 'U', 'D', 'l', 'A', 'B'].any cmd.has)
  else if named ["move-pane"] && ['M', 'P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any cmd.has then some false
  else if named ["join-pane", "move-pane"] then
    if result.events.contains (bytes "pane-moved") then some true else none
  else if named ["select-layout"] then
    if ['n', 'p', 'E'].any cmd.has || !cmd.args.isEmpty then some true else none
  else if named ["set-hook"] && (cmd.has 'E' || cmd.has 'R') then some false
  else if named ["set-hook"] && cmd.has 'B' then none
  else if named ["set-option", "set-window-option", "set-hook"] then
    if !['q', 'u', 'U'].any cmd.has || after.options != st.options then some true else none
  else some false

def noteRecount : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def removedPaneWaits (data : Queue.QueueData) (before after : State) : List Hooks.Payload :=
  data.paneWaits.filterMap fun (pane, _) =>
    if (paneById before pane).isSome && (paneById after pane).isNone then
      some { name := Queue.paneWaitName pane }
    else none

def finalizeDelegateResult (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    (st : State) (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation)
    (result : Result) : Step × Queue.QueueData :=
  let full := queueFull st data keys
  match delegateOutsideReason inputs st prep inv result with
  | some reason => ({ state := st, status := .outside reason }, data)
  | none =>
  if sentTriggersAlert (given params full) result.full.state result.sent
      (Keys.isSend prep.command.name && data.hookMonitors.isEmpty && data.eventWaiters.all (·.pane.isSome)) then
    ({ state := st, status := .outside (bytes "pane output affects alerts or hooks") }, data)
  else match controlOutputs params st inv result with
  | none => ({ state := st, status := .outside (bytes "control output character width") }, data)
  | some (lines, errorLine, completion) =>
    let raw := cliBufferStdout data prep result lines
    let failed := raw.isSome && cliPrintAlreadyOpened data
    let rawStdout := data.cliRawStdout.or (if failed then none else raw)
    let rawReuse := data.cliRawReuse ||
      (data.cliRawStdout.isSome && raw.isSome && cliStderrOpened data)
    let lines := if failed then [] else lines
    let completion := if failed then completion ++ [bytes "Bad file descriptor: -"]
      else completion
    let inv := callerInvocation inputs st inv
    let latest := latestAfterCommand full prep inv result data.latestWindowClients
    let sizing := { params with latestWindowClient := fun id => latest.lookup id }
    let immediatePlan := (prep.command.parsed.map fun cmd => (sizeSchedule sizing st inv cmd result).1).getD []
    if planMissingScrollbar (given sizing result.full) result.full.state immediatePlan then
      ({ state := st, status := .outside (bytes ScrollbarGeometry.missingReason) }, data)
    else
    let result := resizeCommand sizing st inv prep.command.parsed { result with lines, error := errorLine }
    let pending := if inputs.notes then
        prep.command.parsed.toList.flatMap fun cmd => noteLines params full data inv cmd result
      else if prep.command.name == bytes "display-message" then result.controlOutput else []
    let pending := if (Queue.clientAt st prep.client).any (·.control) then
      pending ++ prep.client.toList.flatMap (fun id => completion.map (id, ·)) else pending
    let data := if prep.client.isNone then
      completion.foldl (fun q error => Queue.reply q none (.error (some error))) data else data
    let files := result.fileWrite.elim data.bufferFiles fun write =>
      if result.completionError.isSome || write.path == bytes "-" then data.bufferFiles else
      let old := if write.append then (Queue.get data.bufferFiles write.path).getD
        ((Queue.get inputs.files write.path).getD []) else []
      Queue.put data.bufferFiles write.path (old ++ write.data)
    let manualRefits := result.full.state.windows.filterMap fun w => do
      let old ← windowById st w.id
      if w.panes.length < old.panes.length then some w.id else none
    let errorReported := match data.replies.getLast? with
      | some (client, .error (some message)) => client == prep.client && result.error == some message
      | _ => false
    let error := if prep.command.name == bytes "display-message" && result.status == .ok &&
      errorReported then none else result.error
    let step := { asStep result with error }
    let occurrences := prep.command.parsed.toList.flatMap fun cmd =>
      (extraOccurrences sizing full inv cmd result).filter fun (_, event) =>
        match event with
        | .clientDetached name => !step.state.clients.any (fun c => c.name == name && sessionClientRetiring c)
        | _ => true
    let extra := removedPaneWaits data st step.state ++
      extraClientPayloads (given sizing full) st result.full.state step.events data.latestWindowClients latest
    let base := delegateParams params inputs keys st data
    let updated : Queue.QueueData := { data with
      environment := result.full.environment
      buffers := result.full.buffers
      env := Env.toParseEnv result.full.environment.global
      sent := data.sent ++ result.sent
      terminalEffects := data.terminalEffects ++ result.terminal
      bufferFiles := files
      savedWindowSizes := result.full.state.windows.map fun w =>
        (w.id, (Queue.get data.savedWindowSizes w.id).getD (Events.rootSize w))
      deferredSizes := result.deferredSizes data.deferredSizes
      manualRefits := manualRefits ++ data.manualRefits
      latestWindowClients := latest
      pendingNotices := pending
      cliRawStdout := rawStdout
      cliRawReuse := rawReuse
      exitRecount := if st.clients.any (·.accessExit.isSome) then
        noteRecount data.exitRecount (commandRecount st prep result) else data.exitRecount }
    Queue.stageCommandEvents base st updated prep step occurrences extra

def finishSpecialStep (params : Params) (st : State) (data : Queue.QueueData)
    (base : Queue.Params) (prep : Queue.Prepared) (inv : Invocation)
    (step : Step) (next : Queue.QueueData) : Step × Queue.QueueData :=
  match step.status with
  | .outside _ => (step, data)
  | .ok | .error =>
    match commandOutput params st inv step.lines, commandOutput params st inv step.error.toList with
    | some lines, some errLines =>
      Queue.stageCommandEvents base st next prep { step with lines, error := errLines.head? } [] []
    | _, _ => ({ state := st, status := .outside (bytes "control output character width") }, data)

def queueDelegateWithCheck (check : Bool) (params : Params) (inputs : QueueInputs) (keys : Keys.Store) (st : State)
    (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation) (omitProved : Bool := false) :
    Option (Step × Queue.QueueData) :=
  let full := queueFull st data keys
  let base := delegateParams params inputs keys st data
  match queuedCommandWith id params st data prep inv inputs keys check omitProved with
  | .rejected check => some ({ state := st, status := .outside check.message }, data)
  | .outside reason =>
    match Queue.monitorStep base st data prep with
    | some (step, next) => some (finishSpecialStep params st data base prep inv step next)
    | none =>
      match Queue.hookShowStep base st data prep with
      | some (step, next) => some (finishSpecialStep params st data base prep inv step next)
      | none =>
        match alertNavigateStep base st data prep inv with
        | some step =>
          match step.status with
          | .outside _ => some (step, data)
          | .ok | .error =>
            let navResult := familyResult
              { full with state := step.state, environment := reconcileEnvironment step.state full.environment } step
            some (finalizeDelegateResult params inputs keys st data prep inv navResult)
        | none => some (⟨st, .outside reason, [], none, none, []⟩, data)
  | .step result =>
    let removedSession := result.full.state.sessions.length < st.sessions.length &&
      (["attach-session", "switch-client", "detach-client", "new-session"].map bytes).contains prep.command.name
    let removed := result.full.state.clients.length < st.clients.length || removedSession
    let otherWork := data.queues.any (fun (_, items) =>
      items.any (fun item => item.id != prep.parent.id)) || !data.jobs.isEmpty
    let removalHooks := result.status == .error ||
      (queueMetadata prep.command.name).afterHook ||
      result.events.any ((bytes "after-").isPrefixOf ·) ||
      (removedSession && (Events.optionTrees st.options).any fun tree =>
        tree.entries.any fun opt => result.events.contains opt.name &&
          !(Queue.hookEntryValues opt).isEmpty)
    if removed && (otherWork || removalHooks) then some ({ state := st, status := .outside (bytes "not yet modelled") }, data)
    else
      match (if result.status == .ok then Queue.hookShowStep base st data prep else none) with
      | some (step, next) => some (finishSpecialStep params st data base prep inv step next)
      | none =>
        match alertNavigateStep base st data prep inv with
        | some step =>
          match step.status with
          | .outside _ => some (step, data)
          | .ok | .error =>
            let navResult := familyResult
              { full with state := step.state, environment := reconcileEnvironment step.state full.environment } step
            some (finalizeDelegateResult params inputs keys st data prep inv navResult)
        | none => some (finalizeDelegateResult params inputs keys st data prep inv result)

abbrev queueDelegate (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    (st : State) (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation) :=
  queueDelegateWithCheck true params inputs keys st data prep inv

def queueParams (params : Params) (inputs : QueueInputs) (full : Full) : Queue.Params :=
  { given := given params full
    execQueued := some (queueDelegate params inputs full.keys)
    literalCaller := true
    metadata := queueMetadata
    file := Queue.get inputs.files
    shell := Queue.get inputs.shells
    fuel := inputs.fuel, build := inputs.build
    sourceTree := some (sourceTreeOf inputs.files)
    eventFilter := some (queueEventFilter params full.keys)
    cwd := fun st client =>
      ((client.bind (st.clients[·]?)).bind Client.session >>= sessionById st |>.map Session.cwd).or
        ((caller inputs st client).directory.or (caller inputs st client).home)
    parseContext := fun st inv target =>
      let target := if Find.validState (toFind (given params full) st) target then target
        else (Find.fromClient (toFind (given params full) st) inv.client {}).getD {}
      { parserContext { full with state := st } with
        home := (caller inputs st inv.client).home
        expand := fun text =>
          (expandScoped (formatContext params full.environment) st inv target [] text { noJobs := true }).getD [] }
    parseFormat := some fun st data inv target locals text =>
      let context := formatContext params (queueFull st data full.keys).environment
      (expandScoped context st inv target locals text { noJobs := true }).getD []
    expand := queueExpand params full.keys }

def clearOutput (q : QueueState) (client : Option Nat) (cli : Bool := false) : QueueState :=
  { q with queue := { q.queue with
    caller := client, output := [], replies := [], notices := [],
    sent := [], terminalEffects := [], accessExits := [], cliRawStdout := none, cliRawReuse := false,
    cliSourceFailed := false, cliLive := cli, cliJobAfterLoss := false } }

def cliItemsPending (q : Queue.QueueData) : Bool :=
  q.queues.any fun entry => entry.2.any fun item =>
    item.client.isNone && (Queue.contextAt q item.context).commandLine

def cliLost (q : Queue.QueueData) : Bool :=
  q.cliLive && !cliItemsPending q

def exitClientFailure : String := "exit sweep disposes a locked or exiting client"

def exitJobFailure : String := "exit sweep and pending job order"

def exitOrderFailure : String := "exit sweep and client exit order"

def lossJobFailure : String := "client loss and pending job order"

def timerJob (job : Queue.Job) : Bool :=
  job.prepared.command.name == bytes "run-shell" &&
    (match job.work with
      | .commands _ => true
      | _ => false) &&
    (job.prepared.command.flag 'd').all fun text => text.all fun b => b < 49 || 57 < b

def inertJob (job : Queue.Job) : Bool :=
  job.background && match job.work with
    | .commands none => true
    | _ => false

def lossJobHeld (q : Queue.QueueData) (job : Queue.Job) : Bool :=
  !inertJob job && (q.exitJobRan || !timerJob job)

def lostSourceFailure : String := "lost client's source completion in another queue"

def hookHoldFailure : String := "command-line commands behind a waiting hook"

def jobHoldFailure : String := "hook behind a command-line job"

def globalHookWaits (q : Queue.QueueData) : Bool :=
  (Queue.items q none).head?.any fun item =>
    item.phase == .waiting && !(Queue.contextAt q item.context).commandLine

def hookHoldsCommandLine (q : Queue.QueueData) : Bool :=
  globalHookWaits q && (Queue.items q none).any fun item =>
    (Queue.contextAt q item.context).commandLine

def hookSourceFailure : String := "relative source-file in a hook with no client"

def cliWaiterNameFailure : String := "command-line waiter name unavailable"

def wakeHitsCliWaiter (st : State) (q : Queue.QueueData) (ids : List Nat) (client : Bytes) : Bool :=
  if client.isEmpty then false
  else match ids with
    | [] => false
    | id :: rest =>
      if Queue.isCliWaiter q id then true
      else if Queue.waiterName st q id == client then false
      else wakeHitsCliWaiter st q rest client

def waitNeedsCliName (st : State) (q : Queue.QueueData) (cmd : Queue.Command) : Bool :=
  if cmd.name != bytes "wait-for" then false
  else
    let name := cmd.args.head?.map Queue.valueText |>.getD []
    if cmd.has 'E' then
      if !Options.isUser name && !(Options.options_search Options.catalog name).any (·.isHook) then false
      else
        let ids := (q.eventWaiters.filter (·.name == name)).map Queue.EventWaiter.item
        if cmd.has 'l' then ids.any (Queue.isCliWaiter q)
        else match cmd.flag 'w' with
          | some client => wakeHitsCliWaiter st q ids client
          | none => false
    else
      match Queue.get q.channels name with
      | none => false
      | some ch =>
        let ids := ch.waiters ++ ch.lockers
        if cmd.has 'l' then ids.any (Queue.isCliWaiter q)
        else match cmd.flag 'w' with
          | some client => wakeHitsCliWaiter st q ids client
          | none => false

def hookSourceNeedsHome (p : Queue.Params) (st : State) (q : Queue.QueueData) (item : Queue.Item)
    (cmd : Queue.Command) : Bool :=
  !(Queue.contextAt q item.context).commandLine && (Queue.invocationFor p st q item).client.isNone &&
    cmd.name == bytes "source-file" &&
    cmd.args.any fun arg => (Queue.valueText arg).head? != some 47 && Queue.valueText arg != bytes "-"

def jobHoldsHook (q : Queue.QueueData) (job : Queue.Job) : Bool :=
  !job.background && (match Queue.items q none with
    | head :: rest => head.id == job.prepared.parent.id &&
        (Queue.contextAt q head.context).commandLine &&
        rest.any fun item => (Queue.contextAt q item.context).globalHook
    | [] => false)

def noteState (q : QueueState) : Full := queueFull q.state q.queue q.keys

def queueResultWithKeys (keys : Keys.Store) (result : Queue.Result)
    (clientKeys : ClientKeyQueue := {}) : QueueResult :=
  match result with
  | .done q => .done ⟨q, keys, clientKeys⟩
  | .blocked q => .blocked ⟨q, keys, clientKeys⟩
  | .outside reason => .outside reason
  | .exhausted => .exhausted

def keyStoreAfter (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) : Queue.Action → (check : Bool := true) → (omitProved : Bool := false) → Keys.Store
  | .fire key item _, check, omitProved => Id.run do
    if item.phase != .fresh || item.client.any (fun i => q.state.clients[i]?.isNone) then return q.keys
    let .command cmd := item.body | return q.keys
    if !isClientCommand cmd.name && !(cmd.name == bytes "new-session" && cmd.has 'A') &&
        (!isOptions cmd.name || isOptionShow cmd.name) &&
        cmd.name != bytes "bind-key" && cmd.name != bytes "unbind-key" then
      return q.keys
    let metadata := p.metadata cmd.name
    let data := { q.queue with number := q.queue.number + 1 }
    let data := Queue.guard p q.state data item.client "begin" (Queue.contextAt data item.context).control
    let .ok (data, prep, inv, false) := Queue.prepare p q.state data item cmd metadata
      | return q.keys
    let .ok .delegate := Queue.plan p q.state data prep | return q.keys
    let data := (Queue.takeCommandDone p data key).1
    match queuedCommandWith id params q.state data prep inv inputs q.keys check omitProved with
    | .outside _ | .rejected _ => return q.keys
    | .step result => return result.full.keys
  | _, _, _ => q.keys

def liveQueueParams (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (check : Bool := true) (omitProved : Bool := false) : Queue.Params :=
  let files := q.queue.bufferFiles ++ inputs.files
  { p with
    execQueued := some (fun st data prep inv => queueDelegateWithCheck check params inputs q.keys st data prep inv omitProved)
    file := Queue.get files
    sourceTree := some (sourceTreeOf files)
    eventFilter := some (queueEventFilter params q.keys)
    expand := queueExpand params q.keys }

def routesGlobalReply (before : Queue.QueueData) (item : Queue.Item) : Bool :=
  if !before.cfgFinished then false
  else if (Queue.contextAt before item.context).globalHook then true
  else match item.body with
    | .command _ => !(Queue.contextAt before item.context).commandLine
    | .callback (.sourceComplete _) =>
      !((Queue.items before none).drop 1 |>.any fun it =>
        match it.body with | .callback .commandDone => true | _ => false)
    | .callback _ => false

def routeQueueReplies (before after : Queue.QueueData) (action : Queue.Action) : Queue.QueueData :=
  match action with
  | .fire none item _ =>
    if routesGlobalReply before item then
      let added := after.replies.drop before.replies.length
      if item.client.isNone then
        let unguarded := added.filterMap fun
          | (some id, line) =>
            if some id == before.caller then
              (match line with | .ok text => some text | .error message => message).map (id, ·)
            else none
          | (none, _) => none
        { after with
          replies := before.replies
          notices := after.notices ++ unguarded
          cliRawStdout := before.cliRawStdout
          cliRawReuse := before.cliRawReuse
          cliSourceFailed := before.cliSourceFailed }
      else
        let controlReplies := added.filter (·.1.isSome)
        { after with
          replies := before.replies ++ controlReplies
          cliRawStdout := before.cliRawStdout
          cliRawReuse := before.cliRawReuse
          cliSourceFailed := before.cliSourceFailed }
    else after
  | .complete job =>
    if before.cfgFinished && !(Queue.contextAt before job.prepared.parent.context).commandLine then
      { after with cliSourceFailed := before.cliSourceFailed }
    else after
  | _ => after

def firingInvocation (p : Queue.Params) (q : QueueState) :
    Queue.Action → Option (Queue.QueueData × Queue.Prepared × Invocation)
  | .fire key item _ => do
    if item.phase != .fresh || (item.client.isSome && (Queue.clientAt q.state item.client).isNone)
      then none else
    let .command cmd := item.body | none
    let metadata := p.metadata cmd.name
    let data := { q.queue with number := q.queue.number + 1 }
    let data := Queue.guard p q.state data item.client "begin" (Queue.contextAt data item.context).control
    let .ok (data, prep, inv, false) := Queue.prepare p q.state data item cmd metadata | none
    let .ok .delegate := Queue.plan p q.state data prep | none
    some ((Queue.takeCommandDone p data key).1, prep, inv)
  | _ => none

def insertClientKey (q : QueueState) (item : Queue.Item) (input : QueuedClientKey) : QueueState :=
  let (queue, last) := Queue.insertAfter q.queue item.id item.client item.context [.callback .noop]
  { q with queue, clientKeys.pending := if last == item.id then q.clientKeys.pending else
      (last, input) :: q.clientKeys.pending }

def enqueueClientKeys (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) : Except Bytes QueueState := do
  let .fire _ item _ := action | return q
  let .command cmd := item.body | return q
  if cmd.name != bytes "send-keys" || !cmd.has 'K' then return q
  let some (data, prep, inv) := firingInvocation p q action | return q
  let some client := Queue.clientAt q.state prep.targetClient | return q
  if client.session.isNone || client.countedExit || Clients.clientHas client "suspended" then return q
  let some parsed := cmd.parsed | return q
  let full := noteState q
  let localParams := queuedCommandParams params q.state data prep inputs
  let context := keyContext localParams full (callerInvocation inputs q.state inv) parsed prep.target
  let .ok output := Keys.send context cmd.flags cmd.args | return q
  let some batch := output.clientBatch | return q
  let key :: remaining := batch.keys | return q
  if output.resetInput then return q
  if inputs.clientOverlay client then throw (bytes "client key overlay")
  return insertClientKey q item ⟨client.name, client.created, key, remaining, batch⟩

def queueKeyBinding (q : QueueState) (item : Queue.Item) (event : Keys.Key)
    (target : Find.FindState) (client : Client) (commands : List Parse.Cmd) : QueueState :=
  if (Access.authorize client false commands).isOk then
    let (queue, ctx) := Queue.freshContext q.queue
      { current := target, savedTarget := Queue.saveContextTarget q.state target,
        commandLine := (Queue.contextAt q.queue item.context).commandLine }
    let groups := (Queue.groupRuns commands).zipIdx queue.nextGroup
    let commands := groups.flatMap fun (group, id) =>
      group.map (Queue.commandOf none false ∘ Parse.Build.setGroup id)
    let queue := { queue with nextGroup := queue.nextGroup + groups.length }
    let (queue, _) := Queue.insertAfter queue item.id item.client ctx (Queue.commandBodies commands)
    { q with queue, clientKeys.events := Queue.put q.clientKeys.events ctx event }
  else
    let (queue, _) := Queue.insertAfter q.queue item.id item.client item.context
      [.callback (.parseError (bytes "client is read-only") false)]
    { q with queue }

def noteClientKeyActivity (p : Queue.Params) (g : Given) (q : QueueState)
    (client : Client) (index wid : Nat) : Except Bytes QueueState := do
  if q.queue.latestWindowClients.lookup wid == some client.name then return q
  let latest := Queue.put q.queue.latestWindowClients wid client.name
  let g := { g with latestWindowClient := fun id => latest.lookup id }
  let sizes := if Sessions.optionNumber g q.state (.window wid) "window-size" == 3 then
      (Sizes.planResize g q.state [wid]).toOption.getD [] else []
  let queue := { q.queue with
    latestWindowClients := latest
    deferredSizes := Sizes.recordDeferredSizes q.state q.queue.deferredSizes sizes [] }
  let next ← Queue.submitEvents p ⟨q.state, queue⟩ [Hooks.forClient g q.state (bytes "client-active") index]
  return { q with toQState := next }

def fireClientKey (params : Params) (p : Queue.Params) (q : QueueState) (item : Queue.Item)
    (input : QueuedClientKey) : Except Bytes QueueState := do
  let q := { q with clientKeys.pending := q.clientKeys.pending.filter (·.1 != item.id) }
  let q := input.next.elim q (insertClientKey q item)
  let some (client, i) := q.state.clients.zipIdx.find? (fun (c, _) =>
    c.name == input.name && c.created == input.created) | return q
  let full := noteState q
  let some result ← planClientKey params full i input.key | return q
  let g := given params full
  let st := (applyClientKey g q.state i result).state
  if sentTriggersAlert g st result.sent
      (q.queue.hookMonitors.isEmpty && q.queue.eventWaiters.all (·.pane.isSome)) then
    throw (bytes "pane output affects alerts or hooks")
  let keys := result.table.elim q.keys fun table => (Keys.key_bindings_get_table q.keys table true).1
  let q := { q with state := st, keys, queue.sent := q.queue.sent ++ result.sent }
  let q := result.commands.elim q (queueKeyBinding q item input.key result.target client)
  let some wid := result.target.window | return q
  noteClientKeyActivity p g q client i wid

def markExitJob (q : QueueState) : QueueState :=
  { q with queue := { q.queue with
    exitJobRan := q.queue.exitJobRan || q.state.clients.any (·.accessExit.isSome) } }

def stageClientKeys (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) : Except Bytes QueueState :=
  if !q.queue.cfgFinished then .ok q else
  match action with
  | .fire _ item _ =>
    if item.phase != .fresh then .ok q else
    match item.body with
    | .callback .noop =>
      match Queue.get q.clientKeys.pending item.id with
      | none => .ok q
      | some input => fireClientKey params p q item input
    | .command cmd =>
      if hookSourceNeedsHome p q.state q.queue item cmd then .error (bytes hookSourceFailure)
      else if waitNeedsCliName q.state q.queue cmd then .error (bytes cliWaiterNameFailure)
      else enqueueClientKeys params inputs p q action
    | .callback _ => .ok q
  | .complete job =>
    if jobHoldsHook q.queue job then .error (bytes jobHoldFailure)
    else if q.state.clients.any (·.accessExit.isSome) && lossJobHeld q.queue job then .error (bytes lossJobFailure)
    else if !(cliLost q.queue || q.queue.cliJobAfterLoss) then .ok (markExitJob q)
    else if Clients.autoDestroy (given params (noteState q)) q.state then .error (bytes exitJobFailure)
    else .ok { markExitJob q with queue := { (markExitJob q).queue with cliLive := false, cliJobAfterLoss := true } }
  | _ => .ok q

def clientKeyParams (params : Params) (q : QueueState) (action : Queue.Action) : Params :=
  if !q.queue.cfgFinished then params else
  match action with
  | .fire _ item _ =>
    (Queue.get q.clientKeys.events item.context).elim params
      (fun key => { params with keyEvent := fun _ => key })
  | _ => params

def firingRejection (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (check omitProved : Bool) (action : Queue.Action) : Option InvariantCheck :=
  (firingInvocation p q action).bind fun (data, prep, inv) =>
    match queuedCommandWith id params q.state data prep inv inputs q.keys check omitProved with
    | .rejected tag => some tag
    | .step _ | .outside _ => none

def advancingFailure (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (check omitProved : Bool) : Queue.Result → QueueResult
  | .outside reason => match firingRejection params inputs p q check omitProved action with
    | some tag => .rejected tag
    | none => .outside reason
  | result => queueResultWithKeys q.keys result q.clientKeys

@[simp] theorem advancingFailure_stopped (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState) (act : Queue.Action) (check skip : Bool) :
    advancingFailure params inputs p q act check skip (Queue.stopped q.toQState) =
      queueResultWithKeys q.keys (Queue.stopped q.toQState) q.clientKeys := by
  unfold Queue.stopped
  split <;> rfl

def advanceQueueCore (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan) (check : Bool := true) (omitProved : Bool := false) :
    Except QueueResult (QueueState × Queue.Scan) :=
  let live := liveQueueParams params inputs p q check omitProved
  match Queue.advance live q.toQState action scan with
  | .ok (next, scan) =>
    let next := { next with queue := routeQueueReplies q.queue next.queue action }
    .ok (⟨next, keyStoreAfter params inputs live q action check omitProved, q.clientKeys⟩, scan)
  | .error result => .error (advancingFailure params inputs live q action check omitProved result)

def advanceQueue (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan) (check : Bool := true)
    (omitProved : Bool := false) : Except QueueResult (QueueState × Queue.Scan) := do
  let params := clientKeyParams params q action
  let live := liveQueueParams params inputs p q
  let staged ← (stageClientKeys params inputs live q action).mapError QueueResult.outside
  advanceQueueCore params inputs p staged action scan check omitProved

theorem advanceQueue_startup (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan) (check skip : Bool)
    (startup : q.queue.cfgFinished = false) :
    advanceQueue params inputs p q action scan check skip =
      advanceQueueCore params inputs p q action scan check skip := by
  simp [advanceQueue, clientKeyParams, stageClientKeys, startup, Except.mapError, Bind.bind, Except.bind]

def drainCommands (params : Params) (inputs : QueueInputs) (p : Queue.Params) :
    Nat → QueueState → Queue.Scan → (check : Bool := true) → (omitProved : Bool := false) → QueueResult
  | 0, q, scan, _, _ =>
    match Queue.action p q.queue scan with
    | .stop => queueResultWithKeys q.keys (Queue.stopped q.toQState) q.clientKeys
    | _ => .exhausted
  | fuel + 1, q, scan, check, omitProved =>
    match advanceQueue params inputs p q (Queue.action p q.queue scan) scan check omitProved with
    | .ok (next, scan) => drainCommands params inputs p fuel next scan check omitProved
    | .error result => result

def authorizeSubmission (submitted : Queue.QState) (first : Nat) : Queue.QState :=
  let q := submitted.queue
  let client := q.caller
  match Queue.clientAt submitted.state client with
  | none => submitted
  | some peer =>
    let items := Queue.items q client
    let arrivals := items.filter (fun item => first ≤ item.id)
    let commands := arrivals.filterMap fun item => match item.body with
      | .command cmd => cmd.parsed
      | .callback _ => none
    let authorization : Except Bytes Unit := match peer.accessExit with
      | some reason => .error reason
      | none => Access.authorize peer (Queue.contextAt q first).control commands
    match authorization with
    | .ok () => submitted
    | .error message =>
      let prior := Queue.setItems q client (items.filter (fun item => item.id < first))
      { submitted with queue := Queue.append prior client first [.callback (.parseError message false)] }

def runSubmitted (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (submitted : Queue.QState) (keys : Keys.Store) (first : Nat) (omitProved : Bool := false)
    (clientKeys : ClientKeyQueue := {}) : QueueResult :=
  let authorized := authorizeSubmission submitted first
  drainCommands params inputs p p.fuel ⟨authorized, keys, clientKeys⟩ (Queue.startScan authorized.state) true omitProved

def queueSizing (params : Params) (q : QueueState) : Given :=
  given { params with latestWindowClient := fun id => q.queue.latestWindowClients.lookup id } (noteState q)

def drainResizePlan (params : Params) (q : QueueState) : Clients.ResizePlan :=
  let g := queueSizing params q
  q.state.windows.filterMap fun w => do
    if !(q.queue.caller.isNone || q.queue.manualRefits.contains w.id) ||
        !Sizes.manualSize g q.state w.id then none else
    let size ← (Sizes.sizeFor g q.state w).toOption.getD none
    if size != Events.rootSize w then some (w.id, size) else none

def exitResizePlan (g : Given) (q : QueueState) (force : Bool := false) : Clients.ResizePlan :=
  if q.queue.caller.isSome && !force then q.queue.deferredSizes else
  let ids := (q.state.windows.filter (fun w => !Sizes.manualSize g q.state w.id)).map Window.id
  let exit := (Sizes.planResize g q.state ids).toOption.getD []
  Sizes.recordDeferredSizes q.state q.queue.deferredSizes exit []

def queuedRecalculation (g : Given) (q : QueueState) (force : Bool := false) : Sizes.Recalculation q.state :=
  let first := Sizes.recalculate g q.state (exitResizePlan g q force)
  if q.queue.caller.isNone then Sizes.afterClientExit g first q.queue.deferredSizes else first

def exitSweepRun (g : Given) (st : State) :=
  Clients.sweepUnattached g st (st.clients.zipIdx.map fun (c, i) => (i, c)) (st.sessions.map Session.id)

def sweepMovesClients (g : Given) (st : State) : Bool :=
  Clients.autoDestroy g st && match exitSweepRun g st with
    | .ok (removed, _, _, _) => removed.state.clients.map Client.session != st.clients.map Client.session
    | .error _ => false

def sweepWalkSkips (g : Given) (st : State) : Bool :=
  Clients.autoDestroy g st && match exitSweepRun g st with
    | .ok (_, _, _, visits) => Clients.walkSkips visits
    | .error _ => false

def lossHold (g : Given) (st : State) : Option String :=
  if sweepMovesClients g st then some exitClientFailure
  else if sweepWalkSkips g st then some Clients.walkSkipFailure
  else none

def exitSweep (g : Given) (lost : Bool) (st : State) : Clients.Change st × List (State × Session) :=
  if !lost || !Clients.autoDestroy g st then (Clients.unchanged st, []) else
  match exitSweepRun g st with
  | .ok (removed, _, _, visits) =>
    if removed.state.clients.map Client.session == st.clients.map Client.session then (removed, visits)
    else (Clients.unchanged st, [])
  | .error _ => (Clients.unchanged st, [])

def insertResizeNotices (notices resizes : List (Nat × Bytes)) : List (Nat × Bytes) :=
  let (notices, rest) := notices.foldl (fun (done, wait) (i, line) =>
    if (bytes "%client-detached ").isPrefixOf line then
      let (here, later) := wait.partition (fun notice => notice.1 == i)
      (done ++ here ++ [(i, line)], later)
    else (done ++ [(i, line)], wait)) ([], resizes)
  notices ++ rest

def shiftRemoved (removed len i : Nat) : Nat :=
  if i == removed then len - 1
  else if removed < i && i < len then i - 1
  else i

def reindexClient (removed len : Nat) : Option Nat → Option Nat :=
  Option.map (shiftRemoved removed len)

def reindexCallback (removed len : Nat) : Queue.Callback → Queue.Callback
  | .sourceComplete owner => .sourceComplete (reindexClient removed len owner)
  | cb => cb

def reindexBody (removed len : Nat) : Queue.Body → Queue.Body
  | .command cmd => .command cmd
  | .callback cb => .callback (reindexCallback removed len cb)

def reindexItem (removed len : Nat) (item : Queue.Item) : Queue.Item :=
  { item with
    body := reindexBody removed len item.body
    client := reindexClient removed len item.client }

def reindexPrepared (removed len : Nat) (prep : Queue.Prepared) : Queue.Prepared :=
  { prep with
    client := reindexClient removed len prep.client
    targetClient := reindexClient removed len prep.targetClient
    parent := reindexItem removed len prep.parent }

def reindexJob (removed len : Nat) (job : Queue.Job) : Queue.Job :=
  { job with prepared := reindexPrepared removed len job.prepared }

def reindexQueue (removed len : Nat) (q : Queue.QueueData) : Queue.QueueData :=
  { q with
    queues := q.queues.map fun (k, list) =>
      (reindexClient removed len k, list.map (reindexItem removed len))
    jobs := q.jobs.map (reindexJob removed len)
    sourceDepth := q.sourceDepth.map fun (k, depth) => (reindexClient removed len k, depth)
    retval := q.retval.map fun (k, code) => (shiftRemoved removed len k, code)
    caller := reindexClient removed len q.caller }

def purgeBody (dead : Nat) : Queue.Body → Queue.Body
  | .callback (.sourceComplete owner) =>
    if owner == some dead then .callback .noop else .callback (.sourceComplete owner)
  | body => body

def sourceElsewhere (dead : Nat) (q : Queue.QueueData) : Bool :=
  q.queues.any (fun (key, items) => key != some dead && items.any fun item =>
    match item.body with
    | .callback (.sourceComplete owner) => owner == some dead
    | _ => false) ||
  q.jobs.any fun job =>
    match job.work with
    | .source _ => job.prepared.client == some dead &&
        !(Queue.items q (some dead)).any (·.id == job.prepared.parent.id)
    | _ => false

def purgeDeadClient (dead : Nat) (q : Queue.QueueData) : Queue.QueueData :=
  let deadIds := (Queue.items q (some dead)).map Queue.Item.id
  let queues := (q.queues.filter (·.1 != some dead)).map fun (k, list) =>
    (k, list.map fun it => { it with body := purgeBody dead it.body })
  let jobs := q.jobs.filter fun j =>
    (j.background || !deadIds.contains j.prepared.parent.id) &&
    match j.work with
    | .source _ => j.prepared.client != some dead
    | .commands _ => !j.background || j.prepared.targetClient != some dead
    | .shell _ _ => true
  let allItems := queues.flatMap Prod.snd
  let sourceDepth := q.sourceDepth.filterMap fun (k, _) =>
    let count :=
      jobs.countP (fun j => match j.work with | .source _ => j.prepared.client == k | _ => false) +
      allItems.countP (fun it => match it.body with | .callback (.sourceComplete o) => o == k | _ => false)
    if count == 0 then none else some (k, count)
  let channels := q.channels.filterMap fun (name, ch) =>
    let ch := { ch with
      waiters := ch.waiters.filter (!deadIds.contains ·)
      lockers := ch.lockers.filter (!deadIds.contains ·) }
    if Queue.emptyChannel ch then none else some (name, ch)
  let eventWaiters := q.eventWaiters.filter fun w => !deadIds.contains w.item
  let retval := q.retval.filter (·.1 != dead)
  let caller := if q.caller == some dead then none else q.caller
  { q with queues, jobs, sourceDepth, channels, eventWaiters, retval, caller }

def deadFired (failed : List Nat) : List Queue.Item → List Queue.Item
  | [] => []
  | item :: rest =>
    match item.phase with
    | .waiting => []
    | .continued => deadFired failed rest
    | .fresh =>
      if item.group != 0 && failed.contains item.group then deadFired failed rest
      else match item.body with
        | .command _ => item :: deadFired (item.group :: failed) rest
        | .callback _ => item :: deadFired failed rest

def completesSource (item : Queue.Item) : Bool :=
  match item.body with
  | .callback (.sourceComplete _) => true
  | _ => false

def failDeadQueue (dead : Nat) (q : Queue.QueueData) : Queue.QueueData :=
  let fired := deadFired [] (Queue.items q (some dead))
  { q with
    number := q.number + fired.length
    causes := if fired.any completesSource then [] else q.causes }

def ownWaitReleased (q : QueueState) (index : Nat) : Bool :=
  q.queue.eventWaiters.any (fun w => w.pane.isNone && Queue.waiterBelongs q.queue index w.item) ||
    q.queue.channels.any (fun (_, ch) => (ch.waiters ++ ch.lockers).any (Queue.waiterBelongs q.queue index))

def retiringIndex (q : QueueState) (index : Nat) : Bool :=
  (q.state.clients[index]?).any (·.accessExit.isSome)

def retiringRequests (q : QueueState) : List (Nat × Nat × Bytes) :=
  (Access.exitRequests q.state).filter fun (index, _, _) => retiringIndex q index

def accessFinished (q : QueueState) : Bool :=
  (List.range q.state.clients.length).any (retiringIndex q)

def finishAccessExits (q : QueueState) : Clients.Change q.state :=
  if accessFinished q then Clients.retainClients q.state (fun row => !retiringIndex q row.2)
  else Clients.unchanged q.state

def retireQueue (retires : Nat → Bool) (len : Nat) : Nat → Queue.QueueData → Queue.QueueData
  | 0, data => data
  | index + 1, data =>
    if retires index then
      let shifted := reindexQueue index len data
      retireQueue retires (len - 1) index
        { purgeDeadClient (len - 1) (failDeadQueue (len - 1) shifted) with caller := shifted.caller }
    else retireQueue retires len index data

def settledQueue (q : QueueState) (data : Queue.QueueData) : Queue.QueueData :=
  retireQueue (retiringIndex q) q.state.clients.length q.state.clients.length data

def detachOccurrences (q : QueueState) (connected : State) : List Events.Occurrence :=
  (retiringRequests q).filterMap fun (index, _, _) => do
    let c ← q.state.clients[index]?
    if retiringClientDetaches c then some (connected, Events.Event.clientDetached c.name) else none

def pendingSessionWaits (q : QueueState) : List (Nat × Nat × Bytes) :=
  (Access.exitRequests q.state).filter fun (index, _, _) => ownWaitReleased q index

def settlementLosses (q : QueueState) : List (Nat × Nat × Bytes) :=
  pendingSessionWaits q

def exitLost (q : QueueState) : Bool :=
  cliLost q.queue || accessFinished q

def detachMarks (q : QueueState) : Bool :=
  (Access.exitRequests q.state).all fun (index, _, _) =>
    (q.state.clients[index]?).any fun c => (Clients.pendingSessionExit c || !c.control) && c.session.isSome

def accessControlLoss (q : QueueState) : Bool :=
  accessFinished q && (retiringRequests q).all fun (index, _, _) =>
    (q.state.clients[index]?).any fun c => accessClientRetiring c && c.control

def accessExiting (q : QueueState) : Bool :=
  (retiringRequests q).any fun (index, _, _) =>
    (q.state.clients[index]?).any accessClientRetiring

def postAccessPlan (g : Given) (st : State) : Clients.ResizePlan :=
  let ids := (st.windows.filter (fun w => !Sizes.manualSize g st w.id)).map Window.id
  (Sizes.planResize g st ids).toOption.getD []

def settleRecalc (g : Given) (q base : QueueState) : Sizes.Recalculation base.state :=
  if accessControlLoss q then Sizes.recalculate g base.state base.queue.deferredSizes
  else queuedRecalculation g base (accessExiting q)

def settleExitPlan (g : Given) (q base : QueueState) : Clients.ResizePlan :=
  if accessControlLoss q then base.queue.deferredSizes
  else exitResizePlan g base (accessExiting q)

def recountSinceMark (q : QueueState) : Option Bool :=
  if q.queue.hookMonitors.isEmpty then q.queue.exitRecount else none

def quietDetach (q : QueueState) : Bool :=
  accessFinished q && recountSinceMark q == some false && detachMarks q

def exitStaleState (q : QueueState) : State :=
  Clients.recount { q.state with clients := q.state.clients.map fun c =>
    if Clients.pendingSessionExit c || (!c.control && c.accessExit.isSome) then
      { c with countedExit := false }
    else c }

def settleQueue (params : Params) (inputs : QueueInputs) (q : QueueState)
    (before : Option State := none) : QueueState :=
  let exiting := retiringRequests q
  let lostQueue := (settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
  let connected := (finishAccessExits q).state
  let latest := latestAfterRemoval connected lostQueue.latestWindowClients
  let baseQueue := { lostQueue with latestWindowClients := latest }
  let resizeBase := { q with state := connected, queue := baseQueue }
  let g := queueSizing params resizeBase
  let accessCtrl := accessControlLoss q
  let recalc := settleRecalc g q resizeBase
  let swept := exitSweep g (exitLost q) recalc.change.state
  let resized := swept.1.state
  let manual := drainResizePlan params { q with state := resized, queue := baseQueue }
  let state := (Clients.applyResizePlan resized manual (some g)).1.state
  let deferred := if accessCtrl then Sizes.recordDeferredSizes state recalc.pending (postAccessPlan g state) []
    else recalc.pending
  let recipients := before.getD q.state
  let exitNotices := exiting.filterMap fun (index, _, reason) => do
    let c ← q.state.clients[index]?
    let (_, i) ← recipients.clients.zipIdx.find? fun (client, _) => client.name == c.name
    if inputs.notes && c.control then
      some (i, if reason.isEmpty then bytes "%exit" else bytes "%exit " ++ reason)
    else none
  let terminalExits := exiting.filterMap fun (index, code, reason) => do
    let c ← q.state.clients[index]?
    if c.control then none else some (index, code, Clients.exitLine c reason)
  let layouts := recipients.clients.zipIdx.filterMap fun (client, i) =>
    let client := (state.clients.find? (·.name == client.name)).getD client
    if params.newLayouts client || Clients.clientHas client "new-layouts" then some i else none
  let resized := resizedOccurrences g connected state (recalc.layouts ++ manual.map Prod.fst) ++
    resizedOccurrences g state state recalc.repeatedLayouts
  let sweptEvents := Events.unattachedCloseOccurrences g swept.2
  let afterDetach := quietDetach q || accessCtrl
  let render := fun (occurrences : List Events.Occurrence) => if inputs.notes then
    (renderAdditional recipients state layouts occurrences).flatMap
      fun (i, lines) => lines.map (i, ·)
    else []
  let notices := render (if afterDetach then resized else resized ++ sweptEvents)
  let detached := detachOccurrences q connected
  let detachNotices := render detached ++ (if afterDetach then render sweptEvents else [])
  { q with
    state
    queue := { settledQueue q baseQueue with
      deferredSizes := deferred
      manualRefits := []
      exitJobRan := false
      accessExits := lostQueue.accessExits ++ terminalExits
      notices := insertResizeNotices lostQueue.notices notices ++ detachNotices ++ exitNotices
      cliLive := q.queue.cliLive && cliItemsPending q.queue
      cliJobAfterLoss := false
      exitRecount := some false } }

def exitSweepObserved (g : Given) (q : QueueState) (st : State) : Bool :=
  (Events.unattachedCloseOccurrences g (exitSweep g true st).2).any fun (_, event) =>
    Events.hookMayRun st event || q.queue.eventWaiters.any (·.name == Events.eventName event)

def exitScanHeld (g : Given) (q : QueueState) (st : State) : Bool :=
  if accessControlLoss q then false
  else if !detachMarks q then Clients.autoDestroy g q.state else
  match recountSinceMark q with
  | some false => Clients.autoDestroy g (exitStaleState q)
  | some true => exitSweepObserved g q st
  | none => Clients.autoDestroy g st

def sourceLost (q : QueueState) : Bool :=
  (List.range q.state.clients.length).any fun index => retiringIndex q index && sourceElsewhere index q.queue

def exitOrderHeld (g : Given) (q : QueueState) (st : State) : Bool :=
  accessFinished q && (exitScanHeld g q st ||
    (cliLost q.queue || 2 ≤ (Access.exitRequests q.state).length) && Clients.autoDestroy g st)

def exitHold (params : Params) (q : QueueState) : Option String :=
  let lostQueue := (settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
  let base := { q with state := (finishAccessExits q).state, queue := lostQueue }
  let g := queueSizing params base
  let st := (queuedRecalculation g base).change.state
  if hookHoldsCommandLine q.queue then some hookHoldFailure
  else if sourceLost q then some lostSourceFailure
  else if q.queue.cliJobAfterLoss && Clients.autoDestroy g st then some exitJobFailure
  else if exitOrderHeld g q st then some exitOrderFailure
  else if exitLost q then lossHold g st
  else none

def exitHeld (params : Params) (q : QueueState) : Bool :=
  (exitHold params q).isSome

def exitHeldReason (params : Params) (q : QueueState) : Bytes :=
  bytes ((exitHold params q).getD exitClientFailure)

def queueHasPending (q : Queue.QueueData) : Bool :=
  q.queues.any (fun entry => !entry.2.isEmpty) || !q.jobs.isEmpty

def retiredSessionClientPayloads (g : Given) (q : QueueState) (beforeResize after : State)
    (oldLatest newLatest : List (Nat × Bytes)) : List Hooks.Payload :=
  let active := clientActivePayloads g q.state beforeResize oldLatest newLatest
  let retiring := q.state.clients.zipIdx.filter fun (c, i) =>
    (sessionClientRetiring c || accessClientRetiring c) && retiringIndex q i
  if retiring.isEmpty then active else
  let fallback := (Find.Resolution.fromNothing (toFind g after) {}).getD {}
  let fired := if quietDetach q || accessControlLoss q then beforeResize else after
  let fallbackFields := Hooks.targetFields fired ((Find.Resolution.fromNothing (toFind g fired) {}).getD {})
  active ++ retiring.flatMap fun (client, i) =>
    if accessClientRetiring client && client.control then
      (if client.session.isSome then [Hooks.forClient g q.state (bytes "client-detached") i] else []) ++
      (if !client.name.isEmpty then [Hooks.forClient g q.state (bytes "client-closed") i] else [])
    else
      let formats := Hooks.field "client" client.name ++ fallbackFields
      (if sessionClientRetiring client || client.session.isSome then
        [⟨bytes "client-detached", fallback, formats, some after⟩] else []) ++
      (if sessionClientRetiring client || (client.session.isSome && !client.name.isEmpty) then
        [⟨bytes "client-closed", fallback, formats, some after⟩] else [])

def clientRetirementOrder (q : QueueState) : Bool :=
  accessFinished q && 2 ≤ q.state.clients.countP retiringHookClient &&
    clientRetirementHooks q.state

def rekeyIndex (current recipients : State) (j : Nat) : Nat :=
  match current.clients[j]? with
  | none => j
  | some c => ((recipients.clients.zipIdx.find? fun row => row.1.created == c.created).map Prod.snd).getD j

def rekeyAfter (recipients : Option State) (start drained : QueueState) : QueueState :=
  let key := rekeyIndex start.state (recipients.getD start.state)
  let notices := start.queue.notices.length
  let replies := start.queue.replies.length
  { drained with queue := { drained.queue with
    notices := drained.queue.notices.take notices ++
      (drained.queue.notices.drop notices).map fun (j, line) => (key j, line)
    replies := drained.queue.replies.take replies ++
      (drained.queue.replies.drop replies).map fun (k, line) => (k.map key, line) } }

def rekeyResult (recipients : Option State) (start : QueueState) : QueueResult → QueueResult
  | .done q => .done (rekeyAfter recipients start q)
  | .blocked q => .blocked (rekeyAfter recipients start q)
  | result => result

def quietNotices (q : QueueState) : QueueState :=
  { q with queue := { q.queue with notices := [] } }

def withNotices (written : List (Nat × Bytes)) : QueueResult → QueueResult
  | .done q => .done { q with queue := { q.queue with notices := written ++ q.queue.notices } }
  | .blocked q => .blocked { q with queue := { q.queue with notices := written ++ q.queue.notices } }
  | result => result

def settleAndDrain (params : Params) (inputs : QueueInputs) (before : Option State) :
    Nat → QueueState → Bool → (omitProved : Bool := false) → QueueResult
  | 0, q, blocked, _ =>
    if exitHeld params q then .outside (exitHeldReason params q) else
    let settled := settleQueue params inputs q before
    if blocked then .blocked settled else .done settled
  | fuel + 1, q, blocked, omitProved =>
    if clientRetirementOrder q || exitHeld params q then
      .outside (if clientRetirementOrder q then bytes "client retirement order" else exitHeldReason params q) else
    let lostQueue := (settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
    let beforeResize := (finishAccessExits q).state
    let latest := latestAfterRemoval beforeResize lostQueue.latestWindowClients
    let baseQueue := { lostQueue with latestWindowClients := latest }
    let resizeBase := { q with state := beforeResize, queue := baseQueue }
    let gResize := queueSizing params resizeBase
    let accessCtrl := accessControlLoss q
    let recalc := settleRecalc gResize q resizeBase
    let swept := exitSweep gResize (exitLost q) recalc.change.state
    let exitPlan := settleExitPlan gResize q resizeBase
    let manual := drainResizePlan params { q with state := swept.1.state, queue := baseQueue }
    if planMissingScrollbar gResize beforeResize exitPlan ||
        planMissingScrollbar gResize swept.1.state manual then
      .outside (bytes ScrollbarGeometry.missingReason)
    else
    let sized := settleQueue params inputs q before
    match OptionEffects.finishRenames (formatContext params (noteState sized).environment) sized.state with
    | .error reason => .outside reason
    | .ok renames =>
    let settled := rekeyAfter before sized
      { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue }
    let g := queueSizing params sized
    let sweptEvents := Events.unattachedCloseOccurrences gResize swept.2
    let afterDetach := quietDetach q || accessCtrl
    let resizeEvents := resizedOccurrences g beforeResize sized.state (recalc.layouts ++ manual.map Prod.fst) ++
      resizedOccurrences g sized.state sized.state recalc.repeatedLayouts ++
      sweptEvents.filter (fun _ => !afterDetach)
    let base := queueParams params inputs (noteState settled)
    let p := liveQueueParams params inputs base settled
    let exitPayloads := if accessFinished q then
        retiredSessionClientPayloads p.given q beforeResize settled.state lostQueue.latestWindowClients latest
      else []
    let payloads := Queue.eventsFromOccurrences p beforeResize (resizeEvents ++ renames.events) ++ exitPayloads ++
      Queue.eventsFromOccurrences p beforeResize (sweptEvents.filter fun _ => afterDetach)
    let alertEffect := Alerts.settleSelections p.given ⟨settled.state, settled.queue.alerts, [], []⟩
    let moreResize := accessCtrl && !(Sizes.dueSizes settled.state settled.queue.deferredSizes).isEmpty
    let needsPost := !alertEffect.events.isEmpty || !alertEffect.presentation.isEmpty ||
      !settled.queue.alerts.scheduled.isEmpty || !payloads.isEmpty || !(pendingSessionWaits q).isEmpty || moreResize
    if !needsPost then
      if blocked then .blocked settled else .done settled
    else
      match Queue.postAlerts p settled.toQState alertEffect with
      | .error reason => .outside reason
      | .ok afterAlerts =>
        match Queue.submitEvents p afterAlerts payloads with
        | .error reason => .outside reason
        | .ok afterEvents =>
          let next : QueueState := { settled with toQState := afterEvents }
          if !queueHasPending next.queue && !moreResize then .done next
          else
            match drainCommands params inputs p p.fuel next (Queue.startScan next.state) true omitProved with
            | .done drained =>
              let rekeyed := rekeyAfter before settled drained
              withNotices rekeyed.queue.notices
                (settleAndDrain params inputs before fuel (quietNotices rekeyed) false omitProved)
            | .blocked drained =>
              let rekeyed := rekeyAfter before settled drained
              withNotices rekeyed.queue.notices
                (settleAndDrain params inputs before fuel (quietNotices rekeyed) true omitProved)
            | .outside reason => .outside reason
            | .rejected check => .rejected check
            | .exhausted => .exhausted

def settleResult (params : Params) (inputs : QueueInputs) (before : Option State) : QueueResult → (omitProved : Bool := false) → QueueResult
  | .done q, omitProved => settleAndDrain params inputs before 16 q false omitProved
  | .blocked q, omitProved => settleAndDrain params inputs before 16 q true omitProved
  | .outside reason, _ => .outside reason
  | .rejected check, _ => .rejected check
  | .exhausted, _ => .exhausted

def bufferInvariant (store : Buffers.Store) :
    Decidable (store.namesDistinct ∧ store.liveOrdersDistinct) :=
  inferInstanceAs (Decidable ((store.records.map Buffers.Buffer.name).Nodup ∧
    (store.records.map Buffers.Buffer.order).Nodup))

def checkQueueStores : QueueResult → QueueResult
  | .done q =>
    @ite _ _ (bufferInvariant q.queue.buffers) (.done q) (.rejected .bufferStore)
  | .blocked q =>
    @ite _ _ (bufferInvariant q.queue.buffers) (.blocked q) (.rejected .bufferStore)
  | .outside reason => .outside reason
  | .rejected check => .rejected check
  | .exhausted => .exhausted

inductive LockEvent where
  | activity (session now : Nat)
  | expire (session now : Nat)
  | unlock (client now : Nat) (liveTTY : Bool) (payloadLength : Nat := 0)

def lockEventResult (g : Given) (st : State) : LockEvent → Locks.Result st
  | .activity session now => ⟨Clients.success (Locks.activity g st session now), [], false⟩
  | .expire session now => Locks.withResize (Locks.expire g st session now) (Locks.resize g)
  | .unlock client now live length => Locks.withResize (Locks.unlock g st client now live length) (Locks.resize g)

def runLockEvent (params : Params) (inputs : QueueInputs) (q : QueueState)
    (event : LockEvent) (publish : QueueResult → QueueResult := checkQueueStores) (omitProved : Bool := false) : QueueResult :=
  let g := queueSizing params q
  let result := lockEventResult g q.state event
  match result.reply.status with
  | .outside reason => .outside (familyReason reason)
  | .ok | .error =>
    let next := result.reply.change.state
    let clear := clearOutput q none
    let notices := if inputs.notes then
      let layouts := q.state.clients.zipIdx.filterMap fun (c, i) =>
        if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none
      (renderAdditional q.state next layouts
        (resizedOccurrences g q.state next result.reply.appliedSizes)).flatMap
        fun (i, lines) => lines.map (i, ·)
    else []
    publish (settleResult params inputs (some q.state) (.done { clear with
      state := next
      queue := { clear.queue with
        notices
        terminalEffects := result.terminal
        deferredSizes := result.reply.recordSizes q.queue.deferredSizes } }) omitProved)

def runText (params : Params) (inputs : QueueInputs) (q : QueueState) (client : Option Nat)
    (text : Bytes) (publish : QueueResult → QueueResult := checkQueueStores) (omitProved : Bool := false) : QueueResult :=
  let p := queueParams params inputs (noteState q)
  let control := (Queue.clientAt q.state client).any Client.control
  let submitted := Queue.submit p (clearOutput q client client.isNone).toQState client text { control }
  publish (settleResult params inputs (some q.state)
    (runSubmitted params inputs p submitted q.keys q.queue.nextId omitProved q.clientKeys) omitProved)

def runArgv (params : Params) (inputs : QueueInputs) (q : QueueState) (client : Option Nat)
    (argv : List Bytes) (publish : QueueResult → QueueResult := checkQueueStores) (omitProved : Bool := false) : QueueResult :=
  let p := queueParams params inputs (noteState q)
  let submitted := Queue.submitArgv p (clearOutput q client client.isNone).toQState client argv
  publish (settleResult params inputs (some q.state)
    (runSubmitted params inputs p submitted q.keys q.queue.nextId omitProved q.clientKeys) omitProved)

def runAlertInput (params : Params) (inputs : QueueInputs) (q : QueueState)
    (input : Alerts.Input) (publish : QueueResult → QueueResult := checkQueueStores) (omitProved : Bool := false) : QueueResult :=
  let base := queueParams params inputs (noteState q)
  let clear := clearOutput q none
  let p := liveQueueParams params inputs base clear
  match Queue.submitInput p clear.toQState input with
  | .error reason => .outside reason
  | .ok submitted =>
    publish (settleResult params inputs (some q.state)
      (runSubmitted params inputs p submitted q.keys q.queue.nextId omitProved q.clientKeys) omitProved)

def runExternalEvents (params : Params) (inputs : QueueInputs) (q : QueueState)
    (events : List Hooks.Payload) (publish : QueueResult → QueueResult := checkQueueStores) (omitProved : Bool := false) : QueueResult :=
  let base := queueParams params inputs (noteState q)
  let clear := clearOutput q none
  let p := liveQueueParams params inputs base clear
  match Queue.submitEvents p clear.toQState events with
  | .error reason => .outside reason
  | .ok submitted =>
    publish (settleResult params inputs (some q.state)
      (runSubmitted params inputs p submitted q.keys q.queue.nextId omitProved q.clientKeys) omitProved)

def dropClientAt (st : State) (client : Nat) : Clients.Change st :=
  Clients.putClients st (st.clients.eraseIdx client)
    (fun wf c hc id h => wf.clientSessions c (List.mem_of_mem_eraseIdx hc) id h)
    (fun _ wf c hc id h => wf.lastSessions c (List.mem_of_mem_eraseIdx hc) id h)

def silenced (q next : QueueState) : QueueState :=
  { next with queue := { next.queue with replies := q.queue.replies, notices := q.queue.notices } }

def drainDeadClient (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (dead : Nat) : Nat → QueueState → (omitProved : Bool := false) → QueueResult
  | 0, q, _ =>
    match (Queue.items q.queue (some dead)).head? with
    | none => .done q
    | some item => if item.phase == .waiting then .blocked q else .exhausted
  | fuel + 1, q, omitProved =>
    match (Queue.items q.queue (some dead)).head? with
    | none => .done q
    | some item =>
      if item.phase == .waiting then .blocked q
      else
        match advanceQueueCore params inputs p q (.fire (some dead) item [some dead]) ⟨[some dead], false⟩ true omitProved with
        | .ok (next, _) => drainDeadClient params inputs p dead fuel (silenced q next) omitProved
        | .error result => result

def lossSweep (params : Params) (inputs : QueueInputs) (recipients : State) (q : QueueState) :
    QueueState × List Events.Occurrence :=
  let g := queueSizing params q
  let swept := exitSweep g true q.state
  let closes := Events.unattachedCloseOccurrences g swept.2
  let layouts := recipients.clients.zipIdx.filterMap fun (c, i) =>
    if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none
  let notices := if inputs.notes then
      (renderAdditional recipients swept.1.state layouts closes).flatMap fun (i, lines) => lines.map (i, ·)
    else []
  ({ q with state := swept.1.state, queue := { q.queue with notices := q.queue.notices ++ notices } }, closes)

def disconnectClient (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Nat) (publish : QueueResult → QueueResult := checkQueueStores) (omitProved : Bool := false) : QueueResult :=
  match q.state.clients[client]? with
  | none => .outside (bytes "unknown client")
  | some old =>
    let clear := clearOutput q none
    let lost := Queue.clientLost clear.queue client
    let before := q.state
    let len := before.clients.length
    let after := (dropClientAt before client).state
    let latest := latestAfterRemoval after lost.latestWindowClients
    let g := queueSizing params q
    let activePayloads := clientActivePayloads g before after lost.latestWindowClients latest
    let detachedPayloads := if old.session.isSome then
        [Hooks.forClient g before (bytes "client-detached") client] else []
    let closedPayloads := if !old.name.isEmpty then
        [Hooks.forClient g before (bytes "client-closed") client] else []
    let detachNotices := if inputs.notes && old.session.isSome then
        let layouts := before.clients.zipIdx.filterMap fun (c, i) =>
          if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none
        (renderAdditional before after layouts [(before, .clientDetached old.name)]).flatMap
          fun (i, lines) => lines.map (i, ·)
      else []
    let reindexed := { reindexQueue client len lost with
      latestWindowClients := latest
      notices := lost.notices ++ detachNotices }
    let detached : QueueState := { q with state := after, queue := reindexed }
    let base := queueParams params inputs (noteState detached)
    let p := liveQueueParams params inputs base detached
    let drained := drainDeadClient params inputs p (len - 1) p.fuel detached omitProved
    match drained with
    | .outside reason => .outside reason
    | .rejected check => .rejected check
    | .exhausted => .exhausted
    | .done mid | .blocked mid =>
      let cleaned : QueueState := { mid with queue := purgeDeadClient (len - 1) mid.queue }
      if (lossHold (queueSizing params cleaned) cleaned.state).isSome || sourceElsewhere client lost then
        .outside (bytes (if sourceElsewhere client lost then lostSourceFailure
          else (lossHold (queueSizing params cleaned) cleaned.state).getD exitClientFailure)) else
      let swept := lossSweep params inputs before cleaned
      let quiet := quietNotices swept.1
      let p2 := liveQueueParams params inputs (queueParams params inputs (noteState quiet)) quiet
      let events := activePayloads ++ detachedPayloads ++ closedPayloads ++
        Queue.eventsFromOccurrences p2 cleaned.state swept.2
      withNotices swept.1.queue.notices (match Queue.submitEvents p2 quiet.toQState events with
      | .error reason => .outside reason
      | .ok submitted =>
        publish (settleResult params inputs (some before)
          (rekeyResult (some before) quiet
            (runSubmitted params inputs p2 submitted quiet.keys quiet.queue.nextId omitProved quiet.clientKeys)) omitProved))

def queueReply (q : QueueState) (client : Option Nat) : Result :=
  let replies := q.queue.replies.filterMap fun (issuer, line) =>
    if issuer == client then some line else none
  let errors := replies.filterMap fun
    | .error message => some message
    | .ok _ => none
  let message := if client.isNone then
    match errors.filterMap id with
    | [] => none
    | lines => some (([10] : Bytes).intercalate lines)
    else errors.head?.getD none
  let raw := if client.isNone then q.queue.cliRawStdout else none
  { full := noteState q, status := if errors.isEmpty then .ok else .error,
    lines := raw.elim (replies.filterMap Except.toOption) (· :: []),
    rawStdout := raw.isSome, error := message, sent := q.queue.sent
    terminal := q.queue.terminalEffects, accessExits := q.queue.accessExits }

end Tmuxspec.Server.Exec
