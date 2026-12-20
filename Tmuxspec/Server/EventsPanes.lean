import Tmuxspec.Server.EventsSessions
import Tmuxspec.Server.Maintenance
import Tmuxspec.Layout.JsonApply

namespace Tmuxspec.Server.Events

open Parse (bytes)
open Sessions (flag has)

def named (step : Step) (name : String) : Bool := step.events.contains (bytes name)

def paneSize (g : Given) (st : State) (w : Window) (id : Nat) : Option (Nat × Nat) := do
  let pane ← (findWindow g st w).panes.find? (·.id == id)
  let cell : Rect := ⟨pane.raw.x.toNat, pane.raw.y.toNat, pane.raw.sx, pane.raw.sy⟩
  let kept := (paneIn w id).bind (Formats.keptRect st w ·)
  let shown := (paneIn w id).bind fun p => ScrollbarGeometry.project (Panes.zoomContext g) st w p cell
  let rect := kept.getD (shown.getD cell)
  return (rect.w, rect.h)

def rootSize (w : Window) : Nat × Nat := Formats.floatingWindowSize w

def paneResize (st : State) (window pane : Nat) (oldSize newSize : Nat × Nat) : List Occurrence :=
  if oldSize == newSize then [] else [(st, .paneResized window pane oldSize newSize)]

def fixPanes (g : Given) (before after : State) (old new : Window) (order : List Nat) :
    List Occurrence :=
  order.flatMap fun pane =>
    match paneSize g before old pane, paneSize g after new pane with
    | some oldSize, some newSize => paneResize after new.id pane oldSize newSize
    | _, _ => []

def optionPaneRect (ctx : Formats.Context) (st : State) (w : Window) (p : Pane)
    (useApplied : Bool) : Option Rect :=
  match w.floating with
  | none => Formats.paneRectIn ctx st w (Formats.visibleRoot w) p
  | some layout => do
    let root := Formats.floatingWindowRoot w layout true
    let (rect, floating) ← root.lookup p.id
    if floating then
      return if useApplied && w.zoom.isSome then (layout.liveApplied.lookup p.id).getD rect else rect
    (root.tiles.bind fun tiles => Formats.paneRectIn ctx st w tiles p).or (some rect)

private def optionPaneSize (ctx : Formats.Context) (st : State) (w : Window) (p : Pane) (useApplied : Bool) :
    Option (Nat × Nat) :=
  ((optionPaneRect ctx st w p useApplied).bind (ScrollbarGeometry.project ctx st w p)).map fun rect => (rect.w, rect.h)

def optionPaneResizes (ctx : Formats.Context) (before after : State) : List Occurrence :=
  before.windows.flatMap fun w =>
    w.panes.flatMap fun p =>
      match optionPaneSize ctx before w p true, optionPaneSize ctx after w p false with
      | some oldSize, some newSize => paneResize after w.id p.id oldSize newSize
      | _, _ => []

theorem optionPaneResizes_wellFormed (ctx : Formats.Context) {before after : State}
    (wf : WellFormed after) {event : Occurrence}
    (emitted : event ∈ optionPaneResizes ctx before after) : WellFormed event.1 := by
  unfold optionPaneResizes at emitted
  obtain ⟨w, _, panes⟩ := List.mem_flatMap.mp emitted
  obtain ⟨p, _, pane⟩ := List.mem_flatMap.mp panes
  cases old : optionPaneSize ctx before w p true <;> cases new : optionPaneSize ctx after w p false <;>
    simp only [old, new, List.not_mem_nil] at pane
  unfold paneResize at pane
  split at pane
  · cases pane
  · simp only [List.mem_singleton] at pane
    subst event
    exact wf

def paneChange (st : State) (old new : Window) : List Occurrence :=
  if old.focus.active == new.focus.active then []
  else [(st, .windowPaneChanged new.id new.focus.active (some old.focus.active))]

def layoutChange (st : State) (w : Window) : Occurrence := (st, .windowLayoutChanged w.id)

def paneTargetWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (type : Find.FindType := .pane) : Option (Find.FindState × Window) := do
  let target ← resolve g st inv cmd 't' type
  let w ← target.window >>= windowById st
  return (target, w)

def splitTraceCommand (cmd : Parse.Cmd) : Parse.Cmd :=
  if Sessions.entryName cmd == bytes "new-pane" && has cmd 'L' then
    match cmd with
    | .mk _ line group flags args =>
      .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args
  else cmd

def splitTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) : Option (List Occurrence) := do
  let (target, old) ← paneTargetWindow g st inv cmd
  let s ← target.session >>= sessionById st
  let link ← target.link >>= fun l => linkAt s l.index
  let new ← windowById after old.id
  let pane ← paneIn new st.nextPane
  let empty := has cmd 'E' || Sessions.positionals cmd == [[]]
  if !empty && pane.pid == 0 then none else
  let newborn := { pane with title := [] }
  let w := Panes.modifyPane new pane.id (fun _ => newborn)
  let early := { w with focus := old.focus }
  let geometry := replaceWindow after early
  let birth := newPaneEvent geometry s link newborn cmd (Sessions.defaultShell g st s)
  let fitted := early.panes.flatMap fun p =>
    if p.id == pane.id then
      if has cmd 'Z' then [] else
      (paneSize g geometry early pane.id).elim [] (paneResize geometry w.id pane.id (rootSize old))
    else fixPanes g st geometry old early [p.id]
  let activated := replaceWindow after w
  let title ← match flag cmd 'T' with
    | none => some []
    | some format => do
      let raw ← g.expand (g.recordStyles activated) inv target format
      pure [(after, .paneTitleChanged w.id pane.id raw)]
  return fitted ++ [birth] ++ paneChange activated old w ++ [layoutChange activated w] ++ title

def closedCell (g : Given) (st : State) (w : Window) (id : Nat)
    (activeFirst : Bool := false) : Option (State × List Occurrence) := do
  let next ← Panes.removeTiledPane w id
  let remaining := replaceWindow (Panes.clearPaneMark st id) next
  let paneState := if activeFirst then next else w
  let atClose := { next with
    focus := paneState.focus
    panes := paneState.panes
    tiledZOrder := paneState.tiledZOrder, tiledOrderValid := paneState.tiledOrderValid
    layout := { next.layout with paneOrder := if activeFirst then next.layout.paneOrder else some w.layout.paneIds } }
  let close := replaceWindow (if activeFirst then Panes.clearPaneMark st id else st) atClose
  let changes := fixPanes g st close w atClose (next.panes.map Pane.id)
  let activeState := replaceWindow (Panes.clearPaneMark st id) { w with focus := next.focus, panes := next.panes, tiledZOrder := next.tiledZOrder, tiledOrderValid := next.tiledOrderValid }
  let events := if activeFirst then
    paneChange activeState w next ++ changes ++ [layoutChange close atClose]
    else changes ++ [layoutChange close atClose] ++ paneChange remaining w next
  return (remaining, events)

def killPaneTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Option (List Occurrence) := do
  let (target, w) ← paneTargetWindow g st inv cmd
  let id ← target.pane
  if !has cmd 'a' then
    if w.panes.length == 1 then return (← killWindowTrace g st w.id true).2
    return (← closedCell g st w id).2
  let (_, events) ← (w.panes.filter (·.id != id)).foldlM (fun (st, events) pane => do
    let keep ← (Sessions.matchesFilter g st { inv with client := none }
      (Panes.paneTarget target pane.id) (flag cmd 'f')).toOption
    if !keep then return (st, events)
    let current ← windowById st w.id
    let (st, here) ← closedCell g st current pane.id
    return (st, events ++ here)) (st, [])
  return events

def selectPaneTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (last : Bool) : Option (List Occurrence) := do
  let (target, old) ← paneTargetWindow g st inv cmd (if last then .window else .pane)
  let after := step.state
  let w ← windowById after old.id
  if named step "marked-pane-changed" then
    let oldPane := (findMark st).bind (·.pane)
    let newPane := (findMark after).bind (·.pane)
    let pane ← newPane.or (oldPane.or target.pane)
    let (mw, _) ← paneById after pane
    return [(after, .markedPaneChanged mw.id pane oldPane newPane)] ++ paneChange after old w
  if named step "pane-title-changed" then
    let pane ← target.pane
    let pane ← match Panes.direction cmd with
      | none => some pane
      | some dir => g.paneDirection (findWindow g st old) pane dir
    let format ← flag cmd 'T'
    let title ← g.expand st inv target format
    return [(after, .paneTitleChanged w.id pane title)]
  return paneChange after old w

def resizePaneTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Option (List Occurrence) := do
  if has cmd 'T' || has cmd 'M' then return []
  let (target, w) ← paneTargetWindow g st inv cmd
  let pane ← target.pane
  let extra := Panes.scrollbarExtra g st w
  let mut old := w
  let mut events := []
  for argument in Panes.paneResizeArguments g st w cmd pane do
    let .ok command := argument | return events
    let .done _ := old.layout.exec command extra | continue
    let new := { old with layout := old.layout.step command extra }
    let snapshot := replaceWindow st new
    events := events ++ fixPanes g st snapshot old new (new.panes.map Pane.id) ++
      [layoutChange snapshot new]
    old := new
  if step.status == .error then return events
  let w ← windowById step.state w.id
  return events ++ [layoutChange step.state w]

def resizeWindowTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) : Option (List Occurrence) := do
  let (_, old) ← paneTargetWindow g st inv cmd .window
  let w ← windowById after old.id
  return fixPanes g st after old w (w.panes.map Pane.id) ++
    [layoutChange after w, (after, .windowResized w.id (rootSize old) (rootSize w))]

def extraArrangeLayout (st : State) (cmd : Parse.Cmd) (old new : Window) (name : String) : Bool :=
  let next := name == "next-layout" || has cmd 'n'
  let prev := name == "previous-layout" || has cmd 'p'
  let input := (Sessions.positionals cmd).head?
  let preset := if next then some (Preset.next old.layout.lastPreset)
    else if prev then some (Preset.previous old.layout.lastPreset)
    else if has cmd 'E' || has cmd 'o' then none
    else input.elim old.layout.lastPreset (Preset.lookup ∘ Panes.textOf)
  match preset with
    | some _ =>
      let tiledCount := match new.floating with
        | none => new.panes.length
        | some l => (new.panes.filter fun p => !l.root.isFloat p.id).length
      decide (tiledCount > 1)
    | none =>
      let raw := input.or (if has cmd 'o' then Panes.oldLayout st old else none)
      !has cmd 'E' && raw.any fun text =>
        if !LayoutV2.isJsonBytes text then true
        else match old.layout.manual, LayoutV2.read text with
          | some (mx, my), .ok parsed =>
            let (pw, ph) := match parsed with
              | .pane r _ => (r.w, r.h)
              | .node _ r _ => (r.w, r.h)
            Options.options_get_number Options.catalog st.options (.window old.id) (bytes "window-size") == .ok 2 &&
              (pw != mx || ph != my)
          | _, _ => false

def arrangeTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (name : String) : Option (List Occurrence) := do
  if !named step "window-layout-changed" then return []
  let (_, old) ← paneTargetWindow g st inv cmd (if name == "select-layout" then .pane else .window)
  let w ← windowById step.state old.id
  let internal := extraArrangeLayout st cmd old w name
  let line := layoutChange step.state w
  return fixPanes g st step.state old w (w.panes.map Pane.id) ++
    (if internal then [line, line] else [line])

def rotateTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) : Option (List Occurrence) := do
  let (_, old) ← paneTargetWindow g st inv cmd .window
  let w ← windowById after old.id
  let ids := w.panes.map Pane.id
  let geometry := replaceWindow after { w with focus := old.focus }
  return fixPanes g st geometry old w (if has cmd 'D' then ids else ids.reverse) ++
    paneChange after old w

def swapPaneTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) : Option (List Occurrence) := do
  let source ← resolve g st inv cmd 's' .pane { defaultMarked := true }
  let (target, dst) ← paneTargetWindow g st inv cmd
  let to ← target.pane
  let directional := has cmd 'U' || has cmd 'D'
  let src ← if directional then some dst else source.window >>= windowById st
  let sourcePane ← if directional then some (Panes.adjacentId dst.layout.paneIds to (has cmd 'D')) else source.pane
  if sourcePane == to then return []
  let left ← windowById after src.id
  let right ← windowById after dst.id
  let fromSize ← paneSize g st src sourcePane
  let toSize ← paneSize g st dst to
  let view := replaceWindow (replaceWindow after { left with focus := src.focus }) { right with focus := dst.focus }
  let sizes := paneResize view dst.id sourcePane fromSize toSize ++ paneResize view src.id to toSize fromSize
  let detached := has cmd 'd'
  if src.id == dst.id then
    let first := if (!detached || src.focus.active == sourcePane) then src.focus.select to else src.focus
    let mid := { left with focus := first }
    return sizes ++ paneChange (replaceWindow after mid) src mid ++ paneChange after mid left ++
      [layoutChange after left]
  let fromIndex := source.link.map (·.index)
  let toIndex := target.link.map (·.index)
  let mid := replaceWindow after { right with focus := dst.focus }
  let active := paneChange mid src left ++ paneChange after dst right
  let fixes := ((paneSize g after left to).elim [] (paneResize after src.id to fromSize)) ++
    ((paneSize g after right sourcePane).elim [] (paneResize after dst.id sourcePane toSize))
  return sizes ++ active ++ fixes ++
    [(after, .paneMoved sourcePane src.id dst.id fromIndex toIndex),
     (after, .paneMoved to dst.id src.id toIndex fromIndex),
     layoutChange after left, layoutChange after right]

def breakTraceWithGroups (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) : Option (List TraceEntry) := do
  let source ← resolve g original inv cmd 's' .pane
  let target ← resolve g original inv cmd 't' .window { windowIndex := true }
  let w ← source.window >>= windowById original
  let pane ← source.pane
  let src ← source.session >>= sessionById original
  let dst ← target.session >>= sessionById original
  let (st, dst, old, requested) ← Panes.breakIndex original dst source target cmd
  let start := (Panes.number g st (.session dst.id) "base-index").toNat
  let index := if requested < 0 then Panes.firstFree dst.links start else requested.toNat
  let detached := has cmd 'd'
  if w.panes.length == 1 then
    let link : Winlink := ⟨index, w.id⟩
    let dst := Sessions.insertLink dst link
    let preSync := replaceSession st dst
    let (linked, synced) := syncFromTrace preSync dst.id
    let (st, select) := if detached then (linked, []) else
      match sessionById linked dst.id with
      | some live => selectSlotTrace linked live index
      | none => (linked, [])
    let new ← windowById after w.id
    let st := replaceWindow st new
    let rename : List TraceEntry :=
      if has cmd 'n' then [.inl (st, Event.windowRenamed w.id w.name new.name)] else []
    let src ← sessionById st src.id
    let oldLink ← linkAt src old
    let (_, unlinked) ← detachGroupedTrace st src oldLink (dispose := some g)
    let dst ← sessionById after dst.id
    let link' ← dst.links.find? (·.window == w.id)
    return [.inl (preSync, .windowLinked dst.id link)] ++ synced ++ select ++
      rename ++ unlinked ++ [.inl (after, .paneMoved pane w.id w.id (some old) (some link'.index))]
  let (st, closed) ← closedCell g st w pane true
  let new ← windowById after original.nextWindow
  let link : Winlink := ⟨index, new.id⟩
  let dst ← sessionById st dst.id
  let dst := Sessions.insertLink dst link
  let linked := replaceSession (insertWindow st { new with panes := [], tiledZOrder := none, tiledOrderValid := by simp }) dst
  let initialized := replaceWindow linked new
  let (syncedState, synced) := syncFromTrace initialized dst.id
  let dimension ← paneSize g original w pane
  let changed := paneResize initialized new.id pane dimension (rootSize new)
  let selected := if detached then [] else
    match sessionById syncedState dst.id with
    | some live => (selectSlotTrace syncedState live index).2
    | none => []
  return closed.map Sum.inl ++ [.inl (linked, .windowLinked dst.id link)] ++ synced ++
    changed.map Sum.inl ++
    [.inl (initialized, .windowCreated new.id),
     .inl (initialized, .paneMoved pane w.id new.id (some old) (some index))] ++ selected

def breakTrace (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) : Option (List Occurrence) :=
  (breakTraceWithGroups g original inv cmd after).map traceOccurrences

def joinTraceWithGroups (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) : Option (List TraceEntry) := do
  if has cmd 'M' && Sessions.entryName cmd == bytes "move-pane" then return []
  let source ← resolve g st inv cmd 's' .pane { defaultMarked := true }
  let (target, dst) ← paneTargetWindow g st inv cmd
  let src ← source.window >>= windowById st
  let sid ← source.pane
  let tid ← target.pane
  let newDst ← windowById after dst.id
  let same := src.id == dst.id
  let size ← (Panes.splitSize g st inv cmd target (Panes.splitReference g st dst cmd tid)).bind Except.toOption
  let base := { dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds }
  let .done reserved := base.exec (Panes.splitCommand cmd tid size) (Panes.scrollbarExtra g st dst) | none
  let (mid, closed) ← if same then do
    let .done layout := reserved.exec (.kill sid) | none
    let w := { src with layout := { layout with paneOrder := some src.layout.paneIds } }
    let middle := replaceWindow st w
    pure (middle, fixPanes g st middle src w (w.panes.map Pane.id) ++
      [(middle, .windowLayoutChanged src.id true (some st.nextPane))])
    else if src.panes.length == 1 then
      some (st, [(st, .windowLayoutChanged src.id false)])
    else closedCell g st src sid
  let assigned := { newDst with focus := dst.focus }
  let prior := (windowById mid dst.id).getD dst
  let mid := replaceWindow mid assigned
  let priorSize ← paneSize g st src sid
  let newSize ← paneSize g after newDst sid
  let fixes := assigned.panes.flatMap fun pane =>
    if pane.id == sid then paneResize mid dst.id sid priorSize newSize
    else fixPanes g st mid prior assigned [pane.id]
  let (mid, srcRefit) :=
    if same || src.panes.length == 1 then (mid, [])
    else match windowById mid src.id, windowById after src.id with
      | some oldSrc, some newSrc =>
        if rootSize oldSrc == rootSize newSrc then (mid, [])
        else
          let shrunk := replaceWindow mid newSrc
          (shrunk, fixPanes g mid shrunk oldSrc newSrc (newSrc.panes.map Pane.id) ++
            [layoutChange shrunk newSrc])
      | _, _ => (mid, [])
  let activated := replaceWindow mid newDst
  let sel ← if has cmd 'd' then some (activated, []) else do
    let s ← target.session >>= sessionById activated
    let l ← target.link
    pure (selected activated s l.index)
  let (mid, selection) := sel
  let moved : TraceEntry := .inl (mid, Event.paneMoved sid src.id dst.id (source.link.map (·.index)) (target.link.map (·.index)))
  let ending ← if !same && src.panes.length == 1 then do
    if mid.sessions.any (·.group.isSome) then
      let (_, events) ← killWindowGroupedTrace g mid src.id true
      pure events
    else
      let (_, events) ← killWindowTrace g mid src.id true
      pure (events.map Sum.inl)
    else some [.inl (mid, Event.windowLayoutChanged src.id)]
  return closed.map Sum.inl ++ fixes.map Sum.inl ++ srcRefit.map Sum.inl ++ (paneChange activated assigned newDst).map Sum.inl ++
    selection.map Sum.inl ++ [moved] ++ ending ++ [.inl (layoutChange after newDst)]

def joinTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) : Option (List Occurrence) :=
  (joinTraceWithGroups g st inv cmd after).map traceOccurrences

def respawnTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (whole : Bool) : Option (List Occurrence) := do
  let (target, old) ← paneTargetWindow g st inv cmd (if whole then .window else .pane)
  let s ← target.session >>= sessionById st
  let link ← target.link >>= fun r => linkAt s r.index
  let w ← windowById step.state old.id
  let p ← if whole then w.panes.head? else target.pane >>= paneIn w
  let spawned := if whole then Maintenance.keepPane st old p else step.state
  let resized := if whole then
    let full := rootSize old
    (paneSize g st old p.id).elim [] (fun size => paneResize spawned w.id p.id size full) ++
      (paneSize g spawned w p.id).elim [] (paneResize spawned w.id p.id full)
    else []
  if step.status == .error then return resized
  let source := { Sessions.fromLink spawned s link with pane := some p.id }
  let command := if p.startCommand.isEmpty then Sessions.defaultShell g st s else p.startCommand
  let birth := (spawned, Event.paneCreated source command p.startPath (has cmd 'E') true)
  if whole then
    let (selected, switching) := selectSlotTrace spawned s link.index
    return resized ++ [birth] ++ traceOccurrences (switching ++ (syncFromTrace selected s.id).2)
  else return [birth]

def paneEvents (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Option (List Occurrence) :=
  let name := Panes.textOf (Sessions.entryName cmd)
  if step.status == .error then
    if name == "resize-pane" then
      (resizePaneTrace g st inv cmd step).orElse fun () => some []
    else if name == "respawn-window" && st.nextActivePoint < step.state.nextActivePoint then
      (respawnTrace g st inv cmd step true).orElse fun () => some []
    else some []
  else match name with
    | "split-window" => splitTrace g st inv cmd step.state
    | "kill-pane" => killPaneTrace g st inv cmd
    | "select-pane" | "last-pane" => selectPaneTrace g st inv cmd step (name == "last-pane")
    | "swap-pane" => swapPaneTrace g st inv cmd step.state
    | "rotate-window" => rotateTrace g st inv cmd step.state
    | "resize-pane" => resizePaneTrace g st inv cmd step
    | "resize-window" => resizeWindowTrace g st inv cmd step.state
    | "select-layout" | "next-layout" | "previous-layout" => arrangeTrace g st inv cmd step name
    | "break-pane" => breakTrace g st inv cmd step.state
    | "join-pane" | "move-pane" => joinTrace g st inv cmd step.state
    | "respawn-pane" => respawnTrace g st inv cmd step false
    | "respawn-window" => respawnTrace g st inv cmd step true
    | "list-panes" => some []
    | "display-message" => if has cmd 'p' then some [] else none
    | _ => none

def paneEventsWithGroups (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Option (List TraceEntry) :=
  let name := Panes.textOf (Sessions.entryName cmd)
  if step.status == .error then
    (paneEvents g st inv cmd step).map (·.map Sum.inl)
  else match name with
    | "kill-pane" => do
      if !st.sessions.any (·.group.isSome) then
        return (← killPaneTrace g st inv cmd).map Sum.inl
      let (target, w) ← paneTargetWindow g st inv cmd
      let _ ← target.pane
      if !has cmd 'a' && w.panes.length == 1 then
        return (← killWindowGroupedTrace g st w.id true).2
      return (← killPaneTrace g st inv cmd).map Sum.inl
    | "break-pane" => breakTraceWithGroups g st inv cmd step.state
    | "join-pane" | "move-pane" => joinTraceWithGroups g st inv cmd step.state
    | _ => (paneEvents g st inv cmd step).map (·.map Sum.inl)

end Tmuxspec.Server.Events
