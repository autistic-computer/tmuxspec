import Tmuxspec.Server.Panes
import Tmuxspec.Server.SessionsGroups

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

def killPaneGrouped (dispose : Option Groups.Dispose := none) : Executor := fun g st inv cmd =>
  withWindow g st inv cmd .pane fun t w =>
    if has cmd 'f' && !has cmd 'a' then message st (bytes "-f only valid with -a")
    else match t.pane with
    | none => message st (bytes "no active pane to kill")
    | some id =>
      if (paneIn w id).isNone then silentError st
      else if has cmd 'a' then killOthers g st inv t w id (flag cmd 'f')
      else if w.panes.length == 1 then
        match Groups.killWindowId g st w.id true dispose with
        | .error failed => Sessions.atomicOutside st failed
        | .ok (next, events) =>
          let server := toFind g next
          let hook := Find.validState server inv.current || (Find.fromClient server inv.client {}).isSome
          { state := next
            events := events.map (bytes ∘ Groups.Event.name) ++
              (if hook then [bytes "after-kill-pane"] else []) }
      else match killFromWindow st w id with
        | some (next, events) => success next (events ++ ["after-kill-pane"])
        | none => outside st "kill layout"

def breakIndexGrouped (st : State) (s : Session) (source target : Find.FindState) (cmd : Command) :
    Option (State × Session × Nat × Option Nat) := do
  if has cmd 'a' || has cmd 'b' then
    let anchor := (target.link.bind fun l => linkAt s l.index).orElse fun () => linkAt s s.current
    let (st, shifted, index, rekey) ← Groups.shuffleLinks st s anchor (has cmd 'b')
    let old := source.link.map Find.LinkRef.index |>.getD 0
    let old := if source.session == some s.id then rekey old else old
    return (st, shifted, old, some index)
  else
    return (st, s, source.link.map Find.LinkRef.index |>.getD 0, Sessions.targetIndex target)

def breakExistingGrouped (g : Given) (original st : State) (inv : Invocation) (cmd : Command)
    (src dst : Session) (sourceIndex index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes) (dispose : Option Groups.Dispose := none) : Step := Id.run do
  if Sessions.sameGroup src dst then
    return message st (bytes "sessions are grouped")
  if let some old := linkAt dst index then
    let leading := if old.window == w.id then "same index: " else "index in use: "
    return message st (bytes (leading ++ toString index))
  let some oldLink := (sessionById st src.id).bind (fun s => linkAt s sourceIndex)
    | return silentError original
  if oldLink.window != w.id then return silentError original
  let link : Winlink := ⟨index, w.id⟩
  let dst := Sessions.insertLink dst link
  let st := replaceSession st dst
  let (st, synced) := Groups.syncFrom st dst.id
  let st := relinkPaneMark st src.id dst.id sourceIndex index
  let (st, selected) := if has cmd 'd' then (st, []) else
    match sessionById st dst.id with
    | some live => Groups.selectSlot st live index
    | none => (st, [])
  let st := match name with
    | none => st
    | some name =>
      setNumber (replaceWindow st { w with name }) (.window w.id) "automatic-rename" 0
  let some srcLive := sessionById st src.id | return silentError original
  let some srcLink := linkAt srcLive sourceIndex | return silentError original
  match Groups.detachLink st srcLive srcLink none dispose with
  | .error failed => return Sessions.atomicOutside original failed
  | .ok (st, detached) =>
    let some dstLive := sessionById st dst.id | return outside original Groups.sweptDestinationFailure
    let some finalLink := dstLive.links.find? (·.window == w.id) | return silentError original
    let groupEvs := ([Groups.Event.linked dst.id link] ++ synced ++ selected ++ detached).map
      (bytes ∘ Groups.Event.name)
    let step : Step := { state := st, events := groupEvs ++ [bytes "pane-moved"] }
    return printResult g original inv cmd (linkTarget dstLive finalLink p.id) step

def breakNewGrouped (g : Given) (original st : State) (inv : Invocation) (cmd : Command)
    (dst : Session) (index : Nat) (w : Window) (p : Pane) (name : Option Bytes) : Step := Id.run do
  if (linkAt dst index).isSome then
    return message st (bytes ("index in use: " ++ toString index))
  let some remaining := removeTiledPane w p.id | return outside original "break layout"
  let (id, st) := freshWindow st
  let layout := { Layout.init w.layout.root.sx w.layout.root.sy with
    root := .pane p.id w.layout.root.sx w.layout.root.sy,
    next := st.nextPane }
  let new : Window :=
    { id, name := breakName p name, layout, panes := [p], focus := ⟨p.id, []⟩ }
  let windows := insertWindow (replaceWindow (clearPaneMark st p.id) remaining) new
  let opts := Options.reparentPane (Options.addWindow windows.options id) p.id id
  let windows := { windows with options := opts }
  let windows := if name.isSome then setNumber windows (.window id) "automatic-rename" 0 else windows
  let link : Winlink := ⟨index, id⟩
  let dst := Sessions.insertLink dst link
  let next := replaceSession windows dst
  let (next, synced) := Groups.syncFrom next dst.id
  let detached := has cmd 'd'
  let (next, selected) := if detached then (next, []) else
    match sessionById next dst.id with
    | some live => Groups.selectSlot next live index
    | none => (next, [])
  let liveDst := (sessionById next dst.id).getD dst
  let headEvents := (["window-layout-changed"] ++
    (if w.focus.active == p.id then ["window-pane-changed"] else [])).map bytes
  let linkEvents := ([Groups.Event.linked dst.id link] ++ synced).map (bytes ∘ Groups.Event.name)
  let tailEvents := [bytes "window-created", bytes "pane-moved"] ++
    selected.map (bytes ∘ Groups.Event.name)
  let current := linkTarget liveDst link p.id
  let step : Step := { state := next, events := headEvents ++ linkEvents ++ tailEvents }
  return printResult g original inv cmd current (setCurrent step detached current)

def breakPaneGrouped (dispose : Option Groups.Dispose := none) : Executor := fun g original inv cmd =>
  withTarget g original inv cmd 's' .pane {} fun source =>
  withTarget g original inv cmd 't' .window { windowIndex := true } fun target => Id.run do
    if has cmd 'W' then return outside original "break-pane -W floating"
    let some w := targetWindow original source | return silentError original
    let some p := source.pane >>= paneIn w | return silentError original
    let some src := source.session >>= sessionById original | return silentError original
    let some dst := target.session >>= sessionById original | return silentError original
    let givenName := flag cmd 'n'
    let name := givenName >>= cleanTitle
    if givenName.isSome && name.isNone then
      return message original (bytes "invalid window name: " ++ givenName.getD [])
    let some (st, dst, old, requested) := breakIndexGrouped original dst source target cmd
      | return silentError original
    let base := Sessions.baseIndex g st dst
    let some index := requested.orElse (fun () => Sessions.vacancy dst base true)
      | return message st (bytes ("index in use: -" ++ toString (base + 1)))
    if w.panes.length == 1 then return breakExistingGrouped g original st inv cmd src dst old index w p name dispose
    return breakNewGrouped g original st inv cmd dst index w p name

def transferPaneGrouped (g : Given) (st : State) (cmd : Command) (t : Find.FindState)
    (src dst : Window) (source : Pane) (target : Nat) (after : Layout)
    (dispose : Option Groups.Dispose := none) : Step := Id.run do
  let same := src.id == dst.id
  if same || src.panes.length != 1 then
    return transferPane g st cmd t src dst source target after
  let paneOrder := Layout.insertPane target source.id (has cmd 'b')
    (dst.layout.paneIds.filter (· != source.id))
  let after := { after with paneOrder := some paneOrder }
  let layout : Layout :=
    { after with
      root := after.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i)
      next := dst.layout.next }
  let detached := has cmd 'd'
  let savedPane := st.options.panes.find? (·.id == source.id)
  let base := clearPaneMark st source.id
  let (selected, selectEvs, targetSid) :=
    if detached then (base, [], none)
    else match t.session >>= sessionById base with
    | none => (base, [], none)
    | some s =>
      match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
          (fun () => s.links.find? (·.window == dst.id)) with
      | none => (base, [], none)
      | some l =>
        let (next, evs) := Groups.selectSlot base s l.index
        (next, evs, some s.id)
  match Groups.killWindowId g selected src.id true dispose with
  | .error failed => return Sessions.atomicOutside st failed
  | .ok (killed, killEvs) =>
    if (windowById killed src.id).isSome then return silentError st
    let some liveDst := windowById killed dst.id | return outside st Groups.sweptDestinationFailure
    let some saved := savedPane | return silentError st
    let w := transferLayoutPane liveDst (manualRefit g killed liveDst layout) source target (has cmd 'b')
    let keepFocus := transferKeepsFocus cmd dst source.id
    let (next, w) := if keepFocus then (killed, w) else activate killed w source.id
    let next := replaceWindow next w
    let opts := { next.options with panes := { saved with window := dst.id } :: next.options.panes }
    let next := { next with options := opts }
    let current := targetSid.bind fun sid =>
      (sessionById next sid).bind fun s =>
        (linkAt s s.current).map fun l => linkTarget s l w.focus.active
    let headEvents := (["window-layout-changed"] ++
      (if !keepFocus && dst.focus.active != source.id then ["window-pane-changed"] else [])).map bytes
    let selectBytes := selectEvs.map (bytes ∘ Groups.Event.name)
    let killBytes := killEvs.map (bytes ∘ Groups.Event.name)
    return {
      state := next
      current := current
      events := headEvents ++ selectBytes ++ [bytes "pane-moved"] ++ killBytes ++ [bytes "window-layout-changed"] }

def joinOrMoveGrouped (move : Bool) (dispose : Option Groups.Dispose := none) : Executor := fun g st inv cmd =>
  withTarget g st inv cmd 's' .pane { defaultMarked := true } fun s =>
  withWindow g st inv cmd .pane fun t dst => Id.run do
    if move && has cmd 'M' then return success st
    if move && ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (has cmd) then
      return message st (bytes "pane is not floating")
    let some src := targetWindow st s | return silentError st
    let some source := s.pane >>= paneIn src | return silentError st
    let some target := t.pane | return silentError st
    if source.id == target then return message st (bytes "source and target panes must be different")
    let some parsed := splitSize g st inv cmd t (splitReference g st dst cmd target)
      | return outside st "move size format"
    let .ok size := parsed | return message st (bytes "size or position invalid tiled geometry " ++ (errorValue parsed).getD [])
    if !scrollbarExtraReady g st dst target then return outside st ScrollbarGeometry.missingReason
    if !splitHasSpace g st dst cmd target then
      return message st (bytes "size or position no space for a new pane")
    let before := { dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds }
    match before.exec (splitCommand cmd target size) (scrollbarExtra g st dst) with
    | .undefined => return outside st "move layout"
    | .noop => return message st (bytes "size or position no space for a new pane")
    | .done after => return transferPaneGrouped g st cmd t src dst source target after dispose

def groupedExecutor (st : State) (name : String) : Option Executor :=
  if !st.sessions.any (·.group.isSome) then executor name
  else match name with
  | "kill-pane" => some killPaneGrouped
  | "break-pane" => some breakPaneGrouped
  | "join-pane" => some (joinOrMoveGrouped false)
  | "move-pane" => some (joinOrMoveGrouped true)
  | _ => executor name

def runWithGroupsUnchecked (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Option Step :=
  (groupedExecutor st (textOf (entryName cmd))).map (paneTransition g st inv cmd)

def runWithGroups (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Option Step :=
  (groupedExecutor st (textOf (entryName cmd))).map (paneTransition g st inv cmd)

def killPaneForGroups (dispose : Option Groups.Dispose := none) : Executor := fun g st inv cmd =>
  if dispose.isSome || st.sessions.any (·.group.isSome) then killPaneGrouped dispose g st inv cmd
  else killPane g st inv cmd

def breakPaneForGroups (dispose : Option Groups.Dispose := none) : Executor := fun g st inv cmd =>
  if dispose.isSome || st.sessions.any (·.group.isSome) then breakPaneGrouped dispose g st inv cmd
  else breakPane g st inv cmd

def transferPaneForGroups (g : Given) (st : State) (cmd : Command) (t : Find.FindState)
    (src dst : Window) (source : Pane) (target : Nat) (after : Layout) (dispose : Option Groups.Dispose := none) : Step :=
  if dispose.isSome || st.sessions.any (·.group.isSome) then
    transferPaneGrouped g st cmd t src dst source target after dispose
  else transferPane g st cmd t src dst source target after

end Tmuxspec.Server.Panes
