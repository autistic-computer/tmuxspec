import Tmuxspec.Server.Coverage
import Tmuxspec.Layout.JsonApply
import Tmuxspec.Server.ExecKeys
import Tmuxspec.Server.PanesFloating
import Tmuxspec.Server.Maintenance
import Tmuxspec.Server.EventsSessions

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open Sessions (has flag entryName)

def isFamilyReadOnly (cmd : Parse.Cmd) : Bool :=
  let names := ["has-session", "list-sessions", "list-windows", "list-panes", "display-message"]
  (names.map bytes).contains (entryName cmd) ||
  (entryName cmd == bytes "select-pane" && has cmd 'g' &&
    (flag cmd 'P').isNone && !(['m', 'M', 'l'].any (has cmd)))

def familyRestriction (_inv : Invocation) (cmd : Parse.Cmd) : Option String :=
  let name := entryName cmd
  if name == bytes "resize-pane" && has cmd 'M' then
    some "resize-pane mouse or mode"
  else if name == bytes "move-pane" && has cmd 'M' then some "floating pane mouse"
  else none

def runSessionUnchecked (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Option Step :=
  match Sessions.groupCommand (entryName cmd) g st inv cmd with
  | some step => some (Sessions.atomicOutside st step)
  | none =>
    (Sessions.command (entryName cmd)).map fun run =>
      Sessions.commandBoundary st cmd (run g st inv cmd)

def familyStep (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (check : Bool := true) : Option Step :=
  let g := givenForCommand params full inv cmd
  (if check then Sessions.runWithGroups g full.state inv cmd
   else runSessionUnchecked g full.state inv cmd).orElse fun _ =>
    Panes.runWithGroups g full.state inv cmd

def familyStepChecked (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    Option CheckedStep :=
  let g := givenForCommand params full inv cmd
  (Sessions.runWithGroupsChecked g full.state inv cmd).orElse fun _ =>
    (Panes.runWithGroups g full.state inv cmd).map Except.ok

def lostClientSession (before after : State) : Bool :=
  before.clients.any fun client =>
    client.session.any fun id => (sessionById after id).isNone

def windowDestructionNeedsDisposition (st : State) (window : Nat) : Bool :=
  st.sessions.any fun s => s.links.all (·.window == window) && Sessions.dispositionNeeded st s

def lastPaneDisposition (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option Bool := do
  if entryName cmd != bytes "kill-pane" || st.sessions.any (·.group.isSome) ||
      !Panes.zoomFastPath st cmd || has cmd 'a' || has cmd 'f' then none else
  let .found target := resolveTarget g st inv (flag cmd 't') .pane {} | none
  let window ← Panes.targetWindow st target
  let pane ← target.pane
  if window.panes.length != 1 || (paneIn window pane).isNone then none else
  some (windowDestructionNeedsDisposition st window.id)

def familyNeedsDisposition (g : Given) (before : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) : Bool :=
  match lastPaneDisposition g before inv cmd with
  | some required => required
  | none => lostClientSession before after

def runFamily (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (check : Bool := true) : Outcome :=
  match familyRestriction inv cmd with
  | some reason => beyond reason
  | none =>
    match (if check then familyStepChecked params full inv cmd
      else (familyStep params full inv cmd false).map Except.ok) with
    | none => beyond "command implementation"
    | some (.error check) => .rejected check
    | some (.ok step) =>
      if isFamilyReadOnly cmd then
        match step.status with
        | .outside reason => familyOutside reason
        | .ok | .error => .step (familyResult full step)
      else if check then checkFamily params full inv cmd step
      else publishFamily params full inv cmd step

def isClientCommand (name : Bytes) : Bool :=
  (["attach-session", "switch-client", "detach-client", "list-clients", "refresh-client",
    "kill-server", "start-server", "list-commands", "show-messages", "kill-session",
    "lock-client", "lock-session", "lock-server", "server-access"].map bytes).contains name

def isClientReadOnly (name : Bytes) : Bool :=
  (["list-clients", "list-commands", "show-messages", "start-server"].map bytes).contains name

def visibleInZoom (w : Window) (pane : Nat) : Bool :=
  w.floating.elim (w.focus.active == pane)
    (fun l => ((Formats.floatingWindowRoot w l true).lookup pane).isSome)

def switchWindowZoom (g : Given) (st : State) (w : Window) (keep : Bool) : Window :=
  let changed := match w.floating with
    | none =>
      let plain := Panes.unzoom w
      if keep then Panes.zoom g st plain else plain
    | some l =>
      let plain := Panes.mixedUnzoom w l
      if keep then Panes.mixedZoom g st plain (plain.floating.getD l) w.focus.active else plain
  { w with zoom := changed.zoom, floating := changed.floating }

def switchZoom (g : Given) (before : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : State × List Bytes :=
  let isSwitch := entryName cmd == bytes "switch-client"
  if (!isSwitch && entryName cmd != bytes "attach-session") || step.status != .ok ||
      inv.client.isNone || (isSwitch && ['l', 'n', 'p', 'T'].any (has cmd)) then (step.state, [])
  else
    match Clients.sessionTarget g before inv cmd isSwitch with
    | .error _ => (step.state, [])
    | .ok target =>
      match target.window.bind (windowById before), target.pane with
      | some old, some pane =>
        match windowById step.state old.id with
        | some w =>
          if old.zoom.isNone || visibleInZoom old pane || w.focus.active != pane then
            (step.state, [])
          else
            let changed := switchWindowZoom g step.state w (has cmd 'Z')
            (replaceWindow step.state changed, [bytes "window-layout-changed"] ++
              (if changed.zoom.isSome then [bytes "window-layout-changed"] else []))
        | none => (step.state, [])
      | _, _ => (step.state, [])

def refreshLockTimer (g : Given) (inv : Invocation) (cmd : Parse.Cmd) {st : State}
    (reply : Clients.Result st) : Clients.Result st :=
  if reply.events.contains (bytes "client-session-changed") then
    let next := reply.change.state
    let target := if entryName cmd == bytes "switch-client" then flag cmd 'c' else none
    let lookup := fun target => Clients.currentClient g st inv target >>= (st.clients[·]?)
    let caller := target.elim ((Clients.callingClient st inv).orElse (fun _ => lookup none))
      (fun name => lookup (some name))
    let client := caller.bind fun old =>
      next.clients.find? (fun c => c.created == old.created && c.name == old.name)
    match client >>= Client.session with
    | some sid => { reply with change := reply.change.next (Locks.activity g next sid next.clock) }
    | none => reply
  else reply

def clientCommand (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (keyTables : List Bytes) : Option (Locks.Result st) :=
  if Locks.handled (entryName cmd) then
    (Locks.run g st inv cmd).map (fun result => Locks.withResize result (Locks.resize g))
  else if entryName cmd == bytes "server-access" then
    (Access.run g st inv cmd).map (fun reply => ⟨reply, [], false⟩)
  else (Clients.runDetailed g st inv cmd (some keyTables)).map
    (fun reply => ⟨refreshLockTimer g inv cmd (Clients.scheduleSessionExits g (entryName cmd) reply), [], false⟩)

def runClients (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Outcome :=
  if entryName cmd == bytes "attach-session" && has cmd 'x' then beyond "not yet modelled"
  else
    let snapshot := (clientSnapshot full params).state
    let g := given params full
    match clientCommand g snapshot inv cmd (full.keys.tables.map Prod.fst) with
    | none => beyond "not yet modelled"
    | some result =>
      let reply := result.reply
      let step := result.step inv
      match step.status with
      | .outside reason => familyOutside reason
      | .ok | .error =>
        let zoom := switchZoom g snapshot inv cmd step
        let next := if isClientReadOnly (entryName cmd) then full else { full with
          state := zoom.1
          environment := clientEnvironment zoom.1 full.environment
          keys := clientKeyTables full zoom.1 }
        .step { familyResult next { step with events := step.events ++ zoom.2 } with
          lines := reply.lines
          controlOutput := reply.output
          deferredSizes := if params.deferWindowSizes && reply.appliedSizes.isEmpty && !Locks.handled (entryName cmd)
            then id else reply.recordSizes
          resizedWindows := reply.appliedSizes
          terminal := result.terminal }

def safeAutomaticRenumberBool (g : Given) (st : State) : Bool :=
  st.options.sessions.all (fun p => Sessions.optionNumber g st (.session p.1) "renumber-windows" == 0) ||
  st.sessions.all (fun s => decide (s.links.map Winlink.window).Nodup)

def floatingUnsafeReason (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option String :=
  let name := Panes.textOf (entryName cmd)
  let given := Panes.floatingTargetGiven g st cmd
  if name == "break-pane" && has cmd 'W' then
    match resolveTarget given st inv (flag cmd 's') .pane {} with
    | .found t =>
      match Panes.targetWindow st t, t.pane with
      | some w, some id =>
        if (paneIn w id).isNone then some "floating target pane outside window" else none
      | _, _ => none
    | _ => none
  else if name == "join-pane" ||
      (name == "move-pane" && !has cmd 'M' && !Panes.floatMoveFlags.any (has cmd)) then
    match Panes.zoomTarget given st inv cmd 't' .pane,
          Panes.zoomTarget given st inv cmd 's' .pane { defaultMarked := true } with
    | some (t, dst), some (source, src) =>
      let id := t.pane.getD dst.focus.active
      match source.pane >>= paneIn src with
      | some a =>
        if src.floating.isNone && dst.floating.isNone then none
        else
          let origin := Panes.floatLayoutOf given st src
          let dest := Panes.floatLayoutOf given st dst
          if origin.modal == some a.id || dest.modal == some id then none
          else if src.id != dst.id && a.id == id then
            some "floating target pane outside window"
          else if src.id != dst.id && src.panes.length == 1 && st.sessions.any (·.group.isSome) &&
              !given.guardGroupRenumber && !safeAutomaticRenumberBool given st then
            some "grouped floating transfer with renumber collision"
          else none
      | none => none
    | _, _ => none
  else if name == "kill-pane" then
    match Panes.zoomTarget given st inv cmd 't' .pane with
    | some (t, w) =>
      if w.floating.isNone then none
      else
        let id := t.pane.getD w.focus.active
        if has cmd 'f' && !has cmd 'a' then none
        else if w.panes.length == 1 && st.sessions.any (·.group.isSome) &&
            !given.guardGroupRenumber && !safeAutomaticRenumberBool given st then
          some "grouped floating kill with renumber collision"
        else if w.panes.length != 1 && has cmd 'a' && (paneIn w id).isNone then
          some "floating target pane outside window"
        else none
    | none => none
  else if name == "resize-pane" && !has cmd 'T' && !has cmd 'M' && has cmd 'Z' then
    match Panes.zoomTarget given st inv cmd 't' .pane with
    | some (t, w) =>
      if w.floating.isNone || w.zoom.isSome || w.panes.length ≤ 1 then none
      else if (paneIn w (t.pane.getD w.focus.active)).isNone then
        some "floating target pane outside window"
      else none
    | none => none
  else none

def floatingStep (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Option Step :=
  let name := entryName cmd
  if isFamilyReadOnly cmd || (familyRestriction inv cmd).isSome then none
  else if name == bytes "new-pane" || (name == bytes "break-pane" && has cmd 'W') ||
      full.state.windows.any (·.floating.isSome) ||
      (name == bytes "select-layout" && (Sessions.positionals cmd).head?.any LayoutV2.isJsonBytes) then
    let g := givenForCommand params full inv cmd
    match floatingUnsafeReason g full.state inv cmd with
    | some reason => some (Panes.outside full.state reason)
    | none => Panes.runFloatingUnchecked g full.state inv cmd
  else none

def jsonLayoutWindow (g : Given) (st : State) (inv : Invocation) (window : Window) (raw : Bytes) : Step :=
  match selectLayoutV2 window.layout window.focus (Panes.textOf raw) window.id with
  | .error (.rejected error) =>
    let step := Panes.message st (error.message ++ bytes ": " ++ raw)
    if window.zoom.isNone then step
    else { step with
      state := replaceWindow st (Panes.unzoom window)
      events := [bytes "window-unzoomed", bytes "window-layout-changed"] ++ step.events }
  | .error _ => Panes.outside st "not yet modelled"
  | .ok (layout, focus) =>
    match Panes.scrollbarExtraOption g st window focus.active with
    | none => Panes.outside st ScrollbarGeometry.missingReason
    | some extra =>
      let saved := Panes.saveLayoutFor g st (Sessions.withTargetClient g st inv) window
      let state := replaceWindow saved { window with layout := layout.refitBorder (Panes.paneBorder g st window) extra, focus, zoom := none }
      let paneChanged := if focus.active == window.focus.active then [] else ["window-pane-changed"]
      Panes.success state ((if window.zoom.isSome then ["window-unzoomed", "window-layout-changed"] else []) ++
        paneChanged ++ ["window-layout-changed", "after-select-layout"])

def jsonLayout (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    Option Step := do
  if entryName cmd != bytes "select-layout" || ['E', 'n', 'p'].any (has cmd) then none
  else
    let raw ← (Sessions.positionals cmd).head?
    if !LayoutV2.isJson (Panes.textOf raw) then none
    else some (Panes.withWindow (given params full) full.state inv cmd .pane fun _ window =>
      jsonLayoutWindow (given params full) full.state inv window raw)

def publishJson (full : Full) (step : Step) : Outcome :=
  match step.status with
  | .outside reason => familyOutside reason
  | .ok | .error =>
    let next := { full with
      state := step.state
      environment := reconcileEnvironment step.state full.environment }
    .step (familyResult next step)

def runJson (full : Full) (step : Step) : Outcome :=
  match step.status with
  | .outside reason => familyOutside reason
  | .ok | .error =>
    if @decide (Server.WellFormed step.state) (Sessions.decideState step.state) then
      let next := { full with
        state := step.state
        environment := reconcileEnvironment step.state full.environment }
      .step (familyResult next step)
    else .rejected .json

def checkedPaneStep (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Option Step :=
  (floatingStep params full inv cmd).orElse fun _ => jsonLayout params full inv cmd

def windowDispositionCommand (name : Bytes) : Bool :=
  (["kill-window", "unlink-window", "move-window", "kill-pane", "break-pane", "join-pane",
    "move-pane"].map bytes).contains name

def dispositionRenumberSafe (g : Given) (st : State) : Bool :=
  st.options.sessions.all (fun p => Sessions.optionNumber g st (.session p.1) "renumber-windows" == 0) ||
    (st.sessions.all (fun s => decide (s.links.map Winlink.window).Nodup) &&
      st.sessions.all fun a => st.sessions.all fun b =>
        a.group.isNone || a.group != b.group || Sessions.baseIndex g st a == Sessions.baseIndex g st b)

def dispositionBreakSameGroup (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Bool :=
  (has cmd 'a' || has cmd 'b') && Id.run (do
    let .found source := resolveTarget g st inv (flag cmd 's') .pane {} | return false
    let .found target := resolveTarget g st inv (flag cmd 't') .window { windowIndex := true } | return false
    let some window := Panes.targetWindow st source | return false
    let some src := source.session.bind (sessionById st) | return false
    let some dst := target.session.bind (sessionById st) | return false
    return window.panes.length == 1 && Sessions.sameGroup src dst)

def dispositionMoveWindowUnsafe (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Bool :=
  has cmd 'r' || Id.run (do
    let .ok source := Sessions.resolve g st inv (flag cmd 's') .window | return false
    let some src := source.session.bind (sessionById st) | return false
    if !has cmd 's' && Sessions.optionNumber g st (.session src.id) "renumber-windows" != 0 then return true
    if !(has cmd 'a' || has cmd 'b') then return false
    let .ok target := Sessions.resolve g st inv (flag cmd 't') .window { windowIndex := true } | return false
    let some dst := target.session.bind (sessionById st) | return false
    return Sessions.sameGroup src dst)

def dispositionKillCommand (name : String) : Bool :=
  ["kill-window", "kill-pane", "join-pane", "move-pane"].contains name

def dispositionBreakUnsafe (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Bool :=
  let (given, args) := Panes.paneRunArgs g st inv cmd
  dispositionBreakSameGroup given st inv args ||
    dispositionBreakSameGroup (Panes.floatingTargetGiven g st cmd) st inv
      (Panes.withoutFlags cmd [Parse.Args.ascii 'P'])

def dispositionInputGuard (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option String :=
  let name := Panes.textOf (entryName cmd)
  if name == "break-pane" && dispositionBreakUnsafe g st inv cmd then some "break-pane group shuffle"
  else if name == "move-window" && dispositionMoveWindowUnsafe g st inv cmd then some "move-window group relocation"
  else none

def windowSessionDispose (g : Given) (deferExit : Bool) : Groups.Dispose := fun st sid pin =>
  let (next, events) := Events.windowDispositionSwept g deferExit st sid pin
  (Clients.finishDisposition next, events ++
    if pin.any (Groups.savedNextClosed st next sid) then [.hook Groups.savedNextFailure] else [])

def runWindowDispositionCore (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (deferExit floating : Bool) : Option Step :=
  let dispose := some (windowSessionDispose g deferExit)
  let name := Panes.textOf (entryName cmd)
  match dispositionInputGuard g st inv cmd with
  | some reason => some (Sessions.outside st reason)
  | none =>
    if floating then
      match floatingUnsafeReason g st inv cmd with
      | some reason => some (Sessions.outside st reason)
      | none => Panes.runFloatingUnchecked g st inv cmd dispose
    else match name with
    | "kill-window" => some (Sessions.killGroupedWindow g st inv cmd (dispose := dispose))
    | "unlink-window" => some (Sessions.unlinkGroupedWindow g st inv cmd (dispose := dispose))
    | "move-window" => some (Sessions.commandBoundary st cmd
        (Sessions.relocateGroupedWindow g st inv cmd true (dispose := dispose)))
    | "kill-pane" => some (Panes.paneTransition g st inv cmd (Panes.killPaneGrouped dispose))
    | "break-pane" => some (Panes.paneTransition g st inv cmd (Panes.breakPaneGrouped dispose))
    | "join-pane" | "move-pane" =>
      some (Panes.paneTransition g st inv cmd (Panes.joinOrMoveGrouped (name == "move-pane") dispose))
    | _ => none

def runWindowDisposition (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (deferExit floating : Bool) : Option Step :=
  (runWindowDispositionCore { g with guardGroupRenumber := true } st inv cmd deferExit floating).map fun step =>
    let renumber := step.events.contains (bytes Groups.renumberFailure)
    let reentry := step.events.contains (bytes Groups.reentrySweepFailure)
    let saved := step.events.contains (bytes Groups.savedNextFailure)
    if renumber || reentry || saved || step.events.contains (bytes Clients.walkSkipFailure) then
      Sessions.outside st (if renumber then Groups.renumberFailure
        else if reentry then Groups.reentrySweepFailure
        else if saved then Groups.savedNextFailure else Clients.walkSkipFailure)
    else step

def dispositionPanePreview (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) : Option Step :=
  let plain := checkedPaneStep params full inv cmd
  if plain.any (fun step => match step.status with
      | .outside reason =>
        reason == bytes "grouped floating kill with renumber collision" ||
          reason == bytes "grouped floating transfer with renumber collision"
      | _ => false) then
    let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
    Panes.runFloatingUnchecked g full.state inv cmd
  else plain

def windowDispositionTarget (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) : Option Bool := do
  if !windowDispositionCommand (entryName cmd) || (familyRestriction inv cmd).isSome ||
      !full.state.clients.any (fun c => c.session.isSome || c.lastSession.isSome) then none else
  let floating := dispositionPanePreview params full inv cmd
  let plain := floating.orElse fun _ => familyStep params full inv cmd false
  let raw ← plain
  let attached := match raw.status with
    | .outside reason => (["kill-window client disposition", "unlink-window client disposition",
        "move-window client disposition", "session group client disposition"].map bytes).contains reason
    | .ok | .error => lostClientSession full.state raw.state
  let previous := full.state.clients.any fun c =>
    c.lastSession.any (fun id => (sessionById full.state id).isSome && (sessionById raw.state id).isNone)
  if !attached && !previous then none else
  return floating.isSome

def windowDispositionStep (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) : Option Step := do
  let floating ← windowDispositionTarget params full inv cmd
  let g := givenForCommand params full inv cmd
  runWindowDisposition g full.state inv cmd params.deferWindowSizes floating

def decideDispositionState (st : State) :
    Decidable (Server.WellFormed st ∧ Groups.GroupsOK st ∧ Groups.Synchronized st) :=
  letI := Sessions.decideState st
  letI : Decidable (Groups.GroupsOK st) := Sessions.decideMembers st.sessions _ fun _ =>
    Sessions.decideMembers st.sessions _ fun _ => inferInstance
  letI : Decidable (Groups.Synchronized st) := Sessions.decideMembers st.sessions _ fun _ =>
    Sessions.decideMembers st.sessions _ fun _ => inferInstance
  inferInstance

def dispositionGroupEntry (s : Session) : Nat × Option Bytes × Nat × List Nat :=
  (s.id, s.group, s.groupPosition, s.links.map Winlink.window)

def DispositionGroups (before after : State) : Prop :=
  ∀ a ∈ after.sessions, ∀ b ∈ after.sessions,
    a.group.isSome = true → a.group = b.group →
      ((a.id ≠ b.id → a.groupPosition ≠ b.groupPosition) ∧ a.links = b.links) ∨
      (∃ oldA ∈ before.sessions, ∃ oldB ∈ before.sessions,
        dispositionGroupEntry oldA = dispositionGroupEntry a ∧
        dispositionGroupEntry oldB = dispositionGroupEntry b ∧
        (oldA.links ≠ oldB.links ∨ (a.links = oldA.links ∧ b.links = oldB.links)))

def decideDispositionPublication (before after : State) :
    Decidable (Server.WellFormed after ∧ DispositionGroups before after) :=
  letI := Sessions.decideState after
  letI : Decidable (DispositionGroups before after) := Sessions.decideMembers after.sessions _ fun a =>
    Sessions.decideMembers after.sessions _ fun b =>
      letI : Decidable (∃ oldA ∈ before.sessions, ∃ oldB ∈ before.sessions,
          dispositionGroupEntry oldA = dispositionGroupEntry a ∧
          dispositionGroupEntry oldB = dispositionGroupEntry b ∧
          (oldA.links ≠ oldB.links ∨ (a.links = oldA.links ∧ b.links = oldB.links))) :=
        Sessions.decideWitness before.sessions _ fun _ =>
          Sessions.decideWitness before.sessions _ fun _ => inferInstance
      inferInstance
  inferInstance

def sameDispositionClient (old new : Client) : Bool :=
  old.created == new.created && old.name == new.name

def publishDisposition (full : Full) (step : Step) (check : Bool := true) : Outcome :=
  match step.status with
  | .outside reason => familyOutside reason
  | .ok | .error =>
    if (if check then @decide _ (decideDispositionPublication full.state step.state) else true) then
      let state := Clients.finishDisposition step.state
      let next := { full with
        state
        environment := reconcileEnvironment state full.environment }
      let closed := full.state.clients.zipIdx.filter fun (c, _) =>
        c.session.isSome && !step.state.clients.any (fun new =>
          sameDispositionClient c new && !Clients.pendingSessionExit new)
      .step { familyResult next step with
        events := step.events ++ closed.map (fun _ => bytes "client-closed")
        controlOutput := closed.filterMap fun (c, i) =>
          if c.control && !step.state.clients.any (sameDispositionClient c) then some (i, bytes "%exit") else none }
    else .rejected .disposition

def familyChecksProved (cmd : Parse.Cmd) : Bool :=
  isFamilyReadOnly cmd || (entryName cmd == bytes "new-session" && (flag cmd 't').isSome)

abbrev routesToClients (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Bool :=
  let name := entryName cmd
  isClientCommand name || (name == bytes "new-session" && has cmd 'A' &&
    (Sessions.newSessionAttachTarget (given params full) (clientSnapshot full params).state inv cmd).isSome)

def runMaintenance (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Outcome :=
  publishFamily params full inv cmd
    (Maintenance.run (givenForCommand params full inv cmd) full.state inv cmd)

def executeCommand (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (check : Bool := true) (omitProved : Bool := false) : Outcome :=
  let name := entryName cmd
  match coverageFor name with
  | some (.outside reason) => beyond reason.text
  | none => beyond "missing coverage row"
  | some .modelled | some (.partly _) =>
    if Maintenance.handled name then runMaintenance params full inv cmd
    else if name == bytes "display-message" then runDisplayMessage params full inv cmd
    else if isOptions name then runOptions params full inv cmd
    else if isEnvironment name then runEnvironment params full inv cmd
    else if isBuffer name then runBuffer params full inv cmd
    else if routesToClients params full inv cmd then runClients params full inv cmd
    else if isKeys name then runKeys params full inv cmd
    else match windowDispositionStep params full inv cmd with
      | some step => publishDisposition full step (if omitProved then false else check)
      | none => match checkedPaneStep params full inv cmd with
        | some step => if !omitProved && check then runJson full step else publishJson full step
        | none => runFamily params full inv cmd (!(omitProved && familyChecksProved cmd) && check)

def isReadOnly (cmd : Parse.Cmd) : Bool :=
  isFamilyReadOnly cmd || isOptionShow (entryName cmd) || isBufferReadOnly (entryName cmd) ||
    isClientReadOnly (entryName cmd) || isKeyReadOnly (entryName cmd) ||
    entryName cmd == bytes "show-environment"

def preserveFull (full : Full) : Outcome → Outcome
  | .step result => .step { result with full }
  | .outside reason => .outside reason
  | .rejected check => .rejected check

def Ungrouped (st : State) : Prop := ∀ s ∈ st.sessions, s.group = none

def cellRects (w : Window) : List (Option Rect) :=
  w.panes.map (Formats.unzoomedPaneRectAt 0 w)

def refitWindows (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (result : Result) : List Nat :=
  let g := givenForCommand params full inv cmd
  let st := full.state
  let after := result.full.state
  let found := fun (key : Char) (type : Find.FindType) (flags : Find.Flags) =>
    (Sessions.resolve g st inv (flag cmd key) type flags).toOption
  let window := fun (key : Char) (type : Find.FindType) (flags : Find.Flags) =>
    ((found key type flags).bind (·.window)).toList
  let owner := fun (s : State) (id : Nat) => s.windows.find? fun w => w.panes.any (·.id == id)
  let many := fun (id : Nat) => (windowById st id).any fun w => 1 < w.panes.length
  let name := entryName cmd
  if result.status != .ok then [] else
  if name == bytes "select-layout" || name == bytes "next-layout" || name == bytes "previous-layout" then
    let ids := window 't' (if name == bytes "select-layout" then .pane else .window) {}
    if !result.events.contains (bytes "window-layout-changed") then []
    else if has cmd 'E' then ids.filter fun id =>
      ((windowById st id).map cellRects) != ((windowById after id).map cellRects)
    else ids
  else if name == bytes "resize-pane" then
    if has cmd 'T' || has cmd 'M' || has cmd 'Z' then [] else window 't' .pane {}
  else if name == bytes "swap-pane" then
    let target := found 't' .pane {}
    let ids := (target.bind (·.window)).toList.filter many
    if has cmd 'D' || has cmd 'U' then ids
    else
      let source := found 's' .pane { defaultMarked := true }
      if (source.bind (·.pane)) == (target.bind (·.pane)) then []
      else (source.bind (·.window)).toList ++ ids
  else if name == bytes "join-pane" || name == bytes "move-pane" then
    window 's' .pane { defaultMarked := true } ++ window 't' .pane {}
  else if name == bytes "break-pane" then
    let source := found 's' .pane {}
    let ids := (source.bind (·.window)).toList.filter many
    if ids.isEmpty then [] else
      ids ++ ((source.bind (·.pane)).bind (owner after)).toList.map Window.id
  else if name == bytes "kill-pane" || name == bytes "split-window" || name == bytes "new-pane" then
    window 't' .pane {}
  else if name == bytes "resize-window" then window 't' .window {}
  else []

def keptAfter (refit : List Nat) (before after : State) : List (Nat × Rect) :=
  after.keptRects.filter fun entry =>
    let owner := fun (s : State) => s.windows.find? fun w => w.panes.any (·.id == entry.1)
    (owner after).any fun w =>
      w.zoom.isNone && (!before.keptRects.contains entry ||
        !(refit.contains w.id || (owner before).any fun old => refit.contains old.id))

def settleState (ctx : Formats.Context) (refit : List Nat) (before after : State) : State :=
  OptionEffects.captureStyles ctx { after with keptRects := keptAfter refit before after }

def settle (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Outcome → Outcome
  | .step result => .step { result with full := { result.full with
      state := settleState (formatContext params result.full.environment)
        (refitWindows params full inv cmd result) full.state result.full.state } }
  | .outside reason => .outside reason
  | .rejected check => .rejected check

def settles (cmd : Parse.Cmd) : Bool :=
  let name := entryName cmd
  !isReadOnly cmd && !Maintenance.handled name && !isEnvironment name && !isBuffer name && !isKeys name

def execute (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (check : Bool := true) (omitProved : Bool := false) : Outcome :=
  if settles cmd then settle params full inv cmd (executeCommand params full inv cmd check omitProved)
  else executeCommand params full inv cmd check omitProved

theorem settleState_eq (ctx : Formats.Context) (refit : List Nat) (before after : State) :
    ∃ styles, settleState ctx refit before after =
      { after with keptRects := keptAfter refit before after, scrollbarStyles := styles } := by
  obtain ⟨styles, eq⟩ := OptionEffects.captureStyles_eq ctx { after with keptRects := keptAfter refit before after }
  exact ⟨styles, by rw [settleState, eq]⟩

theorem settleState_wellFormed {ctx : Formats.Context} {refit : List Nat} {before after : State}
    (wf : WellFormed after) : WellFormed (settleState ctx refit before after) := by
  obtain ⟨styles, eq⟩ := OptionEffects.captureStyles_eq ctx { after with keptRects := keptAfter refit before after }
  rw [settleState, eq]
  exact ⟨{ wf.toRegistryWF with }, { wf.toReferencesMatch with }, { wf.optionsMatch with }⟩

@[simp] theorem settleState_sessions {ctx : Formats.Context} {refit : List Nat} {before after : State} :
    (settleState ctx refit before after).sessions = after.sessions := by
  obtain ⟨styles, eq⟩ := OptionEffects.captureStyles_eq ctx { after with keptRects := keptAfter refit before after }
  rw [settleState, eq]

@[simp] theorem settleState_windows {ctx : Formats.Context} {refit : List Nat} {before after : State} :
    (settleState ctx refit before after).windows = after.windows := by
  obtain ⟨styles, eq⟩ := OptionEffects.captureStyles_eq ctx { after with keptRects := keptAfter refit before after }
  rw [settleState, eq]

@[simp] theorem settleState_clients {ctx : Formats.Context} {refit : List Nat} {before after : State} :
    (settleState ctx refit before after).clients = after.clients := by
  obtain ⟨styles, eq⟩ := OptionEffects.captureStyles_eq ctx { after with keptRects := keptAfter refit before after }
  rw [settleState, eq]

@[simp] theorem settleState_options {ctx : Formats.Context} {refit : List Nat} {before after : State} :
    (settleState ctx refit before after).options = after.options := by
  obtain ⟨styles, eq⟩ := OptionEffects.captureStyles_eq ctx { after with keptRects := keptAfter refit before after }
  rw [settleState, eq]

@[simp] theorem settle_outside (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (reason : Bytes) : settle params full inv cmd (.outside reason) = .outside reason := rfl

@[simp] theorem settle_rejected (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (check : InvariantCheck) : settle params full inv cmd (.rejected check) = .rejected check := rfl

theorem execute_cases (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (check omitProved : Bool) :
    execute params full inv cmd check omitProved = executeCommand params full inv cmd check omitProved ∨
      execute params full inv cmd check omitProved =
        settle params full inv cmd (executeCommand params full inv cmd check omitProved) := by
  unfold execute
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem execute_of_not_settles {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {check omitProved : Bool} (still : settles cmd = false) :
    execute params full inv cmd check omitProved = executeCommand params full inv cmd check omitProved := by
  simp only [execute, still, Bool.false_eq_true, ite_false]

theorem settles_of_readOnly {cmd : Parse.Cmd} (read : isReadOnly cmd = true) : settles cmd = false := by
  simp [settles, read]

theorem execute_outside_iff {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {check omitProved : Bool} {reason : Bytes} :
    execute params full inv cmd check omitProved = .outside reason ↔
      executeCommand params full inv cmd check omitProved = .outside reason := by
  rcases execute_cases params full inv cmd check omitProved with h | h <;> rw [h]
  cases executeCommand params full inv cmd check omitProved <;> simp [settle]

theorem execute_rejected_iff {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {check omitProved : Bool} {rejection : InvariantCheck} :
    execute params full inv cmd check omitProved = .rejected rejection ↔
      executeCommand params full inv cmd check omitProved = .rejected rejection := by
  rcases execute_cases params full inv cmd check omitProved with h | h <;> rw [h]
  cases executeCommand params full inv cmd check omitProved <;> simp [settle]

theorem execute_step {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {check omitProved : Bool} {result : Result}
    (ran : execute params full inv cmd check omitProved = .step result) :
    ∃ raw, executeCommand params full inv cmd check omitProved = .step raw ∧
      (result = raw ∨ result = { raw with full := { raw.full with
        state := settleState (formatContext params raw.full.environment)
          (refitWindows params full inv cmd raw) full.state raw.full.state } }) := by
  rcases execute_cases params full inv cmd check omitProved with h | h <;> rw [h] at ran
  · exact ⟨result, ran, Or.inl rfl⟩
  · cases hraw : executeCommand params full inv cmd check omitProved with
    | step raw => rw [hraw] at ran; cases ran; exact ⟨raw, rfl, Or.inr rfl⟩
    | outside _ | rejected _ => rw [hraw] at ran; cases ran

theorem execute_steps_iff {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {check omitProved : Bool} :
    (∃ result, execute params full inv cmd check omitProved = .step result) ↔
      ∃ result, executeCommand params full inv cmd check omitProved = .step result := by
  constructor
  · rintro ⟨result, ran⟩
    obtain ⟨raw, h, _⟩ := execute_step ran
    exact ⟨raw, h⟩
  · rintro ⟨raw, h⟩
    rcases execute_cases params full inv cmd check omitProved with e | e <;> rw [e, h]
    · exact ⟨raw, rfl⟩
    · exact ⟨_, rfl⟩

def prepare (full : Full) (argv : List Bytes) : Except Diagnostic Parse.Cmd := do
  let ctx := parserContext full
  let (name, arguments) ← match Parse.splitArguments 0 argv with
    | [(_, .text name :: args)] => pure (name, args)
    | [] | [(_, [])] => throw (.error (some (bytes "no command")))
    | _ => throw (unsupported "command queue")
  if (Parse.Build.aliasFor ctx name).isNone then
    match Parse.lookup Parse.table name with
    | .error error => throw (.error (some error))
    | .ok index =>
      if let some entry := Parse.table[index]? then
        if let some (.outside reason) := coverageFor entry.name then
          throw (unsupported reason.text)
    let args ← arguments.mapM fun arg => match arg with
      | .text value => pure (.text value : Parse.Value)
      | .block _ => throw (unsupported "nested command argument")
    match Parse.parseCmd Parse.table 0 0 (.text name :: args) with
    | .ok cmd => return cmd
    | .error error => throw (.error (some error))
  let env := Env.toParseEnv full.environment.global
  let parsed := Parse.parseArguments ctx env argv
  if parsed.env.vars != env.vars then throw (unsupported "alias changes the parser environment")
  match parsed.result with
  | .ok [cmd] => pure cmd
  | .ok _ => throw (unsupported "command queue")
  | .error error => throw (.error (some error.message))

def dispatchCandidate (params : Params) (full : Full) (inv : Invocation) (argv : List Bytes)
    (check : Bool := true) (omitProved : Bool := false) : Outcome :=
  match prepare full argv with
  | .error error => diagnose full error
  | .ok cmd => execute params full inv cmd check omitProved

def dispatchUnchecked (params : Params) (full : Full) (inv : Invocation) (argv : List Bytes) : Outcome :=
  dispatchCandidate params full inv argv false

def validate : Outcome → Outcome
  | .outside reason => .outside reason
  | .rejected check => .rejected check
  | .step result =>
    if @decide (Server.WellFormed result.full.state) (Sessions.decideState result.full.state) then
      .step result
    else .rejected .publication

theorem validate_outside_iff {out : Outcome} {reason : Bytes} :
    validate out = .outside reason ↔ out = .outside reason := by
  cases out with
  | outside r => simp [validate]
  | rejected c => simp [validate]
  | step result =>
    simp only [validate]
    split <;> simp

def dispatchParsed (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    Outcome :=
  validate (execute params full inv cmd)

def dispatch (params : Params) (full : Full) (inv : Invocation) (argv : List Bytes) : Outcome :=
  validate (dispatchCandidate params full inv argv)

end Tmuxspec.Server.Exec
