import Tmuxspec.Server.ExecState
import Tmuxspec.Server.EventsRender
import Tmuxspec.Server.QueueCore
import Tmuxspec.Server.UpdateThm

namespace Tmuxspec.Server.OptionEffects

open Parse (bytes)

def paneGeometryPush (pushed : Option Bytes) : Bool :=
  pushed.any fun name =>
    (["pane-border-status", "pane-scrollbars", "pane-scrollbars-position", "pane-scrollbars-style"].map bytes).contains name

export Exec (paneStyleDimensions captureStyles captureStyles_eq)

def scrollbarStylesAfter (ctx : Formats.Context) (st : State) (pushed : Option Bytes) :
    Except Exec.Diagnostic (List (Nat × (Nat × Nat))) :=
  if pushed != some (bytes "pane-scrollbars-style") then .ok st.scrollbarStyles
  else st.windows.flatMapM fun w => w.panes.mapM fun p => (p.id, ·) <$> paneStyleDimensions ctx st w p

theorem scrollbarStylesAfter_no_push (ctx : Formats.Context) (st : State) :
    scrollbarStylesAfter ctx st none = .ok st.scrollbarStyles := rfl

def renameEnabled (catalog : Options.Catalog) (st : State) (window : Window) : Bool :=
  (Options.options_get_number catalog st.options (.window window.id)
    (bytes "automatic-rename")).toOption.any (· != 0)

def markRename (catalog : Options.Catalog) (st : State) (pushed : Option Bytes) : State :=
  if pushed == some (bytes "automatic-rename") then
    let active := st.windows.filterMap fun w =>
      if renameEnabled catalog st w then (paneIn w w.focus.active).map Pane.id else none
    { st with renamePending := active ++ st.renamePending.filter (!active.contains ·) }
  else st

theorem markRename_wellFormed (catalog : Options.Catalog) (st : State) (pushed : Option Bytes)
    (wf : WellFormed st) : WellFormed (markRename catalog st pushed) := by
  unfold markRename
  split
  · exact ⟨⟨wf.sessionIds, wf.windowIds, wf.paneIds, wf.sessionOrder, wf.windowOrder,
        wf.sessionBound, wf.windowBound, wf.paneBound, wf.sessionsValid, wf.windowsValid⟩,
      ⟨wf.linkWindows, wf.windowLinks, wf.clientSessions, wf.markedPane⟩,
      ⟨wf.optionsMatch.sessions, wf.optionsMatch.windows, wf.optionsMatch.panes⟩⟩
  · exact wf

@[simp] theorem markRename_sessions (catalog : Options.Catalog) (st : State) (pushed : Option Bytes) :
    (markRename catalog st pushed).sessions = st.sessions := by
  unfold markRename
  split <;> rfl

def resetKeyTables (g : Given) (st : State) : State :=
  { st with clients := st.clients.map fun c =>
      let table := (c.session >>= sessionById st).elim Keys.rootTable (Clients.defaultKeyTable g st)
      { c with keyTable := table } }

theorem resetKeyTables_wellFormed (g : Given) {st : State} (wf : WellFormed st) :
    WellFormed (resetKeyTables g st) := by
  refine ⟨{ wf.toRegistryWF with },
    ⟨wf.linkWindows, wf.windowLinks, ?_, wf.markedPane⟩, { wf.optionsMatch with }⟩
  intro c member id reference
  obtain ⟨old, live, rfl⟩ := List.mem_map.mp member
  exact wf.clientSessions old live id reference

def liveFit (g : Given) (st : State) (w : Window) : Window :=
  { w with floating := w.floating.map fun l =>
      { (if w.zoom.isNone then l.fixStatus (Formats.paneStatus (Panes.zoomContext g) st w) else l) with
        liveApplied := [] } }

def applyLiveGeometry (g : Given) (st : State) : State :=
  { st with windows := st.windows.map (liveFit g st), keptRects := [] }

theorem applyLiveGeometry_wellFormed {g : Given} {st : State} (wf : WellFormed st) :
    WellFormed (applyLiveGeometry g st) := by
  let fit := liveFit g st
  have ids : (applyLiveGeometry g st).windows.map Window.id = st.windows.map Window.id := by
    simp [applyLiveGeometry, liveFit, List.map_map, Function.comp_def]
  have owners : paneOwners (applyLiveGeometry g st).windows = paneOwners st.windows := by
    simp [applyLiveGeometry, liveFit, paneOwners, List.flatMap_map]
  refine ⟨⟨wf.sessionIds, ?_, ?_, wf.sessionOrder, ?_, wf.sessionBound, ?_, ?_, wf.sessionsValid, ?_⟩,
    ⟨?_, ?_, wf.clientSessions, ?_⟩, ⟨wf.optionsMatch.sessions, ?_, ?_⟩⟩
  · rw [ids]; exact wf.windowIds
  · rw [owners]; exact wf.paneIds
  · simpa [applyLiveGeometry, liveFit, List.pairwise_map] using wf.windowOrder
  · intro w hw
    obtain ⟨old, live, rfl⟩ := List.mem_map.mp hw
    exact wf.windowBound old live
  · intro i hi
    rw [owners] at hi
    exact wf.paneBound i hi
  · intro w hw
    obtain ⟨old, live, rfl⟩ := List.mem_map.mp hw
    have valid := wf.windowsValid old live
    exact ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩
  · intro s hs l hl
    obtain ⟨w, live, eq⟩ := wf.linkWindows s hs l hl
    exact ⟨fit w, List.mem_map_of_mem (f := fit) live, eq⟩
  · intro w hw
    obtain ⟨old, live, rfl⟩ := List.mem_map.mp hw
    exact wf.windowLinks old live
  · intro m hm
    obtain ⟨s, hs, l, hl, w, live, eq⟩ := wf.markedPane m hm
    exact ⟨s, hs, l, hl, fit w, List.mem_map_of_mem (f := fit) live, eq⟩
  · rw [ids]; exact wf.optionsMatch.windows
  · rw [owners]; exact wf.optionsMatch.panes

def applyState (g : Given) (st : State) (pushed : Option Bytes) : State :=
  if pushed == some (bytes "history-limit") then PaneHistory.reload g.catalog st
  else if pushed == some (bytes "key-table") then resetKeyTables g st
  else if paneGeometryPush pushed then applyLiveGeometry g st
  else markRename g.catalog st pushed

theorem applyState_wellFormed (g : Given) (st : State) (pushed : Option Bytes)
    (wf : WellFormed st) : WellFormed (applyState g st pushed) := by
  unfold applyState
  split
  · exact ⟨{ wf.toRegistryWF with }, { wf.toReferencesMatch with }, { wf.optionsMatch with }⟩
  · split
    · exact resetKeyTables_wellFormed g wf
    · split
      · exact applyLiveGeometry_wellFormed wf
      · exact markRename_wellFormed _ _ _ wf

@[simp] theorem applyState_sessions (g : Given) (st : State) (pushed : Option Bytes) :
    (applyState g st pushed).sessions = st.sessions := by
  unfold applyState
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact markRename_sessions _ _ _

def applyKeyStore (st : State) (pushed : Option Bytes) (caller : Option Nat) (keys : Keys.Store) :
    Keys.Store :=
  if pushed == some (bytes "key-table") then
    let keys := if caller.isNone then (Keys.key_bindings_get_table keys Keys.rootTable true).1 else keys
    st.clients.foldl (fun store c => (Keys.key_bindings_get_table store c.keyTable true).1) keys
  else keys

structure RenamePass (before : State) where
  state : State
  events : List Events.Occurrence
  wellFormed : WellFormed before → WellFormed state
  sessions : state.sessions = before.sessions
  clients : state.clients = before.clients

private def unchanged (st : State) : RenamePass st := ⟨st, [], id, rfl, rfl⟩

private def applyName (st : State) (w : Window) (member : w ∈ st.windows) (pane : Pane)
    (name : Option Bytes) : RenamePass st :=
  let updated := { w with name := name.getD w.name }
  let active := st.renameActive.filter (fun (id, _) => id != w.id && (windowById st id).isSome)
  let next := { replaceWindow st updated with
    renamePending := st.renamePending.filter (· != pane.id)
    renameActive := (w.id, (pane.id, pane.activePoint)) :: active }
  ⟨next, name.toList.map (fun newName => (next, .windowRenamed w.id w.name newName)), by
    intro wf
    have valid : updated.Valid := { wf.windowsValid w member with }
    have samePanes : ∀ old ∈ st.windows, old.id = updated.id →
        (updated.panes.map Pane.id).Perm (old.panes.map Pane.id) := by
      intro old hm same
      have eq := Sessions.registryId_inj Window.id wf.windowIds hm member same
      subst old
      exact List.Perm.refl _
    have renamed := replaceWindow_samePanes_wellFormed wf valid samePanes
    exact ⟨⟨renamed.sessionIds, renamed.windowIds, renamed.paneIds, renamed.sessionOrder,
        renamed.windowOrder, renamed.sessionBound, renamed.windowBound, renamed.paneBound,
        renamed.sessionsValid, renamed.windowsValid⟩,
      ⟨renamed.linkWindows, renamed.windowLinks, renamed.clientSessions, renamed.markedPane⟩,
      ⟨renamed.optionsMatch.sessions, renamed.optionsMatch.windows, renamed.optionsMatch.panes⟩⟩,
    rfl, rfl⟩

private def safeName : Bytes → Bytes
  | 35 :: 40 :: rest => 95 :: 40 :: safeName rest
  | b :: rest => b :: safeName rest
  | [] => []

private def expandName (ctx : Formats.Context) (st : State) (w : Window) (pane : Pane) :
    Except Bytes (Option Bytes) := do
  let .ok template := Options.options_get_string ctx.catalog st.options (.window w.id)
    (bytes "automatic-rename-format") | throw (bytes "automatic rename needs the pane's running program")
  let scope := Formats.defaults st none none none none (some (w, pane)) []
  let raw ← (Format.expand (Exec.formatEngine ctx st) scope {} template).mapError fun reason =>
    bytes (match reason with
      | .observation => "automatic rename needs the pane's running program or another unavailable observation"
      | _ => formatFailure "automatic rename format expansion" reason)
  let name := Parse.Lex.cString raw
  if name == w.name || !Sessions.validName (fun _ => none) name then return none
  return some (Sessions.clean (safeName name))

private def renameWindow (ctx : Formats.Context) (st : State) (id : Nat) :
    Except Bytes (RenamePass st) :=
  match found : st.windows.find? (·.id == id) with
  | none => .ok (unchanged st)
  | some w => do
    if !renameEnabled ctx.catalog st w then return unchanged st
    let some pane := paneIn w w.focus.active | return unchanged st
    let previous := st.renameActive.lookup w.id
    let changed := previous.any (· != (pane.id, pane.activePoint))
    if !changed && !st.renamePending.contains pane.id then return unchanged st
    let name ← expandName ctx st w pane
    if previous.isSome && name.isSome then throw (bytes "automatic rename needs the 500 ms timer")
    return applyName st w (List.mem_of_find?_eq_some found) pane name

private def renameWindows (ctx : Formats.Context) (st : State) : List Nat →
    Except Bytes (RenamePass st)
  | [] => .ok (unchanged st)
  | id :: rest => do
    let here ← renameWindow ctx st id
    let later ← renameWindows ctx here.state rest
    return ⟨later.state, here.events ++ later.events, later.wellFormed ∘ here.wellFormed,
      later.sessions.trans here.sessions, later.clients.trans here.clients⟩

def finishRenames (ctx : Formats.Context) (st : State) : Except Bytes (RenamePass st) :=
  if st.renamePending.isEmpty && st.renameActive.isEmpty then .ok (unchanged st)
  else renameWindows ctx st (st.windows.map Window.id)

theorem finishRenames_wellFormed {ctx : Formats.Context} {st : State} {pass : RenamePass st}
    (_ran : finishRenames ctx st = .ok pass) (wf : WellFormed st) : WellFormed pass.state :=
  pass.wellFormed wf

private theorem renameWindow_clock {ctx : Formats.Context} {st : State} {id : Nat} {pass : RenamePass st}
    (ran : renameWindow ctx st id = .ok pass) : pass.state.clock = st.clock := by
  unfold renameWindow at ran
  split at ran
  · cases ran
    rfl
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
    repeat' first | contradiction | (cases ran; rfl) | split at ran

private theorem renameWindows_clock {ctx : Formats.Context} {st : State} {ids : List Nat} {pass : RenamePass st}
    (ran : renameWindows ctx st ids = .ok pass) : pass.state.clock = st.clock := by
  induction ids generalizing st with
  | nil => cases ran; rfl
  | cons id rest ih =>
    unfold renameWindows at ran
    cases here : renameWindow ctx st id with
    | error reason => simp [here, Bind.bind, Except.bind] at ran
    | ok named =>
      simp only [here, Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
      cases later : renameWindows ctx named.state rest with
      | error reason => simp [later] at ran
      | ok final =>
        rw [later] at ran
        cases ran
        exact (ih later).trans (renameWindow_clock here)

theorem finishRenames_clock {ctx : Formats.Context} {st : State} {pass : RenamePass st}
    (ran : finishRenames ctx st = .ok pass) : pass.state.clock = st.clock := by
  unfold finishRenames at ran
  split at ran
  · cases ran
    rfl
  · exact renameWindows_clock ran

private def renameNotices (events : List Events.Occurrence) : List (Nat × Bytes) :=
  events.flatMap fun (snapshot, event) =>
    snapshot.clients.zipIdx.filterMap fun (client, index) =>
      if Clients.pendingSessionExit client then none
      else (Events.render snapshot index event).map (index, ·)

def RenamePass.recordNotices (pass : RenamePass st) (notes : Bool) (data : Queue.QueueData) :
    Queue.QueueData :=
  { data with notices := if notes then data.notices ++ renameNotices pass.events else data.notices }

end Tmuxspec.Server.OptionEffects
