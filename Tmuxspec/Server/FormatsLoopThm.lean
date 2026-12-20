import Tmuxspec.Server.FormatsLookup
import Tmuxspec.Server.BaseExample
import Tmuxspec.Format.LoopThm

namespace Tmuxspec.Server.Formats

open Tmuxspec.Parse (bytes)
open Tmuxspec.Format (LoopItem)

theorem window_loop_index_order (ctx : Context) (st : State) (scope : Scope) (s : Session)
    (wf : WellFormed st) (member : s ∈ st.sessions) (session : scope.session = some s) :
    (loopRows ctx st scope .windows {}).map LoopItem.index = s.links.map Winlink.index ∧
    ((loopRows ctx st scope .windows {}).map LoopItem.index).Pairwise (· < ·) := by
  have indices : (loopRows ctx st scope .windows {}).map LoopItem.index = s.links.map Winlink.index := by
    simp [loopRows, windowRows, session, orderedLinks, sortedRows, windowRow, List.map_map,
      Function.comp_def]
  refine ⟨indices, ?_⟩
  rw [indices, List.pairwise_map]
  exact (wf.sessionsValid s member).linkOrder

theorem window_loop_spec (ctx : Context) (st : State) (scope : Scope) (s : Session)
    (body : Bytes) (frame : Format.Framed (87 :: 58 :: body)) (session : scope.session = some s) :
    expandIn ctx st scope (Format.braces (87 :: 58 :: body)) =
      (Format.renderRows (Format.expandAt (given ctx st) 99) {} [] .windows
        (s.links.map (windowRow ctx st scope s)) body).toOption := by
  unfold expandIn
  have parsed := Format.parse_bare (Format.expandAt (given ctx st) 99 scope [] {} [])
    [87] body (by decide)
  have ready : Format.LoopReady (given ctx st) scope [] .windows := by
    simp [Format.LoopReady, given, Scope.hasObject, session]
  rw [Format.loop_spec (given ctx st) scope {} .windows _ body [] frame (by rfl) parsed trivial ready
    (by rfl)]
  congr 2
  simp [given, loopRows, windowRows, session, orderedLinks, sortedRows]
  rfl

theorem window_rows_named (ctx : Context) (st : State) (scope : Scope) (s : Session) (rev : Bool)
    (session : scope.session = some s) :
    loopRows ctx st scope .windows ⟨.name, rev⟩ =
      (sortRows (fun a b : Winlink =>
        let order := compare ((windowById st a.window).map Window.name)
          ((windowById st b.window).map Window.name)
        if rev then order != .lt else order != .gt) s.links.length s.links).map
          (windowRow ctx st scope s) := by
  simp [loopRows, windowRows, session, orderedLinks, sortedRows, compareLink]

theorem pane_rows_registry_order (ctx : Context) (st : State) (scope : Scope) (w : Window)
    (wf : WellFormed st) (member : w ∈ st.windows) (window : scope.window = some w) :
    (loopRows ctx st scope .panes {}).map (fun row => row.scope.pane.map (fun pair => pair.2.id)) =
      w.layout.paneIds.map some := by
  rw [← (wf.windowsValid w member).paneOrder]
  simp [loopRows, paneRows, window, sortedRows, List.map_map, Function.comp_def,
    defaults]

theorem pane_loop_creation (ctx : Context) (st : State) (scope : Scope) (body : Bytes)
    (frame : Format.Framed (80 :: 58 :: body)) (window : scope.window.isSome = true) :
    expandIn ctx st scope (Format.braces (80 :: 58 :: body)) =
      (Format.renderRows (Format.expandAt (given ctx st) 99) {} [] .panes
        (loopRows ctx st scope .panes ⟨.creation, false⟩) body).toOption := by
  unfold expandIn
  exact congrArg Except.toOption (Format.loop_spec (given ctx st) scope {} .panes _ body []
    frame (by rfl) (Format.parse_bare _ [80] body (by decide)) trivial
    (by simp [Format.LoopReady, given, Scope.hasObject, window]) (by rfl))

theorem session_rows_index (ctx : Context) (st : State) (scope : Scope) :
    loopRows ctx st scope .sessions ⟨.index, false⟩ =
      (sortRows (fun a b : Session =>
        ((compare a.id b.id).then (compare a.name b.name)) != .gt) st.sessions.length st.sessions).map
        (fun s => {
          scope := defaults st scope.creator scope.client (some s) none none scope.commandNames
          current := scope.client.any (·.session == some s.id) }) := by rfl

theorem session_loop_spec (ctx : Context) (st : State) (scope : Scope) (body : Bytes)
    (frame : Format.Framed (83 :: 58 :: body)) :
    expandIn ctx st scope (Format.braces (83 :: 58 :: body)) =
      (Format.renderRows (Format.expandAt (given ctx st) 99) {} [] .sessions
        ((sortRows (fun a b : Session =>
          ((compare a.id b.id).then (compare a.name b.name)) != .gt) st.sessions.length st.sessions).map
          (fun s => {
            scope := defaults st scope.creator scope.client (some s) none none scope.commandNames
            current := scope.client.any (·.session == some s.id) })) body).toOption := by
  rw [← session_rows_index ctx st scope]
  unfold expandIn
  exact congrArg Except.toOption (Format.loop_spec (given ctx st) scope {} .sessions _ body []
    frame (by rfl) (Format.parse_bare _ [83] body (by decide)) trivial
    (by simp [Format.LoopReady]) (by rfl))

theorem expandSortedLoop_total (ctx : Context) (st : State) (scope : Scope)
    (eval : Format.Evaluate Scope) (flags : Format.Flags) (ancestors : List Format.LoopKind)
    (settings : Format.Settings) (kind : Format.LoopKind) (body : Bytes)
    (ready : Format.LoopReady (given ctx st) scope ancestors kind)
    (supported : (kind = .windows ∧ settings.sort.order = .creation) ∨
      (kind = .panes ∧ settings.sort.order = .zIndex ∧ scope.window.any paneZTitleTie = false) ∨
      kind = .clients)
    (eachRow : let rows := loopRows ctx st scope kind settings.sort
      ∀ pair ∈ rows.zipIdx, ∃ out,
        eval pair.1.scope (Format.rowLocals kind rows.toArray pair.2 ++ pair.1.entries) flags
          (kind :: ancestors) (Format.loopTemplate kind pair.1.current body) = .ok out) :
    ∃ output, Format.expandLoop (given ctx st) eval scope flags ancestors settings kind body =
      .ok (some output) := by
  have observed : (given ctx st).loopError scope kind settings.sort = none := by
    change loopError st scope kind settings.sort = none
    rcases supported with ⟨rfl, creation⟩ | ⟨rfl, zIndex, titles⟩ | rfl
    · simp [loopError, creation]
    · simp [loopError, zIndex, titles]
    · rfl
  obtain ⟨output, expanded⟩ := Format.renderRows_total eval flags ancestors kind
    (loopRows ctx st scope kind settings.sort) body eachRow
  refine ⟨output, ?_⟩
  rw [Format.expandLoop_rows _ _ _ _ _ _ _ _ ready observed]
  change (Format.renderRows eval flags ancestors kind
    (loopRows ctx st scope kind settings.sort) body).map some = .ok (some output)
  simp [expanded, Except.map]

theorem pane_loop_layout_order_counterexample :
    let ctx : Context := { catalog := workedGiven.catalog, convert := workedGiven.convert, environment := {} }
    let target : Find.FindState := { session := some 0, link := some ⟨0, 1⟩, window := some 0, pane := some 2 }
    WellFormed workedState ∧ Find.validState (toFind workedGiven workedState) target = true ∧
      expandFor ctx workedState {} target (bytes "#{P:#D}") = some (bytes "%0%1%2") ∧
      expandFor ctx workedState {} target (bytes "#{Pi:#D}") = some (bytes "%0%2%1") := by
  exact ⟨workedState_wellFormed, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Tmuxspec.Server.Formats
