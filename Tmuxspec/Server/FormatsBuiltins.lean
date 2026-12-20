import Tmuxspec.Server.FormatsLookup
import Tmuxspec.Server.ExecByteThm
import Tmuxspec.Server.ExecState

namespace Tmuxspec.Server.Formats

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

inductive BuiltinClass where
  | modelled | conditional | buffer | clock | argv | mouse | client | paneRuntime | process | configuration
deriving DecidableEq, Repr

def BuiltinClass.implemented : BuiltinClass → Bool
  | .modelled | .conditional => true
  | _ => false

def builtinClassification : List (String × BuiltinClass) :=
  [ ("active_window_index", .conditional) , ("alternate_on", .paneRuntime),
    ("alternate_saved_x", .paneRuntime) , ("alternate_saved_y", .paneRuntime),
    ("bracket_paste_flag", .paneRuntime) , ("buffer_created", .buffer),
    ("buffer_full", .buffer) , ("buffer_mode_format", .configuration),
    ("buffer_name", .buffer) , ("buffer_sample", .buffer),
    ("buffer_size", .buffer) , ("client_activity", .client),
    ("client_cell_height", .client) , ("client_cell_width", .client),
    ("client_colours", .client) , ("client_control_mode", .modelled),
    ("client_created", .client) , ("client_discarded", .client),
    ("client_flags", .client) , ("client_height", .conditional),
    ("client_key_table", .client) , ("client_last_session", .client),
    ("client_mode_format", .configuration) , ("client_name", .client),
    ("client_pid", .client) , ("client_prefix", .client),
    ("client_readonly", .client) , ("client_session", .modelled),
    ("client_termfeatures", .client) , ("client_termname", .client),
    ("client_termtype", .client) , ("client_theme", .client),
    ("client_tty", .client) , ("client_uid", .client),
    ("client_user", .client) , ("client_utf8", .client),
    ("client_width", .conditional) , ("client_written", .client),
    ("config_files", .configuration) , ("cursor_blinking", .paneRuntime),
    ("cursor_character", .paneRuntime) , ("cursor_colour", .paneRuntime),
    ("cursor_flag", .paneRuntime) , ("cursor_shape", .paneRuntime),
    ("cursor_very_visible", .paneRuntime) , ("cursor_x", .paneRuntime),
    ("cursor_y", .paneRuntime) , ("history_added", .paneRuntime),
    ("history_all_bytes", .paneRuntime) , ("history_bytes", .paneRuntime),
    ("history_collected", .modelled) , ("history_generation", .paneRuntime),
    ("history_limit", .modelled) , ("history_size", .modelled),
    ("host", .process) , ("host_short", .process),
    ("insert_flag", .paneRuntime) , ("keypad_cursor_flag", .paneRuntime),
    ("keypad_flag", .paneRuntime) , ("last_window_index", .modelled),
    ("mouse_all_flag", .paneRuntime) , ("mouse_any_flag", .paneRuntime),
    ("mouse_button_flag", .paneRuntime) , ("mouse_hyperlink", .mouse),
    ("mouse_line", .mouse) , ("mouse_pane", .mouse),
    ("mouse_sgr_flag", .paneRuntime) , ("mouse_standard_flag", .paneRuntime),
    ("mouse_status_line", .mouse) , ("mouse_status_range", .mouse),
    ("mouse_utf8_flag", .paneRuntime) , ("mouse_word", .mouse),
    ("mouse_x", .mouse) , ("mouse_y", .mouse),
    ("next_session_id", .modelled) , ("origin_flag", .paneRuntime),
    ("pane_active", .modelled) , ("pane_at_bottom", .conditional),
    ("pane_at_left", .conditional) , ("pane_at_right", .conditional),
    ("pane_at_top", .conditional) , ("pane_bg", .paneRuntime),
    ("pane_bottom", .conditional) , ("pane_command_duration", .paneRuntime),
    ("pane_command_end_time", .paneRuntime) , ("pane_command_running", .paneRuntime),
    ("pane_command_start_time", .paneRuntime) , ("pane_command_status", .paneRuntime),
    ("pane_current_command", .paneRuntime) , ("pane_current_path", .conditional),
    ("pane_dead", .paneRuntime) , ("pane_dead_signal", .paneRuntime),
    ("pane_dead_status", .paneRuntime) , ("pane_dead_time", .paneRuntime),
    ("pane_fg", .paneRuntime) , ("pane_flags", .modelled),
    ("pane_floating_flag", .modelled) , ("pane_format", .modelled),
    ("pane_height", .conditional) , ("pane_id", .modelled),
    ("pane_in_mode", .paneRuntime) , ("pane_index", .modelled),
    ("pane_input_off", .modelled) , ("pane_key_mode", .paneRuntime),
    ("pane_last", .modelled) , ("pane_last_output_time", .paneRuntime),
    ("pane_last_prompt_time", .paneRuntime) , ("pane_left", .conditional),
    ("pane_marked", .modelled) , ("pane_marked_set", .modelled),
    ("pane_modal_flag", .modelled) , ("pane_mode", .paneRuntime),
    ("pane_output_generation", .paneRuntime) , ("pane_path", .paneRuntime),
    ("pane_pb_progress", .paneRuntime) , ("pane_pb_state", .paneRuntime),
    ("pane_pid", .paneRuntime) , ("pane_pipe", .modelled),
    ("pane_pipe_pid", .paneRuntime) , ("pane_private_modes", .paneRuntime),
    ("pane_right", .conditional) , ("pane_search_string", .paneRuntime),
    ("pane_start_command", .modelled) , ("pane_start_command_list", .argv),
    ("pane_start_path", .conditional) , ("pane_synchronized", .modelled),
    ("pane_tabs", .paneRuntime) , ("pane_title", .paneRuntime),
    ("pane_top", .conditional) , ("pane_tty", .paneRuntime),
    ("pane_unseen_changes", .paneRuntime) , ("pane_unzoomed_height", .conditional),
    ("pane_unzoomed_width", .conditional) , ("pane_width", .conditional),
    ("pane_x", .conditional) , ("pane_y", .conditional),
    ("pane_z", .modelled) , ("pane_zoomed_flag", .modelled),
    ("pid", .process) , ("scroll_region_lower", .paneRuntime),
    ("scroll_region_upper", .paneRuntime) , ("server_sessions", .modelled),
    ("session_active", .modelled) , ("session_activity", .clock),
    ("session_activity_flag", .modelled) , ("session_alert", .modelled),
    ("session_alerts", .modelled) , ("session_attached", .modelled),
    ("session_attached_list", .modelled) , ("session_bell_flag", .modelled),
    ("session_created", .clock) , ("session_format", .modelled),
    ("session_group", .modelled) , ("session_group_attached", .modelled),
    ("session_group_attached_list", .modelled) , ("session_group_list", .modelled),
    ("session_group_many_attached", .modelled) , ("session_group_size", .modelled),
    ("session_grouped", .modelled) , ("session_id", .modelled),
    ("session_last_attached", .clock) , ("session_many_attached", .modelled),
    ("session_marked", .modelled) , ("session_name", .modelled),
    ("session_path", .conditional) , ("session_silence_flag", .modelled),
    ("session_stack", .conditional) , ("session_windows", .modelled),
    ("sixel_support", .process) , ("socket_path", .process),
    ("start_time", .process) , ("synchronized_output_flag", .paneRuntime),
    ("tree_mode_format", .configuration) , ("uid", .process),
    ("user", .process) , ("version", .process),
    ("window_active", .modelled) , ("window_active_clients", .conditional),
    ("window_active_clients_list", .conditional) , ("window_active_sessions", .modelled),
    ("window_active_sessions_list", .conditional) , ("window_activity", .clock),
    ("window_activity_flag", .modelled) , ("window_bell_flag", .modelled),
    ("window_bigger", .client) , ("window_cell_height", .modelled),
    ("window_cell_width", .modelled) , ("window_end_flag", .modelled),
    ("window_flags", .modelled) , ("window_format", .modelled),
    ("window_height", .modelled) , ("window_id", .modelled),
    ("window_index", .modelled) , ("window_last_flag", .modelled),
    ("window_layout", .modelled) , ("window_linked", .modelled),
    ("window_linked_sessions", .modelled) , ("window_linked_sessions_list", .conditional),
    ("window_manual_height", .conditional) , ("window_manual_width", .conditional),
    ("window_marked_flag", .modelled) , ("window_modal_pane", .modelled),
    ("window_name", .modelled) , ("window_offset_x", .client),
    ("window_offset_y", .client) , ("window_panes", .modelled),
    ("window_raw_flags", .modelled) , ("window_silence_flag", .modelled),
    ("window_stack_index", .modelled) , ("window_start_flag", .modelled),
    ("window_visible_layout", .modelled) , ("window_width", .modelled),
    ("window_zoomed_flag", .modelled) , ("wrap_flag", .paneRuntime) ]

theorem builtinClassification_complete :
    builtinClassification.map Prod.fst = builtinNames ∧ builtinClassification.length = 214 := by
  decide +kernel

theorem builtinClassification_callbacks :
    builtinClassification.all (fun (key, category) =>
      category.implemented == (stateVariables ++ clientVariables).any (fun entry => bytes entry.1 == bytes key)) = true := by
  decide +kernel

theorem builtin_outside (ctx : Context) (st : State) (scope : Scope) (name : String) (reason : BuiltinClass)
    (classified : (name, reason) ∈ builtinClassification) (outside : reason.implemented = false)
    (fallback : fallbackBuiltin ctx scope (bytes name) = none) :
    builtin ctx st scope (bytes name) = some (.outside .observation) := by
  have member : name ∈ builtinNames := by
    rw [← builtinClassification_complete.1]
    exact List.mem_map.mpr ⟨_, classified, rfl⟩
  have checked := beq_iff_eq.mp (List.all_eq_true.mp builtinClassification_callbacks _ classified)
  rw [outside] at checked
  have absent : (stateVariables ++ clientVariables).find? (fun e => bytes e.1 == bytes name) = none := by
    apply List.find?_eq_none.mpr
    intro entry em equal
    have occurs : ((stateVariables ++ clientVariables).any (fun e => bytes e.1 == bytes name)) = true :=
      List.any_eq_true.mpr ⟨entry, em, equal⟩
    rw [occurs] at checked
    contradiction
  have hit : builtinNames.any (fun key => bytes key == bytes name) = true :=
    List.any_eq_true.mpr ⟨name, member, by simp⟩
  simp [builtin, absent, fallback, hit]

theorem builtin_fallback (ctx : Context) (st : State) (scope : Scope) (name : Bytes)
    (absent : (stateVariables ++ clientVariables).find? (fun entry => bytes entry.1 == name) = none)
    {value : Format.Value} (fallback : fallbackBuiltin ctx scope name = some value) :
    builtin ctx st scope name = some value := by
  simp [builtin, absent, fallback]

def Observable : Format.Value → Prop
  | .outside _ => False
  | _ => True

def SamePrintedNames (names : List Bytes) : Prop :=
  (names.map Format.cString).all (· == (names.map Format.cString).headD []) = true

theorem unorderedNameList_observable (names : List Bytes) (same : SamePrintedNames names) :
    Observable (unorderedNameList names) := by
  unfold SamePrintedNames at same
  rw [unorderedNameList, ite_eq_left same]
  unfold nameList
  dsimp only
  split <;> trivial

structure BuiltinObservations (ctx : Context) (st : State) (scope : Scope) : Prop where
  current : ∀ s, scope.session = some s → (linkAt s s.current).isSome = true
  activeClientsExist : ∀ s l, scope.link = some (s, l) → (activeClients st l.window).isSome = true
  activeSessionNames : ∀ s l, scope.link = some (s, l) →
    SamePrintedNames ((linkedRows st l.window).filterMap fun (s, row) =>
      if row.index == s.current then some s.name else none)
  linkedSessionNames : ∀ s l, scope.link = some (s, l) →
    SamePrintedNames ((linkedRows st l.window).map (fun (s, _) => s.name))
  manual : ∀ w, scope.window = some w → optionNumber ctx st (.window w.id) "window-size" = 2 →
    ∃ width height, w.layout.manual = some (width, height) ∧
      width ≠ 1 ∧ width ≠ 10000 ∧ height ≠ 1 ∧ height ≠ 10000
  sessionPath : ∀ s, scope.session = some s → s.cwd ≠ [47]
  panePath : ∀ w p, scope.pane = some (w, p) → p.startPath ≠ [47]
  paneGeometry : ∀ w p, scope.pane = some (w, p) → (paneRect ctx st w p).isSome = true
  savedPaneGeometry : ∀ w p, scope.pane = some (w, p) → (unzoomedPaneRect ctx st w p).isSome = true
  scrollbar : ∀ w p, scope.pane = some (w, p) →
    optionNumber ctx st (.window w.id) "pane-scrollbars" ≠ 2
  control : ∀ c, scope.client = some c → c.control = true

structure BuiltinObservationsFor (ctx : Context) (st : State) (scope : Scope) (name : String) : Prop where
  current : ∀ s, scope.session = some s → name ∈ ["active_window_index", "session_stack"] →
    (linkAt s s.current).isSome = true
  last : ∀ s, scope.session = some s → name = "last_window_index" → s.links.getLast?.isSome = true
  activeClientsExist : ∀ s l, scope.link = some (s, l) →
    name ∈ ["window_active_clients", "window_active_clients_list"] →
    (activeClients st l.window).isSome = true
  activeSessionNames : ∀ s l, scope.link = some (s, l) → name = "window_active_sessions_list" →
    SamePrintedNames ((linkedRows st l.window).filterMap fun (s, row) =>
      if row.index == s.current then some s.name else none)
  linkedSessionNames : ∀ s l, scope.link = some (s, l) → name = "window_linked_sessions_list" →
    SamePrintedNames ((linkedRows st l.window).map (fun (s, _) => s.name))
  manual : ∀ (vertical : Bool) w, scope.window = some w →
    name = (if vertical then "window_manual_height" else "window_manual_width") →
    optionNumber ctx st (.window w.id) "window-size" = 2 →
    ∃ width height, w.layout.manual = some (width, height) ∧
      let size := if vertical then height else width
      size ≠ 1 ∧ size ≠ 10000
  sessionPath : ∀ s, scope.session = some s → name = "session_path" → s.cwd ≠ [47]
  panePath : ∀ w p, scope.pane = some (w, p) →
    (name = "pane_start_path" ∨ name = "pane_current_path" ∧ (p.pid == 0 || p.dead) = false) →
    p.startPath ≠ [47]
  paneGeometry : ∀ w p, scope.pane = some (w, p) →
    name ∈ ["pane_at_bottom", "pane_at_left", "pane_at_right", "pane_at_top",
      "pane_bottom", "pane_height", "pane_left", "pane_right", "pane_top", "pane_width", "pane_x", "pane_y"] →
    (paneRect ctx st w p).isSome = true
  savedPaneGeometry : ∀ w p, scope.pane = some (w, p) →
    name ∈ ["pane_unzoomed_height", "pane_unzoomed_width"] →
    (unzoomedPaneRect ctx st w p).isSome = true
  scrollbar : ∀ w p, scope.pane = some (w, p) →
    name ∈ ["pane_at_left", "pane_at_right", "pane_left", "pane_right", "pane_unzoomed_width", "pane_width", "pane_x"] →
    optionNumber ctx st (.window w.id) "pane-scrollbars" ≠ 2
  control : ∀ c, scope.client = some c → name = "client_height" →
    (c.control || (c.session.isNone && c.tty.isEmpty)) = true

theorem BuiltinObservations.forKey {ctx : Context} {st : State} {scope : Scope}
    (ready : BuiltinObservations ctx st scope) (name : String) : BuiltinObservationsFor ctx st scope name := by
  refine ⟨fun s hs _ => ready.current s hs, ?_,
    fun s l hl _ => ready.activeClientsExist s l hl, fun s l hl _ => ready.activeSessionNames s l hl,
    fun s l hl _ => ready.linkedSessionNames s l hl, ?_,
    fun s hs _ => ready.sessionPath s hs, fun w p hp _ => ready.panePath w p hp,
    fun w p hp _ => ready.paneGeometry w p hp, fun w p hp _ => ready.savedPaneGeometry w p hp,
    fun w p hp _ => ready.scrollbar w p hp, fun c hc _ => by simp [ready.control c hc]⟩
  · intro s hs _
    have current := ready.current s hs
    cases h : s.links with
    | nil => simp [linkAt, h] at current
    | cons head rest => simp [h, List.getLast?_cons]
  · intro vertical w hw _ enabled
    obtain ⟨width, height, stored, wa, wb, ha, hb⟩ := ready.manual w hw enabled
    cases vertical
    · exact ⟨width, height, stored, wa, wb⟩
    · exact ⟨width, height, stored, ha, hb⟩

theorem BuiltinObservationsFor.paneId (ctx : Context) (st : State) (scope : Scope) :
    BuiltinObservationsFor ctx st scope "pane_id" := by
  constructor <;> intros <;> try (solve | simp_all)
  rename_i vertical _ _ _ _
  cases vertical <;> simp_all

theorem fromObject_observable {α : Type} (object : Option α) (render : α → Format.Value)
    (defined : ∀ a, object = some a → Observable (render a)) :
    Observable (fromObject object render) := by
  cases object with
  | none => trivial
  | some a => exact defined a rfl

theorem text_observable (value : Option Bytes) : Observable (text value) := by
  cases value <;> trivial

theorem nameList_observable (names : List Bytes) : Observable (nameList names) := by
  unfold nameList
  dsimp only
  split <;> trivial

private theorem paneFormatRect_present (ctx : Context) (st : State) (w : Window) (p : Pane)
    (ready : (paneRect ctx st w p).isSome = true) : (paneFormatRect ctx st w p).isSome = true := by
  unfold paneFormatRect
  cases keptRect st w p with
  | some _ => rfl
  | none =>
    try dsimp only [Option.orElse]
    split
    · exact ready
    · try dsimp only
      split
      · rfl
      · exact ready

theorem withPaneRect_observable (ctx : Context) (st : State) (w : Window) (p : Pane)
    (render : Rect → Format.Value)
    (ready : (paneRect ctx st w p).isSome = true) (output : ∀ r, Observable (render r)) :
    Observable (withPaneRect ctx st w p render) := by
  unfold withPaneRect
  have present := paneFormatRect_present ctx st w p ready
  cases h : paneFormatRect ctx st w p with
  | none => simp [h] at present
  | some rect => exact output rect

theorem withPaneWidth_observable (ctx : Context) (st : State) (w : Window) (p : Pane)
    (render : Rect → Format.Value)
    (ready : (paneRect ctx st w p).isSome = true)
    (bars : optionNumber ctx st (.window w.id) "pane-scrollbars" ≠ 2)
    (output : ∀ r, Observable (render r)) :
    Observable (withPaneWidth ctx st w p render) := by
  obtain ⟨rect, found⟩ := Option.isSome_iff_exists.mp (paneFormatRect_present ctx st w p ready)
  unfold withPaneWidth paneSizeRect
  split
  · rw [found]
    simpa using output rect
  · rw [found]
    simpa [ScrollbarGeometry.project, bars] using output rect

theorem callbacks_observable (ctx : Context) (st : State) (scope : Scope)
    (entry : String × Variable) (ready : BuiltinObservationsFor ctx st scope entry.1)
    (registered : entry ∈ stateVariables ++ clientVariables) :
    Observable (entry.2 ctx st scope) := by
  simp only [stateVariables, List.mem_append, List.mem_map] at registered
  rcases registered with (((((base | ses) | link) | win) | pane) | client)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at base
    rcases base with rfl | rfl | rfl | rfl | rfl <;> trivial
  · obtain ⟨callback, member, rfl⟩ := ses
    apply fromObject_observable
    intro s hs
    simp only [sessionVariables, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
    · simp [ready.current s hs (by decide), Observable, number]
    · exact fromObject_observable _ _ (fun _ _ => trivial)
    · exact nameList_observable _
    · exact text_observable _
    · exact fromObject_observable _ _ (fun _ _ => trivial)
    · exact fromObject_observable _ _ (fun _ _ => nameList_observable _)
    · exact fromObject_observable _ _ (fun _ _ => nameList_observable _)
    · exact fromObject_observable _ _ (fun _ _ => trivial)
    · exact fromObject_observable _ _ (fun _ _ => trivial)
    · simp [recordedPath, ready.sessionPath s hs rfl, Observable]
    · have hit := ready.current s hs (by decide)
      cases h : linkAt s s.current <;> simp_all [Observable]
  · obtain ⟨callback, member, rfl⟩ := link
    apply fromObject_observable
    rintro ⟨s, l⟩ hl
    simp only [linkVariables, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
    · have observed := ready.activeClientsExist s l hl (by decide)
      cases h : activeClients st l.window <;> simp_all [Observable, number]
    · have observed := ready.activeClientsExist s l hl (by decide)
      cases h : activeClients st l.window <;> simp_all [nameList_observable]
    · exact unorderedNameList_observable _ (ready.activeSessionNames s l hl rfl)
    · exact unorderedNameList_observable _ (ready.linkedSessionNames s l hl rfl)
  · obtain ⟨callback, member, rfl⟩ := win
    apply fromObject_observable
    intro w hw
    have layout (root : Cell) : Observable (renderWindowRoot ctx st scope w root) := by
      unfold renderWindowRoot
      split
      · trivial
      · exact text_observable _
    have mixed (l : Floating.Layout) (visible : Bool) :
        Observable (renderFloatingWindow ctx st scope w l visible) := by
      unfold renderFloatingWindow
      split
      · trivial
      · exact text_observable _
    have saved : Observable (windowLayout ctx st scope w) := by
      cases h : w.floating with
      | none => simpa [windowLayout, h] using layout w.layout.root
      | some l => simpa [windowLayout, h] using mixed l false
    have visible : Observable (windowVisibleLayout ctx st scope w) := by
      cases h : w.floating with
      | none => simpa [windowVisibleLayout, h] using layout (visibleRoot w)
      | some l => simpa [windowVisibleLayout, h] using mixed l true
    have size (vertical : Bool)
        (key : callback.1 = (if vertical then "window_manual_height" else "window_manual_width")) :
        Observable (manualSize ctx st w vertical) := by
      unfold manualSize
      by_cases enabled : optionNumber ctx st (.window w.id) "window-size" = 2
      · obtain ⟨width, height, stored, lo, hi⟩ := ready.manual vertical w hw key enabled
        cases vertical <;> simp_all [Observable, number]
      · simp [enabled, Observable]
    simp only [windowVariables, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst callback <;> first | trivial | exact saved | exact visible | exact size _ rfl | exact text_observable _
  · obtain ⟨callback, member, rfl⟩ := pane
    apply fromObject_observable
    rintro ⟨w, p⟩ hp
    simp only [paneVariables, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> try (first | trivial |
      (apply withPaneRect_observable _ _ _ _ _ (ready.paneGeometry w p hp (by decide)); intro; trivial) |
      (apply withPaneWidth_observable _ _ _ _ _
        (ready.paneGeometry w p hp (by decide)) (ready.scrollbar w p hp (by decide)); intro; trivial) |
      exact fromObject_observable _ _ (fun _ _ => trivial))
    · change Observable (if p.pid == 0 || p.dead then .missing else recordedPath p.startPath)
      by_cases dead : (p.pid == 0 || p.dead) = true
      · simp [dead, Observable]
      · have path := ready.panePath w p hp (.inr ⟨rfl, Bool.eq_false_iff.mpr dead⟩)
        simp [dead, recordedPath, path, Observable]
    · simp [recordedPath, ready.panePath w p hp (.inl rfl), Observable]
    · change Observable (((unzoomedPaneRect ctx st w p).map (fun r => number r.h)).getD
        (.outside .observation))
      obtain ⟨saved, savedRect⟩ := Option.isSome_iff_exists.mp (ready.savedPaneGeometry w p hp (by decide))
      rw [savedRect]
      trivial
    · change Observable ((((unzoomedPaneRect ctx st w p).bind (ScrollbarGeometry.project ctx st w p)).map
        (fun r => number r.w)).getD (.outside .observation))
      obtain ⟨saved, savedRect⟩ := Option.isSome_iff_exists.mp (ready.savedPaneGeometry w p hp (by decide))
      simp [savedRect, ScrollbarGeometry.project, ready.scrollbar w p hp (by decide), Observable, number]
  · simp only [clientVariables, List.mem_cons, List.not_mem_nil, or_false] at client
    rcases client with rfl | rfl | rfl | rfl | rfl
    · exact fromObject_observable _ _ (fun _ _ => trivial)
    · apply fromObject_observable
      intro c hc
      simp [ready.control c hc rfl, Observable]
    · exact fromObject_observable _ _ (fun _ _ => trivial)
    · exact fromObject_observable _ _ (fun _ _ => text_observable _)
    · exact fromObject_observable _ _ (fun _ _ => fromObject_observable _ _ (fun _ _ => trivial))

inductive BuiltinSubject where
  | global | session | link | window | pane | client | clientAndSession
deriving DecidableEq

def builtinSubject (name : String) : BuiltinSubject :=
  if sessionVariables.any (fun e => e.1 == name) then .session
  else if linkVariables.any (fun e => e.1 == name) then .link
  else if windowVariables.any (fun e => e.1 == name) then .window
  else if paneVariables.any (fun e => e.1 == name) then .pane
  else if name == "session_active" then .clientAndSession
  else if clientVariables.any (fun e => e.1 == name) then .client
  else .global

def builtinScopePresent (scope : Scope) (name : String) : Bool :=
  match builtinSubject name with
  | .global => true
  | .session => scope.session.isSome
  | .link => scope.link.isSome
  | .window => scope.window.isSome
  | .pane => scope.pane.isSome
  | .client => scope.client.isSome
  | .clientAndSession => scope.client.isSome && scope.session.isSome

theorem builtinSubjects_checked :
    (sessionVariables.map Prod.fst).all (fun name => decide (builtinSubject name = .session)) = true ∧
    (linkVariables.map Prod.fst).all (fun name => decide (builtinSubject name = .link)) = true ∧
    (windowVariables.map Prod.fst).all (fun name => decide (builtinSubject name = .window)) = true ∧
    (paneVariables.map Prod.fst).all (fun name => decide (builtinSubject name = .pane)) = true := by
  decide +kernel

def noPrintedNames (names : List Bytes) : Bool :=
  names.all (fun name => (Format.cString name).isEmpty)

def builtinScopedMissing (ctx : Context) (st : State) (scope : Scope) (name : String) : Bool :=
  let modernLayout := !(scope.creator.any (fun c => c.control && !ctx.newLayouts c))
  match name with
  | "client_height" => scope.client.isSome
  | "client_session" => scope.client.any fun c => (c.session.bind (sessionById st)).isNone
  | "pane_current_path" => scope.pane.any fun (_, p) => p.pid == 0 || p.dead
  | "pane_index" => scope.pane.any fun (w, p) => (panePosition ctx st w p).isNone
  | "session_attached_list" => scope.session.any fun s =>
      noPrintedNames ((st.clients.filter (·.session == some s.id)).map Client.name)
  | "session_group" | "session_group_attached" | "session_group_many_attached" | "session_group_size" =>
      scope.session.any (·.group.isNone)
  | "session_group_attached_list" => scope.session.any fun s =>
      s.group.elim true fun g => noPrintedNames (st.clients.filterMap fun c =>
        if c.session.any (fun sid => Groups.groupOf st sid == some g) then some c.name else none)
  | "session_group_list" => scope.session.any fun s =>
      s.group.elim true fun g => noPrintedNames ((Groups.members st g).map Session.name)
  | "window_active_clients_list" => scope.link.any fun (_, l) =>
      (activeClients st l.window).any fun cs => noPrintedNames (cs.map Client.name)
  | "window_active_sessions_list" => scope.link.any fun (_, l) =>
      noPrintedNames ((linkedRows st l.window).filterMap fun (s, row) =>
        if row.index == s.current then some s.name else none)
  | "window_layout" => modernLayout && scope.window.any fun w =>
      (w.floating.elim (windowRootJson ctx st w w.layout.root)
        (fun l => floatingWindowJson ctx st w l false)).isNone
  | "window_linked_sessions_list" => scope.link.any fun (_, l) =>
      noPrintedNames ((linkedRows st l.window).map (fun (s, _) => s.name))
  | "window_modal_pane" => scope.window.any fun w => (w.floating.bind (·.modal)).isNone
  | "window_visible_layout" => modernLayout && scope.window.any fun w =>
      (w.floating.elim (windowRootJson ctx st w (visibleRoot w))
        (fun l => floatingWindowJson ctx st w l true)).isNone
  | _ => false

theorem noPrintedNames_fold (names : List Bytes) (acc : Bytes) :
    ((names.foldl (fun acc name =>
      if acc.isEmpty then Format.cString name else acc ++ 44 :: Format.cString name) acc).isEmpty) =
      (acc.isEmpty && noPrintedNames names) := by
  induction names generalizing acc with
  | nil => simp [noPrintedNames]
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, noPrintedNames, List.all_cons]
    cases acc <;> simp [List.isEmpty]

theorem nameList_missing (names : List Bytes) :
    nameList names = .missing ↔ noPrintedNames names = true := by
  unfold nameList
  dsimp only
  rw [noPrintedNames_fold]
  split <;> simp_all

theorem noPrintedNames_cString (names : List Bytes) :
    noPrintedNames (names.map Format.cString) = noPrintedNames names := by
  have idem (input : Bytes) : Format.cString (Format.cString input) = Format.cString input := by
    induction input with
    | nil => rfl
    | cons x xs ih =>
      by_cases zero : x = 0
      · subst x; rfl
      · simpa [Format.cString, zero] using congrArg (x :: ·) ih
  simp [noPrintedNames, List.all_map, Function.comp_def, idem]

theorem unorderedNameList_missing (names : List Bytes) (same : SamePrintedNames names) :
    unorderedNameList names = .missing ↔ noPrintedNames names = true := by
  unfold SamePrintedNames at same
  rw [unorderedNameList, ite_eq_left same, nameList_missing, noPrintedNames_cString]

theorem text_missing (value : Option Bytes) :
    text value = .missing ↔ value.isNone = true := by
  cases value <;> simp [text]

theorem windowRendering_missing (ctx : Context) (st : State) (scope : Scope)
    (w : Window) (root : Cell) (visible : Bool) :
    (w.floating.elim (renderWindowRoot ctx st scope w root)
      (fun l => renderFloatingWindow ctx st scope w l visible)) = .missing ↔
      (!(scope.creator.any (fun c => c.control && !ctx.newLayouts c)) &&
        (w.floating.elim (windowRootJson ctx st w root)
          (fun l => floatingWindowJson ctx st w l visible)).isNone) = true := by
  cases hf : w.floating <;> simp only [Option.elim, renderWindowRoot, renderFloatingWindow] <;>
    by_cases classic : (scope.creator.any (fun c => c.control && !ctx.newLayouts c)) = true <;>
    simp [classic, text_missing, windowRootJsonBytes_eq, floatingWindowJsonBytes_eq]

set_option maxHeartbeats 8000000 in
theorem sessionCallbacks_missing (ctx : Context) (st : State) (scope : Scope)
    (entry : String × (State → Session → Format.Value))
    (ready : BuiltinObservationsFor ctx st scope entry.1) (member : entry ∈ sessionVariables) :
    (sessionVariable entry).2 ctx st scope = .missing ↔
      (!builtinScopePresent scope entry.1 || builtinScopedMissing ctx st scope entry.1) = true := by
  have subject := of_decide_eq_true (List.all_eq_true.mp builtinSubjects_checked.1 _ (List.mem_map_of_mem member))
  simp only [builtinScopePresent, subject]
  obtain ⟨client, creator, session, link, window, pane, kind, names⟩ := scope
  simp only [sessionVariables, List.mem_cons, List.not_mem_nil, or_false] at member
  cases session with
  | none =>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | some s =>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try (change Format.Value.text _ = .missing ↔ false = true; simp)
    · change (if (linkAt s s.current).isSome then number s.current else .outside .observation) = .missing ↔ false = true
      simp [ready.current s rfl (by decide), number]
    · change fromObject s.links.getLast? _ = .missing ↔ false = true
      obtain ⟨last, hit⟩ := Option.isSome_iff_exists.mp (ready.last s rfl rfl)
      simp [hit, fromObject, number]
    · exact nameList_missing _
    · exact text_missing _
    · change fromObject s.group _ = .missing ↔ s.group.isNone = true
      cases s.group <;> simp [fromObject, number]
    · change fromObject s.group _ = .missing ↔ (s.group.elim true _) = true
      cases s.group <;> simp [fromObject, nameList_missing]
    · change fromObject s.group _ = .missing ↔ (s.group.elim true _) = true
      cases s.group <;> simp [fromObject, nameList_missing]
    · change fromObject s.group _ = .missing ↔ s.group.isNone = true
      cases s.group <;> simp [fromObject, bool]
    · change fromObject s.group _ = .missing ↔ s.group.isNone = true
      cases s.group <;> simp [fromObject, number]
    · change recordedPath s.cwd = .missing ↔ false = true
      unfold recordedPath; split <;> simp
    · change (if (linkAt s s.current).isNone then Format.Value.outside .observation else .text _) = .missing ↔ false = true
      cases linkAt s s.current <;> simp

set_option maxHeartbeats 8000000 in
theorem linkCallbacks_missing (ctx : Context) (st : State) (scope : Scope)
    (entry : String × (State → Session → Winlink → Format.Value))
    (ready : BuiltinObservationsFor ctx st scope entry.1) (member : entry ∈ linkVariables) :
    (linkVariable entry).2 ctx st scope = .missing ↔
      (!builtinScopePresent scope entry.1 || builtinScopedMissing ctx st scope entry.1) = true := by
  have subject := of_decide_eq_true (List.all_eq_true.mp builtinSubjects_checked.2.1 _ (List.mem_map_of_mem member))
  simp only [builtinScopePresent, subject]
  obtain ⟨client, creator, session, link, window, pane, kind, names⟩ := scope
  cases link with
  | none => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | some row =>
    obtain ⟨s, l⟩ := row
    simp only [linkVariables, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try (change Format.Value.text _ = .missing ↔ false = true; simp)
    · change ((activeClients st l.window).map (fun cs => number cs.length)).getD (.outside .observation) =
        .missing ↔ false = true
      cases activeClients st l.window <;> simp [number]
    · change ((activeClients st l.window).map (fun cs => nameList (cs.map Client.name))).getD
        (.outside .observation) = .missing ↔
        ((activeClients st l.window).any fun cs => noPrintedNames (cs.map Client.name)) = true
      cases activeClients st l.window <;> simp [nameList_missing]
    · exact unorderedNameList_missing _ (ready.activeSessionNames s l rfl rfl)
    · exact unorderedNameList_missing _ (ready.linkedSessionNames s l rfl rfl)

set_option maxHeartbeats 8000000 in
theorem windowCallbacks_missing (ctx : Context) (st : State) (scope : Scope)
    (entry : String × (Context → State → Scope → Window → Format.Value)) (member : entry ∈ windowVariables) :
    (windowVariable entry).2 ctx st scope = .missing ↔
      (!builtinScopePresent scope entry.1 || builtinScopedMissing ctx st scope entry.1) = true := by
  have subject := of_decide_eq_true (List.all_eq_true.mp builtinSubjects_checked.2.2.1 _ (List.mem_map_of_mem member))
  simp only [builtinScopePresent, subject]
  obtain ⟨client, creator, session, link, window, pane, kind, names⟩ := scope
  cases window with
  | none => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | some w =>
    simp only [windowVariables, List.mem_cons, List.not_mem_nil, or_false] at member
    have size (vertical : Bool) :
        manualSize ctx st w vertical = .missing ↔ false = true := by
      unfold manualSize
      split
      · simp
      · dsimp only
        split
        · simp
        · split <;> simp [number]
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try (first | (change Format.Value.text _ = .missing ↔ false = true; simp) |
        exact windowRendering_missing _ _ _ _ _ _ | exact size _)
    change text (((w.floating.bind (·.modal)).map (objectId 37))) = .missing ↔
      (w.floating.bind (·.modal)).isNone = true
    rw [text_missing, Option.isNone_map]

set_option maxHeartbeats 8000000 in
theorem paneCallbacks_missing (ctx : Context) (st : State) (scope : Scope)
    (entry : String × (Context → State → Window → Pane → Format.Value)) (member : entry ∈ paneVariables) :
    (paneVariable entry).2 ctx st scope = .missing ↔
      (!builtinScopePresent scope entry.1 || builtinScopedMissing ctx st scope entry.1) = true := by
  have subject := of_decide_eq_true (List.all_eq_true.mp builtinSubjects_checked.2.2.2 _ (List.mem_map_of_mem member))
  simp only [builtinScopePresent, subject]
  obtain ⟨client, creator, session, link, window, pane, kind, names⟩ := scope
  cases pane with
  | none => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | some pair =>
    obtain ⟨w, p⟩ := pair
    have withRect (render : Rect → Bytes) :
        withPaneRect ctx st w p (fun r => .text (render r)) = .missing ↔ false = true := by
      unfold withPaneRect
      cases paneFormatRect ctx st w p <;> simp
    have withWidth (render : Rect → Bytes) :
        withPaneWidth ctx st w p (fun r => .text (render r)) = .missing ↔ false = true := by
      unfold withPaneWidth
      cases paneSizeRect ctx st w p <;> simp
    simp only [paneVariables, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      try (first | (change Format.Value.text _ = .missing ↔ false = true; simp) |
        exact withRect _ | exact withWidth _)
    · change (if p.pid == 0 || p.dead then .missing else recordedPath p.startPath) = .missing ↔
        (p.pid == 0 || p.dead) = true
      unfold recordedPath
      split
      · simp_all
      · split <;> simp_all
    · change fromObject (panePosition ctx st w p) number = .missing ↔ (panePosition ctx st w p).isNone = true
      cases panePosition ctx st w p <;> simp [fromObject, number]
    · change recordedPath p.startPath = .missing ↔ false = true
      unfold recordedPath; split <;> simp
    · change ((unzoomedPaneRect ctx st w p).map (fun r => number r.h)).getD (.outside .observation) =
        .missing ↔ false = true
      cases unzoomedPaneRect ctx st w p <;> simp [number]
    · change (((unzoomedPaneRect ctx st w p).bind (ScrollbarGeometry.project ctx st w p)).map
        (fun r => number r.w)).getD (.outside .observation) =
        .missing ↔ false = true
      cases (unzoomedPaneRect ctx st w p).bind (ScrollbarGeometry.project ctx st w p) <;> simp [number]

theorem clientCallbacks_missing (ctx : Context) (st : State) (scope : Scope)
    (entry : String × Variable) (ready : BuiltinObservationsFor ctx st scope entry.1)
    (member : entry ∈ clientVariables) :
    entry.2 ctx st scope = .missing ↔
      (!builtinScopePresent scope entry.1 || builtinScopedMissing ctx st scope entry.1) = true := by
  simp only [clientVariables, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · change fromObject scope.client _ = .missing ↔ (!scope.client.isSome || false) = true
    cases scope.client <;> simp [fromObject, bool]
  · change controlClient scope _ = .missing ↔ (!scope.client.isSome || scope.client.isSome) = true
    cases hc : scope.client with
    | none => simp [controlClient, fromObject, hc]
    | some c =>
      simp only [controlClient, hc, fromObject, Option.map_some, Option.getD_some,
        ready.control c hc rfl, ite_true]
      simp
  · change fromObject scope.client _ = .missing ↔ (!scope.client.isSome || false) = true
    cases scope.client <;> simp [fromObject, number]
  · change fromObject scope.client _ = .missing ↔ (!scope.client.isSome || scope.client.any _) = true
    cases scope.client <;> simp [fromObject, text_missing]
  · change fromObject scope.client _ = .missing ↔ (!(scope.client.isSome && scope.session.isSome) || false) = true
    cases scope.client <;> cases scope.session <;> simp [fromObject, bool]

theorem callbacks_missing (ctx : Context) (st : State) (scope : Scope)
    (entry : String × Variable) (ready : BuiltinObservationsFor ctx st scope entry.1)
    (registered : entry ∈ stateVariables ++ clientVariables) :
    entry.2 ctx st scope = .missing ↔
      (!builtinScopePresent scope entry.1 || builtinScopedMissing ctx st scope entry.1) = true := by
  simp only [stateVariables, List.mem_append, List.mem_map] at registered
  rcases registered with (((((base | ses) | link) | win) | pane) | client)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at base
    rcases base with rfl | rfl | rfl | rfl | rfl <;>
      (change Format.Value.text _ = .missing ↔ false = true; simp)
  · obtain ⟨row, member, rfl⟩ := ses
    exact sessionCallbacks_missing ctx st scope row ready member
  · obtain ⟨row, member, rfl⟩ := link
    exact linkCallbacks_missing ctx st scope row ready member
  · obtain ⟨row, member, rfl⟩ := win
    exact windowCallbacks_missing ctx st scope row member
  · obtain ⟨row, member, rfl⟩ := pane
    exact paneCallbacks_missing ctx st scope row member
  · exact clientCallbacks_missing ctx st scope entry ready client

theorem builtin_defined (ctx : Context) (st : State) (scope : Scope) (name : String) (category : BuiltinClass)
    (classified : (name, category) ∈ builtinClassification) (supported : category.implemented = true)
    (ready : BuiltinObservationsFor ctx st scope name) :
    ∃ value, builtin ctx st scope (bytes name) = some value ∧ Observable value ∧
      (value = .missing ↔ (!builtinScopePresent scope name || builtinScopedMissing ctx st scope name) = true) := by
  have checked := beq_iff_eq.mp (List.all_eq_true.mp builtinClassification_callbacks _ classified)
  rw [supported] at checked
  obtain ⟨entry, mem, eq⟩ := List.any_eq_true.mp checked.symm
  have hit : ((stateVariables ++ clientVariables).find? (fun e => bytes e.1 == bytes name)).isSome = true := by
    cases h : (stateVariables ++ clientVariables).find? (fun e => bytes e.1 == bytes name) with
    | some _ => rfl
    | none =>
      exact (List.find?_eq_none.mp h entry mem eq).elim
  unfold builtin
  cases h : (stateVariables ++ clientVariables).find? (fun e => bytes e.1 == bytes name) with
  | none => simp [h] at hit
  | some found =>
    have registered := List.mem_of_find?_eq_some h
    have keyMatch : (bytes found.1 == bytes name) = true :=
      List.find?_some (p := fun e : String × Variable => bytes e.1 == bytes name) h
    have key := (Exec.bytes_eq_iff found.1 name).mp (beq_iff_eq.mp keyMatch)
    have observed : BuiltinObservationsFor ctx st scope found.1 := key.symm ▸ ready
    refine ⟨_, rfl, callbacks_observable ctx st scope found observed registered, ?_⟩
    simpa only [key] using callbacks_missing ctx st scope found observed registered

def executableBuiltin (ctx : Context) (st : State) (scope : Scope) (key : Bytes) : Option Format.Value :=
  match Clients.clientVariables.find? (fun row => bytes row.1 == key) with
  | some (_, callback) => some (callback ctx st scope)
  | none => builtin ctx st scope key

theorem executableBuiltin_lookup (ctx : Context) (st : State) (scope : Scope)
    (mode : Format.LookupMode) (locals : Format.Locals) (key : Bytes) (value : Format.Value)
    (found : executableBuiltin ctx st scope key = some value) :
    (Exec.formatEngine ctx st).lookup scope mode locals key =
      (optionValue ctx st scope key).elim value Format.Value.text := by
  cases option : optionValue ctx st scope key with
  | some output => simp [Exec.formatEngine, option]
  | none =>
    unfold executableBuiltin at found
    cases callback : Clients.clientVariables.find? (fun row => bytes row.1 == key) with
    | none =>
      simp only [callback] at found
      simp [Exec.formatEngine, option, callback, given, lookup, found]
    | some pair =>
      obtain ⟨name, get⟩ := pair
      have evaluated : get ctx st scope = value := Option.some.inj (by simpa only [callback] using found)
      simp [Exec.formatEngine, option, callback, evaluated]

theorem executable_pane_id (ctx : Context) (st : State) (scope : Scope)
    (mode : Format.LookupMode) (locals : Format.Locals) :
    (Exec.formatEngine ctx st).lookup scope mode locals (bytes "pane_id") =
      (optionValue ctx st scope (bytes "pane_id")).elim
        (fromObject scope.pane fun (_, pane) => .text (objectId 37 pane.id)) Format.Value.text := by
  apply executableBuiltin_lookup
  have outside : (Clients.clientVariables.find? (fun row => bytes row.1 == bytes "pane_id")) = none :=
    Option.isNone_iff_eq_none.mp (by decide +kernel)
  have index : (stateVariables ++ clientVariables).findIdx?
      (fun row => bytes row.1 == bytes "pane_id") = some 73 := by decide +kernel
  simp only [executableBuiltin, outside, builtin, List.find?_eq_bind_findIdx?_getElem?, index]
  rfl

theorem executable_client_name (ctx : Context) (st : State) (scope : Scope)
    (mode : Format.LookupMode) (locals : Format.Locals) :
    (Exec.formatEngine ctx st).lookup scope mode locals (bytes "client_name") =
      (optionValue ctx st scope (bytes "client_name")).elim
        (fromObject scope.client fun client => .text client.name) Format.Value.text := by
  apply executableBuiltin_lookup
  have index : Clients.clientVariables.findIdx? (fun row => bytes row.1 == bytes "client_name") = some 0 := by
    decide +kernel
  simp only [executableBuiltin, List.find?_eq_bind_findIdx?_getElem?, index]
  rfl

theorem executable_window_modal_pane (ctx : Context) (st : State) (scope : Scope)
    (mode : Format.LookupMode) (locals : Format.Locals) :
    (Exec.formatEngine ctx st).lookup scope mode locals (bytes "window_modal_pane") =
      (optionValue ctx st scope (bytes "window_modal_pane")).elim
        (fromObject scope.window fun w => text ((w.floating.bind (·.modal)).map (objectId 37)))
        Format.Value.text := by
  apply executableBuiltin_lookup
  have outside : (Clients.clientVariables.find? (fun row => bytes row.1 == bytes "window_modal_pane")) = none :=
    Option.isNone_iff_eq_none.mp (by decide +kernel)
  have index : (stateVariables ++ clientVariables).findIdx?
      (fun row => bytes row.1 == bytes "window_modal_pane") = some 54 := by decide +kernel
  simp only [executableBuiltin, outside, builtin, List.find?_eq_bind_findIdx?_getElem?, index]
  rfl

end Tmuxspec.Server.Formats
