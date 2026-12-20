import Tmuxspec.Pin
import Tmuxspec.Server.FormatsLoops

namespace Tmuxspec.Server.Formats

open Tmuxspec.Parse (bytes)

def builtinNames : List String :=
  [ "active_window_index", "alternate_on", "alternate_saved_x",
  "alternate_saved_y", "bracket_paste_flag", "buffer_created",
  "buffer_full", "buffer_mode_format", "buffer_name",
  "buffer_sample", "buffer_size", "client_activity",
  "client_cell_height", "client_cell_width", "client_colours",
  "client_control_mode", "client_created", "client_discarded",
  "client_flags", "client_height", "client_key_table",
  "client_last_session", "client_mode_format", "client_name",
  "client_pid", "client_prefix", "client_readonly",
  "client_session", "client_termfeatures", "client_termname",
  "client_termtype", "client_theme", "client_tty",
  "client_uid", "client_user", "client_utf8",
  "client_width", "client_written", "config_files",
  "cursor_blinking", "cursor_character", "cursor_colour",
  "cursor_flag", "cursor_shape", "cursor_very_visible",
  "cursor_x", "cursor_y", "history_added",
  "history_all_bytes", "history_bytes", "history_collected",
  "history_generation", "history_limit", "history_size",
  "host", "host_short", "insert_flag",
  "keypad_cursor_flag", "keypad_flag", "last_window_index",
  "mouse_all_flag", "mouse_any_flag", "mouse_button_flag",
  "mouse_hyperlink", "mouse_line", "mouse_pane",
  "mouse_sgr_flag", "mouse_standard_flag", "mouse_status_line",
  "mouse_status_range", "mouse_utf8_flag", "mouse_word",
  "mouse_x", "mouse_y", "next_session_id",
  "origin_flag", "pane_active", "pane_at_bottom",
  "pane_at_left", "pane_at_right", "pane_at_top",
  "pane_bg", "pane_bottom", "pane_command_duration",
  "pane_command_end_time", "pane_command_running", "pane_command_start_time",
  "pane_command_status", "pane_current_command", "pane_current_path",
  "pane_dead", "pane_dead_signal", "pane_dead_status",
  "pane_dead_time", "pane_fg", "pane_flags",
  "pane_floating_flag", "pane_format", "pane_height",
  "pane_id", "pane_in_mode", "pane_index",
  "pane_input_off", "pane_key_mode", "pane_last",
  "pane_last_output_time", "pane_last_prompt_time", "pane_left",
  "pane_marked", "pane_marked_set", "pane_modal_flag",
  "pane_mode", "pane_output_generation", "pane_path",
  "pane_pb_progress", "pane_pb_state", "pane_pid",
  "pane_pipe", "pane_pipe_pid", "pane_private_modes",
  "pane_right", "pane_search_string", "pane_start_command",
  "pane_start_command_list", "pane_start_path", "pane_synchronized",
  "pane_tabs", "pane_title", "pane_top",
  "pane_tty", "pane_unseen_changes", "pane_unzoomed_height",
  "pane_unzoomed_width", "pane_width", "pane_x",
  "pane_y", "pane_z", "pane_zoomed_flag",
  "pid", "scroll_region_lower", "scroll_region_upper",
  "server_sessions", "session_active", "session_activity",
  "session_activity_flag", "session_alert", "session_alerts",
  "session_attached", "session_attached_list", "session_bell_flag",
  "session_created", "session_format", "session_group",
  "session_group_attached", "session_group_attached_list", "session_group_list",
  "session_group_many_attached", "session_group_size", "session_grouped",
  "session_id", "session_last_attached", "session_many_attached",
  "session_marked", "session_name", "session_path",
  "session_silence_flag", "session_stack", "session_windows",
  "sixel_support", "socket_path", "start_time",
  "synchronized_output_flag", "tree_mode_format", "uid",
  "user", "version", "window_active",
  "window_active_clients", "window_active_clients_list", "window_active_sessions",
  "window_active_sessions_list", "window_activity", "window_activity_flag",
  "window_bell_flag", "window_bigger", "window_cell_height",
  "window_cell_width", "window_end_flag", "window_flags",
  "window_format", "window_height", "window_id",
  "window_index", "window_last_flag", "window_layout",
  "window_linked", "window_linked_sessions", "window_linked_sessions_list",
  "window_manual_height", "window_manual_width", "window_marked_flag",
  "window_modal_pane", "window_name", "window_offset_x",
  "window_offset_y", "window_panes", "window_raw_flags",
  "window_silence_flag", "window_stack_index", "window_start_flag",
  "window_visible_layout", "window_width", "window_zoomed_flag",
  "wrap_flag" ]

def fallbackBuiltin (ctx : Context) (scope : Scope) (name : Bytes) : Option Format.Value :=
  let oneOf := fun keys : List String => keys.any (fun key => bytes key == name)
  if name == bytes "version" then some (.text (bytes tmuxVersion))
  else if oneOf ["mouse_hyperlink", "mouse_line", "mouse_pane", "mouse_status_line",
    "mouse_status_range", "mouse_word", "mouse_x", "mouse_y"] then some .missing
  else if name == bytes "pane_title" then
    match scope.pane with
    | none => some .missing
    | some (_, pane) => if pane.title.isEmpty then none else some (.text pane.title)
  else if name == bytes "pane_start_command_list" then
    some (fromObject scope.pane (fun (_, pane) => paneCommandList pane.startCommand))
  else if scope.pane.isNone && oneOf ["pane_current_command", "pane_dead", "pane_in_mode",
    "pane_mode", "pane_pid", "pane_tty"] then some .missing
  else if scope.session.isNone && oneOf ["session_activity", "session_created", "session_last_attached"]
    then some .missing
  else if scope.window.isNone && name == bytes "window_activity" then some .missing
  else if scope.client.all (fun c => c.control || (c.session.isNone && c.tty.isEmpty)) &&
    oneOf ["client_cell_height", "client_cell_width", "client_colours"] then some .missing
  else (scope.buffer.lookup name).orElse fun _ => ctx.defaultBuffer.lookup name

def builtin (ctx : Context) (st : State) (scope : Scope) (name : Bytes) : Option Format.Value :=
  match (stateVariables ++ clientVariables).find? (fun entry => bytes entry.1 == name) with
  | some (_, evaluate) => some (evaluate ctx st scope)
  | none => (fallbackBuiltin ctx scope name).orElse fun _ =>
    if builtinNames.any (fun key => bytes key == name) then some (.outside .observation) else none

def lookup (ctx : Context) (st : State) (scope : Scope) (mode : Format.LookupMode)
    (locals : Format.Locals) (name : Bytes) : Format.Value :=
  if let some value := optionValue ctx st scope name then .text value
  else if let some value := builtin ctx st scope name then value
  else if let some value := (locals ++ scope.names).lookup name then .text value
  else if mode == .withoutEnvironment then .missing
  else text ((Env.formatLookup ctx.environment (scope.session.map Session.id)
    (Env.CStringBytes.ofBytes name)).map Env.CStringBytes.data)

def given (ctx : Context) (st : State) : Format.Given Scope :=
  { lookup := lookup ctx st
    loopRows := loopRows ctx st
    hasObject := Scope.hasObject
    nameExists := nameExists st
    now := Int.ofNat st.clock
    wallClock := false
    utcTimestamps := ctx.utcTimestamps
    width := ctx.width
    loopError := loopError st }

def expandIn (ctx : Context) (st : State) (scope : Scope) (input : Bytes) : Option Bytes :=
  (Format.expand (given ctx st) scope {} input).toOption

def expandForWith (ctx : Context) (st : State) (invocation : Invocation) (target : Find.FindState)
    (names : Format.Locals) (input : Bytes) : Option Bytes :=
  expandIn ctx st { scopeOf st invocation target with names := names.reverse } input

def expandFor (ctx : Context) (st : State) (invocation : Invocation) (target : Find.FindState)
    (input : Bytes) : Option Bytes :=
  expandIn ctx st (scopeOf st invocation target) input

end Tmuxspec.Server.Formats
