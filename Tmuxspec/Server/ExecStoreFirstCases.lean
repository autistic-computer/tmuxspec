import Tmuxspec.Server.ExecExamples
import Tmuxspec.Server.FixtureCatalogThm
import Tmuxspec.Options.InitialLookupThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def renameCatalogRows := Options.catalog.rows

private def usedRenameFormat (row : Options.Row) : Bool :=
  row.name == bytes "automatic-rename-format"

private theorem renameFormatRows_checked : Options.catalog.rows.filter usedRenameFormat =
    #[renameCatalogRows[115]!] :=
  catalog_filter_indices renameCatalogRows usedRenameFormat [115] (by decide +kernel)

private def renameNames : Option (Bytes × Bytes × Except Bytes (Option Bytes)) := do
  let rows := sceneCatalog.rows ++ Options.catalog.rows.filter
    (fun row => row.name == bytes "automatic-rename-format")
  let params : Params := { catalog := { sceneCatalog with rows } }
  let full ← sceneState params (initial params) (a ++
    [["setw", "-t", "a:0", "automatic-rename-format", "named-#{pane_id}"],
      ["setw", "-t", "a:0", "automatic-rename", "on"]])
  let before ← windowById full.state 0
  let renamed ← (OptionEffects.finishRenames (formatContext params full.environment) full.state).toOption
  let after ← windowById renamed.state 0
  let split ← sceneState params { full with state := renamed.state } [["splitw", "-t", "a:0"]]
  let later := OptionEffects.finishRenames (formatContext params split.environment) split.state
  return (before.name, after.name, later.map fun pass => (windowById pass.state 0).map Window.name)

theorem automatic_rename_timer_outside : renameNames =
    some (bytes "A0", bytes "named-%0", .error (bytes "automatic rename needs the 500 ms timer")) := by
  have named : (fun row : Options.Row => row.name == bytes "automatic-rename-format") = usedRenameFormat :=
    rfl
  simp only [renameNames, named, renameFormatRows_checked]
  decide +kernel

private def timestampZoneName := Env.cstr "TZ"
private def timestampStartup := Env.environ_set ∅ timestampZoneName (Env.cstr ":UTC0")
private def timestampParams : Params := { globalEnvironment := timestampStartup }
private def timestampEnvironment : Env.Store :=
  { global := Env.environ_set timestampStartup timestampZoneName (Env.cstr "EST5") }
private def timestampKey := bytes "@ts"
private def timestampText := bytes "1700000000"
private def timestampEntry : Options.Entry := ⟨timestampKey, .scalar (.string timestampText)⟩
private def timestampInitial := initial timestampParams
private def timestampState (w : Options.World) : State :=
  { timestampInitial.state with options := Options.options_replace w .globalSession timestampEntry }
private def timestampContext := formatContext timestampParams timestampEnvironment
private def timestampScope (w : Options.World) : Formats.Scope :=
  (scopedFormat timestampContext (timestampState w) {}
    (Formats.scopeOf (timestampState w) {} {}) [] false false).2

private theorem cachedOptionLookup (ctx : Formats.Context) (st : State) (base : Formats.Scope)
    (key value : Bytes) (checked : Formats.optionValue ctx st base key = some value) :
    formatEngine ctx st =
      { formatEngine ctx st with lookup := fun scope mode locals name =>
          if (Formats.optionNodes scope = Formats.optionNodes base ∧ name = key) then .text value
          else (formatEngine ctx st).lookup scope mode locals name } := by
  let engine := formatEngine ctx st
  suffices same : engine.lookup = fun scope mode locals name =>
      if (Formats.optionNodes scope = Formats.optionNodes base ∧ name = key) then .text value
      else engine.lookup scope mode locals name by
    change engine = { engine with lookup := _ }
    rw [← same]
  funext scope mode locals name
  by_cases within : Formats.optionNodes scope = Formats.optionNodes base ∧ name = key
  · rw [ite_eq_left within]
    obtain ⟨nodes, sameName⟩ := within
    subst name
    have found : Formats.optionValue ctx st scope key = some value := by
      unfold Formats.optionValue
      rw [nodes]
      exact checked
    simp only [engine, formatEngine, found]
  · rw [ite_eq_right within]

private theorem get_outer_eq (cat : Options.Catalog) (a b : Options.World) (name : Bytes)
    {node : Options.Node} (outer : node = .server ∨ node = .globalWindow)
    (server : a.server = b.server) (window : a.globalWindow = b.globalWindow) :
    Options.get cat a node name = Options.get cat b node name := by
  rcases outer with rfl | rfl
  · simp [Options.get, Options.chain, Options.parent, Options.options_get_only,
      Options.options_entries, Options.nodeTree, server]
  · simp [Options.get, Options.chain, Options.parent, Options.options_get_only,
      Options.options_entries, Options.nodeTree, window]

private theorem timestampOption_checked (w : Options.World)
    (server : Options.get timestampContext.catalog w .server timestampKey = none)
    (window : Options.get timestampContext.catalog w .globalWindow timestampKey = none) :
    Formats.optionValue timestampContext (timestampState w) (timestampScope w) timestampKey = some timestampText := by
  have parsed : Options.options_parse timestampKey = some (timestampKey, none) := by decide +kernel
  have nodes : Formats.optionNodes (timestampScope w) = [.server, .globalWindow, .globalSession] := rfl
  have missingServer : Options.get timestampContext.catalog (timestampState w).options .server timestampKey = none :=
    (get_outer_eq timestampContext.catalog (timestampState w).options w timestampKey (.inl rfl) rfl rfl).trans server
  have missingWindow : Options.get timestampContext.catalog (timestampState w).options .globalWindow timestampKey = none :=
    (get_outer_eq timestampContext.catalog (timestampState w).options w timestampKey (.inr rfl) rfl rfl).trans window
  have session : Options.get timestampContext.catalog (timestampState w).options .globalSession timestampKey =
      some (.globalSession, timestampEntry) :=
    Options.get_replaced_globalSession timestampContext.catalog w timestampEntry
  unfold Formats.optionValue
  rw [parsed, nodes]
  simp only [Bind.bind, Option.bind_some, List.findSome?_cons, missingServer, missingWindow, session]
  have printed : Options.options_to_string timestampContext.convert timestampContext.catalog
      timestampEntry none true = timestampText := by decide +kernel
  rw [printed]
  rfl

private theorem renderTimestamp (w : Options.World)
    (server : Options.get timestampContext.catalog w .server timestampKey = none)
    (window : Options.get timestampContext.catalog w .globalWindow timestampKey = none) :
    expandScoped timestampContext (timestampState w) {} {} [] (bytes "#{t/f/%Y-%m-%d %H#:%M#:%S/:@ts}") =
        some (bytes "2023-11-14 22:13:20") := by
  change (Format.expand (formatEngine timestampContext (timestampState w)) (timestampScope w) {}
    (bytes "#{t/f/%Y-%m-%d %H#:%M#:%S/:@ts}")).toOption = _
  rw [cachedOptionLookup timestampContext (timestampState w) (timestampScope w) timestampKey timestampText
    (timestampOption_checked w server window)]
  with_unfolding_all rfl

private theorem initial_root_options (params : Params) :
    let world := Options.initial (conversion params { global := params.globalEnvironment })
      params.catalog params.startup
    (initial params).state.options.server = world.server ∧
      (initial params).state.options.globalWindow = world.globalWindow := ⟨rfl, rfl⟩

private theorem initial_lookup_in_outer_root (params : Params) (environment : Env.Store)
    (name : Bytes) (noEditor : params.startup.editor = none)
    (builtins : Options.BuiltinRowNames params.catalog) (user : Options.isUser name = true)
    (fixed : Options.options_map_name params.catalog name = name) {node : Options.Node}
    (outer : node = .server ∨ node = .globalWindow) :
    Options.get (formatContext params environment).catalog (initial params).state.options node name = none := by
  let cv := conversion params { global := params.globalEnvironment }
  let world := Options.initial cv params.catalog params.startup
  have roots := initial_root_options params
  have unchanged := get_outer_eq params.catalog (initial params).state.options world name outer roots.1 roots.2
  exact unchanged.trans (Options.initial_outer_user_absent cv params.catalog params.startup name noEditor
    builtins user fixed outer)

private theorem timestamp_checked :
    expandScoped timestampContext (timestampState timestampInitial.state.options) {} {} []
      (bytes "#{t/f/%Y-%m-%d %H#:%M#:%S/:@ts}") = some (bytes "2023-11-14 22:13:20") := by
  have absent {node : Options.Node} (outer : node = .server ∨ node = .globalWindow) :=
    initial_lookup_in_outer_root timestampParams timestampEnvironment timestampKey rfl
      Options.catalog_builtin_names (by decide +kernel) (by decide +kernel) outer
  exact renderTimestamp timestampInitial.state.options (absent (.inl rfl)) (absent (.inr rfl))

example :
    let timeZone := Env.cstr "TZ"
    let startup := Env.environ_set ∅ timeZone (Env.cstr ":UTC0")
    let params : Params := { globalEnvironment := startup }
    let full := initial params
    let options := Options.options_replace full.state.options .globalSession
      ⟨bytes "@ts", .scalar (.string (bytes "1700000000"))⟩
    let environment : Env.Store := { global := Env.environ_set startup timeZone (Env.cstr "EST5") }
    expandScoped (formatContext params environment) { full.state with options } {} {} []
      (bytes "#{t/f/%Y-%m-%d %H#:%M#:%S/:@ts}") = some (bytes "2023-11-14 22:13:20") := by
  simpa only [timestampState, timestampInitial, timestampContext, timestampParams, timestampStartup,
    timestampEnvironment, timestampEntry, timestampZoneName, timestampKey, timestampText]
    using timestamp_checked

example : sees ab ["ls", "-O", "order", "-r", "-F", "#{line}:#{session_name}"]
    ["0:b", "1:a"] := by decide +kernel

example : sees (h ++ [["kill-session", "-t", "a"]]) ["ls", "-F", "#{session_name}"]
    [] := by decide +kernel

example : sees (a ++ [["splitw", "-E"]]) (showPane "#{pane_id}")
    ["%1"] := by decide +kernel

example : sees (a ++ [["splitw", "-dE"]]) (showPane "#{pane_id}")
    ["%0"] := by decide +kernel

example : sees (panes ++ [["splitw", "-bd", "-t", "%1"]]) paneRows
    ["%0", "%3", "%1", "%2"] := by decide +kernel

example : sees (panes ++ [["splitw", "-bfd", "-t", "%1"]]) paneRows
    ["%3", "%0", "%1", "%2"] := by decide +kernel

example : sees (panes ++ [["splitw", "-fd", "-t", "%1"]]) paneRows
    ["%0", "%1", "%2", "%3"] := by decide +kernel

example : sees (panes ++ [["selectp", "-t", "%1"], ["selectp", "-t", "%2"], ["selectp", "-t", "%1"], ["killp", "-t", "%1"]]) (showPane "#{pane_id}")
    ["%2"] := by decide +kernel

example : sees (panes ++ [["selectp", "-t", "%2"], ["selectp", "-t", "%1"],
      ["selectp", "-t", "%0"], ["killp", "-a", "-t", "%2", "-f", "#{pane_active}"]]) paneRows
    ["%2"] := by decide +kernel

example : sees (a ++ [["splitw", "-hd"], ["selectp", "-R", "-t", "%0"]]) (showPane "#{pane_id}")
    ["%1"] := by decide +kernel

example : sees (a ++ [["breakp", "-s", "%0", "-t", "a:4", "-n", "moved"]]) (windows)
    ["4:moved:1"] := by decide +kernel

example : sees alphaBeta ["ls", "-F", "#{session_id}:#{session_name}"]
    ["$0:alpha", "$1:beta"] := by decide +kernel

example : sees (alphaBeta ++ [["set", "-t", "beta", "default-size", "90x28"]]) ["show", "-t", "beta", "-v", "default-size"]
    ["90x28"] := by decide +kernel

example : sees (alpha ++ [["neww", "-t", "alpha", "-n", "ed", "cat", "-"], ["resizew", "-t", "alpha:1", "-x", "120", "-y", "40"]]) (showPane "#{window_width}x#{window_height}" "alpha:1")
    ["120x40"] := by decide +kernel

example : sees (alpha ++ [["resizew", "-t", "alpha:0", "-x", "120", "-y", "40"]]) ["show", "-wv", "-t", "alpha:0", "window-size"]
    ["manual"] := by decide +kernel

example : sees (alpha ++ [["set", "-gw", "pane-base-index", "1"], ["set", "-gwu", "pane-base-index"]]) (showPane "#{pane_index}" "alpha:0")
    ["0"] := by decide +kernel

example : sees (alpha ++ [["set", "-s", "command-alias[10]", "myls=list-sessions"]])
    ["show", "-sv", "command-alias[10]"] ["myls=list-sessions"] := by decide +kernel

example : sees (alpha ++ [["set", "-g", "@global-str", "hello"], ["set", "-ga", "@global-str", "!"]]) ["show", "-gv", "@global-str"]
    ["hello!"] := by decide +kernel

example : sees (alpha ++ [["setenv", "-g", "FOO", "bar"], ["setenv", "-t", "alpha", "-r", "FOO"]]) (showPane "#{FOO}" "alpha:0")
    [""] := by decide +kernel

example : sees (alpha ++ [["setenv", "-g", "FOO", "bar"], ["setenv", "-t", "alpha", "-F", "LOCAL", "#{FOO}:#{session_name}"]]) (showPane "#{LOCAL}" "alpha:0")
    ["bar:alpha"] := by decide +kernel

example : sees (alphaBeta ++ [["setenv", "-t", "alpha", "B_ONLY", "old"], ["kill-session", "-t", "alpha"], ["new", "-d", "-s", "alpha", "-n", "main"]]) (showPane "#{session_id}:#{B_ONLY}" "alpha:0")
    ["$2:"] := by decide +kernel

end Tmuxspec.Server.Exec
