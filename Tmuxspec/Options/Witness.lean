import Tmuxspec.Options.ColourThm
import Tmuxspec.Options.CommandsThm
import Tmuxspec.Options.Model
import Tmuxspec.Options.TotalThm

namespace Tmuxspec.Options.Witness

open Tmuxspec.Parse (bytes)
open Command (positionals has scopeFlags entryName)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

deriving instance DecidableEq for Except, ScopeFlags

def conversion : Convert := convert { shells := [bytes "/bin/bash"] }

def startup : Startup := ⟨bytes "/bin/bash", some (bytes "vi")⟩

def statusInterval : Bytes := bytes "status-interval"

def statusIntervalInput : Bytes := bytes "030"

def mouse : Bytes := bytes "mouse"

def statusPosition : Bytes := bytes "status-position"

def intervalRow : Row :=
  { name := bytes "status-interval", type := .number,
    server := false, session := true, window := false, pane := false,
    isArray := false, isHook := false, isStyle := false, isColour := false,
    minimum := 0, maximum := 2147483647, choices := [],
    defaultStr := none, defaultNum := 15,
    defaultArr := none, separator := none,
    pattern := none, unit := some (bytes "seconds") }

def mouseRow : Row :=
  { name := bytes "mouse", type := .flag,
    server := false, session := true, window := false, pane := false,
    isArray := false, isHook := false, isStyle := false, isColour := false,
    minimum := 0, maximum := 0, choices := [],
    defaultStr := none, defaultNum := 1,
    defaultArr := none, separator := none,
    pattern := none, unit := none }

def positionRow : Row :=
  { name := bytes "status-position", type := .choice,
    server := false, session := true, window := false, pane := false,
    isArray := false, isHook := false, isStyle := false, isColour := false,
    minimum := 0, maximum := 0, choices := [bytes "top", bytes "bottom"],
    defaultStr := none, defaultNum := 1,
    defaultArr := none, separator := none,
    pattern := none, unit := none }

def sessionCatalog : Catalog := ⟨#[intervalRow, mouseRow, positionRow], []⟩

def initialWorld (options : Catalog) : World := initial conversion options startup

def workspace (options : Catalog) : World :=
  addPane (addWindow (addSession (initialWorld options) 1) 4) 2 4

def target : Target := ⟨some 1, some 4, some 2⟩

def sessionNode : Node := .session 1

def setCommand (name value : Bytes) : Parse.Cmd :=
  .mk 72 0 0 [] [.text name, .text value]

def intervalSetter : Parse.Cmd := setCommand statusInterval statusIntervalInput

def mouseSetter : Parse.Cmd := setCommand mouse (bytes "no")

def positionSetter : Parse.Cmd := setCommand statusPosition (bytes "top")

def intervalWorld (options : Catalog) : World :=
  (setOption conversion options (workspace options) target intervalSetter).world

def mouseWorld (options : Catalog) : World :=
  (setOption conversion options (intervalWorld options) target mouseSetter).world

def configuredWorld (options : Catalog) : World :=
  (setOption conversion options (mouseWorld options) target positionSetter).world

private theorem run_set (options : Catalog) (world : World) (setter : Parse.Cmd)
    (named : entryName setter = bytes "set-option") :
    run conversion options world target setter = some (setOption conversion options world target setter) := by
  have accepted : [bytes "set-option", bytes "set-window-option", bytes "set-hook"].contains
      (bytes "set-option") = true := by decide +kernel
  simp only [run, named, accepted, ite_true]

theorem interval_run (options : Catalog) :
    run conversion options (workspace options) target intervalSetter =
      some (setOption conversion options (workspace options) target intervalSetter) :=
  run_set options (workspace options) intervalSetter (by decide +kernel)

theorem mouse_run (options : Catalog) :
    run conversion options (intervalWorld options) target mouseSetter =
      some (setOption conversion options (intervalWorld options) target mouseSetter) :=
  run_set options (intervalWorld options) mouseSetter (by decide +kernel)

theorem position_run (options : Catalog) :
    run conversion options (mouseWorld options) target positionSetter =
      some (setOption conversion options (mouseWorld options) target positionSetter) :=
  run_set options (mouseWorld options) positionSetter (by decide +kernel)

private theorem succeeded_output (out : Output) (lines : out.lines = []) (error : out.error = none) :
    out = ⟨out.world, [], none⟩ := by
  cases out
  cases lines
  cases error
  rfl

theorem configured_reachable (options : Catalog) :
    Reachable conversion options startup (configuredWorld options) := by
  have opened : Reachable conversion options startup (workspace options) :=
    .pane (.window (.session .initial 1) 4) 2 4
  have interval : Reachable conversion options startup (intervalWorld options) :=
    .command (out := setOption conversion options (workspace options) target intervalSetter)
      opened target intervalSetter (interval_run options)
  have mouseSet : Reachable conversion options startup (mouseWorld options) :=
    .command (out := setOption conversion options (intervalWorld options) target mouseSetter)
      interval target mouseSetter (mouse_run options)
  exact .command (out := setOption conversion options (mouseWorld options) target positionSetter)
    mouseSet target positionSetter (position_run options)

theorem reachable_total_hypotheses_hold :
    FixedRowNames catalog ∧ BuiltinRowNames catalog ∧
      Reachable conversion catalog startup (configuredWorld catalog) :=
  ⟨catalog_fixed_names, catalog_builtin_names, configured_reachable catalog⟩

theorem configured_lookup_total : LookupTotal catalog (configuredWorld catalog) :=
  reachable_total reachable_total_hypotheses_hold.1 reachable_total_hypotheses_hold.2.1
    reachable_total_hypotheses_hold.2.2

theorem configured_values :
    options_get_number sessionCatalog (configuredWorld sessionCatalog) sessionNode statusInterval = .ok 30 ∧
    options_get_number sessionCatalog (configuredWorld sessionCatalog) sessionNode mouse = .ok 0 ∧
    options_get_number sessionCatalog (configuredWorld sessionCatalog) sessionNode statusPosition = .ok 0 := by
  decide +kernel

theorem configured_world_changed :
    configuredWorld sessionCatalog ≠ initialWorld sessionCatalog ∧
    configuredWorld sessionCatalog ≠ workspace sessionCatalog := by
  constructor
  · intro eq
    exact (by decide +kernel :
      (configuredWorld sessionCatalog).panes ≠ (initialWorld sessionCatalog).panes)
      (congrArg World.panes eq)
  · intro eq
    exact (by decide +kernel :
      options_get_only sessionCatalog (configuredWorld sessionCatalog) sessionNode statusInterval ≠
      options_get_only sessionCatalog (workspace sessionCatalog) sessionNode statusInterval)
      (congrArg (fun world => options_get_only sessionCatalog world sessionNode statusInterval) eq)

theorem session_reachable_total_hypotheses_hold :
    FixedRowNames sessionCatalog ∧ BuiltinRowNames sessionCatalog ∧
      Reachable conversion sessionCatalog startup (configuredWorld sessionCatalog) := by
  refine ⟨?_, ?_, configured_reachable sessionCatalog⟩
  · have fixed : sessionCatalog.rows.toList.all
        (fun row => options_map_name sessionCatalog row.name == row.name) = true := by
      decide +kernel
    intro row member
    simpa using List.all_eq_true.mp fixed row member
  · have builtins : sessionCatalog.rows.toList.all (fun row => !isUser row.name) = true := by
      decide +kernel
    intro row member
    simpa using List.all_eq_true.mp builtins row member

theorem session_options_lookup_total : LookupTotal sessionCatalog (configuredWorld sessionCatalog) :=
  reachable_total session_reachable_total_hypotheses_hold.1
    session_reachable_total_hypotheses_hold.2.1 session_reachable_total_hypotheses_hold.2.2

private theorem configured_complete (options : Catalog)
    (fixed : FixedRowNames options) (builtins : BuiltinRowNames options) :
    Complete options (configuredWorld options) := by
  have session := (add_complete (initial_complete conversion options startup fixed) 1 4).1
  have window := (add_complete session 4 4).2.1
  have pane := (add_complete window 2 4).2.2
  have interval := run_complete builtins pane (interval_run options)
  have mouseSet := run_complete builtins interval (mouse_run options)
  exact run_complete builtins mouseSet (position_run options)

theorem lookup_total_hypotheses_hold : Complete catalog (configuredWorld catalog) :=
  configured_complete catalog catalog_fixed_names catalog_builtin_names

theorem complete_world_lookup_total : LookupTotal catalog (configuredWorld catalog) :=
  lookup_total lookup_total_hypotheses_hold

def intervalEntry : Entry := ⟨statusInterval, .scalar (.number 30)⟩

def defaultIntervalEntry : Entry := ⟨statusInterval, .scalar (.number 15)⟩

theorem configured_interval_is_present :
    (get sessionCatalog (configuredWorld sessionCatalog) sessionNode intervalRow.name).isSome = true :=
  ((session_options_lookup_total intervalRow (by simp [sessionCatalog])).2.1 rfl).2 1

example :
    (get sessionCatalog (configuredWorld sessionCatalog) sessionNode intervalRow.name).isSome = true := by
  decide +kernel

def intervalPrefix : Bytes := bytes "status-interv"

theorem match_spec_hypotheses_hold : (91 : UInt8) ∉ intervalPrefix := by decide +kernel

theorem interval_prefix_resolves :
    options_match catalog intervalPrefix = .ok (statusInterval, none) := by
  have rule := (match_spec catalog intervalPrefix match_spec_hypotheses_hold).2.2
    (by decide +kernel) (by decide +kernel)
  exact (rule.1 statusInterval).mpr
    (Or.inr ⟨intervalRow, by decide +kernel, by decide +kernel, by decide +kernel⟩)

example : options_match catalog intervalPrefix = .ok (statusInterval, none) := by decide +kernel

theorem remove_canonical_then_get_hypotheses_hold :
    parent (configuredWorld sessionCatalog) sessionNode = some .globalSession ∧
      options_map_name sessionCatalog statusInterval = statusInterval :=
  by decide +kernel

theorem removed_interval_inherits :
    get sessionCatalog (options_remove (configuredWorld sessionCatalog) sessionNode statusInterval) sessionNode statusInterval =
      some (.globalSession, defaultIntervalEntry) :=
  (remove_canonical_then_get sessionCatalog (configuredWorld sessionCatalog) sessionNode .globalSession statusInterval
    remove_canonical_then_get_hypotheses_hold.1 remove_canonical_then_get_hypotheses_hold.2).trans
      (by decide +kernel)

example :
    get sessionCatalog (options_remove (configuredWorld sessionCatalog) sessionNode statusInterval) sessionNode statusInterval =
      some (.globalSession, defaultIntervalEntry) := by decide +kernel

def intervalValueViewer : Parse.Cmd := .mk 78 0 0 [(118, ⟨1, false, []⟩)] [.text statusInterval]

def intervalUnset : Parse.Cmd := .mk 72 0 0 [(117, ⟨1, false, []⟩)] [.text statusInterval]

def intervalInheritedViewer : Parse.Cmd := .mk 78 0 0 [(65, ⟨1, false, []⟩)] [.text statusInterval]

theorem set_then_show_value_hypotheses_hold :
    positionals intervalSetter = [statusInterval, statusIntervalInput] ∧
    positionals intervalValueViewer = [statusInterval] ∧
    ['a', 'u', 'U', 'o', 'F'].all (fun flag => !has intervalSetter flag) = true ∧
    Command.resolve sessionCatalog intervalSetter target (conversion.expand statusInterval) =
      .ok (sessionNode, statusInterval, none) ∧
    scopeFlags intervalSetter = scopeFlags intervalValueViewer ∧
    has intervalValueViewer 'v' = true ∧
    (has intervalValueViewer 'F' || (entryName intervalValueViewer == bytes "show-hooks" &&
      has intervalValueViewer 'B')) = false ∧
    setOption conversion sessionCatalog (workspace sessionCatalog) target intervalSetter = ⟨(intervalWorld sessionCatalog), [], none⟩ ∧
    options_get_only sessionCatalog (intervalWorld sessionCatalog) sessionNode statusInterval =
      some (sessionNode, intervalEntry) ∧
    options_is_array sessionCatalog intervalEntry = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, succeeded_output _ (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel⟩

theorem set_interval_shows_canonical_value :
    showOptions conversion sessionCatalog (setOption conversion sessionCatalog (workspace sessionCatalog) target intervalSetter).world
      target intervalValueViewer = ⟨(intervalWorld sessionCatalog), [bytes "30"], none⟩ := by
  obtain ⟨setArgs, showArgs, plain, resolved, scope, valueOnly, format, succeeded, stored, scalar⟩ :=
    set_then_show_value_hypotheses_hold
  have rendered : options_to_string conversion sessionCatalog intervalEntry none false = bytes "30" := by
    decide +kernel
  simpa only [rendered] using
    set_then_show_value conversion sessionCatalog (workspace sessionCatalog) (intervalWorld sessionCatalog) target intervalSetter
      intervalValueViewer statusInterval statusIntervalInput statusInterval sessionNode intervalEntry
      setArgs showArgs plain resolved scope valueOnly format succeeded stored scalar

example :
    showOptions conversion sessionCatalog (intervalWorld sessionCatalog) target intervalValueViewer =
      ⟨intervalWorld sessionCatalog, [bytes "30"], none⟩ := by
  decide +kernel

theorem unset_then_show_inherits_hypotheses_hold :
    positionals intervalUnset = [statusInterval] ∧
    positionals intervalInheritedViewer = [statusInterval] ∧
    (entryName intervalUnset != bytes "set-hook" ||
      !(has intervalUnset 'E' || has intervalUnset 'B' || has intervalUnset 'R')) = true ∧
    has intervalUnset 'u' = true ∧ has intervalUnset 'U' = false ∧
    Command.resolve sessionCatalog intervalUnset target (conversion.expand statusInterval) =
      .ok (sessionNode, statusInterval, none) ∧
    scopeFlags intervalUnset = scopeFlags intervalInheritedViewer ∧
    has intervalInheritedViewer 'A' = true ∧ has intervalInheritedViewer 'v' = false ∧
    (has intervalInheritedViewer 'F' || (entryName intervalInheritedViewer == bytes "show-hooks" &&
      has intervalInheritedViewer 'B')) = false ∧
    parent (configuredWorld sessionCatalog) sessionNode = some .globalSession ∧
    options_get_only sessionCatalog (configuredWorld sessionCatalog) sessionNode statusInterval =
      some (sessionNode, intervalEntry) ∧
    lookupEntries sessionCatalog statusInterval
      ((options_entries (configuredWorld sessionCatalog) sessionNode).filter (·.name != intervalEntry.name)) = none ∧
    options_get sessionCatalog (configuredWorld sessionCatalog) .globalSession statusInterval =
      some (.globalSession, defaultIntervalEntry) :=
  by decide +kernel

theorem unset_interval_shows_marked_default :
    showOptions conversion sessionCatalog (setOption conversion sessionCatalog (configuredWorld sessionCatalog) target intervalUnset).world
      target intervalInheritedViewer =
      ⟨options_remove (configuredWorld sessionCatalog) sessionNode statusInterval, [bytes "status-interval* 15"], none⟩ := by
  obtain ⟨setArgs, showArgs, ordinary, unset, only, resolved, scope, inherit, named, format,
    edge, existing, cleared, parentValue⟩ := unset_then_show_inherits_hypotheses_hold
  have rendered : Command.printEntry conversion sessionCatalog false defaultIntervalEntry none
      (!(options_is_array sessionCatalog defaultIntervalEntry &&
        (options_array_items defaultIntervalEntry).isEmpty)) = [bytes "status-interval* 15"] := by
    decide +kernel
  simpa only [rendered, intervalEntry] using
    unset_then_show_inherits conversion sessionCatalog (configuredWorld sessionCatalog) target intervalUnset
      intervalInheritedViewer statusInterval statusInterval sessionNode .globalSession .globalSession
      intervalEntry defaultIntervalEntry [] setArgs showArgs ordinary unset only resolved scope
      inherit named format edge existing cleared parentValue

example :
    showOptions conversion sessionCatalog
      (setOption conversion sessionCatalog (configuredWorld sessionCatalog) target intervalUnset).world
      target intervalInheritedViewer =
      ⟨options_remove (configuredWorld sessionCatalog) sessionNode statusInterval,
        [bytes "status-interval* 15"], none⟩ := by
  decide +kernel

theorem number_set_show_hypotheses_hold :
    ScalarSite sessionCatalog (workspace sessionCatalog) sessionNode intervalRow ∧ intervalRow.type = .number ∧
    DecimalText statusIntervalInput 30 ∧ (intervalRow.minimum : Int) ≤ 30 ∧
    (30 : Int) ≤ intervalRow.maximum ∧ (30 : Int) ≤ 9223372036854775807 := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      .globalSession, defaultIntervalEntry, by decide +kernel, by decide +kernel⟩, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact ⟨[], .unsigned, [48, 51, 48], by decide +kernel, by simp, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem interval_number_round_trip :
    ScalarRoundTrip conversion sessionCatalog (workspace sessionCatalog) sessionNode intervalRow
      (some statusIntervalInput) 30 (bytes "30") := by
  obtain ⟨site, kind, input, lower, upper, max64⟩ := number_set_show_hypotheses_hold
  simpa only [show bytes (toString (30 : Int)) = bytes "30" by decide +kernel] using
    number_set_show (cv := conversion) site kind input lower upper max64

example :
    ScalarRoundTrip conversion sessionCatalog (workspace sessionCatalog) sessionNode intervalRow
      (some statusIntervalInput) 30 (bytes "30") := by unfold ScalarRoundTrip; decide +kernel

theorem flag_set_show_hypotheses_hold :
    ScalarSite sessionCatalog (intervalWorld sessionCatalog) sessionNode mouseRow ∧ mouseRow.type = .flag ∧
      FlagWord (bytes "no") false :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      .globalSession, ⟨mouse, .scalar (.number 1)⟩, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by unfold FlagWord; decide +kernel⟩

theorem mouse_flag_round_trip :
    ScalarRoundTrip conversion sessionCatalog (intervalWorld sessionCatalog) sessionNode mouseRow
      (some (bytes "no")) 0 (bytes "off") :=
  flag_set_show flag_set_show_hypotheses_hold.1 flag_set_show_hypotheses_hold.2.1
    flag_set_show_hypotheses_hold.2.2

example :
    ScalarRoundTrip conversion sessionCatalog (intervalWorld sessionCatalog) sessionNode mouseRow
      (some (bytes "no")) 0 (bytes "off") := by unfold ScalarRoundTrip; decide +kernel

theorem choice_set_show_hypotheses_hold :
    ScalarSite sessionCatalog (mouseWorld sessionCatalog) sessionNode positionRow ∧ positionRow.type = .choice ∧
    bytes "top" ∈ positionRow.choices ∧ positionRow.choices.length ≤ 9223372036854775808 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      .globalSession, ⟨statusPosition, .scalar (.number 1)⟩, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem status_position_round_trip :
    ScalarRoundTrip conversion sessionCatalog (mouseWorld sessionCatalog) sessionNode positionRow
      (some (bytes "top")) 0 (bytes "top") := by
  obtain ⟨site, kind, member, length⟩ := choice_set_show_hypotheses_hold
  obtain ⟨index, found, _, trip⟩ := choice_set_show (cv := conversion) site kind member length
  have zero : Int.ofNat index = 0 := Except.ok.inj (found.symm.trans (by decide +kernel))
  rw [zero] at trip
  exact trip

example :
    ScalarRoundTrip conversion sessionCatalog (mouseWorld sessionCatalog) sessionNode positionRow
      (some (bytes "top")) 0 (bytes "top") := by unfold ScalarRoundTrip; decide +kernel

theorem flag_toggle_hypotheses_hold :
    ScalarSite sessionCatalog (intervalWorld sessionCatalog) sessionNode mouseRow ∧ mouseRow.type = .flag ∧
      options_get_number sessionCatalog (intervalWorld sessionCatalog) sessionNode mouseRow.name = .ok 1 :=
  ⟨flag_set_show_hypotheses_hold.1, flag_set_show_hypotheses_hold.2.1, by decide +kernel⟩

theorem mouse_toggles_off :
    ScalarRoundTrip conversion sessionCatalog (intervalWorld sessionCatalog) sessionNode mouseRow none 0 (bytes "off") :=
  flag_toggle flag_toggle_hypotheses_hold.1 flag_toggle_hypotheses_hold.2.1
    flag_toggle_hypotheses_hold.2.2

example :
    ScalarRoundTrip conversion sessionCatalog (intervalWorld sessionCatalog) sessionNode mouseRow none 0 (bytes "off") := by
  unfold ScalarRoundTrip
  decide +kernel

theorem choice_toggle_hypotheses_hold :
    ScalarSite sessionCatalog (mouseWorld sessionCatalog) sessionNode positionRow ∧ positionRow.type = .choice ∧
    positionRow.choices = [bytes "top", bytes "bottom"] ∧
    options_get_number sessionCatalog (mouseWorld sessionCatalog) sessionNode positionRow.name = .ok 1 ∧
    ((1 : Int) = 0 ∨ (1 : Int) = 1) :=
  ⟨choice_set_show_hypotheses_hold.1, choice_set_show_hypotheses_hold.2.1,
    by decide +kernel, by decide +kernel, Or.inr rfl⟩

theorem status_position_toggles_to_top :
    ScalarRoundTrip conversion sessionCatalog (mouseWorld sessionCatalog) sessionNode positionRow none 0 (bytes "top") := by
  obtain ⟨site, kind, choices, old, valid⟩ := choice_toggle_hypotheses_hold
  exact choice_toggle site kind choices old valid

example :
    ScalarRoundTrip conversion sessionCatalog (mouseWorld sessionCatalog) sessionNode positionRow none 0 (bytes "top") := by
  unfold ScalarRoundTrip
  decide +kernel

def statusColour : Int := Colour.rgbFlag + 0x3e8fb0

theorem colour_print_parse_hypotheses_hold :
    (0 ≤ statusColour ∧ statusColour ≤ 9) ∨ (90 ≤ statusColour ∧ statusColour ≤ 97) ∨
    (Colour.indexedFlag ≤ statusColour ∧ statusColour < Colour.indexedFlag + 256) ∨
    (Colour.rgbFlag ≤ statusColour ∧ statusColour < Colour.rgbFlag + 0x1000000) ∨
    (Colour.themeFlag ≤ statusColour ∧ statusColour < Colour.themeFlag + 10) := by decide +kernel

theorem status_rgb_round_trip :
    colourFromString colourNames (bytes "#3e8fb0") = some statusColour := by
  rw [← show colourToString statusColour = bytes "#3e8fb0" by decide +kernel]
  exact colour_print_parse colourNames statusColour colour_print_parse_hypotheses_hold

example : colourToString statusColour = bytes "#3e8fb0" := by decide +kernel

example : colourFromString colourNames (bytes "#3e8fb0") = some statusColour := by decide +kernel

end Tmuxspec.Options.Witness
