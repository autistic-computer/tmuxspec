import Tmuxspec.Options.Commands
import Tmuxspec.Options.TreeThm
import Tmuxspec.Parse.Parser

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)
open Command

theorem show_does_not_change (cv : Convert) (cat : Catalog) (w : World)
    (target : Target) (cmd : Tmuxspec.Parse.Cmd) :
    (showOptions cv cat w target cmd).world = w := by
  unfold showOptions
  cases showLines cv cat w target cmd <;> rfl

theorem set_error_keeps_or_says (cv : Convert) (cat : Catalog) (w : World)
    (target : Target) (cmd : Tmuxspec.Parse.Cmd)
    (failed : (setOption cv cat w target cmd).error.isSome = true) :
    (setOption cv cat w target cmd).world = w ↔
      match setPlan cv cat w target cmd with
      | .ok (some (.scalar node name row value append)) =>
        (options_from_string cv cat w node (some row) name value append).1 = w
      | .ok (some (.array node row localEntry (some _) _ _)) =>
        (arrayBase cat w node row localEntry).1 = w
      | .ok (some (.array node row localEntry none value append)) =>
        let (base, entry) := arrayBase cat w node row localEntry
        let source := if append then entry else options_array_clear entry
        options_replace base node (options_array_assign cv cat base source value).1 = w
      | .ok (some (.unset panes name _ key)) =>
        (unsetPanes cv cat name key w panes).world = w
      | _ => True := by
  cases plan : setPlan cv cat w target cmd with
  | error error => simp [setOption, plan, Command.failure]
  | ok planned =>
    cases planned with
    | none => simp [setOption, plan, success] at failed
    | some action =>
      cases action with
      | user node name value append register =>
        cases update : options_set_string cv cat w node name value append <;>
          simp_all [setOption, applySet, changeResult, success, Command.failure, Except.map]
      | scalar => simp [setOption, plan, applySet]
      | array node row localEntry key value append =>
        cases base : arrayBase cat w node row localEntry with
        | mk world entry =>
          cases key with
          | none => simp [setOption, plan, applySet, base, setArray]
          | some key =>
            cases update : options_array_set cv cat world entry (keyBytes key) (some value) append <;>
              simp_all [setOption, applySet, setArray, changeResult, success, Command.failure, Except.map]
      | unset panes name localEntry key =>
        cases earlier : (unsetPanes cv cat name key w panes).error.isSome <;>
          cases localEntry with
          | none => simp_all [setOption, applySet]
          | some located =>
            cases update : options_remove_or_default cv cat
                (unsetPanes cv cat name key w panes).world located key <;>
              simp_all [setOption, applySet, changeResult, success, Command.failure]

private theorem resolve_same_scope (cat : Catalog) (setter viewer : Tmuxspec.Parse.Cmd)
    (target : Target) (argument : Bytes) (scope : scopeFlags setter = scopeFlags viewer) :
    resolve cat viewer target argument = resolve cat setter target argument := by
  unfold resolve
  rw [scope]

theorem set_then_show_value (cv : Convert) (cat : Catalog) (w updated : World) (target : Target)
    (setter viewer : Tmuxspec.Parse.Cmd) (raw value name : Bytes) (node : Node) (entry : Entry)
    (_setArgs : positionals setter = [raw, value]) (showArgs : positionals viewer = [raw])
    (_plain : ['a', 'u', 'U', 'o', 'F'].all (fun flag => !has setter flag) = true)
    (resolved : resolve cat setter target (cv.expand raw) = .ok (node, name, none))
    (scope : scopeFlags setter = scopeFlags viewer)
    (valueOnly : has viewer 'v' = true)
    (defaultFormat : (has viewer 'F' || (entryName viewer == bytes "show-hooks" &&
      has viewer 'B')) = false)
    (succeeded : setOption cv cat w target setter = ⟨updated, [], none⟩)
    (stored : options_get_only cat updated node name = some (node, entry))
    (scalar : options_is_array cat entry = false) :
    showOptions cv cat (setOption cv cat w target setter).world target viewer =
      ⟨updated, [options_to_string cv cat entry none false], none⟩ := by
  simp [succeeded, showOptions, showLines, showArgs, defaultFormat, resolve_same_scope cat setter viewer _ _ scope,
    resolved, showNamed, picked, stored, printEntry, scalar, valueOnly, printLine]

private theorem findEdited {α : Type} (items : List α) (test : α → Bool) (edit : α → α)
    (preserve : ∀ item, test (edit item) = test item) :
    (items.map fun item => if test item then edit item else item).find? test =
      (items.find? test).map edit := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.map_cons, List.find?_cons]
    cases hit : test item <;> simp [hit, preserve, ih]

private theorem nodeTree_modify (w : World) (node : Node) (f : Tree → Tree) :
    nodeTree (modifyTree w node f) node = (nodeTree w node).map f := by
  cases node <;> simp only [modifyTree, nodeTree, Option.map_some]
  case session id =>
    rw [findEdited w.sessions (·.1 == id) (fun pair => (pair.1, f pair.2)) (by intro; rfl)]
    cases w.sessions.find? (·.1 == id) <;> rfl
  case window id =>
    rw [findEdited w.windows (·.1 == id) (fun pair => (pair.1, f pair.2)) (by intro; rfl)]
    cases w.windows.find? (·.1 == id) <;> rfl
  case pane id =>
    simp only [paneRecord]
    rw [findEdited w.panes (·.id == id) (fun pane => { pane with tree := f pane.tree }) (by intro; rfl)]
    cases w.panes.find? (·.id == id) <;> rfl

private theorem entries_modify (w : World) (node : Node) (f : List Entry → List Entry)
    (onEmpty : f [] = []) :
    options_entries (modifyTree w node (fun tree => ⟨f tree.entries⟩)) node =
      f (options_entries w node) := by
  unfold options_entries
  rw [nodeTree_modify]
  cases nodeTree w node
  · exact onEmpty.symm
  · rfl

theorem unset_then_show_inherits (cv : Convert) (cat : Catalog) (w : World) (target : Target)
    (setter viewer : Tmuxspec.Parse.Cmd) (raw name : Bytes) (node ancestor owner : Node)
    (localEntry inherited : Entry) (rest : List Bytes)
    (setArgs : positionals setter = raw :: rest) (showArgs : positionals viewer = [raw])
    (ordinary : entryName setter != bytes "set-hook" ||
      !(has setter 'E' || has setter 'B' || has setter 'R'))
    (unset : has setter 'u' = true) (only : has setter 'U' = false)
    (resolved : resolve cat setter target (cv.expand raw) = .ok (node, name, none))
    (scope : scopeFlags setter = scopeFlags viewer)
    (inherit : has viewer 'A' = true) (named : has viewer 'v' = false)
    (defaultFormat : (has viewer 'F' || (entryName viewer == bytes "show-hooks" &&
      has viewer 'B')) = false)
    (edge : parent w node = some ancestor)
    (existing : options_get_only cat w node name = some (node, localEntry))
    (cleared : lookupEntries cat name
      ((options_entries w node).filter (·.name != localEntry.name)) = none)
    (parentValue : options_get cat w ancestor name = some (owner, inherited)) :
    showOptions cv cat (setOption cv cat w target setter).world target viewer =
      ⟨options_remove w node localEntry.name, printEntry cv cat false inherited none
        (!(options_is_array cat inherited && (options_array_items inherited).isEmpty)), none⟩ := by
  have plan : setPlan cv cat w target setter =
      .ok (some (.unset [] name (some (node, localEntry)) none)) := by
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_false_iff] at ordinary
    rcases ordinary with other | ⟨⟨event, monitor⟩, fire⟩
    · simp [setPlan, setAt, setArgs, other, unset, only, resolved, existing, bind, pure, Except.bind, Except.pure]
    · simp [setPlan, setAt, setArgs, event, monitor, fire, unset, only, resolved, existing, bind, pure, Except.bind, Except.pure]
  have deleted : (setOption cv cat w target setter).world = options_remove w node localEntry.name := by
    cases node <;>
      simp_all [setOption, applySet, unsetPanes, success, options_remove_or_default, changeResult, parent]
  have absent : options_get_only cat (options_remove w node localEntry.name) node name = none := by
    unfold options_get_only options_remove
    rw [entries_modify w node (fun entries => entries.filter (·.name != localEntry.name)) (by rfl),
      cleared]
    rfl
  have inheritedLookup := (remove_then_get cat w node ancestor localEntry.name name edge cleared).trans
    parentValue
  simp [deleted, showOptions, showLines, showArgs, defaultFormat,
    resolve_same_scope cat setter viewer _ _ scope, resolved, showNamed, picked, absent, inherit,
    inheritedLookup, named]

set_option maxRecDepth 4096

private def row (name : String) (type : OptType) : Row :=
  { name := bytes name, type, server := false, session := false, window := false, pane := false,
    isArray := false, isHook := false, isStyle := false, isColour := false,
    minimum := 0, maximum := 2147483647, choices := [], defaultStr := none, defaultNum := 0,
    defaultArr := none, separator := none, pattern := none, unit := none }

private def sample : Catalog :=
  { rows := #[
      { row "buffer-limit" .number with server := true, minimum := 1, defaultNum := 50 },
      { row "codepoint-widths" .string with server := true, isArray := true, separator := some [44] },
      { row "copy-command" .string with server := true },
      { row "cursor-colour" .string with window := true, pane := true, isColour := true },
      { row "cursor-style" .choice with window := true, pane := true, choices := [bytes "default"] },
      { row "default-client-command" .command with server := true, defaultStr := some (bytes "new-session") },
      { row "escape-time" .number with server := true, defaultNum := 10 },
      { row "focus-events" .flag with server := true },
      { row "user-keys" .string with server := true, isArray := true, separator := some [44] },
      { row "base-index" .number with session := true },
      { row "default-command" .string with session := true },
      { row "default-shell" .string with session := true, defaultStr := some (bytes "/bin/sh") },
      { row "default-size" .string with
        session := true, defaultStr := some (bytes "80x24"),
        pattern := some (bytes "[0-9]*x[0-9]*") },
      { row "prefix" .key with session := true, defaultNum := 2 },
      { row "renumber-windows" .flag with session := true },
      { row "repeat-time" .number with session := true, maximum := 2000000, defaultNum := 500 },
      { row "status" .choice with
        session := true, defaultNum := 1,
        choices := ["off", "on", "2", "3", "4", "5"].map bytes },
      { row "status-bg" .colour with session := true, defaultNum := 8 },
      { row "status-left-style" .string with
        session := true, isStyle := true,
        defaultStr := some (bytes "default"), separator := some [44] },
      { row "status-style" .string with
        session := true, isStyle := true,
        defaultStr := some (bytes "bg=themegreen,fg=themeblack"), separator := some [44] },
      { row "pane-status-style" .string with
        window := true, isStyle := true,
        defaultStr := some (bytes "default"), separator := some [44] },
      { row "update-environment" .string with
        session := true, isArray := true,
        defaultStr := some (bytes ("DISPLAY KRB5CCNAME MSYSTEM SSH_ASKPASS SSH_AUTH_SOCK " ++
          "SSH_AGENT_PID SSH_CONNECTION WAYLAND_DISPLAY WINDOWID XAUTHORITY " ++
          "XDG_CURRENT_DESKTOP XDG_SESSION_DESKTOP XDG_SESSION_TYPE")) },
      { row "aggressive-resize" .flag with window := true },
      { row "allow-rename" .flag with window := true, pane := true },
      { row "clock-mode-colour" .string with
        window := true, isColour := true,
        defaultStr := some (bytes "themeblue") },
      { row "display-panes-colour" .string with
        window := true, isColour := true,
        defaultStr := some (bytes "themeblue") },
      { row "pane-colours" .colour with window := true, pane := true, isArray := true },
      { row "pane-bell" .command with
        window := true, pane := true, isArray := true,
        isHook := true, separator := some [] },
      { row "window-created" .command with
        window := true, isArray := true,
        isHook := true, separator := some [] }],
    renames := [("clock-mode-color", "clock-mode-colour"), ("pane-colors", "pane-colours")].map
      (fun (old, name) => (bytes old, bytes name)) }

private def colours : List (List String) :=
  [["black"], ["red"], ["blue", "BLUE"], ["cyan"], ["#aa00bb", "#AA00BB"],
    ["#f0f8ff", "AliceBlue"], ["#ffffff", "gray100"], ["colour8", "color+08"],
    ["terminal"], ["themeblue"], ["#112233"], ["colour42", "color42"]]

private def converters : Convert where
  colourFromString := fun text =>
    ((colours.map (List.map bytes)).zipIdx.find? (fun (names, _) => names.contains text)).map
      (fun (_, n) => Int.ofNat n)
  colourToString := fun n => bytes ((colours[n.toNat]?.getD []).head?.getD "")
  keyFromString := fun text => if text == bytes "C-a" then some 1 else none
  keyToString := fun n => if n == 1 then bytes "C-a" else bytes "C-b"
  styleValid := fun text =>
    (["default", "bold", "fg=red", "fg=red,bold", "range=unknown|stuff",
      "bg=red,fg=white,bold", "bg=themegreen,fg=themeblack,underscore"].map bytes).contains text
  fnmatch := fun _ text => (["80x24", "1junkx2tail", "0foox0bar"].map bytes).contains text
  shellValid := (· == bytes "/bin/sh")
  expand := fun text =>
    if text == bytes "@#{session_name}" then bytes "@s"
    else if text == bytes "#{pane_id}" then bytes "%1"
    else text
  parseCommand := fun _ text =>
    if text == bytes "has-invalid-command" || text == bytes "no-such-cmd" then
      .error (bytes "unknown command: " ++ text)
    else if text == bytes "display -p \"foo bar\"" then .ok (bytes "display-message -p \"foo bar\"")
    else .ok text

private def start : World :=
  let w := initial converters sample ⟨bytes "/bin/sh", none⟩
  let w := addSession w 0
  let w := addWindow (addWindow w 0) 1
  addPane (addPane (addPane w 0 0) 1 0) 2 1

private def at0 : Target := ⟨some 0, some 0, some 0⟩
private def at1 : Target := ⟨some 0, some 0, some 1⟩
private def at2 : Target := ⟨some 0, some 1, some 2⟩

private def parseArgv (argv : List String) : Except Tmuxspec.Parse.ParseError (List Tmuxspec.Parse.Cmd) :=
  (Tmuxspec.Parse.parseArguments {} Tmuxspec.Parse.Env.empty (argv.map bytes)).result

private theorem build_text_arguments (ops : Tmuxspec.Parse.BuildOps) (ctx : Tmuxspec.Parse.Ctx)
    (noAlias : Bool) (cursor : Tmuxspec.Parse.Build.Cursor) (argv : List String) :
    Tmuxspec.Parse.Build.arguments ops ctx noAlias cursor (argv.map fun arg => .text (bytes arg)) =
      .ok (argv.map fun arg => .text (bytes arg), cursor) := by
  induction argv with
  | nil => rw [Tmuxspec.Parse.Build.arguments.eq_def]; rfl
  | cons arg rest ih =>
    rw [List.map_cons, Tmuxspec.Parse.Build.arguments.eq_def]
    simp [ih, bind, pure, Except.bind, Except.pure]

private theorem parseArgv_eq (argv : List String)
    (single : Tmuxspec.Parse.splitArguments 0 (argv.map bytes) =
      [(0, argv.map fun arg => .text (bytes arg))]) :
    parseArgv argv =
      match Tmuxspec.Parse.parseCmd Tmuxspec.Parse.table 0 0 (argv.map fun arg => .text (bytes arg)) with
      | .ok cmd => .ok [Tmuxspec.Parse.Build.setGroup 0 cmd]
      | .error message => .error ⟨0, message⟩ := by
  cases argv with
  | nil => simp [Tmuxspec.Parse.splitArguments, Tmuxspec.Parse.Build.split] at single
  | cons word words =>
    have split : Tmuxspec.Parse.splitArguments (Tmuxspec.Parse.argumentsCtx {}).firstLine
        ((word :: words).map bytes) = [(0, (word :: words).map fun arg => .text (bytes arg))] := single
    simp only [parseArgv, Tmuxspec.Parse.parseArguments, Tmuxspec.Parse.build, split]
    rw [Tmuxspec.Parse.Build.commands.eq_def]
    dsimp only
    rw [Tmuxspec.Parse.Build.command.eq_def]
    simp [Tmuxspec.Parse.argumentsCtx, Tmuxspec.Parse.Build.aliasFor]
    have buildCons (ops : Tmuxspec.Parse.BuildOps) (ctx : Tmuxspec.Parse.Ctx)
        (cursor : Tmuxspec.Parse.Build.Cursor) :
        Tmuxspec.Parse.Build.arguments ops ctx false cursor
            (.text (bytes word) :: words.map fun arg => .text (bytes arg)) =
          .ok (.text (bytes word) :: words.map (fun arg => .text (bytes arg)), cursor) := by
      exact build_text_arguments ops ctx false cursor (word :: words)
    rw [buildCons]
    simp [bind, Except.bind, Tmuxspec.Parse.buildOps]
    cases Tmuxspec.Parse.parseCmd Tmuxspec.Parse.table 0 0
        (.text (bytes word) :: words.map fun arg => .text (bytes arg)) <;>
      simp [Tmuxspec.Parse.Build.commands, Tmuxspec.Parse.Build.atLine, Except.map,
        Functor.map]

private def execute (w : World) (target : Target) (argv : List String) : Output :=
  match parseArgv argv with
  | .ok [cmd] => (run converters sample w target cmd).getD (failure w (bytes "unhandled command"))
  | .ok _ => Command.failure w (bytes "expected one command")
  | .error error => Command.failure w error.message

private def mutate (w : World) (target : Target) (argv : List String) : World :=
  (execute w target argv).world

private def report (w : World) (target : Target) (argv : List String) :
    List Bytes × Option Bytes :=
  let output := execute w target argv
  (output.lines, output.error)

private def base8 : World := mutate start at2 ["set-window-option", "-t", "@1", "base-ind", " +08"]
private def choice3 : World := mutate start at0 ["set-option", "-g", "status", "3"]
private def inheritedUser : World := mutate start at0 ["set-option", "-g", "@parent", "outer"]
private def localUser : World := mutate inheritedUser at0 ["set-option", "-a", "@parent", "inner"]
private def formatUser : World :=
  mutate start at1 ["set-option", "-F", "-t", "%1", "@#{session_name}", "#{pane_id}"]
private def windowColours : World :=
  mutate start at0 ["set-option", "-t", "@0", "pane-colours", "red,BLUE"]
private def paneColours : World :=
  mutate windowColours at1 ["set-option", "-op", "-t", "%1", "pane-colors[zz]", "color+08"]
private def failedArray : Output :=
  execute paneColours at1 ["set-option", "-p", "-t", "%1", "pane-colours", "red,bogus,cyan"]
private def emptiedArray : World :=
  mutate failedArray.world at1 ["set-option", "-pu", "-t", "%1", "pane-colours[0]"]
private def updatedEnvironment : World :=
  mutate (mutate start at0 ["set-option", "-a", "update-environment", "a,b a"])
    at0 ["set-option", "-a", "update-environment[01]", " + c"]
private def invalidStyle : Output :=
  execute start at0 ["set-option", "-q", "status-left-style", "no-such-attribute"]
private def appendStyle : World :=
  mutate (mutate start at0 ["set-option", "status-style", "fg=red"])
    at0 ["set-option", "-a", "status-style", "bold"]
private def hooks : World :=
  let w := options_replace start (.window 0) ⟨bytes "@z", .scalar (.string (bytes "ordinary"))⟩
  let w := options_replace w (.window 0) ⟨bytes "@a", .scalar (.string (bytes "first"))⟩
  let w := options_replace w (.window 0) ⟨bytes "aggressive-resize", .scalar (.number 1)⟩
  let w := options_replace w (.window 0) ⟨bytes "pane-status-style", .scalar (.string (bytes "bold"))⟩
  let w := options_replace w (.window 0)
    ⟨bytes "window-created", .array [(.index 1, .command (bytes "display-message old"))]⟩
  let w := mutate w at0 ["set-hook", "-w", "-t", "@0", "@ev", "display-message U"]
  mutate w at0 ["set-hook", "-a", "-t", "@0", "window-created", "display-message hi,there"]

private def overrides : World :=
  let w := options_replace start (.window 0) ⟨bytes "allow-rename", .scalar (.number 1)⟩
  let w := options_replace w (.pane 0) ⟨bytes "allow-rename", .scalar (.number 0)⟩
  let w := options_replace w (.pane 1) ⟨bytes "allow-rename", .scalar (.number 0)⟩
  options_replace w (.pane 2) ⟨bytes "allow-rename", .scalar (.number 1)⟩

private def paneUnset : World := mutate overrides at0 ["set-option", "-gU", "-t", "@0", "allow-rename"]
private def quoteUser (value : String) : World := mutate start at0 ["set", "-s", "@q", value]

local macro "parse_examples" : tactic =>
  `(tactic| simp (disch := cbv) only [report, failedArray, invalidStyle, paneColours, windowColours,
    base8, choice3, inheritedUser, localUser, formatUser, emptiedArray, updatedEnvironment, appendStyle,
    hooks, overrides, paneUnset, quoteUser, mutate, execute, parseArgv_eq])

example : failedArray.error = some (bytes "bad colour: bogus") ∧
    failedArray.world ≠ paneColours := by parse_examples; decide +kernel

example : invalidStyle.error = some (bytes "invalid style: no-such-attribute") ∧
    invalidStyle.world ≠ start := by parse_examples; decide +kernel

example : report start {}
    ["show-options", "-s", "-t", "%999", "escape-time"] =
    (["escape-time 10"].map bytes, none) := by parse_examples; decide +kernel

example : report start {}
    ["show-options", "-t", "%999"] =
    ([], some (bytes "no such session: %999")) := by parse_examples; decide +kernel

example : report start {}
    ["show-options", "-gp", "-t", "%999", "cursor-style"] =
    ([], some (bytes "no such pane: %999")) := by parse_examples; decide +kernel

example : report start {}
    ["set-option", "-q", "-t", "%999", "status", "off"] =
    ([], none) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "st", "1"] =
    ([], some (bytes "ambiguous option: st")) := by parse_examples; decide +kernel

example : report start at0
    ["show-options", "-g", "display-panes-colo"] =
    (["display-panes-colour themeblue"].map bytes, none) := by parse_examples; decide +kernel

example : report base8 at0
    ["show-options", "-sp", "-t", "%0", "base-index[0003]"] =
    (["base-index[3] 8"].map bytes, none) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "-q", "base-index[0003]", "5"] =
    ([], some (bytes "not an array: base-index[0003]")) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "-q", "base-index", "-1"] =
    ([], some (bytes "value is too small: -1")) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "buffer-limit", "999999999999999999999"] =
    ([], some (bytes "value is too large: 999999999999999999999")) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "base-index"] =
    ([], some (bytes "empty value")) := by parse_examples; decide +kernel

example : report base8 at0
    ["set-option", "-o", "base-index", "4"] =
    ([], some (bytes "already set: base-index")) := by parse_examples; decide +kernel

example : report base8 at0
    ["set-option", "-oq", "base-index", "4"] =
    ([], none) := by parse_examples; decide +kernel

example : report (mutate base8 at0 ["set-option", "-ou", "base-index"]) at0
    ["show-options", "-A", "base-index"] =
    (["base-index* 0"].map bytes, none) := by parse_examples; decide +kernel

example : report (mutate choice3 at0 ["set-option", "-o", "status"]) at0
    ["show-options", "status"] =
    (["status 3"].map bytes, none) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "status", ""] =
    ([], some (bytes "unknown value: ")) := by parse_examples; decide +kernel

example : report (mutate choice3 at0 ["set-option", "-gu", "status"]) at0
    ["show-options", "-g", "status"] =
    (["status on"].map bytes, none) := by parse_examples; decide +kernel

example : report (mutate start at0 ["set-option", "renumber-windows", ""]) at0
    ["show-options", "renumber-windows"] =
    (["renumber-windows on"].map bytes, none) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "default-shell", "relative"] =
    ([], some (bytes "not a suitable shell: relative")) := by parse_examples; decide +kernel

example : report (mutate start at0 ["set-option", "default-command", ""]) at0
    ["show-options", "-v", "default-command"] =
    ([""].map bytes, none) := by parse_examples; decide +kernel

example : report inheritedUser at0
    ["show-options", "-A", "@parent"] =
    (["@parent* outer"].map bytes, none) := by parse_examples; decide +kernel

example : report inheritedUser at0
    ["show-options", "@parent"] =
    ([], some (bytes "invalid option: @parent")) := by parse_examples; decide +kernel

example : report localUser at0
    ["show-options", "@parent[004]"] =
    (["@parent[4] inner"].map bytes, none) := by parse_examples; decide +kernel

example : report formatUser at0
    ["show-options", "@s"] =
    (["@s \"%1\""].map bytes, none) := by parse_examples; decide +kernel

example : report formatUser at0
    ["show-options", "-v", "@s"] =
    (["%1"].map bytes, none) := by parse_examples; decide +kernel

example : report overrides at0
    ["set-option", "-oU", "-t", "@0", "allow-rename"] =
    ([], some (bytes "already set: allow-rename")) := by parse_examples; decide +kernel

example : report paneUnset at0
    ["show-options", "-pA", "-t", "%0", "allow-rename"] =
    (["allow-rename* on"].map bytes, none) := by parse_examples; decide +kernel

example : report paneUnset at2
    ["show-options", "-pA", "-t", "%2", "allow-rename"] =
    (["allow-rename on"].map bytes, none) := by parse_examples; decide +kernel

example : report windowColours at1
    ["show-options", "-pA", "-t", "%1", "pane-colors"] =
    (["pane-colours[0]* red", "pane-colours[1]* blue"].map bytes, none) := by parse_examples; decide +kernel

example : report paneColours at1
    ["show-options", "-pA", "-t", "%1", "pane-colours[000]"] =
    (["pane-colours[0] "].map bytes, none) := by parse_examples; decide +kernel

example : report failedArray.world at1
    ["show-options", "-pA", "-t", "%1", "pane-colours"] =
    (["pane-colours[0] red"].map bytes, none) := by parse_examples; decide +kernel

example : report emptiedArray at1
    ["show-options", "-pA", "-t", "%1", "pane-colours"] =
    (["pane-colours"].map bytes, none) := by parse_examples; decide +kernel

example : report emptiedArray at1
    ["show-options", "-pv", "-t", "%1", "pane-colours"] =
    ([], none) := by parse_examples; decide +kernel

example : report emptiedArray at1
    ["show-options", "-pv", "-t", "%1", "pane-colours[0]"] =
    ([""].map bytes, none) := by parse_examples; decide +kernel

example : report windowColours at2
    ["show-options", "-pA", "-t", "%2"] =
    (["cursor-colour* ''", "cursor-style* default", "allow-rename* off", "pane-colours*"].map bytes, none) := by parse_examples; decide +kernel

example : report updatedEnvironment at0
    ["show-options", "update-environment"] =
    (["update-environment[0] a", "update-environment[1] \"b + c\"", "update-environment[2] a"].map bytes, none) := by parse_examples; decide +kernel

example : report updatedEnvironment at0
    ["show-options", "update-environment[99]"] =
    (["update-environment[99] ''"].map bytes, none) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "-q", "update-environment[4294967296]", "x"] =
    ([], none) := by parse_examples; decide +kernel

example : report invalidStyle.world at0
    ["show-options", "-A", "status-left-style"] =
    (["status-left-style default"].map bytes, none) := by parse_examples; decide +kernel

example : report appendStyle at0
    ["show-options", "status-style"] =
    (["status-style fg=red,bold"].map bytes, none) := by parse_examples; decide +kernel

example : report (mutate start at0 ["set-window-option", "-t", "@0", "clock-mode-color", "#AA00BB"]) at0
    ["show-window-options", "-t", "@0", "clock-mode-colour"] =
    (["clock-mode-colour \"#AA00BB\""].map bytes, none) := by parse_examples; decide +kernel

example : report (mutate start at0 ["set-option", "status-bg", "#AA00BB"]) at0
    ["show-options", "status-bg"] =
    (["status-bg #aa00bb"].map bytes, none) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "clock-mode-color", "none"] =
    ([], some (bytes "invalid colour: none")) := by parse_examples; decide +kernel

example : report (mutate start at0 ["set-option", "default-client-command", "display -p \"foo bar\""]) at0
    ["show-options", "default-client-command"] =
    (["default-client-command display-message -p \"foo bar\""].map bytes, none) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "default-client-command", "has-invalid-command"] =
    ([], some (bytes "unknown command: has-invalid-command")) := by parse_examples; decide +kernel

example : report hooks at0
    ["show-options", "-w", "-t", "@0"] =
    (["@a first", "@z ordinary", "pane-status-style bold", "aggressive-resize on"].map bytes, none) := by parse_examples; decide +kernel

example : report hooks at0
    ["show-options", "-wH", "-t", "@0"] =
    (["@a first", "@ev \"display-message U\"", "@z ordinary", "pane-status-style bold", "aggressive-resize on", "window-created[0] display-message hi,there", "window-created[1] display-message old"].map bytes, none) := by parse_examples; decide +kernel

example : report hooks at0
    ["show-hooks", "-w", "-t", "@0"] =
    (["@ev \"display-message U\"", "window-created[0] display-message hi,there", "window-created[1] display-message old"].map bytes, none) := by parse_examples; decide +kernel

example : report start at0
    ["set-hook", "-E", "nope"] =
    ([], some (bytes "event name must start with @")) := by parse_examples; decide +kernel

example : report start at0
    ["set-hook"] =
    ([], some (bytes "missing argument")) := by parse_examples; decide +kernel

example : report start at0
    ["set-hook", "-B", "@watch::foo"] =
    ([], some (bytes "outside the model")) := by parse_examples; decide +kernel

example : report start at0
    ["show-hooks", "-B", "@watch"] =
    ([], some (bytes "outside the model")) := by parse_examples; decide +kernel

example : report start at0
    ["show-options", "-F", "#{option_name}"] =
    ([], some (bytes "outside the model")) := by parse_examples; decide +kernel

example : report start at0
    ["show-window-options", "-F", "#{option_name}"] =
    ([], some (bytes "outside the model")) := by parse_examples; decide +kernel

example : report start at0
    ["show-hooks", "-F", "#{option_name}"] =
    ([], some (bytes "outside the model")) := by parse_examples; decide +kernel

example : report start {}
    ["set-option", "-gU", "allow-rename"] =
    ([], some (bytes "server exited unexpectedly")) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "-s", "user-keys[]", "a"] =
    ([], some (bytes "invalid option: user-keys[]")) := by parse_examples; decide +kernel

example : report start at0
    ["set-option", "-g", "prefix", "NotAKey"] =
    ([], some (bytes "bad key: NotAKey")) := by parse_examples; decide +kernel

example : report (mutate start at0 ["set-option", "-s", "copy-command", "xclip -in"]) at0
    ["show-options", "-s", "copy-command"] =
    (["copy-command \"xclip -in\""].map bytes, none) := by parse_examples; decide +kernel

example : report (mutate start at0 ["set-option", "-s", "escape-time", "25"]) at0
    ["show-options", "-sv", "escape-time"] =
    (["25"].map bytes, none) := by parse_examples; decide +kernel

example : report (mutate start at0 ["set-option", "-s", "focus-events", "1"]) at0
    ["show-options", "-s", "focus-events"] =
    (["focus-events on"].map bytes, none) := by parse_examples; decide +kernel

example : report start at0
    ["show-options", "-s", "codepoint-widths"] =
    (["codepoint-widths"].map bytes, none) := by parse_examples; decide +kernel

example : report start at0
    ["show-options", "-sv", "user-keys[99]"] =
    ([""].map bytes, none) := by parse_examples; decide +kernel

example : report (quoteUser "") at0
    ["show-options", "-s", "@q"] =
    (["@q ''"].map bytes, none) := by parse_examples; decide +kernel

example : report (quoteUser "say \"hi\"") at0
    ["show-options", "-s", "@q"] =
    (["@q \"say \\\"hi\\\"\""].map bytes, none) := by parse_examples; decide +kernel

example : report (quoteUser "a\"b\\c") at0
    ["show-options", "-s", "@q"] =
    (["@q 'a\"b\\\\c'"].map bytes, none) := by parse_examples; decide +kernel

example : report (quoteUser "a\x01b") at0
    ["show-options", "-s", "@q"] =
    (["@q a\\001b"].map bytes, none) := by parse_examples; decide +kernel

example : report (quoteUser "$HOME") at0
    ["show-options", "-s", "@q"] =
    (["@q \"\\$HOME\""].map bytes, none) := by parse_examples; decide +kernel

example : report (quoteUser "café 日本語") at0
    ["show-options", "-s", "@q"] =
    (["@q \"café 日本語\""].map bytes, none) := by parse_examples; decide +kernel

example :
    let w := mutate start at2 ["set-option", "-p", "pane-colours[0]", "red"]
    let after := execute w at2 ["set-option", "-pu", "pane-colours"]
    after.error = none ∧ report after.world at2 ["show-options", "-pA", "pane-colours"] =
      ([bytes "pane-colours"], none) := by parse_examples; decide +kernel

example :
    let after := execute start at0 ["set-hook", "-R", "@new", "ignored"]
    after.error = none ∧ report after.world at0 ["show-options", "-v", "@new"] =
      ([], some (bytes "invalid option: @new")) := by parse_examples; decide +kernel

example :
    let w := mutate start at0 ["set-option", "-s", "@ev", "ordinary"]
    let w := mutate w at0 ["set-hook", "-g", "@ev", "registered"]
    let w := mutate w at0 ["set-hook", "-gu", "@ev"]
    report w at0 ["show-options", "-s", "-H", "@ev"] =
      ([bytes "@ev ordinary"], none) ∧
    (report w at0 ["show-options", "-s"]).1.all (· != bytes "@ev ordinary") = true :=
  by parse_examples; decide +kernel

end Tmuxspec.Options
