import Tmuxspec.Options.TotalThm

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)
open Command

open Lean Elab Command in
elab "option_helpers " mod:ident ids:ident+ : command => do
  for id in ids do
    let decl := mkPrivateNameCore mod.getId (`Tmuxspec.Options ++ id.getId)
    modifyEnv fun env => addAlias env (`Tmuxspec.Options ++ id.getId) decl

option_helpers Tmuxspec.Options.Tree emptyEntry setScalar entryType numberType rejectUser
  signedWidth storeString storeNonString printNumber decimal lowerByte colourFromString commandAliases
  wrongType insertBy
option_helpers Tmuxspec.Options.TreeThm nodeTree_modify_self
option_helpers Tmuxspec.Options.TotalThm replace_reads modify_tree_present default_tree_present
  lookup_fixed_name lookup_only_origin

theorem scalar_site_table {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) {entry : Entry} (exactName : entry.name = row.name) :
    options_table_entry cat entry = some row := by
  simp [options_table_entry, exactName, site.builtin, site.recognized]

theorem scalar_site_read {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) :
    (get cat w node row.name).bind (fun (_, entry) => options_table_entry cat entry) = some row ∧
    (get cat w node row.name).any (fun (_, entry) => options_is_array cat entry) = false := by
  obtain ⟨owner, entry, eff, exactName⟩ := site.effective
  simp [eff, options_is_array, scalar_site_table site exactName, site.scalar]

theorem setScalar_at_site {cv : Convert} {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) (kind : Bytes) (valid : OptType → Bool)
    (typeOK : valid row.type = true) (value : Scalar) :
    ∃ base, setScalar cv cat w node row.name kind valid value =
      .ok (options_replace base node ⟨row.name, .scalar value⟩) ∧
      (nodeTree base node).isSome = true := by
  have validEntry (entry : Entry) (name : entry.name = row.name) :
      (!valid (entryType cat entry) || options_is_array cat entry) = false := by
    simp [entryType, options_is_array, scalar_site_table site name, site.scalar, typeOK]
  obtain ⟨owner, entry, effective, exactName⟩ := site.effective
  unfold setScalar
  cases loc : options_get_only cat w node row.name with
  | some found =>
    rw [get_from_parent, loc] at effective
    have same : some found = some (owner, entry) := effective
    cases same
    cases entry with
    | mk name previous =>
      change name = row.name at exactName
      subst name
      exact ⟨w, by simp [bind, Except.bind, pure, Except.pure, validEntry ⟨row.name, previous⟩ rfl], site.tree⟩
  | none =>
    rw [get_from_parent, loc] at effective
    cases par : parent w node with
    | none => simp [par] at effective
    | some p =>
      have inherited : get cat w p row.name = some (owner, entry) := by simpa [par] using effective
      have parentRow : options_parent_table_entry cat w node row.name = .ok (some row) := by
        simp [options_parent_table_entry, par, inherited, pure, Except.pure, scalar_site_table site exactName]
      let base := options_add cat w node (emptyEntry row)
      have baseTree : (nodeTree base node).isSome = true := by
        unfold base options_add options_replace
        apply modify_tree_present
        split
        · exact site.tree
        · exact modify_tree_present _ site.tree
      let filled := { emptyEntry row with value := .scalar (match row.type with
        | .string => .string (row.defaultStr.getD [])
        | .command => .command ((cv.parseCommand (commandAliases cat base) (row.defaultStr.getD [])).toOption.getD [])
        | _ => .number row.defaultNum) }
      have filledName : filled.name = row.name := rfl
      have read : options_get_only cat (options_default cv cat w node row) node row.name =
          some (node, filled) := by
        have actual := replace_reads cat base node filled baseTree
        unfold options_default
        simp only [site.scalar, Bool.false_eq_true, if_false]
        exact actual
      refine ⟨options_default cv cat w node row, ?_,
        default_tree_present cv cat w node row site.tree⟩
      simp [site.builtin, parentRow, read, bind, Except.bind, pure, Except.pure,
        validEntry filled filledName, filledName]

def scalarFlagArgument (cat : Catalog) (w : World) (node : Node) (name value : Bytes) :
    Except Bytes Int :=
  if value.isEmpty then
    (options_get_number cat w node name).map (fun n => if n == 0 then 1 else 0)
  else
    let lower := value.map lowerByte
    if [bytes "1", bytes "on", bytes "yes"].contains lower then .ok 1
    else if [bytes "0", bytes "off", bytes "no"].contains lower then .ok 0
    else .error (bytes "bad value: " ++ value)

def scalarArgument (cv : Convert) (cat : Catalog) (w : World) (node : Node) (row : Row)
    (value : Bytes) : Except Bytes Scalar :=
  match row.type with
  | .string => (options_from_string_check cv (some row) value).map (fun _ => .string value)
  | .flag => (scalarFlagArgument cat w node row.name value).map
      (fun n => .number (signedWidth 18446744073709551616 n))
  | .choice => (options_find_choice row value).map (fun n => .number (signedWidth 18446744073709551616 n))
  | .number =>
    (strtonumCause value row.minimum row.maximum).map (fun n => .number (signedWidth 18446744073709551616 n))
  | .key =>
    match cv.keyFromString value with
    | some n => .ok (.number (signedWidth 18446744073709551616 n))
    | none => .error (bytes "bad key: " ++ value)
  | .colour => (colourFromString cv value).map (fun n => .number (signedWidth 18446744073709551616 n))
  | .command => (cv.parseCommand (commandAliases cat w) value).map Scalar.command

def scalarText (cv : Convert) (row : Row) (value : Scalar) : Bytes :=
  match value with
  | .string text | .command text => text
  | .number n => printNumber cv row.type row.choices n false

theorem scalar_number_write {cv : Convert} {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) (typeOK : numberType row.type = true) (n : Int) :
    ∃ next, options_set_number cv cat w node row.name n = .ok next ∧
      options_get_only cat next node row.name =
        some (node, ⟨row.name, .scalar (.number (signedWidth 18446744073709551616 n))⟩) := by
  obtain ⟨base, written, tree⟩ := setScalar_at_site (cv := cv) site (bytes "number") numberType
    typeOK (.number (signedWidth 18446744073709551616 n))
  exact ⟨_, by simpa [options_set_number, rejectUser, site.builtin, bind, Except.bind, pure, Except.pure] using written,
    replace_reads _ _ _ _ tree⟩

theorem scalar_string_write {cv : Convert} {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) (kind : row.type = .string) (value : Bytes) :
    ∃ next, options_set_string cv cat w node row.name value false = .ok next ∧
      options_get_only cat next node row.name = some (node, ⟨row.name, .scalar (.string value)⟩) := by
  obtain ⟨base, written, tree⟩ := setScalar_at_site (cv := cv) site (bytes "string") (· == .string)
    (by simp [kind]) (.string value)
  have write : options_set_string cv cat w node row.name value false =
      .ok (options_replace base node ⟨row.name, .scalar (.string value)⟩) := by
    unfold options_set_string
    dsimp only
    split <;> simpa using written
  exact ⟨_, write, replace_reads cat base node ⟨row.name, .scalar (.string value)⟩ tree⟩

theorem scalar_get_string {cat : Catalog} {w base : World} {node : Node} {row : Row} {value : Bytes}
    (site : ScalarSite cat w node row) (kind : row.type = .string)
    (read : options_get_only cat base node row.name = some (node, ⟨row.name, .scalar (.string value)⟩)) :
    options_get_string cat base node row.name = .ok value := by
  have table := scalar_site_table site (entry := ⟨row.name, .scalar (.string value)⟩) rfl
  have effective := get_local_first cat base node row.name ⟨row.name, .scalar (.string value)⟩ read
  simp [options_get_string, effective, options_is_string, table, kind, pure, Except.pure]

theorem scalar_argument_writes {cv : Convert} {cat : Catalog} {w : World} {node : Node}
    {row : Row} {value : Bytes} {scalar : Scalar}
    (site : ScalarSite cat w node row)
    (oldString : row.type = .string → ∃ old, options_get_string cat w node row.name = .ok old)
    (accepted : scalarArgument cv cat w node row value = .ok scalar) :
    ∃ next, options_from_string cv cat w node (some row) row.name (some value) false = (next, none) ∧
      options_get_only cat next node row.name = some (node, ⟨row.name, .scalar scalar⟩) ∧
      options_to_string cv cat ⟨row.name, .scalar scalar⟩ none false = scalarText cv row scalar := by
  have table := scalar_site_table site (entry := ⟨row.name, .scalar scalar⟩) rfl
  have number (kind : numberType row.type = true) (n : Int)
      (eq : scalar = .number (signedWidth 18446744073709551616 n))
      (convert : storeNonString cv cat w node row row.name (some value) =
        options_set_number cv cat w node row.name n) :
      ∃ next, options_from_string cv cat w node (some row) row.name (some value) false = (next, none) ∧
        options_get_only cat next node row.name = some (node, ⟨row.name, .scalar scalar⟩) ∧
        options_to_string cv cat ⟨row.name, .scalar scalar⟩ none false = scalarText cv row scalar := by
    subst scalar
    obtain ⟨next, write, read⟩ := scalar_number_write site kind n (cv := cv)
    have ns : (row.type == .string) = false := by cases h : row.type <;> simp_all [numberType]
    exact ⟨next, by simp [options_from_string, ns, convert, write], read,
      by simp [options_to_string, options_value_to_string, table, scalarText]⟩
  cases kind : row.type with
  | string =>
    obtain ⟨old, got⟩ := oldString kind
    cases check : options_from_string_check cv (some row) value with
    | error => simp [scalarArgument, kind, check, Except.map] at accepted
    | ok checked =>
      have eq : scalar = .string value := by simpa [scalarArgument, kind, check, Except.map] using accepted.symm
      subst scalar
      obtain ⟨next, write, read⟩ := scalar_string_write site kind value (cv := cv)
      have gotNew := scalar_get_string site kind read
      exact ⟨next, by simp [options_from_string, kind, storeString, got, write, gotNew, check, Except.bind], read,
        by simp [options_to_string, options_value_to_string, table, kind, scalarText]⟩
  | number =>
    cases parsed : strtonumCause value row.minimum row.maximum with
    | error => simp [scalarArgument, kind, parsed, Except.map] at accepted
    | ok n =>
      exact number (by simp [kind, numberType]) n
        (by simpa [scalarArgument, kind, parsed, Except.map] using accepted.symm)
        (by simp [storeNonString, kind, parsed])
  | choice =>
    cases parsed : options_find_choice row value with
    | error => simp [scalarArgument, kind, parsed, Except.map] at accepted
    | ok n =>
      exact number (by simp [kind, numberType]) n
        (by simpa [scalarArgument, kind, parsed, Except.map] using accepted.symm)
        (by simp [storeNonString, kind, options_from_string_choice, parsed, bind, Except.bind])
  | key =>
    cases parsed : cv.keyFromString value with
    | none => simp [scalarArgument, kind, parsed] at accepted
    | some n =>
      exact number (by simp [kind, numberType]) n
        (by simpa [scalarArgument, kind, parsed] using accepted.symm)
        (by simp [storeNonString, kind, parsed])
  | colour =>
    cases parsed : colourFromString cv value with
    | error => simp [scalarArgument, kind, parsed, Except.map] at accepted
    | ok n =>
      exact number (by simp [kind, numberType]) n
        (by simp [scalarArgument, kind, parsed, Except.map] at accepted; exact accepted.symm)
        (by simp [storeNonString, kind, parsed, bind, Except.bind])
  | command =>
    cases parsed : cv.parseCommand (commandAliases cat w) value with
    | error => simp [scalarArgument, kind, parsed, Except.map] at accepted
    | ok text =>
      have eq : scalar = .command text := by simpa [scalarArgument, kind, parsed, Except.map] using accepted.symm
      subst scalar
      obtain ⟨base, write, tree⟩ := setScalar_at_site (cv := cv) site (bytes "command") (· == .command)
        (by simp [kind]) (.command text)
      have written : options_set_command cv cat w node row.name text =
          .ok (options_replace base node ⟨row.name, .scalar (.command text)⟩) := by
        simpa [options_set_command, rejectUser, site.builtin, bind, Except.bind, pure, Except.pure] using write
      exact ⟨options_replace base node ⟨row.name, .scalar (.command text)⟩,
        by simp [options_from_string, storeNonString, kind, parsed, bind, Except.bind, written],
        replace_reads cat base node ⟨row.name, .scalar (.command text)⟩ tree,
        by simp [options_to_string, options_value_to_string, table, kind, scalarText]⟩
  | flag =>
    have convert : storeNonString cv cat w node row row.name (some value) =
        (scalarFlagArgument cat w node row.name value).bind (options_set_number cv cat w node row.name) := by
      simp only [storeNonString, kind, options_from_string_flag, Option.getD_some, scalarFlagArgument]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
    cases parsed : scalarFlagArgument cat w node row.name value with
    | error => simp [scalarArgument, kind, parsed, Except.map] at accepted
    | ok n =>
      exact number (by simp [kind, numberType]) n
        (by simpa [scalarArgument, kind, parsed, Except.map] using accepted.symm)
        (by simp [convert, parsed, Except.bind])

theorem set_show {cv : Convert} {cat : Catalog} {w : World} {target : Target}
    {setter viewer : Tmuxspec.Parse.Cmd} {raw value : Bytes} {node : Node} {row : Row} {scalar : Scalar}
    (site : ScalarSite cat w node row)
    (setterKind : entryName setter = bytes "set-option" ∨ entryName setter = bytes "set-window-option")
    (setArgs : positionals setter = [raw, value]) (showArgs : positionals viewer = [raw])
    (plain : ['a', 'u', 'U', 'o', 'F'].all (fun flag => !has setter flag) = true)
    (resolved : resolve cat setter target (cv.expand raw) = .ok (node, row.name, none))
    (scope : scopeFlags setter = scopeFlags viewer)
    (valueOnly : has viewer 'v' = true)
    (format : (has viewer 'F' || (entryName viewer == bytes "show-hooks" && has viewer 'B')) = false)
    (oldString : row.type = .string → ∃ old, options_get_string cat w node row.name = .ok old)
    (accepted : scalarArgument cv cat w node row value = .ok scalar) :
    (setOption cv cat w target setter).error = none ∧
    (setOption cv cat w target setter).lines = [] ∧
    showOptions cv cat (setOption cv cat w target setter).world target viewer =
      ⟨(setOption cv cat w target setter).world, [scalarText cv row scalar], none⟩ := by
  obtain ⟨next, stored, read, printed⟩ := scalar_argument_writes site oldString accepted
  obtain ⟨eff, array⟩ := scalar_site_read site
  have nonhook : (entryName setter == bytes "set-hook") = false := by
    rcases setterKind with h | h <;> rw [h] <;> decide +kernel
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at plain
  obtain ⟨append, unset, panes, once, expand⟩ := plain
  have noArray : options_is_array cat ⟨row.name, .scalar scalar⟩ = false := by
    simp [options_is_array, scalar_site_table site (entry := ⟨row.name, .scalar scalar⟩) rfl, site.scalar]
  have succeeds : setOption cv cat w target setter = ⟨next, [], none⟩ := by
    simp [setOption, setPlan, nonhook, setArgs, expand, setAt, resolved, site.builtin,
      unset, panes, once, append, array, eff, bind, Except.bind, pure, Except.pure, applySet, stored]
  refine ⟨by rw [succeeds], by rw [succeeds], ?_⟩
  have showResolve : resolve cat viewer target (cv.expand raw) = .ok (node, row.name, none) := by
    simpa only [resolve, ← scope] using resolved
  simp [succeeds, showOptions, showLines, showArgs, format, showResolve, showNamed, picked,
    read, printEntry, noArray, printLine, valueOnly, printed]

theorem user_string_write {cv : Convert} {cat : Catalog} {w : World} {node : Node}
    {name value : Bytes} (user : isUser name = true) (fixed : options_map_name cat name = name)
    (tree : (nodeTree w node).isSome = true) :
    ∃ next, options_set_string cv cat w node name value false = .ok next ∧
      options_get_only cat next node name = some (node, ⟨name, .scalar (.string value)⟩) := by
  let new : Entry := ⟨name, .scalar (.string value)⟩
  have writeFrom (base : World) (kept : (nodeTree base node).isSome = true)
      (write : options_set_string cv cat w node name value false = .ok (options_replace base node new)) :
      ∃ next, options_set_string cv cat w node name value false = .ok next ∧
        options_get_only cat next node name = some (node, new) :=
    ⟨_, write, replace_reads cat base node new kept⟩
  cases loc : options_get_only cat w node name with
  | none =>
    let empty : Entry := ⟨name, .scalar (.string [])⟩
    let base := options_add cat w node empty
    have kept : (nodeTree base node).isSome = true := by
      unfold base options_add options_replace
      change (nodeTree (modifyTree (match options_get_only cat w node name with
        | none => w | some (_, e) => options_remove w node e.name) node _) node).isSome = true
      rw [loc]
      exact modify_tree_present _ tree
    apply writeFrom base kept
    simp [options_set_string, loc, setScalar, user, bind, Except.bind, pure, Except.pure, entryType,
      options_is_array, options_table_entry, empty, base, new]
  | some found =>
    obtain ⟨owner, e⟩ := found
    have same : e.name = name := by
      unfold options_get_only at loc
      cases hit : lookupEntries cat name (options_entries w node) with
      | none => simp [hit] at loc
      | some actual =>
        have eq : actual = e := by simpa [hit] using (congrArg (fun o => o.map Prod.snd) loc)
        exact eq ▸ lookup_fixed_name fixed hit
    have table : options_table_entry cat e = none := by simp [options_table_entry, same, user]
    apply writeFrom w tree
    have store : setScalar cv cat w node name (bytes "string") (· == .string) (.string value) =
        .ok (options_replace w node new) := by
      simp [setScalar, loc, bind, Except.bind, pure, Except.pure, entryType, options_is_array, table, same, new]
    unfold options_set_string
    dsimp only
    split <;> exact store

theorem set_show_user {cv : Convert} {cat : Catalog} {w : World} {target : Target}
    {setter viewer : Tmuxspec.Parse.Cmd} {raw name value : Bytes} {node : Node}
    (tree : (nodeTree w node).isSome = true)
    (user : isUser name = true) (fixed : options_map_name cat name = name)
    (setterKind : entryName setter = bytes "set-option" ∨ entryName setter = bytes "set-window-option")
    (setArgs : positionals setter = [raw, value]) (showArgs : positionals viewer = [raw])
    (plain : ['a', 'u', 'U', 'o', 'F'].all (fun flag => !has setter flag) = true)
    (resolved : resolve cat setter target (cv.expand raw) = .ok (node, name, none))
    (scope : scopeFlags setter = scopeFlags viewer)
    (valueOnly : has viewer 'v' = true)
    (format : (has viewer 'F' || (entryName viewer == bytes "show-hooks" && has viewer 'B')) = false) :
    (setOption cv cat w target setter).error = none ∧
    (setOption cv cat w target setter).lines = [] ∧
    showOptions cv cat (setOption cv cat w target setter).world target viewer =
      ⟨(setOption cv cat w target setter).world, [value], none⟩ := by
  obtain ⟨next, write, read⟩ := user_string_write (cv := cv) (w := w) (value := value) user fixed tree
  have nonhook : (entryName setter == bytes "set-hook") = false := by
    rcases setterKind with h | h <;> rw [h] <;> decide +kernel
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at plain
  obtain ⟨append, unset, panes, once, expand⟩ := plain
  have succeeds : setOption cv cat w target setter = ⟨next, [], none⟩ := by
    simp [setOption, setPlan, nonhook, setArgs, expand, setAt, resolved, user, unset, panes, once, append,
      bind, Except.bind, pure, Except.pure, requireValue, applySet, write, changeResult, success, Except.map]
  have showResolve : resolve cat viewer target (cv.expand raw) = .ok (node, name, none) := by
    simpa only [resolve, ← scope] using resolved
  simp [succeeds, showOptions, showLines, showArgs, format, showResolve, showNamed, picked, read, printEntry,
    options_is_array, options_table_entry, user, printLine, valueOnly, options_to_string, options_value_to_string]

theorem string_check_restores_effective {cv : Convert} {cat : Catalog} {w : World} {node : Node}
    {row : Row} {value old error : Bytes} (site : ScalarSite cat w node row) (kind : row.type = .string)
    (readOld : options_get_string cat w node row.name = .ok old)
    (rejected : options_from_string_check cv (some row) value = .error error) :
    let result := options_from_string cv cat w node (some row) row.name (some value) false
    result.2 = some error ∧ options_get_only cat result.1 node row.name =
      some (node, ⟨row.name, .scalar (.string old)⟩) := by
  obtain ⟨updated, write, read⟩ := scalar_string_write site kind value (cv := cv)
  have present : (nodeTree updated node).isSome = true := by
    cases found : nodeTree updated node with
    | none =>
      have empty : options_entries updated node = [] := by simp [options_entries, found]
      simp [options_get_only, empty, lookupEntries] at read
    | some tree => rfl
  have effective := get_local_first cat updated node row.name ⟨row.name, .scalar (.string value)⟩ read
  have updatedSite : ScalarSite cat updated node row :=
    ⟨present, site.builtin, site.recognized, site.scalar, node, _, effective, rfl⟩
  obtain ⟨restored, rollback, retained⟩ := scalar_string_write updatedSite kind old (cv := cv)
  have readNew := scalar_get_string site kind read
  simp [options_from_string, kind, storeString, readOld, write, readNew, rejected, rollback,
    Except.bind, Except.toOption, retained]

end Tmuxspec.Options
