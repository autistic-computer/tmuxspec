import Tmuxspec.Options.WorldThm

namespace Tmuxspec.Options

open Command
open Tmuxspec.Parse (bytes)

def ScalarTyped (row : Row) : Scalar → Prop
  | .string _ => row.type = .string
  | .command _ => row.type = .command
  | .number n =>
    match row.type with
    | .number => (row.minimum : Int) ≤ n ∧ n ≤ (row.maximum : Int)
    | .flag => n = 0 ∨ n = 1
    | .choice => 0 ≤ n ∧ n < (row.choices.length : Int)
    | .key | .colour => True
    | _ => False

def ValueTyped (row : Row) : Value → Prop
  | .scalar value => row.isArray = false ∧ ScalarTyped row value
  | .array items => row.isArray = true ∧ ∀ item ∈ items, ScalarTyped row item.2

def EntryTyped (cat : Catalog) (entry : Entry) : Prop :=
  ∀ row, options_table_entry cat entry = some row → ValueTyped row entry.value

def Typed (cat : Catalog) (w : World) : Prop :=
  AllTrees (fun t => ∀ entry ∈ t.entries, EntryTyped cat entry) w

theorem show_total_requires_inherit :
    let cv : Convert := ⟨fun _ => none, fun _ => [], fun _ => none, fun _ => [],
      fun _ => false, fun _ _ => false, fun _ => false, id, fun _ => .ok⟩
    let root : Tree := ⟨[⟨bytes "status", .scalar (.number 1)⟩]⟩
    let w : World := ⟨⟨[]⟩, root, ⟨[]⟩, [(0, ⟨[]⟩)], [], []⟩
    let index := Tmuxspec.Parse.table.toList.findIdx (fun e => e.name == bytes "show-options")
    let cmd := Tmuxspec.Parse.Cmd.mk index 0 0 [(118, ⟨1, false, []⟩)] [.text (bytes "status")]
    (showOptions cv catalog w { session := some 0 } cmd).lines = [] ∧
      (get catalog w (.session 0) (bytes "status")).any (fun (_, e) => !options_is_array catalog e) = true := by
  decide +kernel

option_helpers Tmuxspec.Options.Tree insertBy emptyEntry setItem assignParts assign compareKey
  firstGap splitParts unsignedMax signedWidth setScalar entryType numberType rejectUser
  storeString storeNonString colourFromString commandAliases containsBytes
option_helpers Tmuxspec.Options.TreeThm nodeTree_modify_self
option_helpers Tmuxspec.Options.TotalThm lookup_fixed_name

theorem typed_entry_mem {cat : Catalog} {w : World} (h : Typed cat w) {node : Node} {entry : Entry}
    (mem : entry ∈ options_entries w node) : EntryTyped cat entry := by
  cases tree : nodeTree w node with
  | none => simp [options_entries, tree] at mem
  | some t => exact allTrees_node h tree entry (by simpa [options_entries, tree] using mem)

theorem typed_replace {cat : Catalog} {w : World} (h : Typed cat w) (node : Node)
    (entry : Entry) (good : EntryTyped cat entry) : Typed cat (options_replace w node entry) := by
  apply allTrees_modify h
  intro t prev item mem
  rcases insertBy_member mem with rfl | old
  · exact good
  · exact prev _ old

theorem typed_remove {cat : Catalog} {w : World} (h : Typed cat w) (node : Node) (name : Bytes) :
    Typed cat (options_remove w node name) := by
  apply allTrees_modify h
  intro t prev entry mem
  exact prev entry (List.mem_filter.mp mem).1

theorem typed_add {cat : Catalog} {w : World} (h : Typed cat w) (node : Node) (entry : Entry)
    (good : EntryTyped cat entry) : Typed cat (options_add cat w node entry) := by
  unfold options_add
  apply typed_replace _ _ _ good
  split
  · exact h
  · exact typed_remove h _ _

theorem insertBy_replace_same {α β : Type} (cmp : β → β → Ordering) (key : α → β)
    (old new : α) (name : key old = key new) (refl : cmp (key new) (key new) = .eq)
    (xs : List α) :
    insertBy (fun a b => cmp (key a) (key b)) new (insertBy (fun a b => cmp (key a) (key b)) old xs) =
      insertBy (fun a b => cmp (key a) (key b)) new xs := by
  induction xs with
  | nil => simp [insertBy, name, refl]
  | cons hd tl ih =>
    cases h : cmp (key new) (key hd) <;> simp [insertBy, name, h, refl, ih]

theorem options_replace_replace (w : World) (node : Node) (old new : Entry)
    (name : old.name = new.name) :
    options_replace (options_replace w node old) node new = options_replace w node new := by
  have edit (t : Tree) :
      insertBy (fun a b : Entry => compare a.name b.name) new
        (insertBy (fun a b : Entry => compare a.name b.name) old t.entries) =
          insertBy (fun a b : Entry => compare a.name b.name) new t.entries :=
    insertBy_replace_same compare Entry.name old new name (by simp) _
  cases node <;> simp [options_replace, modifyTree, List.map_map, Function.comp_def, edit]
  all_goals
    intros
    split <;> simp_all [edit]

theorem setItem_typed (cv : Convert) (cat : Catalog) (w : World) (row : Row) (entry : Entry)
    (key : Key) (text : Option Bytes) (append : Bool) (arr : row.isArray = true)
    (typed : ValueTyped row entry.value) {next : Entry}
    (written : setItem cv cat w row entry key text append = .ok next) :
    next.name = entry.name ∧ ValueTyped row next.value := by
  have items : ∀ item ∈ options_array_items entry, ScalarTyped row item.2 := by
    cases entry with
    | mk name value =>
      cases value with
      | scalar scalar => simp [options_array_items]
      | array items => exact typed.2
  cases text with
  | none =>
    simp [setItem, pure, Except.pure] at written
    subst next
    exact ⟨rfl, arr, fun item mem => items item (List.mem_filter.mp mem).1⟩
  | some text =>
    have step (scalar : Scalar) (good : ScalarTyped row scalar)
        (eq : { entry with value := .array (insertBy (fun a b => compareKey a.1 b.1)
          (key, scalar) (options_array_items entry)) } = next) :
        next.name = entry.name ∧ ValueTyped row next.value := by
      subst next
      refine ⟨rfl, arr, fun item mem => ?_⟩
      rcases insertBy_member mem with rfl | old
      · exact good
      · exact items item old
    cases ty : row.type <;> simp only [setItem, ty, bind, Except.bind, pure, Except.pure] at written
    case string => exact step (.string _) ty (Except.ok.inj written)
    case command =>
      cases parsed : cv.parseCommand (commandAliases cat w) text with
      | error => simp [parsed, Except.map] at written
      | ok printed =>
        simp [parsed, Except.map] at written
        exact step (.command printed) ty written
    case colour =>
      cases parsed : colourFromString cv text with
      | error => simp [parsed, Except.map] at written
      | ok n =>
        simp [parsed, Except.map] at written
        exact step (.number n) (by simp [ScalarTyped, ty]) written
    all_goals cases written

theorem assignParts_typed (cv : Convert) (cat : Catalog) (w : World) (row : Row) (parts : List Bytes)
    (entry : Entry) (arr : row.isArray = true) (typed : ValueTyped row entry.value) :
    (assignParts cv cat w row entry parts).1.name = entry.name ∧
      ValueTyped row (assignParts cv cat w row entry parts).1.value := by
  induction parts generalizing entry with
  | nil => exact ⟨rfl, typed⟩
  | cons part rest ih =>
    unfold assignParts
    dsimp only
    split
    · exact ⟨rfl, typed⟩
    · split
      · rename_i next written
        obtain ⟨same, good⟩ := setItem_typed cv cat w row entry _ _ _ arr typed written
        obtain ⟨nm, ok⟩ := ih next good
        exact ⟨nm.trans same, ok⟩
      · exact ⟨rfl, typed⟩

theorem assign_typed (cv : Convert) (cat : Catalog) (w : World) (row : Row) (entry : Entry)
    (text : Bytes) (arr : row.isArray = true) (typed : ValueTyped row entry.value) :
    (assign cv cat w row entry text).1.name = entry.name ∧
      ValueTyped row (assign cv cat w row entry text).1.value := by
  unfold assign
  split
  · exact ⟨rfl, typed⟩
  · dsimp only
    split
    · split
      · exact setItem_typed cv cat w row entry _ _ _ arr typed (by assumption)
      · exact ⟨rfl, typed⟩
    · exact assignParts_typed cv cat w row _ entry arr typed

def DefaultTyped (row : Row) : Prop :=
  match row.type with
  | .string | .command | .key | .colour => True
  | _ => ScalarTyped row (.number row.defaultNum)

instance (row : Row) : Decidable (DefaultTyped row) := by
  unfold DefaultTyped
  cases h : row.type <;> simp [ScalarTyped, h] <;> infer_instance

set_option maxRecDepth 16384 in
theorem catalog_typed_defaults (row : Row) (member : row ∈ catalog.rows.toList) : DefaultTyped row := by
  have check : catalog.rows.toList.all (fun r => decide (DefaultTyped r)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check row member)

theorem typed_catalog_default {cv : Convert} {w : World} (h : Typed catalog w)
    (node : Node) (row : Row) (member : row ∈ catalog.rows.toList) :
    Typed catalog (options_default cv catalog w node row) := by
  let entry := emptyEntry row
  let seeded := options_add catalog w node entry
  let defaultText := row.defaultStr.getD []
  let filled := if row.isArray then
      match row.defaultArr with
      | none => (assign cv catalog seeded row entry defaultText).1
      | some parts =>
        parts.zipIdx.foldl (fun e (part, i) =>
          match setItem cv catalog seeded row e (.index (i % (unsignedMax + 1))) (some part) false with
          | .ok next => next | .error _ => e) entry
    else
      { entry with value := .scalar (match row.type with
        | .string => .string defaultText
        | .command => .command ((cv.parseCommand (commandAliases catalog seeded) defaultText).toOption.getD [])
        | _ => .number row.defaultNum) }
  have result : filled.name = row.name ∧ ValueTyped row filled.value := by
    unfold filled
    by_cases arr : row.isArray = true
    · simp only [arr, if_true]
      have empty : ValueTyped row entry.value := by
        simp [entry, emptyEntry, arr, ValueTyped]
      cases arrParts : row.defaultArr with
      | none => exact assign_typed cv catalog seeded row entry defaultText arr empty
      | some parts =>
        simp only [arrParts]
        generalize parts.zipIdx = inputs
        have writes (inputs : List (Bytes × Nat)) (e : Entry)
            (same : e.name = row.name) (good : ValueTyped row e.value) :
            let out := inputs.foldl (fun e (part, i) =>
              match setItem cv catalog seeded row e (.index (i % (unsignedMax + 1))) (some part) false with
              | .ok next => next | .error _ => e) e
            out.name = row.name ∧ ValueTyped row out.value := by
          induction inputs generalizing e with
          | nil => exact ⟨same, good⟩
          | cons hd tl ih =>
            obtain ⟨part, i⟩ := hd
            simp only [List.foldl_cons]
            cases write : setItem cv catalog seeded row e (.index (i % (unsignedMax + 1))) (some part) false with
            | error => exact ih e same good
            | ok next =>
              obtain ⟨eq, valid⟩ := setItem_typed cv catalog seeded row e _ _ _ arr good write
              exact ih next (eq.trans same) valid
        exact writes inputs entry rfl empty
    · have no : row.isArray = false := Bool.eq_false_iff.mpr arr
      have ok := catalog_typed_defaults row member
      cases ty : row.type <;> simp_all [entry, emptyEntry, ValueTyped, ScalarTyped, DefaultTyped]
  have valid : EntryTyped catalog filled := by
    intro r hit
    have same : r = row := by
      have table : options_table_entry catalog filled = some row := by
        simp [options_table_entry, result.1, catalog_builtin_names row member, (catalog_matches_row row member).2]
      exact Option.some.inj (hit.symm.trans table)
    subst r
    exact result.2
  change Typed catalog (options_replace seeded node filled)
  unfold seeded options_add
  split
  · rw [options_replace_replace _ _ _ _ (show entry.name = filled.name from result.1.symm)]
    exact typed_replace h _ _ valid
  · rw [options_replace_replace _ _ _ _ (show entry.name = filled.name from result.1.symm)]
    exact typed_replace (typed_remove h _ _) _ _ valid

theorem local_name_fixed {cat : Catalog} {w : World} {node owner : Node} {name : Bytes} {entry : Entry}
    (fixed : options_map_name cat name = name)
    (found : options_get_only cat w node name = some (owner, entry)) : entry.name = name := by
  unfold options_get_only at found
  cases hit : lookupEntries cat name (options_entries w node) with
  | none => simp [hit] at found
  | some e =>
    have same : e = entry := by simpa [hit] using (congrArg (fun o => o.map Prod.snd) found)
    exact same ▸ lookup_fixed_name fixed hit

theorem effective_name_fixed {cat : Catalog} {w : World} {node owner : Node} {name : Bytes} {entry : Entry}
    (fixed : options_map_name cat name = name)
    (found : get cat w node name = some (owner, entry)) : entry.name = name := by
  obtain ⟨n, localEntry⟩ := get_entry_mem found
  exact local_name_fixed fixed localEntry

theorem setScalar_typed {cv : Convert} {w next : World} {node : Node} {name kind : Bytes}
    {test : OptType → Bool} {scalar : Scalar} (h : Typed catalog w)
    (good : ∀ e row, options_table_entry catalog e = some row →
      (options_map_name catalog name = name → e.name = name) →
      row.isArray = false → test row.type = true → ScalarTyped row scalar)
    (written : setScalar cv catalog w node name kind test scalar = .ok next) :
    Typed catalog next := by
  have finish (base : World) (e : Entry) (valid : (!test (entryType catalog e) || options_is_array catalog e) = false)
      (canonical : options_map_name catalog name = name → e.name = name)
      (prev : Typed catalog base) : Typed catalog (options_replace base node { e with value := .scalar scalar }) := by
    apply typed_replace prev
    intro row table
    have hit : options_table_entry catalog e = some row := table
    obtain ⟨kind, shape⟩ : test row.type = true ∧ row.isArray = false := by
      simpa [entryType, options_is_array, hit] using valid
    exact ⟨shape, good e row hit canonical shape kind⟩
  unfold setScalar at written
  cases loc : options_get_only catalog w node name with
  | some found =>
    obtain ⟨owner, e⟩ := found
    simp only [loc, pure, Except.pure, bind, Except.bind] at written
    split at written
    · cases written
    · rename_i check
      cases written
      exact finish w e (Bool.eq_false_iff.mpr check) (fun fixed => local_name_fixed fixed loc) h
  | none =>
    by_cases user : isUser name = true
    · simp only [loc, user, ite_true, pure, Except.pure, bind, Except.bind] at written
      split at written
      · cases written
      · rename_i check
        cases written
        exact finish _ _ (Bool.eq_false_iff.mpr check) (fun _ => rfl)
          (typed_add h node _ (by simp [EntryTyped, options_table_entry, user]))
    · have notUser := Bool.eq_false_iff.mpr user
      cases p : options_parent_table_entry catalog w node name with
      | error => simp [loc, notUser, p, bind, Except.bind] at written
      | ok row =>
        cases row with
        | none => simp [loc, notUser, p, bind, Except.bind] at written
        | some row =>
          have source : ∃ target owner e, get catalog w target name = some (owner, e) ∧
              options_table_entry catalog e = some row := by
            cases par : parent w node with
            | none => simp [options_parent_table_entry, par] at p
            | some target =>
              cases found : get catalog w target name with
              | none => simp [options_parent_table_entry, par, found] at p
              | some located =>
                obtain ⟨owner, e⟩ := located
                exact ⟨target, owner, e, found, by simpa [options_parent_table_entry, par, found, pure, Except.pure] using p⟩
          obtain ⟨target, owner, source, found, table⟩ := source
          obtain ⟨member, same⟩ := table_row_member table
          cases created : options_get_only catalog (options_default cv catalog w node row) node row.name with
          | none => simp [loc, notUser, p, created, bind, Except.bind] at written
          | some located =>
            obtain ⟨owner, e⟩ := located
            simp only [loc, notUser, Bool.false_eq_true, ite_false, p, created,
              pure, Except.pure, bind, Except.bind] at written
            split at written
            · cases written
            · rename_i check
              cases written
              apply finish _ e (Bool.eq_false_iff.mpr check) _ (typed_catalog_default h node row member)
              intro fixed
              exact (local_name_fixed (catalog_fixed_names row member) created).trans
                (same.trans (effective_name_fixed fixed found))

theorem typed_set_string {cv : Convert} {w next : World} {node : Node} {name text : Bytes} {append : Bool}
    (h : Typed catalog w) (written : options_set_string cv catalog w node name text append = .ok next) :
    Typed catalog next := by
  unfold options_set_string at written
  exact setScalar_typed h (by intro e row rowAt canonical shape test; simpa [ScalarTyped] using test) written

theorem typed_set_number {cv : Convert} {w next : World} {node : Node} {row : Row} {n : Int}
    (h : Typed catalog w) (member : row ∈ catalog.rows.toList)
    (good : ScalarTyped row (.number (signedWidth 18446744073709551616 n)))
    (written : options_set_number cv catalog w node row.name n = .ok next) :
    Typed catalog next := by
  have write : setScalar cv catalog w node row.name (bytes "number") numberType
      (.number (signedWidth 18446744073709551616 n)) = .ok next := by
    simpa [options_set_number, rejectUser, catalog_builtin_names row member, bind, Except.bind, pure, Except.pure] using written
  apply setScalar_typed h _ write
  intro e actual table canonical _ _
  have same := canonical (catalog_fixed_names row member)
  have expected : options_table_entry catalog e = some row := by
    simp [options_table_entry, same, catalog_builtin_names row member, (catalog_matches_row row member).2]
  have eq : actual = row := Option.some.inj (table.symm.trans expected)
  exact eq.symm ▸ good

theorem typed_chart_world (cv : Convert) :
    Typed catalog (catalog.rows.foldl (fun w row =>
      let w := if row.server then options_default cv catalog w .server row else w
      let w := if row.session then options_default cv catalog w .globalSession row else w
      if row.window then options_default cv catalog w .globalWindow row else w)
      ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩) := by
  rw [← Array.foldl_toList]
  let seed := fun w (row : Row) =>
    let w := if row.server then options_default cv catalog w .server row else w
    let w := if row.session then options_default cv catalog w .globalSession row else w
    if row.window then options_default cv catalog w .globalWindow row else w
  have fold (rows : List Row) (w : World) (h : Typed catalog w)
      (member : ∀ row ∈ rows, row ∈ catalog.rows.toList) : Typed catalog (rows.foldl seed w) := by
    induction rows generalizing w with
    | nil => exact h
    | cons row rest ih =>
      apply ih
      · have present := member row List.mem_cons_self
        have extend (w : World) (h : Typed catalog w) (b : Bool) (node : Node) :
            Typed catalog (if b then options_default cv catalog w node row else w) := by
          split
          · exact typed_catalog_default h node row present
          · exact h
        exact extend _ (extend _ (extend _ h row.server .server) row.session .globalSession) row.window .globalWindow
      · intro r mem
        exact member r (List.mem_cons_of_mem _ mem)
  apply fold
  · simp [Typed, AllTrees]
  · intro row member
    exact member

theorem typed_startup_string {cv : Convert} {w : World} (h : Typed catalog w)
    (node : Node) (name text : Bytes) :
    Typed catalog ((options_set_string cv catalog w node name text false).toOption.getD w) := by
  cases written : options_set_string cv catalog w node name text false with
  | error => exact h
  | ok next => exact typed_set_string h written

theorem typed_startup_choice {cv : Convert} {w : World} (h : Typed catalog w)
    (node : Node) (row : Row) (member : row ∈ catalog.rows.toList) (kind : row.type = .choice)
    (twoChoices : 2 ≤ row.choices.length) (b : Bool) :
    Typed catalog ((options_set_number cv catalog w node row.name (if b then 1 else 0)).toOption.getD w) := by
  cases written : options_set_number cv catalog w node row.name (if b then 1 else 0) with
  | error => exact h
  | ok next =>
    apply typed_set_number h member _ written
    cases b <;> simp [ScalarTyped, kind, signedWidth] <;> omega

set_option maxRecDepth 16384 in
theorem startup_choice_rows (name : Bytes) (mode : name = bytes "status-keys" ∨ name = bytes "mode-keys") :
    ∃ row ∈ catalog.rows.toList, row.name = name ∧ row.type = .choice ∧ 2 ≤ row.choices.length := by
  have checked (name : Bytes) (existsRow : catalog.rows.toList.any (fun r =>
      r.name == name && r.type == .choice && decide (2 ≤ r.choices.length)) = true) :
      ∃ row ∈ catalog.rows.toList, row.name = name ∧ row.type = .choice ∧ 2 ≤ row.choices.length := by
    obtain ⟨r, mem, hit⟩ := List.any_eq_true.mp existsRow
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
    exact ⟨r, mem, hit.1.1, hit.1.2, hit.2⟩
  rcases mode with rfl | rfl <;> exact checked _ (by decide +kernel)

theorem initial_typed (cv : Convert) (startup : Startup) : Typed catalog (initial cv catalog startup) := by
  unfold initial
  dsimp only
  have seeded := typed_startup_string (cv := cv) (typed_chart_world cv) .globalSession (bytes "default-shell") startup.shell
  cases editorFound : startup.editor with
  | none => exact seeded
  | some editor =>
    have editorTyped := typed_startup_string (cv := cv) seeded .server (bytes "editor") editor
    obtain ⟨status, statusMem, statusName, statusTy, statusChoices⟩ := startup_choice_rows (bytes "status-keys") (.inl rfl)
    obtain ⟨mode, modeMem, modeName, modeTy, modeChoices⟩ := startup_choice_rows (bytes "mode-keys") (.inr rfl)
    have checked := typed_startup_choice (cv := cv) editorTyped .globalSession status statusMem statusTy statusChoices
      (containsBytes (bytes "vi") (editor.reverse.takeWhile (· != 47)).reverse)
    rw [statusName] at checked
    have both := typed_startup_choice (cv := cv) checked .globalWindow mode modeMem modeTy modeChoices
      (containsBytes (bytes "vi") (editor.reverse.takeWhile (· != 47)).reverse)
    simpa only [modeName] using both

theorem typed_set_command {cv : Convert} {w next : World} {node : Node} {name text : Bytes}
    (h : Typed catalog w) (written : options_set_command cv catalog w node name text = .ok next) :
    Typed catalog next := by
  unfold options_set_command at written
  cases user : rejectUser name <;> simp [user, bind, Except.bind] at written
  exact setScalar_typed h (by intro e row rowAt canonical shape test; simpa [ScalarTyped] using test) written

theorem signedWidth_identity (modulus n : Int)
    (lo : -(modulus / 2) ≤ n) (hi : n < modulus - modulus / 2) :
    signedWidth modulus n = n := by
  unfold signedWidth
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

option_helpers Tmuxspec.Options.Tree digits

theorem strtonumCause_bounded {text : Bytes} {lo hi n : Int}
    (parsed : strtonumCause text lo hi = .ok n) :
    lo ≤ n ∧ n ≤ hi ∧ -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 := by
  unfold strtonumCause at parsed
  dsimp only at parsed
  repeat' first | contradiction | split at parsed
  all_goals cases parsed <;>
    simp_all only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] <;> simp

option_helpers Tmuxspec.Options.Tree printNumber decimal

theorem scalar_number_text {cv : Convert} {cat : Catalog} {w : World} {node : Node}
    {row : Row} {value : Bytes} {n : Int} (kind : row.type = .number)
    (parsed : strtonumCause value row.minimum row.maximum = .ok n) :
    scalarArgument cv cat w node row value = .ok (.number n) ∧
      scalarText cv row (.number n) = bytes (toString n) := by
  obtain ⟨_, _, lo, hi⟩ := strtonumCause_bounded parsed
  have width := signedWidth_identity 18446744073709551616 n (by omega) (by omega)
  simp [scalarArgument, kind, parsed, Except.map, width, scalarText, printNumber, decimal]

theorem choice_index_of_parse {row : Row} {text : Bytes} {n : Int}
    (parsed : options_find_choice row text = .ok n) :
    0 ≤ n ∧ n < (row.choices.length : Int) := by
  let candidates := row.choices.zipIdx.filter (·.1 == text)
  cases last : candidates.getLast? with
  | none =>
    change (match candidates.getLast? with
      | some (_, i) => Except.ok (Int.ofNat i)
      | none => Except.error (bytes "unknown value: " ++ text)) = Except.ok n at parsed
    simp [last] at parsed
  | some pair =>
    obtain ⟨value, i⟩ := pair
    change (match candidates.getLast? with
      | some (_, i) => Except.ok (Int.ofNat i)
      | none => Except.error (bytes "unknown value: " ++ text)) = Except.ok n at parsed
    simp [last] at parsed
    have member : (value, i) ∈ candidates := by
      obtain ⟨before, eq⟩ := List.getLast?_eq_some_iff.mp last
      simp [eq]
    obtain ⟨_, bound, _⟩ := List.mem_zipIdx (List.mem_filter.mp member).1
    omega

set_option maxRecDepth 16384 in
theorem catalog_choice_width (row : Row) (member : row ∈ catalog.rows.toList) (kind : row.type = .choice) :
    2 ≤ row.choices.length ∧ row.choices.length ≤ 2147483648 := by
  have checked : catalog.rows.toList.all (fun r => r.type != .choice ||
      decide (2 ≤ r.choices.length ∧ r.choices.length ≤ 2147483648)) = true := by decide +kernel
  simpa [kind] using List.all_eq_true.mp checked row member

theorem typed_lookup_number {w : World} {node : Node} {row : Row} {n : Int}
    (h : Typed catalog w) (member : row ∈ catalog.rows.toList)
    (read : options_get_number catalog w node row.name = .ok n) : ScalarTyped row (.number n) := by
  cases found : get catalog w node row.name with
  | none => simp [options_get_number, found] at read
  | some located =>
    obtain ⟨owner, entry⟩ := located
    have name := effective_name_fixed (catalog_fixed_names row member) found
    have table : options_table_entry catalog entry = some row := by
      simp [options_table_entry, name, catalog_builtin_names row member, (catalog_matches_row row member).2]
    obtain ⟨source, localEntry⟩ := get_entry_mem found
    have shape := typed_entry_mem h (local_entry_member localEntry) row table
    cases val : entry.value with
    | array => simp [options_get_number, found, val] at read <;> split at read <;> cases read
    | scalar scalar =>
      cases scalar with
      | string => simp [options_get_number, found, val] at read <;> split at read <;> cases read
      | command => simp [options_get_number, found, val] at read <;> split at read <;> cases read
      | number i =>
        have eq : i = n := by
          unfold options_get_number at read
          simp only [found] at read
          split at read
          · cases read
          · simpa [val, pure, Except.pure] using read
        subst n
        rw [val] at shape
        exact shape.2

theorem typed_storeNonString {cv : Convert} {w next : World} {node : Node} {row : Row}
    {value : Option Bytes} (h : Typed catalog w) (member : row ∈ catalog.rows.toList)
    (written : storeNonString cv catalog w node row row.name value = .ok next) :
    Typed catalog next := by
  have flag (n : Int) (good : n = 0 ∨ n = 1) (kind : row.type = .flag)
      (write : options_set_number cv catalog w node row.name n = .ok next) : Typed catalog next := by
    apply typed_set_number h member _ write
    rcases good with rfl | rfl <;> simp [ScalarTyped, kind, signedWidth]
  cases kind : row.type with
  | flag =>
    simp only [storeNonString, kind, options_from_string_flag] at written
    split at written
    · cases read : options_get_number catalog w node row.name <;>
        simp [read, Except.map, bind, Except.bind] at written
      apply flag _ _ kind written
      split <;> simp
    · split at written
      · exact flag 1 (.inr rfl) kind written
      · split at written
        · exact flag 0 (.inl rfl) kind written
        · cases written
  | choice =>
    obtain ⟨two, max⟩ := catalog_choice_width row member kind
    have choice (n : Int) (lo : 0 ≤ n) (hi : n < (row.choices.length : Int))
        (write : options_set_number cv catalog w node row.name n = .ok next) : Typed catalog next := by
      apply typed_set_number h member _ write
      rw [signedWidth_identity _ _ (by omega) (by omega)]
      simpa [ScalarTyped, kind] using And.intro lo hi
    cases value with
    | some text =>
      cases parsed : options_find_choice row text with
      | error => simp [storeNonString, kind, options_from_string_choice, parsed, bind, Except.bind] at written
      | ok n =>
        simp [storeNonString, kind, options_from_string_choice, parsed, bind, Except.bind] at written
        exact choice n (choice_index_of_parse parsed).1 (choice_index_of_parse parsed).2 written
    | none =>
      cases parsed : options_get_number catalog w node row.name with
      | error => simp [storeNonString, kind, options_from_string_choice, parsed, Except.map, bind, Except.bind] at written
      | ok n =>
        have hOld : 0 ≤ n ∧ n < (row.choices.length : Int) := by
          simpa [ScalarTyped, kind] using typed_lookup_number h member parsed
        have normalized := signedWidth_identity 4294967296 n (by omega) (by omega)
        simp only [storeNonString, kind, options_from_string_choice, parsed, Except.map, bind, Except.bind,
          normalized] at written
        apply choice _ _ _ written
        all_goals (repeat' split) <;> simp_all <;> omega
  | number =>
    cases value with
    | none => simp [storeNonString, kind] at written
    | some text =>
      cases parsed : strtonumCause text row.minimum row.maximum with
      | error => simp [storeNonString, kind, parsed] at written
      | ok n =>
        simp [storeNonString, kind, parsed] at written
        obtain ⟨lo, hi, min, max⟩ := strtonumCause_bounded parsed
        apply typed_set_number h member _ written
        rw [signedWidth_identity _ _ (by omega) (by omega)]
        simpa [ScalarTyped, kind] using And.intro lo hi
  | key =>
    cases value with
    | none => simp [storeNonString, kind] at written
    | some text =>
      cases parsed : cv.keyFromString text with
      | none => simp [storeNonString, kind, parsed] at written
      | some n =>
        simp [storeNonString, kind, parsed] at written
        exact typed_set_number h member (by simp [ScalarTyped, kind]) written
  | colour =>
    cases value with
    | none => simp [storeNonString, kind] at written
    | some text =>
      cases parsed : colourFromString cv text with
      | error => simp [storeNonString, kind, parsed, bind, Except.bind] at written
      | ok n =>
        simp [storeNonString, kind, parsed, bind, Except.bind] at written
        exact typed_set_number h member (by simp [ScalarTyped, kind]) written
  | command =>
    cases value with
    | none => simp [storeNonString, kind] at written
    | some text =>
      cases parsed : cv.parseCommand (commandAliases catalog w) text with
      | error => simp [storeNonString, kind, parsed, bind, Except.bind] at written
      | ok result =>
        simp [storeNonString, kind, parsed, bind, Except.bind] at written
        exact typed_set_command h written
  | string => cases value <;> simp [storeNonString, kind] at written

theorem typed_storeString {cv : Convert} {w : World} (h : Typed catalog w) (node : Node)
    (row : Row) (name : Bytes) (value : Option Bytes) (append : Bool) :
    Typed catalog (storeString cv catalog w node (some row) name value append).1 := by
  cases read : options_get_string catalog w node name with
  | error => simpa [storeString, read] using h
  | ok old =>
    cases write : options_set_string cv catalog w node name (value.getD (bytes "(null)")) append with
    | error => simpa [storeString, read, write] using h
    | ok updated =>
      have kept := typed_set_string h write
      cases check : (options_get_string catalog updated node name).bind (options_from_string_check cv (some row)) with
      | ok => simpa [storeString, read, write, check] using kept
      | error =>
        cases rollback : options_set_string cv catalog updated node name old false with
        | error => simpa [storeString, read, write, check, rollback, Except.toOption] using kept
        | ok next => simpa [storeString, read, write, check, rollback, Except.toOption] using typed_set_string kept rollback

theorem typed_from_string {cv : Convert} {w : World} (h : Typed catalog w) (node : Node)
    (row : Row) (member : row ∈ catalog.rows.toList) (value : Option Bytes) (append : Bool) :
    Typed catalog (options_from_string cv catalog w node (some row) row.name value append).1 := by
  by_cases ty : row.type = .string
  · cases value with
    | none => simpa [options_from_string, ty] using h
    | some text => simpa [options_from_string, ty] using typed_storeString (cv := cv) h node row row.name (some text) append
  · have ns : (row.type == .string) = false := by simpa using ty
    cases written : storeNonString cv catalog w node row row.name value with
    | error => simpa [options_from_string, ns, written] using h
    | ok next => simpa [options_from_string, ns, written] using typed_storeNonString h member written

theorem typed_array_clear {cat : Catalog} {entry : Entry} (good : EntryTyped cat entry) :
    EntryTyped cat (options_array_clear entry) := by
  rcases entry with ⟨name, scalar | items⟩
  · exact good
  · intro row hit
    have typed := good row (show options_table_entry cat ⟨name, .array items⟩ = some row from hit)
    exact ⟨typed.1, by simp⟩

theorem entry_typed_of_write {cat : Catalog} {entry next : Entry} {r : Row}
    (found : options_table_entry cat entry = some r) (same : next.name = entry.name)
    (good : ValueTyped r next.value) : EntryTyped cat next := by
  intro row hit
  have hit' : options_table_entry cat next = some r := by simpa [options_table_entry, same] using found
  have eq := Option.some.inj (hit'.symm.trans hit)
  exact eq ▸ good

theorem typed_array_set {cv : Convert} {cat : Catalog} {w : World} {entry next : Entry}
    {raw : Bytes} {value : Option Bytes} {append : Bool} (good : EntryTyped cat entry)
    (written : options_array_set cv cat w entry raw value append = .ok next) : EntryTyped cat next := by
  cases found : options_table_entry cat entry with
  | none => simp [options_array_set, found] at written
  | some row =>
    cases arr : row.isArray with
    | false => simp [options_array_set, found, arr] at written <;> cases written
    | true =>
      cases key : options_array_correct_key raw with
      | none => simp [options_array_set, found, arr, key] at written
      | some normalized =>
        have write : setItem cv cat w row entry normalized value append = .ok next := by
          simpa [options_array_set, found, arr, key] using written
        obtain ⟨same, typed⟩ := setItem_typed cv cat w row entry normalized value append arr (good row found) write
        exact entry_typed_of_write found same typed

theorem typed_array_assign (cv : Convert) (cat : Catalog) (w : World) (entry : Entry) (text : Bytes)
    (good : EntryTyped cat entry) : EntryTyped cat (options_array_assign cv cat w entry text).1 := by
  unfold options_array_assign
  split
  · rename_i row found
    split
    · rename_i arr
      obtain ⟨same, typed⟩ := assign_typed cv cat w row entry text arr (good row found)
      exact entry_typed_of_write found same typed
    · exact good
  · exact good

theorem typed_remove_or_default {cv : Convert} {w next : World} {located : Located} {key : Option Key}
    (h : Typed catalog w) (good : EntryTyped catalog located.2)
    (written : options_remove_or_default cv catalog w located key = .ok next) : Typed catalog next := by
  obtain ⟨node, entry⟩ := located
  cases key with
  | some k =>
    cases up : options_array_set cv catalog w entry (keyBytes k) none false <;>
      simp [options_remove_or_default, up, Except.map] at written
    subst next
    exact typed_replace h _ _ (typed_array_set good up)
  | none =>
    cases node <;> cases found : options_table_entry catalog entry <;>
      simp [options_remove_or_default, found] at written <;> subst next
    all_goals first | exact typed_catalog_default h _ _ (table_row_member found).1 | exact typed_remove h _ _

theorem typed_unsetPanes (cv : Convert) (name : Bytes) (key : Option Key) (w : World) (ids : List Nat)
    (h : Typed catalog w) : Typed catalog (unsetPanes cv catalog name key w ids).world := by
  induction ids generalizing w with
  | nil => exact h
  | cons id rest ih =>
    unfold unsetPanes
    split
    · exact ih w h
    · rename_i loc found
      split
      · rename_i next written
        exact ih next (typed_remove_or_default h (typed_entry_mem h (local_entry_member found)) written)
      · exact h

theorem typed_setArray {cv : Convert} {w : World} (h : Typed catalog w) (node : Node)
    (entry : Entry) (key : Option Key) (text : Bytes) (append : Bool) (good : EntryTyped catalog entry) :
    Typed catalog (setArray cv catalog w node entry key text append).world := by
  cases key with
  | some key =>
    cases up : options_array_set cv catalog w entry (keyBytes key) (some text) append with
    | error => simpa [setArray, up, Except.map, changeResult, Command.failure] using h
    | ok next =>
      simpa [setArray, up, Except.map, changeResult, success] using
        typed_replace h node next (typed_array_set good up)
  | none =>
    apply typed_replace h
    apply typed_array_assign
    split
    · exact good
    · exact typed_array_clear good

theorem typed_event {w : World} (h : Typed catalog w) (name : Bytes) : Typed catalog (registerEvent w name) := by
  have absent : ∀ r ∈ catalog.rows.toList, r.name.head? ≠ some 0 := by
    intro r mem
    obtain ⟨_, _, _, b, first, lo, _⟩ := catalog_parsed_name r mem
    intro eq
    have zero : b = 0 := Option.some.inj (first.symm.trans eq)
    simp [zero] at lo
  apply typed_replace h
  intro row table
  obtain ⟨mem, same⟩ := table_row_member table
  exact (absent row mem (by simp [same, eventMarker])).elim

theorem typed_applySet {cv : Convert} {w : World} (h : Typed catalog w)
    (action : SetAction) (entries : ActionEntries catalog w action) :
    Typed catalog (applySet cv catalog w action).world := by
  cases action with
  | user node name value append register =>
    cases up : options_set_string cv catalog w node name value append with
    | error => simpa [applySet, up, Except.map, changeResult, Command.failure] using h
    | ok next =>
      have changed := typed_set_string h up
      simp only [applySet, up, Except.map, changeResult, success]
      split
      · exact typed_event changed _
      · exact changed
  | scalar node name row value append =>
    obtain ⟨rfl, argument, owner, entry, lookup, found⟩ := entries
    exact typed_from_string h _ _ (table_row_member found).1 _ _
  | array node row localEntry key text append =>
    obtain ⟨array, rowMember, locals⟩ := entries
    cases localEntry with
    | some entry => exact typed_setArray h _ _ _ _ _ (typed_entry_mem h (locals _ rfl))
    | none =>
      have empty : EntryTyped catalog ⟨row.name, .array []⟩ := by
        intro r found
        have table : options_table_entry catalog ⟨row.name, .array []⟩ = some row := by
          simp [options_table_entry, catalog_builtin_names row rowMember, (catalog_matches_row row rowMember).2]
        have eq := Option.some.inj (table.symm.trans found)
        exact eq ▸ (show ValueTyped row (.array []) from ⟨array, by simp⟩)
      have seed : Typed catalog (options_empty catalog w node row) := by
        apply typed_add h
        simpa [emptyEntry, array] using empty
      exact typed_setArray seed _ _ _ _ _ empty
  | unset panes name localEntry key =>
    let before := unsetPanes cv catalog name key w panes
    have typed := typed_unsetPanes cv name key w panes h
    simp only [applySet]
    split
    · exact typed
    · cases localEntry with
      | none => exact typed
      | some located =>
        obtain ⟨owner, entry⟩ := located
        cases out : options_remove_or_default cv catalog before.world (owner, entry) key with
        | error => simpa [before, out, changeResult, Command.failure] using typed
        | ok next =>
          have good := typed_entry_mem h (entries owner entry rfl)
          simpa [before, out, changeResult, success] using typed_remove_or_default typed good out

theorem run_typed {cv : Convert} {w : World} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {out : Output} (h : Typed catalog w)
    (ran : run cv catalog w target cmd = some out) : Typed catalog out.world := by
  unfold run at ran
  dsimp only at ran
  split at ran
  · cases ran
    unfold setOption
    split
    · exact h
    · rename_i action plan
      exact typed_applySet h action (setPlan_entries plan)
    · exact h
  · split at ran
    · cases ran
      unfold showOptions
      split <;> exact h
    · contradiction

theorem reachable_typed {startup : Startup} {w : World} (reachable : ExtendedReachable catalog startup w) :
    Typed catalog w := by
  have empty : ∀ e ∈ ([] : List Entry), EntryTyped catalog e := by simp
  induction reachable with
  | initial cv => exact initial_typed cv startup
  | session _ id ih => exact (allTrees_add ih empty id 0).1
  | window _ id ih => exact (allTrees_add ih empty id 0).2.1
  | pane _ id window ih => exact (allTrees_add ih empty id window).2.2
  | freeSession _ id ih => exact (allTrees_free ih id).1
  | freeWindow _ id ih => exact (allTrees_free ih id).2.1
  | freePane _ id ih => exact (allTrees_free ih id).2.2
  | movePane _ id window ih => exact allTrees_reparent ih id window
  | command _ _ _ _ ran ih => exact run_typed ih ran

theorem show_total {cv : Convert} {w : World} {startup : Startup} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {row : Row} {node : Node} {raw : Bytes}
    (reachable : ExtendedReachable catalog startup w)
    (member : row ∈ catalog.rows.toList) (present : (nodeTree w node).isSome = true)
    (scope : rowInScope row node = true)
    (resolvedScope : options_scope_from_name catalog (scopeFlags cmd) target row.name = .ok node)
    (args : positionals cmd = [raw]) (expanded : cv.expand raw = row.name)
    (valueOnly : has cmd 'v' = true)
    (format : (has cmd 'F' || (entryName cmd == bytes "show-hooks" && has cmd 'B')) = false)
    (inherit : has cmd 'A' = true ∨ (options_get_only catalog w node row.name).isSome = true) :
    ∃ entry inherited,
      picked catalog w node row.name (has cmd 'A') = some (entry, inherited) ∧
      ValueTyped row entry.value ∧ (showOptions cv catalog w target cmd).error = none ∧
      ((showOptions cv catalog w target cmd).lines = [] ↔ entry.value = .array []) := by
  obtain ⟨entry, inherited, pick, success, lines⟩ := show_option_total reachable member present scope
    resolvedScope args expanded valueOnly format inherit
  obtain ⟨owner, read⟩ := picked_effective_entry pick
  have name := effective_name_fixed (catalog_fixed_names row member) read
  have table : options_table_entry catalog entry = some row := by
    simp [options_table_entry, name, catalog_builtin_names row member, (catalog_matches_row row member).2]
  obtain ⟨source, localEntry⟩ := get_entry_mem read
  have typed := typed_entry_mem (reachable_typed reachable) (local_entry_member localEntry) row table
  refine ⟨entry, inherited, pick, typed, success, lines.trans ?_⟩
  cases val : entry.value with
  | scalar s =>
    rw [val] at typed
    simp [options_is_array, table, typed.1, val]
  | array items =>
    rw [val] at typed
    simp [options_is_array, table, typed.1, options_array_items, val]

theorem reachable_set_show {cv : Convert} {w : World} {startup : Startup} {target : Target}
    {setter viewer : Tmuxspec.Parse.Cmd} {raw value : Bytes} {node : Node} {row : Row} {scalar : Scalar}
    (reachable : ExtendedReachable catalog startup w) (member : row ∈ catalog.rows.toList)
    (present : (nodeTree w node).isSome = true) (inScope : rowInScope row node = true) (scalarRow : row.isArray = false)
    (setterKind : entryName setter = bytes "set-option" ∨ entryName setter = bytes "set-window-option")
    (setArgs : positionals setter = [raw, value]) (showArgs : positionals viewer = [raw])
    (plain : ['a', 'u', 'U', 'o', 'F'].all (fun flag => !has setter flag) = true)
    (resolved : resolve catalog setter target (cv.expand raw) = .ok (node, row.name, none))
    (scope : scopeFlags setter = scopeFlags viewer) (valueOnly : has viewer 'v' = true)
    (format : (has viewer 'F' || (entryName viewer == bytes "show-hooks" && has viewer 'B')) = false)
    (accepted : scalarArgument cv catalog w node row value = .ok scalar) :
    (setOption cv catalog w target setter).error = none ∧
    (setOption cv catalog w target setter).lines = [] ∧
    showOptions cv catalog (setOption cv catalog w target setter).world target viewer =
      ⟨(setOption cv catalog w target setter).world, [scalarText cv row scalar], none⟩ := by
  have found := scoped_lookup (lookup_total (extended_complete catalog_fixed_names catalog_builtin_names reachable))
    member inScope present (catalog_pane_window member)
  cases lookup : get catalog w node row.name with
  | none => simp [lookup] at found
  | some located =>
    obtain ⟨owner, entry⟩ := located
    have name := effective_name_fixed (catalog_fixed_names row member) lookup
    have site : ScalarSite catalog w node row :=
      ⟨present, catalog_builtin_names row member, (catalog_matches_row row member).2, scalarRow, owner, entry, lookup, name⟩
    apply set_show site setterKind setArgs showArgs plain resolved scope valueOnly format _ accepted
    intro kind
    have table := scalar_site_table site name
    obtain ⟨source, localEntry⟩ := get_entry_mem lookup
    have valueTyped := typed_entry_mem (reachable_typed reachable) (local_entry_member localEntry) row table
    cases stored : entry.value with
    | array => simp [stored, ValueTyped, scalarRow] at valueTyped
    | scalar s =>
      cases s with
      | string text =>
        exact ⟨text, by simp [options_get_string, lookup, options_is_string, table, kind, stored, pure, Except.pure]⟩
      | command => simp [stored, ValueTyped, ScalarTyped, kind] at valueTyped
      | number => simp [stored, ValueTyped, ScalarTyped, kind] at valueTyped

end Tmuxspec.Options
