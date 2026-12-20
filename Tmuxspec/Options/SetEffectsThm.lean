import Tmuxspec.Options.SetShowThm

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)
open Command

option_helpers Tmuxspec.Options.Tree setScalar storeString storeNonString rejectUser insertBy wrongType colourFromString commandAliases
option_helpers Tmuxspec.Options.TreeThm nodeTree_modify_self
option_helpers Tmuxspec.Options.TotalThm lookup_fixed_name lookup_only_origin

theorem find_edit_disjoint {α : Type} (items : List α) (select change : α → Bool) (edit : α → α)
    (disjoint : ∀ x, change x = true → select x = false ∧ select (edit x) = false) :
    (items.map fun x => if change x then edit x else x).find? select = items.find? select := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    cases h : change head
    · simp [h, List.find?_cons, ih]
    · obtain ⟨before, after⟩ := disjoint head h
      simp [h, List.find?_cons, before, after, ih]

theorem nodeTree_modify_other (w : World) (node other : Node) (f : Tree → Tree)
    (different : other ≠ node) :
    nodeTree (modifyTree w node f) other = nodeTree w other := by
  cases node <;> cases other
  all_goals first
    | rfl
    | exact False.elim (different rfl)
    | simp only [nodeTree, modifyTree, paneRecord]
      rw [find_edit_disjoint]
      intro item hit
      have ids := beq_iff_eq.mp hit
      simp_all
      intro eq
      exact different (by simp_all)

theorem default_frame (cv : Convert) (cat : Catalog) (w : World) (node other : Node)
    (row : Row) (different : other ≠ node) :
    nodeTree (options_default cv cat w node row) other = nodeTree w other := by
  simp only [options_default, options_add, options_replace]
  rw [nodeTree_modify_other _ _ _ _ different, nodeTree_modify_other _ _ _ _ different]
  split
  · rfl
  · exact nodeTree_modify_other _ _ _ _ different

theorem empty_frame (cat : Catalog) (w : World) (node other : Node)
    (row : Row) (different : other ≠ node) :
    nodeTree (options_empty cat w node row) other = nodeTree w other := by
  unfold options_empty options_add options_replace
  rw [nodeTree_modify_other _ _ _ _ different]
  split
  · rfl
  · exact nodeTree_modify_other _ _ _ _ different

def UpdateFrame (w : World) (node : Node) (result : Except Bytes World) : Prop :=
  ∀ next, result = .ok next → ∀ other, other ≠ node → nodeTree next other = nodeTree w other

theorem setScalar_frame (cv : Convert) (cat : Catalog) (w : World) (node : Node) (name kind : Bytes)
    (test : OptType → Bool) (scalar : Scalar) :
    UpdateFrame w node (setScalar cv cat w node name kind test scalar) := by
  intro next eq other different
  unfold setScalar at eq
  cases found : options_get_only cat w node name with
  | some located =>
    simp only [found, pure, Except.pure, bind, Except.bind] at eq
    split at eq
    · cases eq
    · cases eq
      exact nodeTree_modify_other _ _ _ _ different
  | none =>
    simp only [found] at eq
    split at eq
    · simp only [pure, Except.pure, bind, Except.bind] at eq
      split at eq
      · cases eq
      · cases eq
        unfold options_add options_replace
        rw [nodeTree_modify_other _ _ _ _ different]
        rw [nodeTree_modify_other _ _ _ _ different, found]
    · cases source : options_parent_table_entry cat w node name with
      | error => simp [source, bind, Except.bind] at eq
      | ok row =>
        cases row with
        | none => simp [source, bind, Except.bind] at eq
        | some row =>
          simp only [source, bind, Except.bind] at eq
          split at eq
          · simp only [pure, Except.pure] at eq
            split at eq
            · cases eq
            · cases eq
              exact (nodeTree_modify_other _ _ _ _ different).trans (default_frame _ _ _ _ _ _ different)
          · cases eq

theorem set_string_frame (cv : Convert) (cat : Catalog) (w : World) (node : Node) (name value : Bytes)
    (append : Bool) : UpdateFrame w node (options_set_string cv cat w node name value append) := by
  unfold options_set_string
  exact setScalar_frame _ _ _ _ _ _ _ _

theorem set_number_frame (cv : Convert) (cat : Catalog) (w : World) (node : Node) (name : Bytes)
    (value : Int) : UpdateFrame w node (options_set_number cv cat w node name value) := by
  unfold options_set_number
  cases rejectUser name <;> simp only [bind, Except.bind]
  · intro next eq
    cases eq
  · exact setScalar_frame _ _ _ _ _ _ _ _

theorem set_command_frame (cv : Convert) (cat : Catalog) (w : World) (node : Node) (name value : Bytes) :
    UpdateFrame w node (options_set_command cv cat w node name value) := by
  unfold options_set_command
  cases rejectUser name <;> simp only [bind, Except.bind]
  · intro next eq
    cases eq
  · exact setScalar_frame _ _ _ _ _ _ _ _

theorem storeNonString_frame (cv : Convert) (cat : Catalog) (w : World) (node : Node) (row : Row)
    (name : Bytes) (value : Option Bytes) :
    UpdateFrame w node (storeNonString cv cat w node row name value) := by
  intro next written
  have number (n : Int) (write : options_set_number cv cat w node name n = .ok next) :=
    set_number_frame cv cat w node name n next write
  unfold storeNonString at written
  split at written
  · unfold options_from_string_flag at written
    dsimp only at written
    split at written
    · cases read : options_get_number cat w node name <;>
        simp [read, Except.map, bind, Except.bind] at written
      exact number _ written
    · split at written
      · exact number _ written
      · split at written
        · exact number _ written
        · cases written
  · cases value with
    | none =>
      cases read : options_get_number cat w node name <;>
        simp [options_from_string_choice, read, Except.map, bind, Except.bind] at written
      exact number _ written
    | some text =>
      cases read : options_find_choice row text <;>
        simp [options_from_string_choice, read, bind, Except.bind] at written
      exact number _ written
  · cases value with
    | none => contradiction
    | some text =>
      dsimp at written
      split at written
      · split at written
        · contradiction
        · exact number _ written
      · split at written
        · exact number _ written
        · cases written
      · cases result : colourFromString cv text <;> simp [result, bind, Except.bind] at written
        exact number _ written
      · cases result : cv.parseCommand (commandAliases cat w) text <;> simp [result, bind, Except.bind] at written
        exact set_command_frame cv cat w node name _ next written
      · contradiction

theorem storeString_frame (cv : Convert) (cat : Catalog) (w : World) (node : Node)
    (row : Option Row) (name : Bytes) (value : Option Bytes) (append : Bool)
    (other : Node) (different : other ≠ node) :
    nodeTree (storeString cv cat w node row name value append).1 other = nodeTree w other := by
  cases read : options_get_string cat w node name with
  | error => simp [storeString, read]
  | ok old =>
    cases write : options_set_string cv cat w node name (value.getD (bytes "(null)")) append with
    | error => simp [storeString, read, write]
    | ok updated =>
      have frame := set_string_frame cv cat w node name _ append updated write other different
      cases check : (options_get_string cat updated node name).bind (options_from_string_check cv row) with
      | ok => simpa [storeString, read, write, check] using frame
      | error =>
        cases rollback : options_set_string cv cat updated node name old false with
        | error => simpa [storeString, read, write, check, rollback, Except.toOption] using frame
        | ok restored =>
          have restoredFrame := set_string_frame cv cat updated node name old false restored rollback other different
          simpa [storeString, read, write, check, rollback, Except.toOption] using restoredFrame.trans frame

theorem from_string_frame (cv : Convert) (cat : Catalog) (w : World) (node : Node)
    (row : Row) (name : Bytes) (value : Option Bytes) (append : Bool) (other : Node)
    (different : other ≠ node) :
    nodeTree (options_from_string cv cat w node (some row) name value append).1 other =
      nodeTree w other := by
  by_cases ty : row.type = .string
  · cases value with
    | none => simp [options_from_string, ty]
    | some text => simpa [options_from_string, ty] using
        storeString_frame cv cat w node (some row) name (some text) append other different
  · have ns : (row.type == .string) = false := by simpa using ty
    cases written : storeNonString cv cat w node row name value with
    | error => simp [options_from_string, ns, written]
    | ok next => simpa [options_from_string, ns, written] using
        storeNonString_frame cv cat w node row name value next written other different

theorem remove_or_default_frame (cv : Convert) (cat : Catalog) (w : World) (node : Node)
    (entry : Entry) (key : Option Key) :
    UpdateFrame w node (options_remove_or_default cv cat w (node, entry) key) := by
  intro next eq other different
  cases key with
  | some key =>
    cases updated : options_array_set cv cat w entry (keyBytes key) none false <;>
      simp [options_remove_or_default, updated, Except.map] at eq
    subst next
    exact nodeTree_modify_other _ _ _ _ different
  | none =>
    cases node <;> cases found : options_table_entry cat entry <;>
      simp [options_remove_or_default, found] at eq <;> subst next
    all_goals first | exact default_frame _ _ _ _ _ _ different | exact nodeTree_modify_other _ _ _ _ different

theorem unsetPanes_frame (cv : Convert) (cat : Catalog) (name : Bytes) (key : Option Key)
    (w : World) (panes : List Nat) (other : Node) (outsidePanes : ∀ id ∈ panes, other ≠ .pane id) :
    nodeTree (unsetPanes cv cat name key w panes).world other = nodeTree w other := by
  induction panes generalizing w with
  | nil => rfl
  | cons id rest ih =>
    have restFrame := fun w => ih w (fun i mem => outsidePanes i (List.mem_cons_of_mem _ mem))
    unfold unsetPanes
    cases lookup : options_get_only cat w (.pane id) name with
    | none => exact restFrame w
    | some located =>
      obtain ⟨owner, entry⟩ := located
      have eq := (lookup_only_origin lookup).1
      subst owner
      cases write : options_remove_or_default cv cat w (.pane id, entry) key with
      | error => simp [write, Command.failure]
      | ok next =>
        simpa only [write] using (restFrame next).trans
          (remove_or_default_frame cv cat w (.pane id) entry key next write other
            (outsidePanes id List.mem_cons_self))

def WithinSetScope (w : World) (target : Target) (cmd : Tmuxspec.Parse.Cmd)
    (node : Node) (name : Bytes) (other : Node) : Prop :=
  other = node ∨
    (entryName cmd = bytes "set-hook" ∧ isUser name = true ∧
      has cmd 'u' = false ∧ has cmd 'U' = false ∧ other = .server) ∨
    (has cmd 'U' = true ∧ windowScope node = true ∧
      ∃ window id, target.window = some window ∧ other = .pane id ∧
        ∃ pane ∈ w.panes, pane.window = window ∧ pane.id = id)

theorem setAt_frame {cv : Convert} {cat : Catalog} {w : World} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {argument : Bytes} {input : Option Bytes} {action : SetAction}
    (plan : setAt cat w target cmd argument input = .ok (some action)) (other : Node) :
    (∀ node name key, resolve cat cmd target argument = .ok (node, name, key) →
      ¬ WithinSetScope w target cmd node name other) →
      nodeTree (applySet cv cat w action).world other = nodeTree w other := by
  intro outsideScope
  cases resolved : resolve cat cmd target argument with
  | error error =>
    cases quiet : has cmd 'q' <;> simp [setAt, resolved, quiet, bind, Except.bind, pure, Except.pure] at plan
  | ok result =>
    obtain ⟨node, name, key⟩ := result
    have h := outsideScope node name key resolved
    have different : other ≠ node := fun eq => h (.inl eq)
    simp only [setAt, resolved, bind, Except.bind, pure, Except.pure] at plan
    split at plan
    · cases plan
    split at plan
    · split at plan <;> cases plan
    split at plan
    · let localEntry := options_get_only cat w node name
      have unsetFrame (panes : List Nat) (allowed : ∀ id ∈ panes, other ≠ .pane id) :
          nodeTree (applySet cv cat w (.unset panes name localEntry key)).world other = nodeTree w other := by
        let before := unsetPanes cv cat name key w panes
        have earlier := unsetPanes_frame cv cat name key w panes other allowed
        change nodeTree (if before.error.isSome then before else match localEntry with
          | none => before
          | some located => changeResult before.world
            (options_remove_or_default cv cat before.world located key)).world other = _
        split
        · exact earlier
        · cases lookup : localEntry with
          | none => exact earlier
          | some located =>
            rcases located with ⟨owner, entry⟩
            have origin := (lookup_only_origin lookup).1
            subst owner
            cases write : options_remove_or_default cv cat before.world (node, entry) key with
            | error => simpa [write, changeResult, Command.failure] using earlier
            | ok next =>
              simpa [write, changeResult, success] using
                (remove_or_default_frame cv cat before.world node entry key next write other different).trans earlier
      split at plan
      · rename_i paneFlag
        cases t : target.window with
        | none => simp [t] at plan
        | some window =>
          simp only [t] at plan
          cases plan
          apply unsetFrame
          intro id mem eq
          obtain ⟨pane, hit, rfl⟩ := List.mem_map.mp mem
          have p := List.mem_filter.mp hit
          have flags := Bool.and_eq_true_iff.mp paneFlag
          exact h (.inr (.inr ⟨flags.1, flags.2, window, pane.id, t, eq, pane, p.1, by simpa using p.2, rfl⟩))
      · cases plan
        exact unsetFrame [] (by simp)
    · rename_i noUnset
      split at plan
      · rename_i userName
        cases input <;> simp only [requireValue] at plan <;> cases plan
        rename_i text
        cases wrote : options_set_string cv cat w node name text (has cmd 'a') with
        | error => simp [applySet, wrote, changeResult, Except.map, Command.failure]
        | ok next =>
          have frame := set_string_frame cv cat w node name text _ next wrote other different
          simp only [applySet, wrote, Except.map, changeResult, success]
          split
          · rename_i registered
            have noServer : other ≠ .server := fun eq => by
              have flags : has cmd 'u' = false ∧ has cmd 'U' = false := by
                simpa [Bool.or_eq_true] using noUnset
              exact h (.inr (.inl ⟨by simpa using registered, userName, flags.1, flags.2, eq⟩))
            exact (nodeTree_modify_other _ _ _ _ noServer).trans frame
          · exact frame
      · split at plan
        · rename_i row effective
          split at plan
          · cases input <;> simp only [requireValue] at plan <;> cases plan
            have arrayFrame (base : World) (e : Entry) (value : Bytes) :
                nodeTree (setArray cv cat base node e key value (has cmd 'a')).world other =
                  nodeTree base other := by
              cases key with
              | none => exact nodeTree_modify_other _ _ _ _ different
              | some k =>
                cases wrote : options_array_set cv cat base e (keyBytes k) (some value) (has cmd 'a') with
                | error => simp [setArray, wrote, Except.map, changeResult, Command.failure]
                | ok e =>
                  have frame (e : Entry) : nodeTree (options_replace base node e) other =
                      nodeTree base other := nodeTree_modify_other _ _ _ _ different
                  simpa [setArray, wrote, Except.map, changeResult, success] using frame e
            cases loc : (options_get_only cat w node name).map Prod.snd
            · simp only [applySet, loc, arrayBase]
              exact (arrayFrame _ _ _).trans (empty_frame _ _ _ _ _ different)
            · simp only [applySet, loc, arrayBase]
              exact arrayFrame _ _ _
          · cases plan
            exact from_string_frame _ _ _ _ _ _ _ _ _ different
        · cases plan

theorem set_frame (cv : Convert) (cat : Catalog) (w : World) (target : Target)
    (cmd : Tmuxspec.Parse.Cmd) (other : Node)
    (outsideScope : ∀ raw rest node name key, positionals cmd = raw :: rest →
      resolve cat cmd target (cv.expand raw) = .ok (node, name, key) →
      ¬ WithinSetScope w target cmd node name other) :
    nodeTree (setOption cv cat w target cmd).world other = nodeTree w other := by
  unfold setOption
  split
  · rfl
  · rename_i action plan
    have originates : ∃ raw rest value, positionals cmd = raw :: rest ∧
        setAt cat w target cmd (cv.expand raw) value = .ok (some action) := by
      by_cases event : ((entryName cmd == bytes "set-hook") && has cmd 'E') = true
      · cases args : positionals cmd with
        | nil => simp [setPlan, event, args] at plan
        | cons raw rest =>
          cases rest with
          | nil =>
            simp only [setPlan, event, if_true, args] at plan
            split at plan <;> cases plan
          | cons _ _ => simp [setPlan, event, args] at plan
      · by_cases monitor : ((entryName cmd == bytes "set-hook") && has cmd 'B') = true
        · simp [setPlan, event, monitor] at plan
        · cases args : positionals cmd with
          | nil => simp [setPlan, event, monitor, args] at plan
          | cons raw rest =>
            by_cases fire : ((entryName cmd == bytes "set-hook") && has cmd 'R') = true
            · simp only [setPlan, event, monitor, args, fire, Bool.false_eq_true, if_true, if_false] at plan <;> cases plan
            · refine ⟨raw, rest, if has cmd 'F' then rest.head?.map cv.expand else rest.head?, rfl, ?_⟩
              simpa only [setPlan, event, monitor, args, fire, Bool.false_eq_true, if_false] using plan
    obtain ⟨raw, rest, input, args, actionAt⟩ := originates
    exact setAt_frame (cv := cv) actionAt other (fun n nm key matched => outsideScope raw rest n nm key args matched)
  · rfl

theorem unset_local {cv : Convert} {cat : Catalog} {w : World} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {raw name : Bytes} {rest : List Bytes} {node : Node} {entry : Entry}
    (args : positionals cmd = raw :: rest)
    (ordinary : entryName cmd != bytes "set-hook" || !(has cmd 'E' || has cmd 'B' || has cmd 'R'))
    (unset : has cmd 'u' = true) (only : has cmd 'U' = false)
    (resolved : resolve cat cmd target (cv.expand raw) = .ok (node, name, none))
    (child : (parent w node).isSome = true)
    (existing : options_get_only cat w node name = some (node, entry))
    (fixed : options_map_name cat name = name) :
    setOption cv cat w target cmd = success (options_remove w node name) ∧
    options_get_only cat (setOption cv cat w target cmd).world node name = none := by
  have nameEq : entry.name = name := by
    unfold options_get_only at existing
    cases found : lookupEntries cat name (options_entries w node) with
    | none => simp [found] at existing
    | some hit =>
      simp [found] at existing
      subst entry
      exact lookup_fixed_name fixed found
  have plan : setPlan cv cat w target cmd = .ok (some (.unset [] name (some (node, entry)) none)) := by
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_false_iff] at ordinary
    rcases ordinary with other | ⟨⟨event, monitor⟩, fire⟩
    · simp [setPlan, setAt, args, other, unset, only, resolved, existing, bind, pure, Except.bind, Except.pure]
    · simp [setPlan, setAt, args, event, monitor, fire, unset, only, resolved, existing, bind, pure, Except.bind, Except.pure]
  have changed : setOption cv cat w target cmd = success (options_remove w node name) := by
    cases node <;>
      simp_all [setOption, applySet, unsetPanes, success, options_remove_or_default, changeResult, parent]
  refine ⟨changed, ?_⟩
  rw [changed]
  unfold success options_get_only options_remove options_entries
  dsimp only
  rw [nodeTree_modify_self]
  cases found : nodeTree w node with
  | none => simp [lookupEntries]
  | some tree =>
    have misses : (tree.entries.filter (·.name != name)).find? (·.name == name) = none := by
      apply List.find?_eq_none.mpr
      intro e mem
      have yes := (List.mem_filter.mp mem).2
      simpa using yes
    simp [lookupEntries, fixed, misses]

theorem unset_get_inherits {cv : Convert} {cat : Catalog} {w : World} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {raw name : Bytes} {rest : List Bytes} {node ancestor : Node} {entry : Entry}
    (args : positionals cmd = raw :: rest)
    (ordinary : entryName cmd != bytes "set-hook" || !(has cmd 'E' || has cmd 'B' || has cmd 'R'))
    (unset : has cmd 'u' = true) (only : has cmd 'U' = false)
    (resolved : resolve cat cmd target (cv.expand raw) = .ok (node, name, none))
    (edge : parent w node = some ancestor)
    (existing : options_get_only cat w node name = some (node, entry))
    (fixed : options_map_name cat name = name) :
    get cat (setOption cv cat w target cmd).world node name = get cat w ancestor name := by
  have child : (parent w node).isSome = true := by simp [edge]
  obtain ⟨removed, _⟩ := unset_local args ordinary unset only resolved child existing fixed
  rw [removed]
  exact remove_canonical_then_get cat w node ancestor name edge fixed

theorem remove_without_key_ok (cv : Convert) (cat : Catalog) (w : World)
    (located : Located) : ∃ next, options_remove_or_default cv cat w located none = .ok next := by
  obtain ⟨owner, entry⟩ := located
  cases owner <;> cases table : options_table_entry cat entry <;>
    simp [options_remove_or_default, table]

theorem unsetPanes_without_key_ok (cv : Convert) (cat : Catalog) (name : Bytes)
    (w : World) (panes : List Nat) : (unsetPanes cv cat name none w panes).error = none := by
  induction panes generalizing w with
  | nil => rfl
  | cons pane tail ih =>
    cases found : options_get_only cat w (.pane pane) name with
    | none => simpa [unsetPanes, found] using ih w
    | some located =>
      obtain ⟨next, write⟩ := remove_without_key_ok cv cat w located
      simpa [unsetPanes, found, write] using ih next

theorem applyUnset_without_key_ok (cv : Convert) (cat : Catalog) (w : World)
    (panes : List Nat) (name : Bytes) (localEntry : Option Located) :
    (applySet cv cat w (.unset panes name localEntry none)).error = none := by
  let first := unsetPanes cv cat name none w panes
  have clean : first.error = none := unsetPanes_without_key_ok cv cat name w panes
  change (if first.error.isSome then first else match localEntry with
    | none => first
    | some located => changeResult first.world (options_remove_or_default cv cat first.world located none)).error = none
  cases localEntry with
  | none => simp [clean]
  | some located =>
    obtain ⟨next, write⟩ := remove_without_key_ok cv cat first.world located
    simp [clean, write, changeResult, success]

inductive ErrorWrites (cv : Convert) (cat : Catalog) (w : World) (target : Target)
    (cmd : Tmuxspec.Parse.Cmd) : World → Prop
  | stringCheck {node name row text append old updated error}
      (plan : setPlan cv cat w target cmd = .ok (some (.scalar node name row (some text) append)))
      (kind : row.type = .string)
      (readOld : options_get_string cat w node name = .ok old)
      (wrote : options_set_string cv cat w node name text append = .ok updated)
      (check : (options_get_string cat updated node name).bind (options_from_string_check cv (some row)) =
        .error error) :
      ErrorWrites cv cat w target cmd ((options_set_string cv cat updated node name old false).toOption.getD updated)
  | keyedArray {node row key text append}
      (plan : setPlan cv cat w target cmd = .ok (some (.array node row none (some key) text append))) :
      ErrorWrites cv cat w target cmd (options_empty cat w node row)
  | wholeArray {node row localEntry text append}
      (plan : setPlan cv cat w target cmd = .ok (some (.array node row localEntry none text append))) :
      ErrorWrites cv cat w target cmd
        (options_replace (arrayBase cat w node row localEntry).1 node
          (options_array_assign cv cat (arrayBase cat w node row localEntry).1
            (if append then (arrayBase cat w node row localEntry).2
             else options_array_clear (arrayBase cat w node row localEntry).2) text).1)
  | paneUnset {panes name localEntry} {key : Key}
      (plan : setPlan cv cat w target cmd = .ok (some (.unset panes name localEntry (some key))))
      (nonempty : panes ≠ []) :
      ErrorWrites cv cat w target cmd (unsetPanes cv cat name (some key) w panes).world

theorem set_error_unchanged (cv : Convert) (cat : Catalog) (w : World)
    (target : Target) (cmd : Tmuxspec.Parse.Cmd) (error : Bytes)
    (failed : (setOption cv cat w target cmd).error = some error) :
    (setOption cv cat w target cmd).world = w ∨
      ErrorWrites cv cat w target cmd (setOption cv cat w target cmd).world := by
  cases plan : setPlan cv cat w target cmd with
  | error => exact .inl (by simp [setOption, plan, Command.failure])
  | ok action =>
    cases action with
    | none => simp [setOption, plan, success] at failed
    | some action =>
      rw [show setOption cv cat w target cmd = applySet cv cat w action by simp [setOption, plan]] at failed ⊢
      cases action with
      | user node name value append register =>
        cases write : options_set_string cv cat w node name value append <;>
          simp_all [applySet, changeResult, Except.map, success, Command.failure]
      | scalar node name row value append =>
        by_cases ty : row.type = .string
        · cases value with
          | none => exact .inl (by simp [applySet, options_from_string, ty])
          | some text =>
            simp only [applySet, options_from_string, ty, beq_self_eq_true, if_true,
              Option.isNone_some, Bool.false_eq_true, if_false, storeString] at failed ⊢
            split
            · exact .inl rfl
            · rename_i old found
              split
              · exact .inl rfl
              · rename_i updated wrote
                split
                · simp_all [applySet, options_from_string, storeString]
                · rename_i message check
                  exact .inr (.stringCheck plan ty found wrote check)
        · have neq : (row.type == .string) = false := by simpa using ty
          cases write : storeNonString cv cat w node row name value <;>
            simp_all [applySet, options_from_string, neq]
      | array node row localEntry key value append =>
        cases key with
        | none => exact .inr (.wholeArray plan)
        | some k =>
          cases localEntry with
          | none =>
            cases update : options_array_set cv cat (options_empty cat w node row) ⟨row.name, .array []⟩
                (keyBytes k) (some value) append with
            | error =>
              exact .inr (by simpa [applySet, arrayBase, setArray, update, changeResult, Command.failure, Except.map]
                using (ErrorWrites.keyedArray plan : ErrorWrites cv cat w target cmd (options_empty cat w node row)))
            | ok =>
              simp [applySet, arrayBase, setArray, update, changeResult, success, Except.map] at failed
          | some localEntry =>
            cases update : options_array_set cv cat w localEntry (keyBytes k) (some value) append <;>
              simp_all [applySet, arrayBase, setArray, changeResult, success, Command.failure, Except.map]
      | unset panes name localEntry key =>
        have world : (applySet cv cat w (.unset panes name localEntry key)).world =
            (unsetPanes cv cat name key w panes).world := by
          simp only [applySet]
          split
          · rfl
          · cases localEntry with
            | none => rfl
            | some entry =>
              cases written : options_remove_or_default cv cat (unsetPanes cv cat name key w panes).world
                  entry key <;> simp_all [applySet, changeResult, success, Command.failure]
        rw [world]
        cases panes with
        | nil => exact .inl rfl
        | cons pane tail =>
          cases key with
          | some key => exact .inr (.paneUnset plan (by simp))
          | none =>
            rw [applyUnset_without_key_ok] at failed
            cases failed

def effectConvert : Convert := ⟨fun _ => none, fun _ => [], fun _ => none, fun _ => [],
  fun _ => false, fun _ _ => false, fun _ => false, id, fun _ _ => .error (bytes "bad command")⟩

def effectCmd (kind : Bytes) (flags : List UInt8) (args : List Bytes) : Tmuxspec.Parse.Cmd :=
  let index := Tmuxspec.Parse.table.toList.findIdx (fun entry => entry.name == kind)
  .mk index 0 0 (flags.map fun flag => (flag, ⟨1, false, []⟩)) (args.map .text)

set_option maxRecDepth 16384 in
theorem keyed_array_failure_counterexample :
    let root : Tree := ⟨[⟨bytes "after-new-window", .array []⟩]⟩
    let w : World := ⟨⟨[]⟩, root, ⟨[]⟩, [(0, ⟨[]⟩)], [], []⟩
    let cmd := effectCmd (bytes "set-option") [] [bytes "after-new-window[0]", bytes "invalid-command"]
    let result := setOption effectConvert catalog w { session := some 0 } cmd
    result.error = some (bytes "bad command") ∧
      options_get_only catalog w (.session 0) (bytes "after-new-window") = none ∧
      options_get_only catalog result.world (.session 0) (bytes "after-new-window") =
        some (.session 0, ⟨bytes "after-new-window", .array []⟩) := by decide +kernel

set_option maxRecDepth 16384 in
theorem root_unset_counterexample :
    let root : Tree := ⟨[⟨bytes "default-shell", .scalar (.string (bytes "/startup"))⟩]⟩
    let w : World := ⟨⟨[]⟩, root, ⟨[]⟩, [], [], []⟩
    let cmd := effectCmd (bytes "set-option") [103, 117] [bytes "default-shell"]
    let result := setOption effectConvert catalog w {} cmd
    result.error = none ∧
      (options_get_only catalog result.world .globalSession (bytes "default-shell")).isSome = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem set_show_needs_effective_entry :
    let w : World := ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩
    let name := bytes "buffer-limit"
    let cmd := effectCmd (bytes "set-option") [] [name, bytes "1"]
    (nodeTree w .server).isSome = true ∧
      (options_match catalog name).toOption = some (name, none) ∧
      (strtonumCause (bytes "1") 1 2147483647).toOption = some 1 ∧
      (setOption effectConvert catalog w {} cmd).error = some (bytes "missing option buffer-limit") := by
  decide +kernel

theorem keyed_pane_unset_failure_counterexample :
    let row : Row := { (default : Row) with
      name := bytes "xx", type := .string, window := true, pane := true, isArray := true }
    let sample : Catalog := ⟨#[row, { row with name := bytes "y", isArray := false }],
      [(bytes "xx", bytes "y")]⟩
    let array : Tree := ⟨[⟨bytes "xx", .array [(.index 0, .string [])]⟩]⟩
    let scalar : Tree := ⟨[⟨bytes "y", .scalar (.string [])⟩]⟩
    let w : World := ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [(0, array)], [⟨0, 0, array⟩, ⟨1, 0, scalar⟩]⟩
    let cmd := effectCmd (bytes "set-option") [85] [bytes "x[0]"]
    let result := setOption effectConvert sample w { window := some 0 } cmd
    result.error = some (bytes "not an array") ∧
      nodeTree result.world (.pane 0) = some ⟨[⟨bytes "xx", .array []⟩]⟩ ∧
      nodeTree result.world (.pane 1) = some scalar ∧
      nodeTree result.world (.window 0) = some array := by decide +kernel

set_option maxRecDepth 16384 in
theorem show_pane_wrong_row_scope_counterexample :
    let w : World := ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], [⟨0, 0, ⟨[]⟩⟩]⟩
    let cmd := effectCmd (bytes "show-options") [118, 112, 65] [bytes "window-size"]
    (nodeTree w (.pane 0)).isSome = true ∧
      (showOptions effectConvert catalog w { pane := some 0 } cmd).error =
        some (bytes "no current window") := by decide +kernel

end Tmuxspec.Options
