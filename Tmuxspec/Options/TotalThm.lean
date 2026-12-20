import Lean.Elab.Command
import Tmuxspec.Options.Commands
import Tmuxspec.Options.TreeThm
import Tmuxspec.Options.Table
import Tmuxspec.Options.TotalThm.Catalog

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)

open Lean Elab Command in
local elab "open_option_helpers " mod:ident ids:ident+ : command => do
  for id in ids do
    let decl := mkPrivateNameCore mod.getId (`Tmuxspec.Options ++ id.getId)
    modifyEnv fun env => addAlias env (`Tmuxspec.Options ++ id.getId) decl

open_option_helpers Tmuxspec.Options.Tree insertBy emptyEntry setScalar entryType numberType
  rejectUser signedWidth storeString storeNonString printNumber decimal lowerByte digit digits
  colourFromString wrongType missing containsBytes commandAliases
open_option_helpers Tmuxspec.Options.TreeThm nodeTree_modify_self

def rootBit (node : Node) (row : Row) : Bool :=
  match node with
  | .server => row.server
  | .globalSession => row.session
  | .globalWindow => row.window
  | _ => false

def HoldsName (w : World) (node : Node) (name : Bytes) : Prop :=
  name ∈ (options_entries w node).map Entry.name

def Complete (cat : Catalog) (w : World) : Prop :=
  ∀ row ∈ cat.rows.toList, ∀ node, rootBit node row = true → HoldsName w node row.name

private theorem insert_holds (entry : Entry) (entries : List Entry) (name : Bytes) :
    name ∈ (insertBy (fun (a b : Entry) => compare a.name b.name) entry entries).map Entry.name ↔
      name = entry.name ∨ name ∈ entries.map Entry.name := by
  induction entries with
  | nil => simp [insertBy]
  | cons head rest ih =>
    cases eq : compare entry.name head.name with
    | lt => simp [insertBy, eq]
    | eq =>
      have same := Std.LawfulEqOrd.compare_eq_iff_eq.mp eq
      simp [insertBy, same]
    | gt => simp [insertBy, eq, ih, or_left_comm]

private theorem insert_exact (entry : Entry) (entries : List Entry) :
    (insertBy (fun (a b : Entry) => compare a.name b.name) entry entries).find?
      (fun e => e.name == entry.name) = some entry := by
  induction entries with
  | nil => simp [insertBy]
  | cons head rest ih =>
    cases eq : compare entry.name head.name with
    | lt | eq => simp [insertBy, eq]
    | gt =>
      have ne : head.name ≠ entry.name := fun h => by
        simp [h] at eq
      simp [insertBy, eq, ne, ih]

private theorem entries_modify_self (w : World) (node : Node) (f : Tree → Tree)
    (existsTree : (nodeTree w node).isSome = true) :
    options_entries (modifyTree w node f) node =
      (f ⟨options_entries w node⟩).entries := by
  unfold options_entries
  rw [nodeTree_modify_self]
  cases h : nodeTree w node with
  | none => simp [h] at existsTree
  | some tree => cases tree; rfl

private theorem entries_modify_other_root {w : World} {node root : Node} {row : Row}
    (bit : rootBit root row = true) (other : node ≠ root) (f : Tree → Tree) :
    options_entries (modifyTree w node f) root = options_entries w root := by
  cases root <;> cases node <;> simp_all [rootBit, options_entries, nodeTree, modifyTree]

private theorem root_has_tree {w : World} {node : Node} {row : Row}
    (bit : rootBit node row = true) : (nodeTree w node).isSome = true := by
  cases node <;> simp_all [rootBit, nodeTree]

private theorem replace_keeps {w : World} {node root : Node} {row : Row}
    (bit : rootBit root row = true) (entry : Entry) (held : HoldsName w root row.name) :
    HoldsName (options_replace w node entry) root row.name := by
  by_cases h : node = root
  · subst node
    unfold HoldsName options_replace at *
    rw [entries_modify_self _ _ _ (root_has_tree bit)]
    exact (insert_holds _ _ _).2 (Or.inr held)
  · unfold HoldsName options_replace
    rw [entries_modify_other_root bit h]
    exact held

private theorem replace_complete {cat : Catalog} {w : World} (h : Complete cat w)
    (node : Node) (entry : Entry) : Complete cat (options_replace w node entry) :=
  fun row mem root bit => replace_keeps bit entry (h row mem root bit)

private theorem find_exact_hit (name : Bytes) (entries : List Entry)
    (held : name ∈ entries.map Entry.name) :
    ∃ entry, entries.find? (fun e => e.name == name) = some entry := by
  cases h : entries.find? (fun e => e.name == name) with
  | some entry => exact ⟨entry, rfl⟩
  | none =>
    obtain ⟨entry, member, eq⟩ := List.mem_map.mp held
    have := List.find?_eq_none.mp h entry member
    simp [eq] at this

private theorem lookup_of_exact {cat : Catalog} {entries : List Entry} {entry : Entry}
    {name : Bytes} (h : entries.find? (fun e => e.name == name) = some entry) :
    lookupEntries cat name entries = some entry := by
  simp [lookupEntries, h]

private theorem lookup_fixed_name {cat : Catalog} {name : Bytes} {entries : List Entry}
    {entry : Entry} (fixed : options_map_name cat name = name)
    (found : lookupEntries cat name entries = some entry) : entry.name = name := by
  unfold lookupEntries at found
  rw [fixed] at found
  cases h : entries.find? (fun e => e.name == name) with
  | none => simp [h] at found
  | some e =>
    have eq : e = entry := by simpa [h] using found
    simpa [← eq] using List.find?_some h

private theorem remove_keeps {w : World} {node root : Node} {row : Row}
    (bit : rootBit root row = true) {name : Bytes}
    (safe : node = root → name ≠ row.name) (held : HoldsName w root row.name) :
    HoldsName (options_remove w node name) root row.name := by
  by_cases h : node = root
  · subst node
    unfold HoldsName options_remove at *
    rw [entries_modify_self _ _ _ (root_has_tree bit)]
    obtain ⟨entry, member, eq⟩ := List.mem_map.mp held
    refine List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨member, ?_⟩, eq⟩
    simpa [eq] using (safe rfl).symm
  · unfold HoldsName options_remove
    rw [entries_modify_other_root bit h]
    exact held

private theorem add_keeps_named {cat : Catalog} {w : World} {node root : Node} {row : Row}
    (bit : rootBit root row = true) (entry : Entry)
    (safe : ∀ owner old, options_get_only cat w node entry.name = some (owner, old) →
      node = root → old.name = entry.name) (held : HoldsName w root row.name) :
    HoldsName (options_add cat w node entry) root row.name := by
  unfold options_add
  cases h : options_get_only cat w node entry.name with
  | none => exact replace_keeps bit entry held
  | some located =>
    obtain ⟨owner, old⟩ := located
    by_cases eq : entry.name = row.name
    · by_cases atRoot : node = root
      · subst node
        unfold HoldsName options_replace
        rw [entries_modify_self _ _ _ (root_has_tree bit)]
        exact (insert_holds _ _ _).2 (Or.inl eq.symm)
      · exact replace_keeps bit entry (remove_keeps bit (fun e => (atRoot e).elim) held)
    · exact replace_keeps bit entry (remove_keeps bit (fun e gone => eq ((safe owner old h e).symm.trans gone)) held)

private theorem lookup_only_origin {cat : Catalog} {w : World} {node owner : Node} {name : Bytes}
    {entry : Entry} (found : options_get_only cat w node name = some (owner, entry)) :
    node = owner ∧ lookupEntries cat name (options_entries w node) = some entry := by
  unfold options_get_only at found
  cases h : lookupEntries cat name (options_entries w node) <;> simp_all

private theorem lookup_only_holds {cat : Catalog} {w : World} {node owner : Node} {name : Bytes}
    {entry : Entry} (found : options_get_only cat w node name = some (owner, entry)) :
    HoldsName w owner entry.name := by
  obtain ⟨eq, hit⟩ := lookup_only_origin found
  subst owner
  unfold lookupEntries at hit
  cases exactHit : (options_entries w node).find? (fun e => e.name == name) with
  | none =>
    simp only [exactHit, Option.orElse_none] at hit
    exact List.mem_map.mpr ⟨entry, List.mem_of_find?_eq_some hit, rfl⟩
  | some old =>
    simp only [exactHit, Option.orElse_some, Option.some.injEq] at hit
    subst old
    exact List.mem_map.mpr ⟨entry, List.mem_of_find?_eq_some exactHit, rfl⟩

private theorem add_keeps {cat : Catalog} {w : World} {node root : Node} {row : Row}
    (bit : rootBit root row = true) (entry : Entry)
    (fixed : options_map_name cat entry.name = entry.name) (held : HoldsName w root row.name) :
    HoldsName (options_add cat w node entry) root row.name :=
  add_keeps_named bit entry
    (fun _ _ found _ => lookup_fixed_name fixed (lookup_only_origin found).2) held

private theorem add_installs {cat : Catalog} {w : World} {node : Node} {row : Row}
    (bit : rootBit node row = true) (entry : Entry) :
    HoldsName (options_add cat w node entry) node entry.name := by
  unfold options_add
  split <;> unfold HoldsName options_replace <;>
    rw [entries_modify_self _ _ _ (root_has_tree bit)] <;>
    exact (insert_holds _ _ _).2 (Or.inl rfl)

private theorem default_keeps {cv : Convert} {cat : Catalog} {w : World}
    {node root : Node} {row : Row} (bit : rootBit root row = true) (added : Row)
    (fixed : options_map_name cat added.name = added.name) (held : HoldsName w root row.name) :
    HoldsName (options_default cv cat w node added) root row.name := by
  unfold options_default
  exact replace_keeps bit _ (add_keeps bit _ fixed held)

private theorem default_installs {cv : Convert} {cat : Catalog} {w : World}
    {node : Node} {row : Row} (bit : rootBit node row = true) :
    HoldsName (options_default cv cat w node row) node row.name := by
  unfold options_default
  exact replace_keeps bit _ (add_installs bit _)

private theorem search_row {cat : Catalog} {name : Bytes} {row : Row}
    (h : options_search cat name = some row) : row ∈ cat.rows.toList ∧ row.name = name :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem table_row {cat : Catalog} {entry : Entry} {row : Row}
    (h : options_table_entry cat entry = some row) :
    row ∈ cat.rows.toList ∧ row.name = entry.name := by
  unfold options_table_entry at h
  split at h
  · contradiction
  · exact search_row h

private theorem table_missing_not_required {cat : Catalog} (builtins : BuiltinRowNames cat)
    {entry : Entry} {row : Row} (member : row ∈ cat.rows.toList)
    (h : options_table_entry cat entry = none) : entry.name ≠ row.name := by
  intro eq
  simp [options_table_entry, eq, builtins row member, options_search] at h
  exact h row (by simpa using member) rfl

private theorem add_local_complete {cat : Catalog} {w : World} (h : Complete cat w)
    (node : Node) (entry : Entry) (localNode : ∀ row, rootBit node row = false) :
    Complete cat (options_add cat w node entry) := by
  unfold options_add
  split
  · exact replace_complete h _ _
  · apply replace_complete (node := node) (entry := entry)
    intro row mem root bit
    apply remove_keeps bit _ (h row mem root bit)
    intro eq
    subst root
    simp [localNode row] at bit

private theorem default_local_complete {cv : Convert} {cat : Catalog} {w : World}
    (h : Complete cat w) (node : Node) (row : Row) (localNode : ∀ r, rootBit node r = false) :
    Complete cat (options_default cv cat w node row) :=
  replace_complete (add_local_complete h node (emptyEntry row) localNode) _ _

private theorem add_if_absent_complete {cat : Catalog} {w : World} (h : Complete cat w)
    {node : Node} {entry : Entry} (absent : options_get_only cat w node entry.name = none) :
    Complete cat (options_add cat w node entry) := by
  simpa [options_add, absent] using replace_complete h node entry

private theorem setScalar_complete {cv : Convert} {cat : Catalog} {w next : World}
    (h : Complete cat w) {node : Node} {name type : Bytes} {valid : OptType → Bool}
    {value : Scalar} (written : setScalar cv cat w node name type valid value = .ok next) :
    Complete cat next := by
  have defaultAtParent {row : Row}
      (p : options_parent_table_entry cat w node name = .ok (some row)) :
      Complete cat (options_default cv cat w node row) := by
    apply default_local_complete h
    intro r
    cases node <;> simp_all [rootBit, options_parent_table_entry, parent]
  unfold setScalar at written
  cases localEntry : options_get_only cat w node name with
  | some located =>
    rcases located with ⟨owner, entry⟩
    simp only [localEntry, pure, Except.pure, bind, Except.bind] at written
    split at written
    · contradiction
    · cases written
      exact replace_complete h _ _
  | none =>
    by_cases user : isUser name = true
    · simp only [localEntry, user, ite_true, pure, Except.pure, bind, Except.bind] at written
      split at written
      · contradiction
      · cases written
        exact replace_complete (add_if_absent_complete h localEntry) _ _
    · have notUser : isUser name = false := Bool.eq_false_iff.mpr user
      cases p : options_parent_table_entry cat w node name with
      | error error => simp [localEntry, notUser, p, bind, Except.bind] at written
      | ok parentRow =>
        cases parentRow with
        | none => simp [localEntry, notUser, p, bind, Except.bind] at written
        | some row =>
          cases created : options_get_only cat (options_default cv cat w node row) node row.name with
          | none => simp [localEntry, notUser, p, created, bind, Except.bind] at written
          | some located =>
            rcases located with ⟨owner, entry⟩
            simp only [localEntry, notUser, Bool.false_eq_true, ite_false, p, created,
              pure, Except.pure, bind, Except.bind] at written
            split at written
            · contradiction
            · cases written
              exact replace_complete (defaultAtParent p) _ _

private theorem set_string_complete {cv : Convert} {cat : Catalog} {w next : World}
    (h : Complete cat w) {node : Node} {name value : Bytes} {append : Bool}
    (written : options_set_string cv cat w node name value append = .ok next) :
    Complete cat next := by
  unfold options_set_string at written
  exact setScalar_complete h written

private theorem set_number_complete {cv : Convert} {cat : Catalog} {w next : World}
    (h : Complete cat w) {node : Node} {name : Bytes} {value : Int}
    (written : options_set_number cv cat w node name value = .ok next) : Complete cat next := by
  unfold options_set_number at written
  cases hu : rejectUser name <;> simp_all [bind, Except.bind]
  exact setScalar_complete h written

private theorem set_command_complete {cv : Convert} {cat : Catalog} {w next : World}
    (h : Complete cat w) {node : Node} {name value : Bytes}
    (written : options_set_command cv cat w node name value = .ok next) : Complete cat next := by
  unfold options_set_command at written
  cases hu : rejectUser name <;> simp_all [bind, Except.bind]
  exact setScalar_complete h written

private theorem orOriginal_complete {cat : Catalog} {w : World} {write : Except Bytes World}
    (h : Complete cat w) (ok : ∀ next, write = .ok next → Complete cat next) :
    Complete cat (write.toOption.getD w) := by
  cases write with
  | error => exact h
  | ok next => exact ok next rfl

private def seedRow (cv : Convert) (cat : Catalog) (w : World) (row : Row) : World :=
  let w := if row.server then options_default cv cat w .server row else w
  let w := if row.session then options_default cv cat w .globalSession row else w
  if row.window then options_default cv cat w .globalWindow row else w

private theorem seed_keeps {cv : Convert} {cat : Catalog} {w : World} {seed row : Row} {root : Node}
    (fixed : options_map_name cat seed.name = seed.name) (bit : rootBit root row = true)
    (held : HoldsName w root row.name) : HoldsName (seedRow cv cat w seed) root row.name := by
  have step (base : World) (node : Node) (enabled : Bool) (hb : HoldsName base root row.name) :
      HoldsName (if enabled then options_default cv cat base node seed else base) root row.name := by
    cases enabled
    · exact hb
    · exact default_keeps bit seed fixed hb
  exact step _ _ _ (step _ _ _ (step _ _ _ held))

private theorem seed_installs {cv : Convert} {cat : Catalog} {w : World} {row : Row} {root : Node}
    (fixed : options_map_name cat row.name = row.name) (bit : rootBit root row = true) :
    HoldsName (seedRow cv cat w row) root row.name := by
  have step (base : World) (node : Node) (enabled : Bool) (hb : HoldsName base root row.name) :
      HoldsName (if enabled then options_default cv cat base node row else base) root row.name := by
    cases enabled
    · exact hb
    · exact default_keeps bit row fixed hb
  cases root <;> try contradiction
  case server =>
    have hs : row.server = true := bit
    unfold seedRow
    rw [hs]
    exact step _ _ _ (step _ _ _ (default_installs bit))
  case globalSession =>
    have ht : row.session = true := bit
    unfold seedRow
    rw [ht]
    exact step _ _ _ (default_installs bit)
  case globalWindow =>
    have hw : row.window = true := bit
    unfold seedRow
    rw [hw]
    exact default_installs bit

private theorem seed_fold {cv : Convert} {cat : Catalog} {row : Row} {root : Node}
    (bit : rootBit root row = true) (rows : List Row) (w : World)
    (fixed : ∀ r ∈ rows, options_map_name cat r.name = r.name)
    (present : row ∈ rows ∨ HoldsName w root row.name) :
    HoldsName (rows.foldl (seedRow cv cat) w) root row.name := by
  induction rows generalizing w with
  | nil => simpa using present
  | cons head rest ih =>
    rw [List.foldl_cons]
    apply ih _ (fun r mem => fixed r (List.mem_cons_of_mem _ mem))
    have headFixed := fixed head List.mem_cons_self
    rcases present with member | held
    · rcases List.mem_cons.mp member with eq | later
      · subst head
        exact Or.inr (seed_installs headFixed bit)
      · exact Or.inl later
    · exact Or.inr (seed_keeps headFixed bit held)

theorem initial_complete (cv : Convert) (cat : Catalog) (startup : Startup)
    (fixed : FixedRowNames cat) : Complete cat (initial cv cat startup) := by
  let base : World := ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩
  let seeded := cat.rows.foldl (seedRow cv cat) base
  have complete : Complete cat seeded := by
    intro row mem root bit
    unfold seeded
    rw [← Array.foldl_toList]
    exact seed_fold bit _ _ fixed (Or.inl mem)
  let shelled := (options_set_string cv cat seeded .globalSession
    (bytes "default-shell") startup.shell false).toOption.getD seeded
  have hc : Complete cat shelled := by
    apply orOriginal_complete complete
    intro _ ok
    exact set_string_complete complete ok
  unfold initial
  change Complete cat (match startup.editor with
    | none => shelled
    | some _ => _)
  split
  · exact hc
  · rename_i editor eq
    let edited := (options_set_string cv cat shelled .server
      (bytes "editor") editor false).toOption.getD shelled
    have he : Complete cat edited := by
      apply orOriginal_complete hc
      intro _ ok
      exact set_string_complete hc ok
    apply orOriginal_complete
    · apply orOriginal_complete he
      intro _ ok
      exact set_number_complete he ok
    · intro _ ok
      apply set_number_complete _ ok
      apply orOriginal_complete he
      intro _ written
      exact set_number_complete he written

theorem add_complete {cat : Catalog} {w : World} (h : Complete cat w) (id window : Nat) :
    Complete cat (addSession w id) ∧ Complete cat (addWindow w id) ∧
      Complete cat (addPane w id window) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro row mem root bit <;>
    have held := h row mem root bit <;> cases root <;> try contradiction
  all_goals first | unfold addSession | unfold addWindow | unfold addPane
  all_goals split <;> exact held

private theorem change_complete {cat : Catalog} {w : World} {change : Except Bytes World}
    (h : Complete cat w) (written : ∀ next, change = .ok next → Complete cat next) :
    Complete cat (Command.changeResult w change).world := by
  cases change with
  | error => exact h
  | ok next => exact written next rfl

private theorem remove_or_default_complete {cv : Convert} {cat : Catalog} {w next : World}
    (builtins : BuiltinRowNames cat) (h : Complete cat w) {located : Located} {key : Option Key}
    (held : ∀ row, rootBit located.1 row = true → HoldsName w located.1 located.2.name)
    (written : options_remove_or_default cv cat w located key = .ok next) :
    Complete cat next := by
  obtain ⟨node, entry⟩ := located
  cases key with
  | some key =>
    unfold options_remove_or_default at written
    cases update : options_array_set cv cat w entry (keyBytes key) none false with
    | error => simp [update, Except.map] at written
    | ok changed =>
      simp [update, Except.map] at written
      subst next
      exact replace_complete h node changed
  | none =>
    have removed (safe : ∀ r ∈ cat.rows.toList, rootBit node r = true → entry.name ≠ r.name) :
        Complete cat (options_remove w node entry.name) := by
      intro row mem root bit
      apply remove_keeps bit _ (h row mem root bit)
      intro eq
      subst root
      exact safe row mem bit
    have restored {row : Row} (found : options_table_entry cat entry = some row) :
        Complete cat (options_default cv cat w node row) := by
      intro r mem root bit
      unfold options_default
      apply replace_keeps bit
      apply add_keeps_named bit _ _ (h r mem root bit)
      intro owner old localHit atRoot
      subst root
      have name := (table_row found).2
      have nameHeld : HoldsName w node (emptyEntry row).name := by
        simpa only [emptyEntry, name] using held r bit
      obtain ⟨stored, exactHit⟩ := find_exact_hit _ _ nameHeld
      have same := (lookup_of_exact (cat := cat) exactHit).symm.trans (lookup_only_origin localHit).2
      have storedName := List.find?_some exactHit
      cases same
      simpa using storedName
    cases node <;> cases found : options_table_entry cat entry <;>
      simp only [options_remove_or_default, found, Except.ok.injEq] at written <;> subst next <;>
      first
      | exact restored found
      | exact removed (fun row mem _ => table_missing_not_required builtins mem found)
      | exact removed (by intros; contradiction)

private theorem unsetPanes_entries {cv : Convert} {cat : Catalog} {w : World}
    (name : Bytes) (key : Option Key) (ids : List Nat) {root : Node} {row : Row}
    (bit : rootBit root row = true) :
    options_entries (Command.unsetPanes cv cat name key w ids).world root =
      options_entries w root := by
  induction ids generalizing w with
  | nil => rfl
  | cons id ids ih =>
    unfold Command.unsetPanes
    split
    · exact ih
    · rename_i located found
      obtain ⟨owner, entry⟩ := located
      obtain ⟨eq, _⟩ := lookup_only_origin found
      subst owner
      split
      · rename_i next written
        rw [ih]
        have other : Node.pane id ≠ root := by
          intro eq
          subst root
          contradiction
        cases key with
        | none =>
          have same : options_remove w (.pane id) entry.name = next := Except.ok.inj written
          subst next
          exact entries_modify_other_root bit other _
        | some key =>
          unfold options_remove_or_default at written
          cases set : options_array_set cv cat w entry (keyBytes key) none false <;>
            simp [set, Except.map] at written
          subst next
          exact entries_modify_other_root bit other _
      · rfl

private theorem from_flag_complete {cv : Convert} {cat : Catalog} {w next : World}
    (h : Complete cat w) {node : Node} {name : Bytes} {value : Option Bytes}
    (written : options_from_string_flag cv cat w node name value = .ok next) : Complete cat next := by
  unfold options_from_string_flag at written
  dsimp only at written
  split at written
  · cases read : options_get_number cat w node name <;>
      simp [read, Except.map, bind, Except.bind] at written
    exact set_number_complete h written
  · split at written
    · exact set_number_complete h written
    · split at written
      · exact set_number_complete h written
      · cases written

private theorem from_choice_complete {cv : Convert} {cat : Catalog} {w next : World}
    (h : Complete cat w) {node : Node} {row : Row} {name : Bytes} {value : Option Bytes}
    (written : options_from_string_choice cv cat w node row name value = .ok next) :
    Complete cat next := by
  cases value with
  | none =>
    cases result : options_get_number cat w node name <;>
      simp [options_from_string_choice, result, Except.map, bind, Except.bind] at written
    exact set_number_complete h written
  | some text =>
    cases result : options_find_choice row text <;>
      simp [options_from_string_choice, result, bind, Except.bind] at written
    exact set_number_complete h written

private theorem storeNonString_complete {cv : Convert} {cat : Catalog} {w next : World}
    (h : Complete cat w) {node : Node} {row : Row} {name : Bytes} {value : Option Bytes}
    (written : storeNonString cv cat w node row name value = .ok next) :
    Complete cat next := by
  unfold storeNonString at written
  split at written
  · exact from_flag_complete h written
  · exact from_choice_complete h written
  · cases value with
    | none => contradiction
    | some text =>
      dsimp at written
      split at written
      · split at written
        · contradiction
        · exact set_number_complete h written
      · split at written
        · exact set_number_complete h written
        · cases written
      · cases result : colourFromString cv text <;> simp [result, bind, Except.bind] at written
        exact set_number_complete h written
      · cases result : cv.parseCommand (commandAliases cat w) text <;>
          simp [result, bind, Except.bind] at written
        exact set_command_complete h written
      · contradiction

private theorem storeString_complete {cv : Convert} {cat : Catalog} {w : World}
    (h : Complete cat w) (node : Node) (row : Option Row) (name : Bytes)
    (value : Option Bytes) (append : Bool) :
    Complete cat (storeString cv cat w node row name value append).1 := by
  unfold storeString
  split
  · exact h
  · split
    · exact h
    · rename_i old updated _ written
      have hc := set_string_complete h written
      split
      · exact hc
      · apply orOriginal_complete hc
        intro _ restored
        exact set_string_complete hc restored

private theorem from_string_complete {cv : Convert} {cat : Catalog} {w : World}
    (h : Complete cat w) (node : Node) (row : Option Row) (name : Bytes)
    (value : Option Bytes) (append : Bool) :
    Complete cat (options_from_string cv cat w node row name value append).1 := by
  unfold options_from_string
  split
  · split
    · exact storeString_complete h _ _ _ _ _
    · exact h
  · split
    · split
      · exact h
      · exact storeString_complete h _ _ _ _ _
    · split
      · exact storeNonString_complete h (by assumption)
      · exact h

private def ActionSafe (w : World) (action : Command.SetAction) : Prop :=
  match action with
  | .array node _ entry _ _ _ => entry.isSome = true ∨ ∀ row, rootBit node row = false
  | .unset _ _ localEntry _ => ∀ owner entry, localEntry = some (owner, entry) →
      HoldsName w owner entry.name
  | _ => True

private theorem array_action_safe {cat : Catalog} {w : World} {node : Node} {name : Bytes}
    {row : Row} {key : Option Key} {text : Bytes} {append : Bool}
    (eff : (get cat w node name).bind (fun (_, entry) => options_table_entry cat entry) = some row) :
    ActionSafe w (.array node row ((options_get_only cat w node name).map Prod.snd) key text append) := by
  cases node <;> try (exact Or.inr (fun _ => rfl))
  all_goals
    apply Or.inl
    rw [get_from_parent] at eff
    simp only [parent, Option.bind_none] at eff
    cases localEntry : options_get_only cat w _ name <;> simp_all

private theorem setAt_safe {cat : Catalog} {w : World} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {name : Bytes} {value : Option Bytes} {action : Command.SetAction}
    (planned : Command.setAt cat w target cmd name value = .ok (some action)) :
    ActionSafe w action := by
  cases resolved : Command.resolve cat cmd target name with
  | error error =>
    cases q : Command.has cmd 'q' <;>
      simp [Command.setAt, resolved, q, bind, Except.bind, pure, Except.pure] at planned
  | ok parsed =>
    rcases parsed with ⟨node, matched, key⟩
    simp only [Command.setAt, resolved, bind, Except.bind, pure, Except.pure] at planned
    split at planned
    · cases planned
    · split at planned
      · split at planned <;> cases planned
      · split at planned
        · split at planned
          · cases ht : target.window <;>
              simp only [ht] at planned <;>
              cases planned <;> exact fun _ _ => lookup_only_holds
          · cases planned
            exact fun _ _ => lookup_only_holds
        · split at planned
          · cases value <;> simp only [Command.requireValue] at planned <;>
              cases planned <;> trivial
          · split at planned
            · rename_i row eff
              split at planned
              · cases value with
                | none => cases planned
                | some text =>
                  cases planned
                  exact array_action_safe (by simpa [options_get] using eff)
              · cases planned
                trivial
            · cases planned

private theorem setPlan_safe {cv : Convert} {cat : Catalog} {w : World} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {action : Command.SetAction}
    (planned : Command.setPlan cv cat w target cmd = .ok (some action)) :
    ActionSafe w action := by
  unfold Command.setPlan at planned
  dsimp only at planned
  split at planned
  · split at planned <;> try cases planned
    split at planned <;> cases planned
  · split at planned
    · cases planned
    · split at planned
      · split at planned
        · cases planned
        · exact setAt_safe planned
      · cases planned

private theorem setArray_complete {cv : Convert} {cat : Catalog} {w : World}
    (h : Complete cat w) (node : Node) (entry : Entry) (key : Option Key) (value : Bytes)
    (append : Bool) :
    Complete cat (Command.setArray cv cat w node entry key value append).world := by
  cases key with
  | none => exact replace_complete h _ _
  | some key =>
    apply change_complete h
    intro next written
    cases update : options_array_set cv cat w entry (keyBytes key) (some value) append <;>
      simp [update, Except.map] at written
    subst next
    exact replace_complete h _ _

private theorem applySet_complete {cv : Convert} {cat : Catalog} {w : World}
    (builtins : BuiltinRowNames cat) (h : Complete cat w) (action : Command.SetAction)
    (safe : ActionSafe w action) : Complete cat (Command.applySet cv cat w action).world := by
  cases action with
  | user node name value append register =>
    apply change_complete h
    intro next written
    cases update : options_set_string cv cat w node name value append with
    | error => simp [update, Except.map] at written
    | ok changed =>
      have hc := set_string_complete h update
      simp [update, Except.map] at written
      subst next
      split
      · exact replace_complete hc _ _
      · exact hc
  | scalar node name row value append =>
    simp only [Command.applySet]
    cases written : options_from_string cv cat w node (some row) name value append with
    | mk next error =>
      simpa [written] using from_string_complete (cv := cv) h node (some row) name value append
  | array node row localEntry key value append =>
    cases localEntry with
    | some entry => exact setArray_complete h _ _ _ _ _
    | none =>
      have localNode : ∀ r, rootBit node r = false := by simpa [ActionSafe] using safe
      exact setArray_complete (add_local_complete h node (emptyEntry row) localNode) _ _ _ _ _
  | unset panes name localEntry key =>
    let result := Command.unsetPanes cv cat name key w panes
    have hp : Complete cat result.world := by
      intro row mem root bit
      unfold HoldsName
      rw [unsetPanes_entries name key panes bit]
      exact h row mem root bit
    simp only [Command.applySet]
    split
    · exact hp
    · cases localEntry with
      | none => exact hp
      | some located =>
        obtain ⟨owner, entry⟩ := located
        apply change_complete hp
        intro _ written
        apply remove_or_default_complete builtins hp _ written
        intro row bit
        unfold HoldsName
        rw [unsetPanes_entries name key panes bit]
        exact safe owner entry rfl

theorem run_complete {cv : Convert} {cat : Catalog} {w : World} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {out : Output} (builtins : BuiltinRowNames cat)
    (h : Complete cat w) (ran : run cv cat w target cmd = some out) :
    Complete cat out.world := by
  unfold run at ran
  dsimp only at ran
  split at ran
  · cases ran
    unfold setOption
    split
    · exact h
    · rename_i action planned
      exact applySet_complete builtins h action (setPlan_safe planned)
    · exact h
  · split at ran
    · cases ran
      unfold showOptions
      split <;> exact h
    · contradiction

def LookupTotal (cat : Catalog) (w : World) : Prop :=
  ∀ row ∈ cat.rows.toList,
    (row.server = true → (get cat w .server row.name).isSome = true) ∧
    (row.session = true → (get cat w .globalSession row.name).isSome = true ∧
      ∀ id, (get cat w (.session id) row.name).isSome = true) ∧
    (row.window = true → (get cat w .globalWindow row.name).isSome = true ∧
      (∀ id, (get cat w (.window id) row.name).isSome = true) ∧
      ∀ id, (nodeTree w (.pane id)).isSome = true →
        (get cat w (.pane id) row.name).isSome = true)

theorem lookup_total {cat : Catalog} {w : World} (h : Complete cat w) : LookupTotal cat w := by
  intro row member
  have total (node root : Node) (bit : rootBit root row = true) (ancestor : root ∈ chain w node) :
      (get cat w node row.name).isSome = true := by
    apply get_total cat w node root row.name ancestor
    obtain ⟨entry, hit⟩ := find_exact_hit row.name _ (h row member root bit)
    simp [options_get_only, lookup_of_exact (cat := cat) hit]
  refine ⟨fun bit => total .server .server bit (by simp [chain]), ?_, ?_⟩
  · intro bit
    exact ⟨total .globalSession .globalSession bit (by simp [chain]),
      fun id => total (.session id) .globalSession bit (by simp [chain, parent])⟩
  · intro bit
    refine ⟨total .globalWindow .globalWindow bit (by simp [chain]),
      fun id => total (.window id) .globalWindow bit (by simp [chain, parent]), ?_⟩
    intro id present
    apply total (.pane id) .globalWindow bit
    cases found : paneRecord w id with
    | none => simp [nodeTree, found] at present
    | some pane => simp [chain, parent, found]

theorem lookup_missing_pane {cat : Catalog} {w : World} {id : Nat}
    (missing : nodeTree w (.pane id) = none) (name : Bytes) :
    get cat w (.pane id) name = none := by
  cases found : paneRecord w id with
  | none => simp [get, chain, parent, found, options_get_only, options_entries, nodeTree, lookupEntries]
  | some pane => simp [nodeTree, found] at missing

inductive Reachable (cv : Convert) (cat : Catalog) (startup : Startup) : World → Prop
  | initial : Reachable cv cat startup (Options.initial cv cat startup)
  | session {w} (prev : Reachable cv cat startup w) (id : Nat) :
      Reachable cv cat startup (addSession w id)
  | window {w} (prev : Reachable cv cat startup w) (id : Nat) :
      Reachable cv cat startup (addWindow w id)
  | pane {w} (prev : Reachable cv cat startup w) (id window : Nat) :
      Reachable cv cat startup (addPane w id window)
  | command {w out} (prev : Reachable cv cat startup w) (target : Target)
      (cmd : Tmuxspec.Parse.Cmd) (ran : run cv cat w target cmd = some out) :
      Reachable cv cat startup out.world

theorem reachable_total {cv : Convert} {cat : Catalog} {startup : Startup} {w : World}
    (fixed : FixedRowNames cat) (builtins : BuiltinRowNames cat)
    (reachable : Reachable cv cat startup w) : LookupTotal cat w := by
  apply lookup_total
  induction reachable with
  | initial => exact initial_complete cv cat startup fixed
  | session _ id ih => exact (add_complete ih id 0).1
  | window _ id ih => exact (add_complete ih id 0).2.1
  | pane _ id window ih => exact (add_complete ih id window).2.2
  | command _ _ _ ran ih => exact run_complete builtins ih ran


structure ScalarSite (cat : Catalog) (w : World) (node : Node) (row : Row) : Prop where
  tree : (nodeTree w node).isSome = true
  builtin : isUser row.name = false
  recognized : options_search cat row.name = some row
  scalar : row.isArray = false
  effective : ∃ owner entry, get cat w node row.name = some (owner, entry) ∧ entry.name = row.name

def ScalarRoundTrip (cv : Convert) (cat : Catalog) (w : World) (node : Node) (row : Row)
    (input : Option Bytes) (n : Int) (printed : Bytes) : Prop :=
  let result := options_from_string cv cat w node (some row) row.name input false
  let entry : Entry := ⟨row.name, .scalar (.number n)⟩
  result.2 = none ∧ options_get_only cat result.1 node row.name = some (node, entry) ∧
    options_to_string cv cat entry none false = printed

private theorem table_at_name {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) {entry : Entry} (name : entry.name = row.name) :
    options_table_entry cat entry = some row := by
  simp [options_table_entry, name, site.builtin, site.recognized]

private theorem replace_reads (cat : Catalog) (w : World) (node : Node) (entry : Entry)
    (tree : (nodeTree w node).isSome = true) :
    options_get_only cat (options_replace w node entry) node entry.name = some (node, entry) := by
  unfold options_get_only options_replace
  rw [entries_modify_self _ _ _ tree]
  simp [lookupEntries, insert_exact]

private theorem modify_tree_present {w : World} {node : Node} (f : Tree → Tree)
    (tree : (nodeTree w node).isSome = true) :
    (nodeTree (modifyTree w node f) node).isSome = true := by
  rw [nodeTree_modify_self]
  simpa using tree

private theorem default_tree_present (cv : Convert) (cat : Catalog) (w : World) (node : Node)
    (row : Row) (tree : (nodeTree w node).isSome = true) :
    (nodeTree (options_default cv cat w node row) node).isSome = true := by
  unfold options_default options_replace options_add
  apply modify_tree_present
  apply modify_tree_present
  split
  · exact tree
  · exact modify_tree_present _ tree

private def scalarDefault (row : Row) : Entry :=
  ⟨row.name, .scalar (.number row.defaultNum)⟩

private theorem numberType_of {row : Row}
    (kind : row.type = .number ∨ row.type = .flag ∨ row.type = .choice) :
    numberType row.type = true := by
  rcases kind with h | h | h <;> simp [h, numberType]

private theorem default_reads_number {cv : Convert} {cat : Catalog} {w : World} {node : Node}
    {row : Row} (site : ScalarSite cat w node row)
    (kind : row.type = .number ∨ row.type = .flag ∨ row.type = .choice) :
    options_get_only cat (options_default cv cat w node row) node row.name =
      some (node, scalarDefault row) := by
  have tree : (nodeTree (options_add cat w node (emptyEntry row)) node).isSome = true := by
    unfold options_add options_replace
    apply modify_tree_present
    split
    · exact site.tree
    · exact modify_tree_present _ site.tree
  have read := replace_reads cat (options_add cat w node (emptyEntry row)) node (scalarDefault row) tree
  rcases kind with h | h | h <;> simpa [options_default, site.scalar, h, emptyEntry, scalarDefault] using read

private theorem number_write {cv : Convert} {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row)
    (kind : row.type = .number ∨ row.type = .flag ∨ row.type = .choice) {n : Int}
    (lo : -9223372036854775808 ≤ n) (hi : n ≤ 9223372036854775807) :
    ∃ next, options_set_number cv cat w node row.name n = .ok next ∧
      options_get_only cat next node row.name = some (node, ⟨row.name, .scalar (.number n)⟩) := by
  have width : signedWidth 18446744073709551616 n = n := by
    unfold signedWidth
    rw [show (18446744073709551616 : Int) / 2 = 9223372036854775808 by decide,
      Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have valid (entry : Entry) (name : entry.name = row.name) :
      (!numberType (entryType cat entry) || options_is_array cat entry) = false := by
    simp [entryType, options_is_array, table_at_name site name, site.scalar, numberType_of kind]
  obtain ⟨owner, entry, effective, exactName⟩ := site.effective
  unfold options_set_number
  simp only [rejectUser, site.builtin, Bool.false_eq_true, ite_false, pure, Except.pure,
    bind, Except.bind, width]
  unfold setScalar
  cases loc : options_get_only cat w node row.name with
  | some found =>
    rw [get_from_parent, loc] at effective
    have same : some found = some (owner, entry) := effective
    cases same
    simp only [pure, Except.pure, bind, Except.bind, valid entry exactName]
    refine ⟨_, rfl, ?_⟩
    have read := replace_reads cat w node { entry with value := .scalar (.number n) } site.tree
    simpa [exactName] using read
  | none =>
    rw [get_from_parent, loc] at effective
    have inherited : (parent w node).bind (fun p => get cat w p row.name) = some (owner, entry) := effective
    cases p : parent w node with
    | none => simp [p] at inherited
    | some parentNode =>
      rw [p, Option.bind_some] at inherited
      have parentRow : options_parent_table_entry cat w node row.name = .ok (some row) := by
        simp [options_parent_table_entry, p, inherited, pure, Except.pure,
          table_at_name site exactName]
      simp only [site.builtin, Bool.false_eq_true, ite_false, parentRow, pure, Except.pure,
        bind, Except.bind, default_reads_number site kind, valid (scalarDefault row) rfl]
      refine ⟨_, rfl, ?_⟩
      exact replace_reads cat (options_default cv cat w node row) node
        ⟨row.name, .scalar (.number n)⟩ (default_tree_present cv cat w node row site.tree)

private theorem round_trip {cv : Convert} {cat : Catalog} {w : World} {node : Node}
    {row : Row} {input : Option Bytes} {n : Int}
    (site : ScalarSite cat w node row)
    (kind : row.type = .number ∨ row.type = .flag ∨ row.type = .choice)
    (lo : -9223372036854775808 ≤ n) (hi : n ≤ 9223372036854775807)
    (parse : storeNonString cv cat w node row row.name input =
      options_set_number cv cat w node row.name n) :
    ScalarRoundTrip cv cat w node row input n (printNumber cv row.type row.choices n false) := by
  obtain ⟨next, write, read⟩ := number_write site kind lo hi (cv := cv)
  have ns : (row.type == .string) = false := by
    rcases kind with h | h | h <;> simp [h]
  have table := table_at_name site (entry := ⟨row.name, .scalar (.number n)⟩) rfl
  simp [ScalarRoundTrip, options_from_string, ns, parse, write, read, options_to_string,
    options_value_to_string, table]

private theorem number_set_show_of_parse {cv : Convert} {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) (kind : row.type = .number) {text : Bytes} {n : Int}
    (parsed : strtonumCause text row.minimum row.maximum = .ok n)
    (lo : -9223372036854775808 ≤ n) (hi : n ≤ 9223372036854775807) :
    ScalarRoundTrip cv cat w node row (some text) n (bytes (toString n)) := by
  simpa [kind, printNumber, decimal] using round_trip site (Or.inl kind) lo hi
    (by simp [storeNonString, kind, parsed] : storeNonString cv cat w node row row.name (some text) =
      options_set_number cv cat w node row.name n)

def FlagWord (text : Bytes) (flag : Bool) : Prop :=
  let lower := text.map lowerByte
  if flag then lower ∈ [bytes "1", bytes "on", bytes "yes"]
  else lower ∈ [bytes "0", bytes "off", bytes "no"]

theorem flag_set_show {cv : Convert} {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) (kind : row.type = .flag) {text : Bytes} {flag : Bool}
    (accepted : FlagWord text flag) :
    ScalarRoundTrip cv cat w node row (some text) (if flag then 1 else 0)
      (if flag then bytes "on" else bytes "off") := by
  have nonempty : text.isEmpty = false := by
    cases text with
    | nil =>
      have rejected : ¬ FlagWord [] flag := by unfold FlagWord; cases flag <;> decide +kernel
      exact (rejected accepted).elim
    | cons => rfl
  cases flag with
  | false =>
    have no : [bytes "1", bytes "on", bytes "yes"].contains (text.map lowerByte) = false := by
      simp [FlagWord] at accepted
      rcases accepted with h | h | h <;> rw [h] <;> decide +kernel
    have yes : [bytes "0", bytes "off", bytes "no"].contains (text.map lowerByte) = true := by
      simpa [FlagWord] using accepted
    have parsed : storeNonString cv cat w node row row.name (some text) =
        options_set_number cv cat w node row.name 0 := by
      simp only [storeNonString, kind, options_from_string_flag, Option.getD_some, nonempty, no, yes,
        Bool.false_eq_true, ite_true, ite_false, pure, Except.pure, bind, Except.bind]
    simpa [kind, printNumber] using round_trip site (Or.inr (Or.inl kind)) (by decide) (by decide) parsed
  | true =>
    have yes : [bytes "1", bytes "on", bytes "yes"].contains (text.map lowerByte) = true := by
      simpa [FlagWord] using accepted
    have parsed : storeNonString cv cat w node row row.name (some text) =
        options_set_number cv cat w node row.name 1 := by
      simp only [storeNonString, kind, options_from_string_flag, Option.getD_some, nonempty, yes,
        Bool.false_eq_true, ite_true, ite_false, pure, Except.pure, bind, Except.bind]
    simpa [kind, printNumber] using round_trip site (Or.inr (Or.inl kind)) (by decide) (by decide) parsed

theorem flag_toggle {cv : Convert} {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) (kind : row.type = .flag) {old : Int}
    (read : options_get_number cat w node row.name = .ok old) :
    ScalarRoundTrip cv cat w node row none (if old = 0 then 1 else 0)
      (if old = 0 then bytes "on" else bytes "off") := by
  let n : Int := if old = 0 then 1 else 0
  have parsed : storeNonString cv cat w node row row.name none =
      options_set_number cv cat w node row.name n := by
    simp [storeNonString, kind, options_from_string_flag, read, Except.map, bind, Except.bind, n]
  have result := round_trip site (Or.inr (Or.inl kind)) (by dsimp [n]; split <;> decide)
    (by dsimp [n]; split <;> decide) parsed
  by_cases h : old = 0 <;> simpa [kind, printNumber, n, h] using result

theorem choice_toggle {cv : Convert} {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) (kind : row.type = .choice) {first second : Bytes}
    (choices : row.choices = [first, second]) {old : Int}
    (read : options_get_number cat w node row.name = .ok old) (valid : old = 0 ∨ old = 1) :
    ScalarRoundTrip cv cat w node row none (if old = 0 then 1 else 0)
      (if old = 0 then second else first) := by
  rcases valid with rfl | rfl
  · have parsed : storeNonString cv cat w node row row.name none =
        options_set_number cv cat w node row.name 1 := by
      simp [storeNonString, kind, options_from_string_choice, read, Except.map, bind, Except.bind, signedWidth]
    simpa [kind, printNumber, choices] using
      round_trip site (Or.inr (Or.inr kind)) (by decide) (by decide) parsed
  · have parsed : storeNonString cv cat w node row row.name none =
        options_set_number cv cat w node row.name 0 := by
      simp [storeNonString, kind, options_from_string_choice, read, Except.map, bind, Except.bind, signedWidth]
    simpa [kind, printNumber, choices] using
      round_trip site (Or.inr (Or.inr kind)) (by decide) (by decide) parsed

private theorem find_choice {row : Row} {text : Bytes} (member : text ∈ row.choices) :
    ∃ i : Nat, options_find_choice row text = .ok (Int.ofNat i) ∧
      row.choices[i]? = some text ∧ i < row.choices.length := by
  let candidates := row.choices.zipIdx.filter (fun pair => pair.1 == text)
  have nonempty : candidates ≠ [] := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
    have indexed : (text, i) ∈ row.choices.zipIdx := by
      apply List.mem_iff_getElem.mpr
      exact ⟨i, by simpa using hi, by simp [List.getElem_zipIdx, eq]⟩
    have found : (text, i) ∈ candidates := List.mem_filter.mpr ⟨indexed, by simp⟩
    intro empty
    simp [empty] at found
  cases h : candidates.getLast? with
  | none => exact (nonempty (by simpa using h)).elim
  | some pair =>
    obtain ⟨value, i⟩ := pair
    obtain ⟨earlier, eq⟩ := List.getLast?_eq_some_iff.mp h
    have hit : (value, i) ∈ candidates := by simp [eq]
    obtain ⟨indexed, same⟩ := List.mem_filter.mp hit
    have name : value = text := by simpa using same
    obtain ⟨_, bound, lookup⟩ := List.mem_zipIdx indexed
    have hi : i < row.choices.length := by simpa using bound
    refine ⟨i, ?_, List.getElem?_eq_some_iff.mpr ⟨hi, ?_⟩, hi⟩
    · unfold options_find_choice
      change (match candidates.getLast? with
        | some (_, i) => Except.ok (Int.ofNat i)
        | none => Except.error (bytes "unknown value: " ++ text)) = Except.ok (Int.ofNat i)
      rw [h]
    · simpa [name] using lookup.symm

theorem choice_set_show {cv : Convert} {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) (kind : row.type = .choice) {text : Bytes}
    (member : text ∈ row.choices) (length : row.choices.length ≤ 9223372036854775808) :
    ∃ i : Nat, options_find_choice row text = .ok (Int.ofNat i) ∧ row.choices[i]? = some text ∧
      ScalarRoundTrip cv cat w node row (some text) (Int.ofNat i) text := by
  obtain ⟨i, choice, atIndex, indexBound⟩ := find_choice member
  have parsed : storeNonString cv cat w node row row.name (some text) =
      options_set_number cv cat w node row.name (Int.ofNat i) := by
    simp [storeNonString, kind, options_from_string_choice, choice, bind, Except.bind]
  refine ⟨i, choice, atIndex, ?_⟩
  have nonneg : 0 ≤ (i : Int) := Int.natCast_nonneg i
  have upper : Int.ofNat i ≤ Int.ofNat 9223372036854775807 := Int.ofNat_le.mpr (by omega)
  simpa [kind, printNumber, atIndex, Int.not_lt.mpr nonneg] using
    round_trip site (Or.inr (Or.inr kind)) (Int.le_trans (by decide) nonneg) upper parsed

private def decimalSpace (b : UInt8) : Bool :=
  b == 32 || (b >= 9 && b <= 13)

private def decimalStep (n : Nat) (b : UInt8) : Nat :=
  10 * n + (b.toNat - 48)

inductive DecimalSign where
  | unsigned
  | plus
  | minus

private def signBytes : DecimalSign → Bytes
  | .unsigned => []
  | .plus => [43]
  | .minus => [45]

private def signValue : DecimalSign → Int
  | .minus => -1
  | _ => 1

def DecimalText (text : Bytes) (n : Int) : Prop :=
  ∃ (spaces : Bytes) (sign : DecimalSign) (body : Bytes),
    text = spaces ++ (signBytes sign ++ body) ∧
    (∀ b ∈ spaces, decimalSpace b = true) ∧ body ≠ [] ∧
    (∀ b ∈ body, 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
    n = signValue sign * Int.ofNat (body.foldl decimalStep 0)

private theorem decimal_fold_ge (xs : Bytes) (n : Nat) : n ≤ xs.foldl decimalStep n := by
  induction xs generalizing n with
  | nil => exact Nat.le_refl n
  | cons b bs ih =>
    exact Nat.le_trans (by simp [decimalStep]; omega) (ih (decimalStep n b))

private theorem decimal_fold {xs : Bytes} (n : Nat)
    (digitsOnly : ∀ b ∈ xs, 48 ≤ b.toNat ∧ b.toNat ≤ 57)
    (bound : xs.foldl decimalStep n ≤ 9223372036854775809) :
    xs.foldlM (fun a b => if digit b then some (min 9223372036854775809 (decimalStep a b)) else none) n =
      some (xs.foldl decimalStep n) := by
  induction xs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    have head : digit b = true := by
      simpa [digit, UInt8.le_iff_toNat_le] using digitsOnly b List.mem_cons_self
    have stepBound : decimalStep n b ≤ 9223372036854775809 :=
      Nat.le_trans (decimal_fold_ge bs _) bound
    simp [List.foldlM_cons, head, Nat.min_eq_right stepBound,
      ih (decimalStep n b) (fun a ha => digitsOnly a (List.mem_cons_of_mem _ ha)) bound]

private theorem trim_decimal_prefix (spaces tail : Bytes)
    (onlySpaces : ∀ b ∈ spaces, decimalSpace b = true) :
    (spaces ++ tail).dropWhile decimalSpace = tail.dropWhile decimalSpace := by
  induction spaces with
  | nil => rfl
  | cons b bs ih =>
    simp [onlySpaces b List.mem_cons_self,
      ih (fun a ha => onlySpaces a (List.mem_cons_of_mem _ ha))]

private theorem decimal_parse {text : Bytes} {n lo hi : Int} (decimalInput : DecimalText text n)
    (lower : lo ≤ n) (upper : n ≤ hi)
    (min64 : -9223372036854775808 ≤ n) (max64 : n ≤ 9223372036854775807) :
    strtonumCause text lo hi = .ok n := by
  obtain ⟨spaces, sign, body, rfl, space, nonempty, digitsOnly, value⟩ := decimalInput
  have magnitude : body.foldl decimalStep 0 ≤ 9223372036854775809 := by
    cases sign <;> simp [signValue] at value <;> omega
  have parsed : digits body = some (body.foldl decimalStep 0) := by
    have h : body.isEmpty = false := by cases body <;> simp_all
    simpa [digits, h, decimalStep] using decimal_fold 0 digitsOnly magnitude
  have trim : (spaces ++ (signBytes sign ++ body)).dropWhile decimalSpace = signBytes sign ++ body := by
    rw [trim_decimal_prefix _ _ space]
    cases sign with
    | unsigned =>
      cases body with
      | nil => contradiction
      | cons b bs =>
        have hd := digitsOnly b List.mem_cons_self
        have notSpace : decimalSpace b = false := by
          simp [decimalSpace, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj] at *
          omega
        simp [signBytes, notSpace]
    | plus => rfl
    | minus => rfl
  have signSplit :
      strtonumCause.match_1 (fun _ => Int × Bytes) (signBytes sign ++ body)
        (fun rest => (-1, rest)) (fun rest => (1, rest)) (fun _ => (1, signBytes sign ++ body)) =
      (signValue sign, body) := by
    cases sign with
    | plus => rfl
    | minus => rfl
    | unsigned =>
      cases body with
      | nil => rfl
      | cons b bs =>
        have hd := digitsOnly b List.mem_cons_self
        have minus : b ≠ 45 := by intro e; subst b; contradiction
        have plus : b ≠ 43 := by intro e; subst b; contradiction
        simp only [signBytes, signValue, List.nil_append]
        split <;> simp_all
  have goodBounds : ¬ lo > hi := by omega
  have trimmed : (spaces ++ (signBytes sign ++ body)).dropWhile
      (fun b => b == 32 || (b >= 9 && b <= 13)) = signBytes sign ++ body := trim
  have notLower : ¬ n < lo := by omega
  have notUpper : ¬ hi < n := by omega
  have notMin : ¬ n < -9223372036854775808 := by omega
  have notMax : ¬ 9223372036854775807 < n := by omega
  unfold strtonumCause
  dsimp only
  rw [trimmed, signSplit]
  simp only [goodBounds, ite_false, parsed]
  rw [← value]
  simp [notLower, notUpper, notMin, notMax, pure, Except.pure]

theorem number_set_show {cv : Convert} {cat : Catalog} {w : World} {node : Node} {row : Row}
    (site : ScalarSite cat w node row) (kind : row.type = .number) {text : Bytes} {n : Int}
    (decimalInput : DecimalText text n)
    (lower : (row.minimum : Int) ≤ n) (upper : n ≤ (row.maximum : Int))
    (max64 : n ≤ 9223372036854775807) :
    ScalarRoundTrip cv cat w node row (some text) n (bytes (toString n)) :=
  number_set_show_of_parse site kind (decimal_parse decimalInput lower upper (by omega) max64)
    (by omega) max64

private def exampleConvert : Convert where
  colourFromString := fun _ => none
  colourToString := fun _ => []
  keyFromString := fun _ => none
  keyToString := fun _ => []
  styleValid := fun _ => true
  fnmatch := fun _ _ => true
  shellValid := fun _ => true
  expand := id
  parseCommand := fun _ => .ok

private def exampleStartup : Startup := ⟨[], none⟩

private def exampleRow (name : String) : Row :=
  { (default : Row) with name := bytes name, type := .number, server := true, maximum := 20 }

private def aliasCatalog : Catalog :=
  ⟨#[exampleRow "a", exampleRow "b"], [(bytes "b", bytes "a")]⟩

theorem initial_alias_counterexample :
    get aliasCatalog (initial exampleConvert aliasCatalog exampleStartup) .server (bytes "a") = none := by
  decide +kernel

private def userCatalog : Catalog := ⟨#[exampleRow "@x"], []⟩

private def unsetUserRow : Tmuxspec.Parse.Cmd :=
  let index := Tmuxspec.Parse.table.toList.findIdx (fun row => row.name == bytes "set-option")
  .mk index 0 0 [(115, ⟨1, false, []⟩), (117, ⟨1, false, []⟩)] [.text (bytes "@x")]

theorem run_user_row_counterexample :
    let w := initial exampleConvert userCatalog exampleStartup
    (get userCatalog w .server (bytes "@x")).isSome = true ∧
      ((run exampleConvert userCatalog w {} unsetUserRow).map
        (fun out => get userCatalog out.world .server (bytes "@x"))) = some none := by
  decide +kernel

private def numberExample : Catalog := ⟨#[exampleRow "n"], []⟩

private def showExampleNumber (text : String) : Option Bytes :=
  let w := initial exampleConvert numberExample exampleStartup
  let (next, error) := options_from_string exampleConvert numberExample w .server
    (some (exampleRow "n")) (bytes "n") (some (bytes text)) false
  if error.isSome then none
  else (get numberExample next .server (bytes "n")).map
    (fun (_, entry) => options_to_string exampleConvert numberExample entry none false)

theorem number_text_examples :
    showExampleNumber "08" = some (bytes "8") ∧
    showExampleNumber " +08" = some (bytes "8") ∧
    showExampleNumber "-0" = some (bytes "0") ∧
    showExampleNumber "-1" = none ∧
    showExampleNumber "8 " = none := by
  decide +kernel


theorem lookup_deterministic {cat : Catalog} {w : World} {node : Node} {name : Bytes}
    {a b : Located} (first : get cat w node name = some a) (second : get cat w node name = some b) :
    a = b :=
  Option.some.inj (first.symm.trans second)

private def sessionNumber : Row :=
  { exampleRow "n" with server := false, session := true }

private def sessionNumberCatalog : Catalog := ⟨#[sessionNumber], []⟩

theorem missing_tree_set_counterexample :
    let w := initial exampleConvert sessionNumberCatalog exampleStartup
    let result := options_from_string exampleConvert sessionNumberCatalog w (.session 1)
      (some sessionNumber) (bytes "n") (some (bytes "8")) false
    (get sessionNumberCatalog w (.session 1) (bytes "n")).isSome = true ∧
      (options_get_only sessionNumberCatalog result.1 (.session 1) (bytes "n")) = none := by
  decide +kernel

theorem number_limit_counterexample :
    (match strtonumCause (bytes "9223372036854775808") 0 9223372036854775808 with
    | .ok _ => none
    | .error cause => some cause) = some (bytes "too large") := by
  decide +kernel

private def twoChoiceExample : Row :=
  { exampleRow "choice" with type := .choice, choices := [bytes "a", bytes "b"], defaultNum := 2 }

private def twoChoiceCatalog : Catalog := ⟨#[twoChoiceExample], []⟩

theorem choice_invalid_value_counterexample :
    let w := initial exampleConvert twoChoiceCatalog exampleStartup
    let result := options_from_string exampleConvert twoChoiceCatalog w .server
      (some twoChoiceExample) (bytes "choice") none false
    result.2 = none ∧ (options_get_number twoChoiceCatalog result.1 .server (bytes "choice")).toOption = some 2 := by
  decide +kernel

end Tmuxspec.Options
