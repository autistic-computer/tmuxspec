import Tmuxspec.Options.TypedThm

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)

option_helpers Tmuxspec.Options.Tree insertBy emptyEntry assign setItem setScalar unsignedMax
option_helpers Tmuxspec.Options.TotalThm replace_reads seedRow

private def BuiltinEntries (tree : Tree) : Prop :=
  ∀ entry ∈ tree.entries, isUser entry.name = false

private theorem replace_builtins {w : World} (known : AllTrees BuiltinEntries w)
    (node : Node) (entry : Entry) (builtin : isUser entry.name = false) :
    AllTrees BuiltinEntries (options_replace w node entry) := by
  apply allTrees_modify known
  intro tree treeKnown item member
  change item ∈ insertBy (fun a b : Entry => compare a.name b.name) entry tree.entries at member
  rcases insertBy_member member with rfl | old
  · exact builtin
  · exact treeKnown item old

private theorem remove_builtins {w : World} (known : AllTrees BuiltinEntries w)
    (node : Node) (name : Bytes) :
    AllTrees BuiltinEntries (options_remove w node name) := by
  apply allTrees_modify known
  intro tree treeKnown entry mem
  exact treeKnown entry (List.mem_filter.mp mem).1

private theorem add_builtins {w : World} (known : AllTrees BuiltinEntries w)
    (cat : Catalog) (node : Node) (entry : Entry) (builtin : isUser entry.name = false) :
    AllTrees BuiltinEntries (options_add cat w node entry) := by
  unfold options_add
  split
  · exact replace_builtins known _ _ builtin
  · exact replace_builtins (remove_builtins known _ _) _ _ builtin

private theorem arrayDefaults_name (cv : Convert) (cat : Catalog) (w : World) (row : Row)
    (parts : List (Bytes × Nat)) (entry : Entry) (array : row.isArray = true)
    (typed : ValueTyped row entry.value) :
    (parts.foldl (fun e (part, i) =>
      match setItem cv cat w row e (.index (i % (unsignedMax + 1))) (some part) false with
      | .ok next => next
      | .error _ => e) entry).name = entry.name := by
  induction parts generalizing entry with
  | nil => rfl
  | cons part parts ih =>
    rcases part with ⟨part, i⟩
    cases assigned : setItem cv cat w row entry (.index (i % (unsignedMax + 1))) (some part) false with
    | error _ => simpa only [List.foldl_cons, assigned] using ih entry typed
    | ok next =>
      obtain ⟨name, nextTyped⟩ := setItem_typed cv cat w row entry _ _ _ array typed assigned
      simpa only [List.foldl_cons, assigned] using (ih next nextTyped).trans name

private theorem default_builtins (cv : Convert) (cat : Catalog) {w : World}
    (known : AllTrees BuiltinEntries w) (node : Node) (row : Row)
    (builtin : isUser row.name = false) :
    AllTrees BuiltinEntries (options_default cv cat w node row) := by
  have started := add_builtins known cat node (emptyEntry row) builtin
  unfold options_default
  apply replace_builtins started
  split
  · rename_i array
    have empty : ValueTyped row (emptyEntry row).value := by
      simp [emptyEntry, array, ValueTyped]
    split
    · rw [(assign_typed cv cat _ row _ _ array empty).1]
      exact builtin
    · rename_i parts _
      have same := arrayDefaults_name cv cat (options_add cat w node (emptyEntry row))
        row parts.zipIdx (emptyEntry row) array empty
      exact (congrArg isUser same).trans builtin
  · exact builtin

private theorem seed_builtins (cv : Convert) (cat : Catalog) (rows : List Row) (w : World)
    (known : AllTrees BuiltinEntries w)
    (catalogue : ∀ row ∈ rows, isUser row.name = false) :
    AllTrees BuiltinEntries (rows.foldl (seedRow cv cat) w) := by
  induction rows generalizing w with
  | nil => exact known
  | cons row rest ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun r member => catalogue r (List.mem_cons_of_mem _ member))
    have put (w : World) (node : Node) (world : AllTrees BuiltinEntries w) (enabled : Bool) :
        AllTrees BuiltinEntries (if enabled then options_default cv cat w node row else w) := by
      cases enabled
      · exact world
      · exact default_builtins cv cat world node row (catalogue row List.mem_cons_self)
    exact put _ .globalWindow (put _ .globalSession (put _ .server known row.server) row.session) row.window

private theorem setScalar_session_outer {cv : Convert} {cat : Catalog} {w next : World}
    {name type : Bytes} {valid : OptType → Bool} {value : Scalar}
    (builtin : isUser name = false)
    (ran : setScalar cv cat w .globalSession name type valid value = .ok next) :
    next.server = w.server ∧ next.globalWindow = w.globalWindow := by
  unfold setScalar at ran
  cases read : options_get_only cat w .globalSession name with
  | none =>
    simp [read, builtin, options_parent_table_entry, parent, Bind.bind, Except.bind] at ran
  | some entry =>
    simp only [read, Pure.pure, Except.pure, Bind.bind, Except.bind] at ran
    split at ran
    · cases ran
    · cases ran
      exact ⟨rfl, rfl⟩

private theorem initial_outer_builtins (cv : Convert) (cat : Catalog) (startup : Startup)
    (noEditor : startup.editor = none) (builtin : BuiltinRowNames cat) :
    BuiltinEntries (initial cv cat startup).server ∧ BuiltinEntries (initial cv cat startup).globalWindow := by
  let empty : World := ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩
  let seeded := cat.rows.foldl (seedRow cv cat) empty
  have emptyTree : BuiltinEntries ⟨[]⟩ := by simp [BuiltinEntries]
  have seed : AllTrees BuiltinEntries seeded := by
    unfold seeded
    rw [← Array.foldl_toList]
    exact seed_builtins cv cat _ empty
      ⟨emptyTree, emptyTree, emptyTree, by simp [empty], by simp [empty], by simp [empty]⟩ builtin
  unfold initial
  rw [noEditor]
  change BuiltinEntries ((options_set_string cv cat seeded .globalSession
      (bytes "default-shell") startup.shell false).toOption.getD seeded).server ∧
    BuiltinEntries ((options_set_string cv cat seeded .globalSession
      (bytes "default-shell") startup.shell false).toOption.getD seeded).globalWindow
  cases shell : options_set_string cv cat seeded .globalSession (bytes "default-shell") startup.shell false with
  | error _ => exact ⟨seed.1, seed.2.2.1⟩
  | ok next =>
    unfold options_set_string at shell
    obtain ⟨server, window⟩ := setScalar_session_outer (by decide +kernel) shell
    exact ⟨server.symm ▸ seed.1, window.symm ▸ seed.2.2.1⟩

theorem initial_outer_user_absent (cv : Convert) (cat : Catalog) (startup : Startup) (name : Bytes)
    (noEditor : startup.editor = none) (builtins : BuiltinRowNames cat)
    (user : isUser name = true) (fixed : options_map_name cat name = name) {node : Node}
    (outer : node = .server ∨ node = .globalWindow) :
    get cat (initial cv cat startup) node name = none := by
  let w := initial cv cat startup
  obtain ⟨server, window⟩ := initial_outer_builtins cv cat startup noEditor builtins
  have absent (t : Tree) (all : BuiltinEntries t) : lookupEntries cat name t.entries = none := by
    have miss : t.entries.find? (fun e => e.name == name) = none := by
      apply List.find?_eq_none.mpr
      intro e member matchName
      have same : e.name = name := eq_of_beq matchName
      have good := all e member
      rw [same, user] at good
      cases good
    simp only [lookupEntries, miss, Option.orElse_none, fixed]
  change get cat w node name = none
  rcases outer with rfl | rfl
  · simp only [get, chain, parent, Option.toList_none, List.flatMap_nil,
      List.findSome?_cons, options_get_only, options_entries, nodeTree, Option.map_some,
      Option.getD_some, absent w.server server, Option.map_none, List.findSome?_nil]
  · simp only [get, chain, parent, Option.toList_none, List.flatMap_nil,
      List.findSome?_cons, options_get_only, options_entries, nodeTree, Option.map_some,
      Option.getD_some, absent w.globalWindow window, Option.map_none, List.findSome?_nil]

theorem get_replaced_globalSession (cat : Catalog) (w : World) (entry : Entry) :
    get cat (options_replace w .globalSession entry) .globalSession entry.name =
      some (.globalSession, entry) := by
  simp only [get, chain, parent, Option.toList_none, List.flatMap_nil,
    List.findSome?_cons, replace_reads cat w .globalSession entry rfl]

end Tmuxspec.Options
