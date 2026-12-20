import Tmuxspec.Options.WorldThm

namespace Tmuxspec.Options

open Command
open Tmuxspec.Parse (bytes)

option_helpers Tmuxspec.Options.Tree insertBy compareKey setItem assignParts assign splitParts firstGap
  emptyEntry unsignedMax setScalar rejectUser storeNonString storeString containsBytes
  colourFromString commandAliases

def EntrySorted (entry : Entry) : Prop :=
  (options_array_items entry).Pairwise (fun a b => compareKey a.1 b.1 = .lt)

def TreeSorted (tree : Tree) : Prop :=
  tree.entries.Pairwise (fun a b => compare a.name b.name = .lt) ∧
    ∀ entry ∈ tree.entries, EntrySorted entry

def Sorted (w : World) : Prop := AllTrees TreeSorted w

theorem insertBy_pairwise {α β : Type} (cmp : β → β → Ordering) (key : α → β)
    (trans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt)
    (eq : ∀ a b, cmp a b = .eq → a = b)
    (swap : ∀ a b, cmp a b = .gt → cmp b a = .lt)
    (entry : α) (xs : List α) (sorted : xs.Pairwise (fun a b => cmp (key a) (key b) = .lt)) :
    (insertBy (fun a b => cmp (key a) (key b)) entry xs).Pairwise
      (fun a b => cmp (key a) (key b) = .lt) := by
  induction xs with
  | nil => simp [insertBy]
  | cons head rest ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    cases whereTo : cmp (key entry) (key head) with
    | lt =>
      rw [insertBy, whereTo]
      refine List.pairwise_cons.mpr ⟨?_, sorted⟩
      intro item mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact whereTo
      · exact trans _ _ _ whereTo (first item mem)
    | eq =>
      rw [insertBy, whereTo]
      refine List.pairwise_cons.mpr ⟨?_, tail⟩
      intro item mem
      rw [eq _ _ whereTo]
      exact first item mem
    | gt =>
      rw [insertBy, whereTo]
      refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
      intro item mem
      rcases insertBy_member mem with rfl | inTail
      · exact swap _ _ whereTo
      · exact first item inTail

theorem sorted_replace {w : World} (h : Sorted w) (node : Node) (entry : Entry)
    (entrySorted : EntrySorted entry) : Sorted (options_replace w node entry) := by
  apply allTrees_modify h
  intro tree sorted
  obtain ⟨names, entries⟩ := sorted
  constructor
  · exact insertBy_pairwise compare Entry.name (fun _ _ _ => Std.TransCmp.lt_trans)
      (fun _ _ => Std.LawfulEqOrd.compare_eq_iff_eq.mp) (fun _ _ => Std.OrientedCmp.lt_of_gt)
      entry tree.entries names
  · intro item mem
    rcases insertBy_member mem with rfl | old
    · exact entrySorted
    · exact entries _ old

theorem sorted_remove {w : World} (h : Sorted w) (node : Node) (name : Bytes) :
    Sorted (options_remove w node name) := by
  apply allTrees_modify h
  intro tree sorted
  exact ⟨sorted.1.filter _, fun e mem => sorted.2 e (List.mem_filter.mp mem).1⟩

theorem sorted_add {cat : Catalog} {w : World} (h : Sorted w) (node : Node)
    (entry : Entry) (good : EntrySorted entry) : Sorted (options_add cat w node entry) := by
  unfold options_add
  apply sorted_replace _ _ _ good
  split
  · exact h
  · exact sorted_remove h _ _

theorem compareKey_trans (a b c : Key) (ab : compareKey a b = .lt) (bc : compareKey b c = .lt) :
    compareKey a c = .lt := by
  cases a <;> cases b <;> cases c <;> simp_all [compareKey]
  all_goals exact Std.TransCmp.lt_trans ab bc

theorem compareKey_eq (a b : Key) (same : compareKey a b = .eq) : a = b := by
  cases a <;> cases b <;> simp_all [compareKey, Std.LawfulEqOrd.compare_eq_iff_eq]

theorem compareKey_swap (a b : Key) (gt : compareKey a b = .gt) : compareKey b a = .lt := by
  cases a <;> cases b <;> simp_all [compareKey]
  all_goals exact Std.OrientedCmp.lt_of_gt gt

theorem setItem_sorted {cv : Convert} {cat : Catalog} {w : World} {row : Row}
    {entry next : Entry} {key : Key} {value : Option Bytes} {append : Bool}
    (sorted : EntrySorted entry) (write : setItem cv cat w row entry key value append = .ok next) :
    EntrySorted next := by
  cases value with
  | none =>
    simp [setItem, pure, Except.pure] at write
    subst next
    exact sorted.filter _
  | some text =>
    have inserted (s : Scalar) : EntrySorted
        { entry with value := .array (insertBy (fun a b => compareKey a.1 b.1) (key, s)
          (options_array_items entry)) } :=
      insertBy_pairwise compareKey Prod.fst compareKey_trans compareKey_eq compareKey_swap _ _ sorted
    cases ty : row.type <;> simp only [setItem, ty, bind, Except.bind, pure, Except.pure] at write
    case string => exact (Except.ok.inj write) ▸ inserted (.string _)
    case command =>
      cases parsed : cv.parseCommand (commandAliases cat w) text with
      | error => simp [parsed, Except.map] at write
      | ok printed =>
        simp [parsed, Except.map] at write
        exact write ▸ inserted (.command printed)
    case colour =>
      cases parsed : colourFromString cv text with
      | error => simp [parsed, Except.map] at write
      | ok n =>
        simp [parsed, Except.map] at write
        exact write ▸ inserted (.number n)
    all_goals cases write

theorem assignParts_sorted (cv : Convert) (cat : Catalog) (w : World) (row : Row)
    (parts : List Bytes) (entry : Entry) (sorted : EntrySorted entry) :
    EntrySorted (assignParts cv cat w row entry parts).1 := by
  induction parts generalizing entry with
  | nil => exact sorted
  | cons part rest ih =>
    unfold assignParts
    dsimp only
    split
    · exact sorted
    · split
      · exact ih _ (setItem_sorted sorted (by assumption))
      · exact sorted

theorem assign_sorted (cv : Convert) (cat : Catalog) (w : World) (row : Row)
    (entry : Entry) (value : Bytes) (sorted : EntrySorted entry) :
    EntrySorted (assign cv cat w row entry value).1 := by
  unfold assign
  split
  · exact sorted
  · dsimp only
    split
    · split
      · exact setItem_sorted sorted (by assumption)
      · exact sorted
    · exact assignParts_sorted _ _ _ _ _ _ sorted

theorem sorted_default {cv : Convert} {cat : Catalog} {w : World}
    (h : Sorted w) (node : Node) (row : Row) : Sorted (options_default cv cat w node row) := by
  have empty : EntrySorted (emptyEntry row) := by
    cases arr : row.isArray <;> simp [EntrySorted, emptyEntry, arr, options_array_items]
  unfold options_default
  dsimp only
  apply sorted_replace (sorted_add h _ _ empty)
  split
  · cases arr : row.defaultArr with
    | none => exact assign_sorted _ _ _ _ _ _ empty
    | some parts =>
      simp only [arr]
      generalize parts.zipIdx = inputs
      have writes (inputs : List (Bytes × Nat)) (entry : Entry) (good : EntrySorted entry) :
          EntrySorted (inputs.foldl (fun e (part, i) =>
            match setItem cv cat (options_add cat w node (emptyEntry row)) row e
              (.index (i % (unsignedMax + 1))) (some part) false with
            | .ok next => next | .error _ => e) entry) := by
        induction inputs generalizing entry with
        | nil => exact good
        | cons hd tl ih =>
          obtain ⟨text, i⟩ := hd
          simp only [List.foldl_cons]
          split
          · exact ih _ (setItem_sorted good (by assumption))
          · exact ih _ good
      exact writes inputs _ empty
  · simp [EntrySorted, options_array_items]

theorem sorted_empty {cat : Catalog} {w : World} (h : Sorted w) (node : Node) (row : Row) :
    Sorted (options_empty cat w node row) := by
  apply sorted_add h
  cases arr : row.isArray <;> simp [EntrySorted, emptyEntry, arr, options_array_items]

theorem sorted_setScalar {cv : Convert} {cat : Catalog} {w next : World} {node : Node}
    {name kind : Bytes} {test : OptType → Bool} {scalar : Scalar} (h : Sorted w)
    (written : setScalar cv cat w node name kind test scalar = .ok next) : Sorted next := by
  have finish (w : World) (h : Sorted w) (e : Entry) :
      Sorted (options_replace w node { e with value := .scalar scalar }) :=
    sorted_replace h _ _ (by simp [EntrySorted, options_array_items])
  unfold setScalar at written
  cases localEntry : options_get_only cat w node name with
  | some found =>
    obtain ⟨owner, entry⟩ := found
    simp only [localEntry, pure, Except.pure, bind, Except.bind] at written
    split at written
    · contradiction
    · cases written
      exact finish _ h entry
  | none =>
    by_cases user : isUser name = true
    · simp only [localEntry, user, ite_true, pure, Except.pure, bind, Except.bind] at written
      split at written
      · contradiction
      · cases written
        let empty : Entry := ⟨name, .scalar (.string [])⟩
        exact finish _ (sorted_add (cat := cat) h node empty (by simp [empty, EntrySorted, options_array_items])) empty
    · have notUser : isUser name = false := Bool.eq_false_iff.mpr user
      cases p : options_parent_table_entry cat w node name with
      | error => simp [localEntry, notUser, p, bind, Except.bind] at written
      | ok parentRow =>
        cases parentRow with
        | none => simp [localEntry, notUser, p, bind, Except.bind] at written
        | some row =>
          cases created : options_get_only cat (options_default cv cat w node row) node row.name with
          | none => simp [localEntry, notUser, p, created, bind, Except.bind] at written
          | some located =>
            obtain ⟨owner, entry⟩ := located
            simp only [localEntry, notUser, Bool.false_eq_true, ite_false, p, created,
              pure, Except.pure, bind, Except.bind] at written
            split at written
            · contradiction
            · cases written
              exact finish _ (sorted_default h _ _) entry

theorem sorted_set_string {cv : Convert} {cat : Catalog} {w next : World} {node : Node} {name text : Bytes}
    {append : Bool} (h : Sorted w) (written : options_set_string cv cat w node name text append = .ok next) :
    Sorted next := by
  unfold options_set_string at written
  exact sorted_setScalar h written

theorem sorted_set_number {cv : Convert} {cat : Catalog} {w next : World} {node : Node} {name : Bytes}
    {value : Int} (h : Sorted w) (written : options_set_number cv cat w node name value = .ok next) :
    Sorted next := by
  unfold options_set_number at written
  cases hu : rejectUser name <;> simp_all [bind, Except.bind]
  exact sorted_setScalar h written

theorem sorted_set_command {cv : Convert} {cat : Catalog} {w next : World} {node : Node} {name text : Bytes}
    (h : Sorted w) (written : options_set_command cv cat w node name text = .ok next) : Sorted next := by
  unfold options_set_command at written
  cases hu : rejectUser name <;> simp_all [bind, Except.bind]
  exact sorted_setScalar h written

theorem sorted_storeNonString {cv : Convert} {cat : Catalog} {w next : World} {node : Node}
    {row : Row} {name : Bytes} {value : Option Bytes} (h : Sorted w)
    (written : storeNonString cv cat w node row name value = .ok next) : Sorted next := by
  unfold storeNonString at written
  split at written
  · unfold options_from_string_flag at written
    dsimp only at written
    split at written
    · cases read : options_get_number cat w node name <;>
        simp [read, Except.map, bind, Except.bind] at written
      exact sorted_set_number h written
    · split at written
      · exact sorted_set_number h written
      · split at written
        · exact sorted_set_number h written
        · cases written
  · cases value with
    | none =>
      cases read : options_get_number cat w node name <;>
        simp [options_from_string_choice, read, Except.map, bind, Except.bind] at written
      exact sorted_set_number h written
    | some text =>
      cases read : options_find_choice row text <;>
        simp [options_from_string_choice, read, bind, Except.bind] at written
      exact sorted_set_number h written
  · cases value with
    | none => contradiction
    | some text =>
      dsimp at written
      split at written
      · split at written
        · contradiction
        · exact sorted_set_number h written
      · split at written
        · exact sorted_set_number h written
        · cases written
      · cases result : colourFromString cv text <;> simp [result, bind, Except.bind] at written
        exact sorted_set_number h written
      · cases result : cv.parseCommand (commandAliases cat w) text <;> simp [result, bind, Except.bind] at written
        exact sorted_set_command h written
      · contradiction

theorem sorted_storeString {cv : Convert} {cat : Catalog} {w : World} (h : Sorted w) (node : Node)
    (row : Option Row) (name : Bytes) (value : Option Bytes) (append : Bool) :
    Sorted (storeString cv cat w node row name value append).1 := by
  cases read : options_get_string cat w node name with
  | error => simpa [storeString, read] using h
  | ok old =>
    cases write : options_set_string cv cat w node name (value.getD (bytes "(null)")) append with
    | error => simpa [storeString, read, write] using h
    | ok updated =>
      have kept := sorted_set_string h write
      cases check : (options_get_string cat updated node name).bind (options_from_string_check cv row) with
      | ok => simpa [storeString, read, write, check] using kept
      | error =>
        cases rollback : options_set_string cv cat updated node name old false with
        | error => simpa [storeString, read, write, check, rollback, Except.toOption] using kept
        | ok next => simpa [storeString, read, write, check, rollback, Except.toOption] using sorted_set_string kept rollback

theorem sorted_from_string (cv : Convert) (cat : Catalog) (w : World) (h : Sorted w) (node : Node)
    (row : Row) (name : Bytes) (value : Option Bytes) (append : Bool) :
    Sorted (options_from_string cv cat w node (some row) name value append).1 := by
  by_cases ty : row.type = .string
  · cases value with
    | none => simpa [options_from_string, ty] using h
    | some text => simpa [options_from_string, ty] using sorted_storeString (cv := cv) h node (some row) name (some text) append
  · have ns : (row.type == .string) = false := by simpa using ty
    cases written : storeNonString cv cat w node row name value with
    | error => simpa [options_from_string, ns, written] using h
    | ok next => simpa [options_from_string, ns, written] using sorted_storeNonString h written

theorem sorted_array_clear (entry : Entry) : EntrySorted (options_array_clear entry) := by
  rcases entry with ⟨_, _ | _⟩ <;> simp [EntrySorted, options_array_clear, options_array_items]

theorem sorted_array_set {cv : Convert} {cat : Catalog} {w : World} {entry next : Entry}
    {raw : Bytes} {value : Option Bytes} {append : Bool}
    (good : EntrySorted entry) (written : options_array_set cv cat w entry raw value append = .ok next) :
    EntrySorted next := by
  cases found : options_table_entry cat entry with
  | none => simp [options_array_set, found] at written
  | some row =>
    cases arr : row.isArray with
    | false => simp [options_array_set, found, arr] at written <;> cases written
    | true =>
      cases key : options_array_correct_key raw with
      | none => simp [options_array_set, found, arr, key] at written
      | some normalized =>
        exact setItem_sorted (row := row) (key := normalized) good
          (by simpa [options_array_set, found, arr, key] using written)

theorem sorted_array_assign (cv : Convert) (cat : Catalog) (w : World) (entry : Entry) (value : Bytes)
    (good : EntrySorted entry) :
    EntrySorted (options_array_assign cv cat w entry value).1 := by
  unfold options_array_assign
  split
  · split
    · exact assign_sorted _ _ _ _ _ _ good
    · exact good
  · exact good

theorem sorted_remove_or_default {cv : Convert} {cat : Catalog} {w next : World}
    {located : Located} {key : Option Key} (h : Sorted w) (good : EntrySorted located.2)
    (written : options_remove_or_default cv cat w located key = .ok next) : Sorted next := by
  obtain ⟨node, entry⟩ := located
  cases key with
  | some k =>
    cases up : options_array_set cv cat w entry (keyBytes k) none false <;>
      simp [options_remove_or_default, up, Except.map] at written
    subst next
    exact sorted_replace h _ _ (sorted_array_set good up)
  | none =>
    cases node <;> cases found : options_table_entry cat entry <;>
      simp [options_remove_or_default, found] at written <;> subst next
    all_goals first | exact sorted_default h _ _ | exact sorted_remove h _ _

theorem sorted_local_entry {w : World} {node : Node} {entry : Entry}
    (h : Sorted w) (mem : entry ∈ options_entries w node) : EntrySorted entry := by
  cases tree : nodeTree w node with
  | none => simp [options_entries, tree] at mem
  | some t => exact (allTrees_node h tree).2 entry (by simpa [options_entries, tree] using mem)

theorem sorted_unsetPanes (cv : Convert) (cat : Catalog) (name : Bytes) (key : Option Key)
    (w : World) (ids : List Nat) (h : Sorted w) :
    Sorted (unsetPanes cv cat name key w ids).world := by
  induction ids generalizing w with
  | nil => exact h
  | cons id rest ih =>
    unfold unsetPanes
    split
    · exact ih w h
    · rename_i loc found
      split
      · rename_i next written
        exact ih next (sorted_remove_or_default h (sorted_local_entry h (local_entry_member found)) written)
      · exact h

theorem sorted_setArray {cv : Convert} {cat : Catalog} {w : World} (h : Sorted w) (node : Node)
    (entry : Entry) (key : Option Key) (text : Bytes) (append : Bool) (good : EntrySorted entry) :
    Sorted (setArray cv cat w node entry key text append).world := by
  cases key with
  | some key =>
    cases up : options_array_set cv cat w entry (keyBytes key) (some text) append with
    | error => simpa [setArray, up, Except.map, changeResult, Command.failure] using h
    | ok next =>
      simpa [setArray, up, Except.map, changeResult, success] using
        sorted_replace h node next (sorted_array_set good up)
  | none =>
    apply sorted_replace h
    apply sorted_array_assign
    split
    · exact good
    · exact sorted_array_clear _

theorem sorted_applySet {cv : Convert} {cat : Catalog} {w : World} (h : Sorted w)
    (action : SetAction) (entries : ActionEntries cat w action) : Sorted (applySet cv cat w action).world := by
  cases action with
  | user node name value append register =>
    cases up : options_set_string cv cat w node name value append with
    | error => simpa [applySet, up, Except.map, changeResult, Command.failure] using h
    | ok next =>
      have changed := sorted_set_string h up
      simp only [applySet, up, Except.map, changeResult, success]
      split
      · exact sorted_replace changed _ _ (by simp [EntrySorted, options_array_items])
      · exact changed
  | scalar node name row value append =>
    exact sorted_from_string cv cat w h node row name value append
  | array node row localEntry key text append =>
    cases localEntry with
    | none => exact sorted_setArray (sorted_empty h node row) _ _ _ _ _ (by simp [EntrySorted, options_array_items])
    | some entry => exact sorted_setArray h _ _ _ _ _ (sorted_local_entry h (entries.2.2 entry rfl))
  | unset panes name localEntry key =>
    let before := unsetPanes cv cat name key w panes
    have hs := sorted_unsetPanes cv cat name key w panes h
    simp only [applySet]
    split
    · exact hs
    · cases localEntry with
      | none => exact hs
      | some located =>
        cases out : options_remove_or_default cv cat before.world located key with
        | error => simpa [before, out, changeResult, Command.failure] using hs
        | ok next =>
          have good := sorted_local_entry h (entries _ _ (show some located = some (located.1, located.2) from by cases located; rfl))
          simpa [before, out, changeResult, success] using sorted_remove_or_default hs good out

theorem run_sorted {cv : Convert} {cat : Catalog} {w : World} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {out : Output} (h : Sorted w) (ran : run cv cat w target cmd = some out) :
    Sorted out.world := by
  unfold run at ran
  dsimp only at ran
  split at ran
  · cases ran
    unfold setOption
    split
    · exact h
    · rename_i action plan
      exact sorted_applySet h action (setPlan_entries plan)
    · exact h
  · split at ran
    · cases ran
      unfold showOptions
      split <;> exact h
    · contradiction

theorem initial_sorted (cv : Convert) (cat : Catalog) (startup : Startup) : Sorted (initial cv cat startup) := by
  have withWrite (w : World) (good : Sorted w) (write : Except Bytes World)
      (preserves : ∀ next, write = .ok next → Sorted next) : Sorted (write.toOption.getD w) := by
    cases write
    · exact good
    · exact preserves _ rfl
  let seed := fun w (row : Row) =>
    let w := if row.server then options_default cv cat w .server row else w
    let w := if row.session then options_default cv cat w .globalSession row else w
    if row.window then options_default cv cat w .globalWindow row else w
  have fold (rows : List Row) (w : World) (h : Sorted w) : Sorted (rows.foldl seed w) := by
    induction rows generalizing w with
    | nil => exact h
    | cons row rest ih =>
      apply ih
      have seedWhen (w : World) (h : Sorted w) (b : Bool) (node : Node) :
          Sorted (if b then options_default cv cat w node row else w) := by
        split
        · exact sorted_default h _ _
        · exact h
      exact seedWhen _ (seedWhen _ (seedWhen _ h row.server .server) row.session .globalSession)
        row.window .globalWindow
  have seeded : Sorted (cat.rows.foldl seed ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩) := by
    rw [← Array.foldl_toList]
    apply fold
    simp [Sorted, AllTrees, TreeSorted]
  unfold initial
  dsimp only
  let base := cat.rows.foldl seed ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩
  let shellWrite := options_set_string cv cat base .globalSession (bytes "default-shell") startup.shell false
  have shell := withWrite base seeded shellWrite (fun _ => sorted_set_string seeded)
  cases editor : startup.editor with
  | none => exact shell
  | some text =>
    let withShell := shellWrite.toOption.getD base
    let editorWrite := options_set_string cv cat withShell .server (bytes "editor") text false
    have editorSorted := withWrite withShell shell editorWrite (fun _ => sorted_set_string shell)
    let withEditor := editorWrite.toOption.getD withShell
    let basename := (text.reverse.takeWhile (· != 47)).reverse
    let mode : Int := if containsBytes (bytes "vi") basename then 1 else 0
    let statusWrite := options_set_number cv cat withEditor .globalSession (bytes "status-keys") mode
    have statusSorted := withWrite withEditor editorSorted statusWrite (fun _ => sorted_set_number editorSorted)
    exact withWrite _ statusSorted _ (fun _ => sorted_set_number statusSorted)

theorem reachable_sorted {cat : Catalog} {startup : Startup} {w : World}
    (reachable : ExtendedReachable cat startup w) : Sorted w := by
  have empty : TreeSorted ⟨[]⟩ := by simp [TreeSorted]
  induction reachable with
  | initial cv => exact initial_sorted cv cat startup
  | session _ id ih => exact (allTrees_add ih empty id 0).1
  | window _ id ih => exact (allTrees_add ih empty id 0).2.1
  | pane _ id window ih => exact (allTrees_add ih empty id window).2.2
  | freeSession _ id ih => exact (allTrees_free ih id).1
  | freeWindow _ id ih => exact (allTrees_free ih id).2.1
  | freePane _ id ih => exact (allTrees_free ih id).2.2
  | movePane _ id window ih => exact allTrees_reparent ih id window
  | command _ _ _ _ ran ih => exact run_sorted ih ran

end Tmuxspec.Options
