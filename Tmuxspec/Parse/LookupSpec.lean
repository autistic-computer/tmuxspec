import Tmuxspec.Parse.Lookup
import Tmuxspec.Parse.Table

namespace Tmuxspec.Parse

namespace Lookup

def prefixMatches (name : Bytes) (entries : List (Entry × Nat)) : List (Entry × Nat) :=
  entries.filter fun pair => decide (name <+: pair.1.name)

def firstExactOrAlias (name : Bytes) (entries : List (Entry × Nat)) : Option (Entry × Nat) :=
  entries.find? fun pair => decide (pair.1.alias = some name ∨ pair.1.name = name)

def firstAliasBeforeExact (name : Bytes) (entries : List (Entry × Nat)) : Option (Entry × Nat) :=
  (firstExactOrAlias name entries).filter fun pair => decide (pair.1.alias = some name)

private def nameMatch (name : Bytes) : List (Entry × Nat) → Match
  | [] => .none
  | (entry, i) :: rest =>
    if entry.name = name then .exact i
    else if rest.isEmpty then .abbrevMatch i
    else .ambiguous

private theorem scan_matches (name : Bytes) (entries : List (Entry × Nat)) :
    scan name entries =
      match firstAliasBeforeExact name entries with
      | some (_, i) => .alias i
      | none => nameMatch name (prefixMatches name entries) := by
  induction entries with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨entry, i⟩ := head
    by_cases alias : entry.alias = some name
    · simp [scan, firstAliasBeforeExact, firstExactOrAlias, List.find?, Option.filter, alias]
    by_cases exactName : entry.name = name
    · simp [scan, firstAliasBeforeExact, firstExactOrAlias, List.find?, Option.filter, prefixMatches,
        nameMatch, alias, exactName]
    have first : firstAliasBeforeExact name ((entry, i) :: rest) =
        firstAliasBeforeExact name rest := by
      simp [firstAliasBeforeExact, firstExactOrAlias, List.find?, Option.filter, alias, exactName]
    by_cases isPrefix : name <+: entry.name
    · have prefixes : prefixMatches name ((entry, i) :: rest) =
          (entry, i) :: prefixMatches name rest := by
        simp [prefixMatches, isPrefix]
      simp only [scan, alias, exactName, isPrefix, ite_false, ite_true, first, ih, prefixes]
      cases firstAliasBeforeExact name rest with
      | some pair => cases pair <;> rfl
      | none =>
        cases tail : prefixMatches name rest with
        | nil => simp [nameMatch, exactName]
        | cons next more =>
          obtain ⟨other, j⟩ := next
          simp only [nameMatch, exactName, ite_false, List.isEmpty_cons, Bool.false_eq_true]
          by_cases otherExact : other.name = name
          · simp [otherExact]
          · cases more <;> simp [otherExact]
    · simpa [scan, alias, exactName, isPrefix, first, prefixMatches] using ih

private theorem firstAliasBeforeExact_none {name : Bytes} {entries : List (Entry × Nat)}
    (noAlias : ∀ pair ∈ entries, pair.1.alias ≠ some name) :
    firstAliasBeforeExact name entries = none := by
  unfold firstAliasBeforeExact
  cases found : firstExactOrAlias name entries with
  | none => rfl
  | some pair =>
    unfold firstExactOrAlias at found
    have member := List.mem_of_find?_eq_some found
    simp [Option.filter, noAlias _ member]

private theorem none_iff (name : Bytes) (entries : List (Entry × Nat)) :
    scan name entries = .none ↔
      ∀ pair ∈ entries, ¬ name <+: pair.1.name ∧ pair.1.alias ≠ some name := by
  induction entries with
  | nil => simp [scan]
  | cons head rest ih =>
    obtain ⟨entry, i⟩ := head
    by_cases alias : entry.alias = some name
    · simp [scan, alias]
    by_cases isPrefix : name <+: entry.name
    · by_cases exactName : entry.name = name
      · simp [scan, alias, exactName]
      · cases tail : scan name rest <;> simp [scan, alias, exactName, isPrefix, tail]
    · have exactName : entry.name ≠ name := fun equal => isPrefix (by simp [equal])
      simp [scan, alias, exactName, isPrefix, ih]

end Lookup

theorem lookup_ambiguous_names (entries : Array Entry) (name : Bytes) :
    Lookup.ambiguousNames entries name =
      let names := entries.toList.filter (fun entry => decide (name <+: entry.name))
      let buffer := (names.flatMap fun entry => entry.name ++ bytes ", ").take 8191
      buffer.take (buffer.length - 2) := by
  rfl

private theorem lookup_errors_distinct (a b : Bytes) :
    bytes "ambiguous command: " ++ a ≠ bytes "unknown command: " ++ b := by
  intro equal
  have heads := congrArg List.head? equal
  rw [show bytes "ambiguous command: " = 97 :: (bytes "ambiguous command: ").tail by
      decide +kernel,
    show bytes "unknown command: " = 117 :: (bytes "unknown command: ").tail by
      decide +kernel] at heads
  exact (by decide : some (97 : UInt8) ≠ some 117) heads

private theorem indexed_member {entries : Array Entry} {entry : Entry}
    (member : entry ∈ entries.toList) : ∃ i, (entry, i) ∈ entries.toList.zipIdx := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  exact ⟨i, by simp [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi]⟩

theorem lookup_total_spec (entries : Array Entry) (name : Bytes) :
    lookup entries name =
      match Lookup.firstAliasBeforeExact name entries.toList.zipIdx with
      | some (_, i) => .ok i
      | none =>
        match Lookup.prefixMatches name entries.toList.zipIdx with
        | [] => .error (bytes "unknown command: " ++ name)
        | [(_, i)] => .ok i
        | (entry, i) :: _ :: _ =>
          if entry.name = name then .ok i
          else .error (bytes "ambiguous command: " ++ name ++ bytes ", could be: " ++
            Lookup.ambiguousNames entries name) := by
  unfold lookup
  rw [Lookup.scan_matches]
  cases Lookup.firstAliasBeforeExact name entries.toList.zipIdx with
  | some pair => cases pair <;> rfl
  | none =>
    cases Lookup.prefixMatches name entries.toList.zipIdx with
    | nil => rfl
    | cons first rest =>
      obtain ⟨entry, i⟩ := first
      cases rest <;> by_cases exactName : entry.name = name <;>
        simp [Lookup.nameMatch, exactName]

theorem lookup_prefix {entries : Array Entry} {name : Bytes} {entry : Entry} {i : Nat}
    (unique : Lookup.prefixMatches name entries.toList.zipIdx = [(entry, i)])
    (noAlias : ∀ other ∈ entries.toList, other.alias ≠ some name) :
    lookup entries name = .ok i := by
  rw [lookup_total_spec, Lookup.firstAliasBeforeExact_none, unique]
  intro pair member
  exact noAlias _ (List.fst_mem_of_mem_zipIdx member)

theorem lookup_unknown (entries : Array Entry) (name : Bytes) :
    lookup entries name = .error (bytes "unknown command: " ++ name) ↔
      ∀ entry ∈ entries.toList, ¬ name <+: entry.name ∧ entry.alias ≠ some name := by
  have none := Lookup.none_iff name entries.toList.zipIdx
  have errors : lookup entries name = .error (bytes "unknown command: " ++ name) ↔
      Lookup.scan name entries.toList.zipIdx = .none := by
    cases result : Lookup.scan name entries.toList.zipIdx <;>
      simp [lookup, result, List.append_assoc, lookup_errors_distinct]
  rw [errors, none]
  constructor
  · intro noMatches entry member
    obtain ⟨i, indexed⟩ := indexed_member member
    exact noMatches (entry, i) indexed
  · intro noMatches pair member
    exact noMatches _ (List.fst_mem_of_mem_zipIdx member)

theorem lookup_ambiguous (entries : Array Entry) (name : Bytes) :
    lookup entries name = .error (bytes "ambiguous command: " ++ name ++ bytes ", could be: " ++
      Lookup.ambiguousNames entries name) ↔
    Lookup.firstAliasBeforeExact name entries.toList.zipIdx = none ∧
      ∃ first second rest, Lookup.prefixMatches name entries.toList.zipIdx = first :: second :: rest ∧
        first.1.name ≠ name := by
  rw [lookup_total_spec]
  cases Lookup.firstAliasBeforeExact name entries.toList.zipIdx with
  | some pair => cases pair <;> simp
  | none =>
    cases Lookup.prefixMatches name entries.toList.zipIdx with
    | nil =>
      simp [List.append_assoc, Ne.symm (lookup_errors_distinct _ _)]
    | cons first rest =>
      obtain ⟨entry, i⟩ := first
      cases rest with
      | nil => simp
      | cons second rest =>
        by_cases exactName : entry.name = name <;> simp [exactName]

theorem lookup_ambiguous_of_no_alias {entries : Array Entry} {name : Bytes}
    (noAlias : ∀ entry ∈ entries.toList, entry.alias ≠ some name) :
    lookup entries name = .error (bytes "ambiguous command: " ++ name ++ bytes ", could be: " ++
      Lookup.ambiguousNames entries name) ↔
    ∃ first second rest, Lookup.prefixMatches name entries.toList.zipIdx = first :: second :: rest ∧
      first.1.name ≠ name := by
  have noLeadingAlias : Lookup.firstAliasBeforeExact name entries.toList.zipIdx = none :=
    Lookup.firstAliasBeforeExact_none fun pair member =>
      noAlias _ (List.fst_mem_of_mem_zipIdx member)
  simpa [noLeadingAlias] using lookup_ambiguous entries name

theorem lookup_precedence {entries : Array Entry} {name : Bytes} {entry : Entry} {i : Nat}
    {before after : List (Entry × Nat)}
    (splitTable : entries.toList.zipIdx = before ++ (entry, i) :: after)
    (earlier : ∀ pair ∈ before, pair.1.alias ≠ some name ∧ pair.1.name ≠ name)
    (matched : entry.alias = some name ∨ entry.name = name) :
    lookup entries name =
      if entry.alias = some name ∨ Lookup.prefixMatches name before = [] then .ok i
      else .error (bytes "ambiguous command: " ++ name ++ bytes ", could be: " ++
        Lookup.ambiguousNames entries name) := by
  have first :
      Lookup.firstExactOrAlias name (before ++ (entry, i) :: after) = some (entry, i) := by
    have noEarlier : Lookup.firstExactOrAlias name before = none := by
      unfold Lookup.firstExactOrAlias
      apply List.find?_eq_none.mpr
      intro pair member
      simp [(earlier pair member).1, (earlier pair member).2]
    unfold Lookup.firstExactOrAlias at noEarlier ⊢
    rw [List.find?_append, noEarlier]
    simp [List.find?, matched]
  rw [lookup_total_spec, splitTable]
  by_cases alias : entry.alias = some name
  · simp [Lookup.firstAliasBeforeExact, first, alias, Option.filter]
  · have exactName := matched.resolve_left alias
    have isPrefix : name <+: entry.name := by simp [exactName]
    have leading : Lookup.firstAliasBeforeExact name (before ++ (entry, i) :: after) = none := by
      simp [Lookup.firstAliasBeforeExact, first, alias, Option.filter]
    have prefixes : Lookup.prefixMatches name (before ++ (entry, i) :: after) =
        Lookup.prefixMatches name before ++ (entry, i) :: Lookup.prefixMatches name after := by
      simp [Lookup.prefixMatches, isPrefix]
    rw [leading, prefixes]
    cases prior : Lookup.prefixMatches name before with
    | nil => cases Lookup.prefixMatches name after <;> simp [alias, exactName]
    | cons first rest =>
      have filtered : first ∈ Lookup.prefixMatches name before := by simp [prior]
      have member : first ∈ before := (List.mem_filter.mp filtered).1
      obtain ⟨other, j⟩ := first
      have proper := (earlier _ member).2
      cases rest <;> simp [alias, proper]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem table_alias_ne_name :
    ∀ entry ∈ table.toList, ∀ name, entry.alias = some name →
      ∀ other ∈ table.toList, other.name ≠ name := by
  have checked : table.toList.all (fun entry =>
      entry.alias.all fun name => table.toList.all fun other => decide (other.name ≠ name)) = true :=
    by decide +kernel
  intro entry member name alias other otherMember
  have row := List.all_eq_true.mp checked entry member
  rw [alias] at row
  exact of_decide_eq_true (List.all_eq_true.mp row other otherMember)

private theorem table_firstAliasBeforeExact_none (name : Bytes) :
    Lookup.firstAliasBeforeExact name table.toList.zipIdx = none ↔
      ∀ entry ∈ table.toList, entry.alias ≠ some name := by
  constructor
  · intro noLeading entry member alias
    obtain ⟨i, indexed⟩ := indexed_member member
    cases first : Lookup.firstExactOrAlias name table.toList.zipIdx with
    | none =>
      unfold Lookup.firstExactOrAlias at first
      exact List.find?_eq_none.mp first (entry, i) indexed (by simp [alias])
    | some pair =>
      have found := first
      unfold Lookup.firstExactOrAlias at found
      have pairMember := List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some found)
      have notExact := table_alias_ne_name entry member name alias pair.1 pairMember
      have checked := List.find?_some found
      have pairMatches : pair.1.alias = some name ∨ pair.1.name = name :=
        of_decide_eq_true checked
      simp [Lookup.firstAliasBeforeExact, first, Option.filter,
        pairMatches.resolve_right notExact] at noLeading
  · intro noAlias
    exact Lookup.firstAliasBeforeExact_none fun pair member =>
      noAlias _ (List.fst_mem_of_mem_zipIdx member)

theorem table_lookup_ambiguous (name : Bytes) :
    lookup table name = .error (bytes "ambiguous command: " ++ name ++ bytes ", could be: " ++
      Lookup.ambiguousNames table name) ↔
    (∀ entry ∈ table.toList, entry.alias ≠ some name) ∧
      ∃ first second rest, Lookup.prefixMatches name table.toList.zipIdx = first :: second :: rest ∧
        first.1.name ≠ name := by
  rw [lookup_ambiguous, table_firstAliasBeforeExact_none]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem table_alias_prefix_changes_lookup :
    lookup table (bytes "display") = .ok 17 ∧
    lookup (table.map fun entry => { entry with alias := none }) (bytes "display") =
      .error (bytes "ambiguous command: display, could be: display-menu, display-message, display-popup, display-panes") := by
  have picked : (lookup table (bytes "display")).toOption = some 17 := by decide +kernel
  refine ⟨?_, ?_⟩
  · cases found : lookup table (bytes "display") <;> simp_all [Except.toOption]
  let result := lookup (table.map fun entry => { entry with alias := none }) (bytes "display")
  have cause : (match result with | .ok _ => none | .error message => some message) =
      some (bytes "ambiguous command: display, could be: display-menu, display-message, display-popup, display-panes") := by
    decide +kernel
  change result = _
  cases found : result <;> simp_all

end Tmuxspec.Parse
