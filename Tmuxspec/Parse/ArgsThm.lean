import Tmuxspec.Parse.Print
import Tmuxspec.Parse.Table

namespace Tmuxspec.Parse

private theorem okOfOption {result : Except Bytes Nat} {i : Nat}
    (found : result.toOption = some i) : result = .ok i := by
  cases result <;> simp_all [Except.toOption]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem lookupNameCases : ∀ i : Fin table.size,
    (lookup table table[i].name).toOption = some i.val := by
  decide +kernel

theorem lookup_name (i : Fin table.size) : lookup table table[i].name = .ok i.val :=
  okOfOption (lookupNameCases i)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem lookupAliasCases : ∀ i : Fin table.size,
    table[i].alias.all (fun name => (lookup table name).toOption == some i.val) = true := by
  decide +kernel

theorem lookup_alias (i : Fin table.size) (name : Bytes) (alias : table[i].alias = some name) :
    lookup table name = .ok i.val := by
  have checked := lookupAliasCases i
  change (table[i].alias.all (fun n => (lookup table n).toOption == some i.val)) = true at checked
  rw [alias] at checked
  exact okOfOption (beq_iff_eq.mp checked)

private def scanSpec (name : Bytes) (entries : List (Entry × Nat)) : Lookup.Match → Prop
  | .none => ∀ e j, (e, j) ∈ entries → ¬ name <+: e.name
  | .abbrevMatch i =>
    (∃ e, (e, i) ∈ entries ∧ name <+: e.name) ∧
    ∀ e j, (e, j) ∈ entries → name <+: e.name → j = i
  | .exact i => ∃ e, (e, i) ∈ entries ∧ e.name = name
  | .alias i => ∃ e, (e, i) ∈ entries ∧ e.alias = some name
  | .ambiguous => True

private theorem scan_spec (name : Bytes) (entries : List (Entry × Nat)) :
    scanSpec name entries (Lookup.scan name entries) := by
  induction entries with
  | nil => simp [Lookup.scan, scanSpec]
  | cons head rest ih =>
    obtain ⟨entry, index⟩ := head
    by_cases alias : entry.alias = some name
    · simp [Lookup.scan, alias, scanSpec]
    by_cases exactName : entry.name = name
    · simp [Lookup.scan, alias, exactName, scanSpec]
    by_cases abbreviation : name <+: entry.name
    · cases next : Lookup.scan name rest <;>
        simp only [Lookup.scan, ite_eq_right alias, ite_eq_right exactName, ite_eq_left abbreviation, next,
          scanSpec] at ih ⊢
      case none =>
        refine ⟨⟨entry, by simp, abbreviation⟩, ?_⟩
        intro e j member isPrefix
        rcases List.mem_cons.mp member with same | member
        · exact congrArg Prod.snd same
        · exact False.elim (ih e j member isPrefix)
      case alias =>
        obtain ⟨e, member, matched⟩ := ih
        exact ⟨e, List.mem_cons_of_mem _ member, matched⟩
    · cases next : Lookup.scan name rest <;>
        simp only [Lookup.scan, ite_eq_right alias, ite_eq_right exactName, ite_eq_right abbreviation, next,
          scanSpec] at ih ⊢
      · intro e j member isPrefix
        rcases List.mem_cons.mp member with same | member
        · exact abbreviation (congrArg (fun pair : Entry × Nat => pair.1.name) same ▸ isPrefix)
        · exact ih e j member isPrefix
      · obtain ⟨⟨e, member, matched⟩, unique⟩ := ih
        refine ⟨⟨e, List.mem_cons_of_mem _ member, matched⟩, ?_⟩
        intro e j member isPrefix
        rcases List.mem_cons.mp member with same | member
        · exact False.elim
            (abbreviation (congrArg (fun pair : Entry × Nat => pair.1.name) same ▸ isPrefix))
        · exact unique e j member isPrefix
      · obtain ⟨e, member, matched⟩ := ih
        exact ⟨e, List.mem_cons_of_mem _ member, matched⟩
      · obtain ⟨e, member, matched⟩ := ih
        exact ⟨e, List.mem_cons_of_mem _ member, matched⟩

private theorem tableIndexed {table : Array Entry} {entry : Entry} {i : Nat} :
    (entry, i) ∈ table.toList.zipIdx ↔ table[i]? = some entry := by
  simp [List.mk_mem_zipIdx_iff_getElem?]

theorem lookup_sound {table : Array Entry} {name : Bytes} {i : Nat}
    (found : lookup table name = .ok i) :
    ∃ entry, table[i]? = some entry ∧ (name <+: entry.name ∨ entry.alias = some name) := by
  have spec := scan_spec name table.toList.zipIdx
  cases next : Lookup.scan name table.toList.zipIdx <;>
    simp only [lookup, next, reduceCtorEq, Except.ok.injEq, scanSpec] at found spec
  · subst i
    obtain ⟨⟨entry, member, matched⟩, _⟩ := spec
    exact ⟨entry, tableIndexed.mp member, Or.inl matched⟩
  · subst i
    obtain ⟨entry, member, matched⟩ := spec
    subst name
    exact ⟨entry, tableIndexed.mp member, Or.inl (by simp)⟩
  · subst i
    obtain ⟨entry, member, matched⟩ := spec
    exact ⟨entry, tableIndexed.mp member, Or.inr matched⟩

theorem lookup_unique {table : Array Entry} {name : Bytes} {i : Nat}
    (found : lookup table name = .ok i)
    (proper : ∀ entry ∈ table.toList, entry.name ≠ name ∧ entry.alias ≠ some name)
    (j : Fin table.size) (other : j.val ≠ i) :
    ¬ name <+: table[j].name := by
  have spec := scan_spec name table.toList.zipIdx
  cases next : Lookup.scan name table.toList.zipIdx <;>
    simp only [lookup, next, reduceCtorEq, Except.ok.injEq, scanSpec] at found spec
  · subst i
    intro isPrefix
    exact other (spec.2 table[j] j.val (tableIndexed.mpr (by simp)) isPrefix)
  · obtain ⟨entry, member, matched⟩ := spec
    exact ((proper entry (List.fst_mem_of_mem_zipIdx member)).1 matched).elim
  · obtain ⟨entry, member, matched⟩ := spec
    exact ((proper entry (List.fst_mem_of_mem_zipIdx member)).2 matched).elim

private def emitsValueFlag (flag : UInt8 × FlagUse) : Bool :=
  flag.2.missingFirst || !flag.2.values.isEmpty

private def canonicalFlagUses (template : Bytes) : Args.Flags → Prop
  | [] => True
  | (key, use) :: rest =>
    (match Args.flagMode template key with
    | none => False
    | some .bare => 0 < use.count ∧ use.missingFirst = false ∧ use.values = []
    | some (.argument .required) =>
      0 < use.count ∧ use.missingFirst = false ∧ use.count = use.values.length
    | some (.argument .optional) =>
      if use.missingFirst then
        use.count = 1 ∧ use.values = [] ∧
        (match rest.find? emitsValueFlag with
         | none => True
         | some (next, _) => Args.skipsOptional [Args.ascii '-', next] = true)
      else
        0 < use.count ∧ use.count = use.values.length ∧
        ∀ value ∈ use.values, Args.skipsOptional value = false) ∧
    canonicalFlagUses template rest

private def positionalStart (flags : Args.Flags) (args : List Value) : Prop :=
  args.head?.any Args.isFlagWord = false ∨
    ∃ last, (flags.reverse.find? emitsValueFlag) = some last ∧ last.2.missingFirst = true

mutual
def Canonical (table : Array Entry) : Cmd → Prop
  | .mk i _ _ flags args =>
    ∃ entry, table[i]? = some entry ∧ lookup table entry.name = .ok i ∧
      flags.Pairwise (fun a b => a.1 < b.1) ∧ canonicalFlagUses entry.template flags ∧
      positionalStart flags args ∧ Args.checkPositionals entry flags args = .ok () ∧
      canonicalValues table args

private def canonicalValues (table : Array Entry) : List Value → Prop
  | [] => True
  | value :: rest => canonicalValue table value ∧ canonicalValues table rest

private def canonicalValue (table : Array Entry) : Value → Prop
  | .text _ => True
  | .block commands => canonicalCommands table commands

private def canonicalCommands (table : Array Entry) : List Cmd → Prop
  | [] => True
  | command :: rest => Canonical table command ∧ canonicalCommands table rest
end

def TextOnly : List Value → Prop
  | [] => True
  | .text _ :: rest => TextOnly rest
  | .block _ :: _ => False

private theorem vectorTextOnly (table : Array Entry) {args : List Value} (text : TextOnly args) :
    (args.map fun
      | .text value => .text value
      | .block commands => .text (printList table commands)) = args := by
  induction args with
  | nil => rfl
  | cons value rest ih =>
    cases value with
    | text value => simp [ih text]
    | block commands => exact False.elim text

private theorem scanFlags_positional (template : Bytes) (flags : Args.Flags) (args : List Value)
    (safe : args.head?.any Args.isFlagWord = false) :
    Args.scanFlags template flags none args = .ok (flags, args) := by
  cases args with
  | nil => rw [Args.scanFlags]
  | cons value rest =>
    have stop : Args.isFlagWord value = false := safe
    simp [Args.scanFlags, stop]

theorem parseCmd_toValues {table : Array Entry} {i line group : Nat} {args : List Value}
    (canonical : Canonical table (.mk i line group [] args))
    (text : TextOnly args) :
    parseCmd table line group (toValues table (.mk i line group [] args)) =
      .ok (.mk i line group [] args) := by
  obtain ⟨entry, get, lookupName, _, _, start, valid, _⟩ := canonical
  have safe : args.head?.any Args.isFlagWord = false := by
    rcases start with safe | ⟨last, impossible, _⟩
    · exact safe
    · simp at impossible
  have vector : toValues table (.mk i line group [] args) = .text entry.name :: args := by
    simp only [toValues, get]
    exact congrArg (List.cons (Value.text entry.name)) (vectorTextOnly table text)
  have parsed : Args.parsePositionals entry args = .ok ([], args) := by
    unfold Args.parsePositionals
    rw [scanFlags_positional entry.template [] args safe]
    change (do
      Args.checkPositionals entry [] args
      pure ([], args)) = .ok ([], args)
    rw [valid] <;> rfl
  rw [vector, parseCmd, lookupName]
  change (match table[i]? with
    | none => Except.error (bytes "unknown command: " ++ entry.name)
    | some e =>
      match Args.parsePositionals e args with
      | .ok (flags, args) => Except.ok (Cmd.mk i line group flags args)
      | .error cause => Except.error (Args.commandError e cause)) = _
  simp [get, parsed]

private def typed (words : List String) : List Value := words.map (Value.text ∘ bytes)

private def printed (values : List Value) : Option Bytes :=
  (parseCmd table 0 0 values).toOption.map (printCmd table)

private def parseError (values : List Value) : Option Bytes :=
  match parseCmd table 0 0 values with
  | .error cause => some cause
  | .ok _ => none

private def listed : Cmd := .mk 36 0 0 [] []

example : printed (typed ["neww", "-Pddb", "-nName", "echo", "-X"]) =
    some (bytes "new-window -Pbdd -n Name echo -X") := by decide +kernel

example : printed (typed ["display", "-F", "--"]) =
    some (bytes "display-message -F --") := by decide +kernel

example : parseError (typed ["kill-server", "-?"]) =
    some (bytes "usage: kill-server ") := by decide +kernel

example : parseError (typed ["res"]) =
    some (bytes "ambiguous command: res, could be: resize-pane, resize-window, respawn-pane, respawn-window") := by
  decide +kernel

example : parseError (typed ["display", "a"] ++ [.block [listed]]) =
    some (bytes "command display-message: argument 2 must be \"string\"") := by decide +kernel

example : parseError (typed ["resizep", "-D"] ++ [.block [listed]]) =
    some (bytes "command resize-pane: -D argument must be a string") := by decide +kernel

example :
    printed (typed ["menu", "", "label", "l"] ++ [.block [listed]] ++
      typed ["", "next", "n", "display later"]) =
    some (bytes "display-menu '' label l { list-sessions } '' next n \"display later\"") := by
  decide +kernel

example : printed (typed ["run", "-C"] ++ [.block [listed], .block []]) =
    some (bytes "run-shell -C { list-sessions } {  }") := by decide +kernel

example : printed (typed ["display", "a\"b\tc"]) =
    some (bytes "display-message 'a\"b\\tc'") := by decide +kernel

example : printed (typed ["display", "${HOME} $x $9 $$"]) =
    some (bytes "display-message \"\\${HOME} \\$x $9 $$\"") := by decide +kernel

example : printed (typed ["display", "é"]) = some (bytes "display-message é") := by decide +kernel

example : printList table [listed, .mk 36 0 1 [] []] =
    bytes "list-sessions ;; list-sessions" := by decide +kernel

example :
    (match toValues table (.mk 1 0 0 [] [.text (bytes "x"), .block [listed]]) with
     | [.text name, .text key, .text command] => some [name, key, command]
     | _ => none) = some (["bind-key", "x", "list-sessions"].map bytes) := by
  decide +kernel

private def flagsOf (values : List Value) : Option Args.Flags :=
  match parseCmd table 0 0 values with
  | .error _ => none
  | .ok (.mk _ _ _ flags _) => some flags

private def vectorFlags (values : List Value) : Option Args.Flags :=
  (parseCmd table 0 0 values).toOption.bind (fun command => flagsOf (toValues table command))

example :
    let values := typed ["resizep", "-D", "-D7"]
    printed values = some (bytes "resize-pane -D --") ∧
      flagsOf values ≠ flagsOf (typed ["resize-pane", "-D", "--"]) ∧
      flagsOf values ≠ vectorFlags values := by decide +kernel

example :
    let values := typed ["resizep", "-D7", "-D"]
    printed values = some (bytes "resize-pane -D 7") ∧
      flagsOf values ≠ flagsOf (typed ["resize-pane", "-D", "7"]) ∧
      flagsOf values ≠ vectorFlags values := by decide +kernel

end Tmuxspec.Parse
