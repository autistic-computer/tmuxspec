import Tmuxspec.Parse.ArgsThm
import Tmuxspec.Parse.LexThm

namespace Tmuxspec.Parse

inductive PrintWord where
  | literal (word : Bytes)
  | escaped (word : Bytes)

def PrintWord.raw : PrintWord → Bytes
  | .literal word | .escaped word => word

def PrintWord.printed : PrintWord → Bytes
  | .literal word => word
  | .escaped word => escape word

def PrintWord.PlainLiteral : PrintWord → Prop
  | .literal word => word ≠ [] ∧ word.all Plain = true
  | .escaped _ => True

private def dash : UInt8 := Args.ascii '-'

private def flagWord (key : UInt8) : Bytes := [dash, key]

private def stopWord : Bytes := [dash, dash]

private def isBareUse (flag : UInt8 × FlagUse) : Bool :=
  !flag.2.missingFirst && flag.2.values.isEmpty

private def bareKeys (flags : Args.Flags) : Bytes :=
  (flags.filter isBareUse).flatMap (fun (key, use) => List.replicate use.count key)

def clusterWords (flags : Args.Flags) : List PrintWord :=
  if (flags.filter isBareUse).isEmpty then [] else [.literal (dash :: bareKeys flags)]

private def valueWords (key : UInt8) (values : List Bytes) : List PrintWord :=
  values.flatMap (fun value => [.literal (flagWord key), .escaped value])

private def argumentBody : Args.Flags → List PrintWord
  | [] => []
  | (key, use) :: rest =>
    (if use.missingFirst then [.literal (flagWord key)] else valueWords key use.values) ++
      argumentBody rest

private def lastOmission : Args.Flags → Option Bool
  | [] => none
  | (_, use) :: rest =>
    (lastOmission rest).orElse fun () =>
      if use.missingFirst then some true
      else if use.values.isEmpty then none else some false

def argumentWords (flags : Args.Flags) : List PrintWord :=
  argumentBody flags ++ if lastOmission flags = some true then [.literal stopWord] else []

def textWords (args : List Value) : List PrintWord :=
  args.filterMap fun
    | .text value => some (.escaped value)
    | .block _ => none

def commandWords (table : Array Entry) : Cmd → List PrintWord
  | .mk i _ _ flags args =>
    match table[i]? with
    | none => []
    | some entry =>
      .literal entry.name :: (clusterWords flags ++ argumentWords flags ++ textWords args)

def rawWords (table : Array Entry) (c : Cmd) : List Bytes :=
  (commandWords table c).map PrintWord.raw

def printedWords (table : Array Entry) (c : Cmd) : List Bytes :=
  (commandWords table c).map PrintWord.printed

private def printValueStep (key : UInt8) (words : List Bytes) (value : Bytes) : List Bytes :=
  escape value :: flagWord key :: words

private theorem printValueFold (key : UInt8) (values : List Bytes) (acc : List Bytes) :
    (values.foldl (printValueStep key) acc).reverse =
      acc.reverse ++ (valueWords key values).map PrintWord.printed := by
  induction values generalizing acc with
  | nil => simp [valueWords]
  | cons value rest ih =>
    rw [List.foldl_cons, ih]
    simp [printValueStep, valueWords, PrintWord.printed, List.append_assoc]

private def printFlagStep (state : List Bytes × Bool) (flag : UInt8 × FlagUse) :
    List Bytes × Bool :=
  let (words, last) := state
  let (key, use) := flag
  if use.missingFirst then (flagWord key :: words, true)
  else if use.values.isEmpty then (words, last)
  else (use.values.foldl (printValueStep key) words, false)

private theorem printFlagFold (flags : Args.Flags) (acc : List Bytes) (last : Bool) :
    let out := flags.foldl printFlagStep (acc, last)
    (out.1.reverse, out.2) =
      (acc.reverse ++ (argumentBody flags).map PrintWord.printed,
        (lastOmission flags).getD last) := by
  induction flags generalizing acc last with
  | nil => simp [argumentBody, lastOmission]
  | cons flag rest ih =>
    obtain ⟨key, use⟩ := flag
    cases omitted : use.missingFirst <;> cases values : use.values <;>
      simp only [List.foldl_cons, printFlagStep, omitted, values, List.isEmpty_cons,
        List.isEmpty_nil, Bool.false_eq_true, ite_true, ite_false] <;>
      rw [ih] <;>
      cases h : lastOmission rest <;>
      simp [printValueFold, argumentBody, omitted, values, lastOmission, h, valueWords,
        PrintWord.printed, printValueStep, List.append_assoc]

private theorem stopWord_eq : stopWord = bytes "--" := by decide +kernel

theorem printFlags_words (flags : Args.Flags) :
    printFlags flags = (clusterWords flags ++ argumentWords flags).map PrintWord.printed := by
  have folded := printFlagFold flags [] false
  have words := congrArg Prod.fst folded
  have last := congrArg Prod.snd folded
  change (flags.foldl printFlagStep ([], false)).1.reverse = _ at words
  change (flags.foldl printFlagStep ([], false)).2 = _ at last
  change
    (if (flags.filter isBareUse).isEmpty then [] else [[dash] ++ bareKeys flags]) ++
      (flags.foldl printFlagStep ([], false)).1.reverse ++
        (if (flags.foldl printFlagStep ([], false)).2 then [bytes "--"] else []) = _
  rw [words, last]
  cases h : lastOmission flags with
  | none =>
    cases bare : (flags.filter isBareUse).isEmpty <;>
      simp [argumentWords, clusterWords, bare, h, PrintWord.printed]
  | some omitted =>
    cases omitted <;> cases bare : (flags.filter isBareUse).isEmpty <;>
      simp [argumentWords, clusterWords, bare, h, PrintWord.printed, stopWord_eq]

private theorem printPositionals_words (table : Array Entry) {args : List Value}
    (text : TextOnly args) :
    printPositionals table args = (textWords args).map PrintWord.printed := by
  induction args with
  | nil => rw [printPositionals]; rfl
  | cons value rest ih =>
    cases value with
    | block _ => exact False.elim text
    | text value =>
      rw [printPositionals, ih text]
      rfl

theorem printedWords_length (table : Array Entry) (c : Cmd) :
    (printedWords table c).length = (rawWords table c).length := by
  simp [printedWords, rawWords]

theorem printedWords_at {table : Array Entry} {c : Cmd}
    (plain : ∀ w ∈ commandWords table c, w.PlainLiteral)
    (i : Nat) (hi : i < (commandWords table c).length) :
    let p := (printedWords table c)[i]'(by simpa [printedWords] using hi)
    let r := (rawWords table c)[i]'(by simpa [rawWords] using hi)
    match (commandWords table c)[i] with
    | .literal _ => p = r ∧ r ≠ [] ∧ r.all Plain = true
    | .escaped _ => p = escape r := by
  have valid := plain _ (List.getElem_mem hi)
  simp only [printedWords, rawWords, List.getElem_map]
  cases h : (commandWords table c)[i] <;>
    simp_all [PrintWord.PlainLiteral, PrintWord.raw, PrintWord.printed]

theorem printCmd_words {table : Array Entry} {i line group : Nat}
    {flags : Args.Flags} {args : List Value} {entry : Entry}
    (get : table[i]? = some entry) (text : TextOnly args) :
    printCmd table (.mk i line group flags args) =
      (bytes " ").intercalate (printedWords table (.mk i line group flags args)) := by
  have words : printFlags flags ++ printPositionals table args =
      (clusterWords flags ++ argumentWords flags ++ textWords args).map PrintWord.printed := by
    simp only [printFlags_words, printPositionals_words table text, List.map_append]
  rw [printCmd, printedWords, commandWords, get, words]
  simp only [List.map_cons, PrintWord.printed]
  generalize (clusterWords flags ++ argumentWords flags ++ textWords args).map PrintWord.printed =
    rest
  cases rest <;> simp [List.intercalate]

def FlagBefore (a b : UInt8 × FlagUse) : Prop := a.1 < b.1

def PrefixBefore (pre flags : Args.Flags) : Prop :=
  ∀ a ∈ pre, ∀ b ∈ flags, FlagBefore a b

private def CanTake (arity : Args.FlagArity) (value : Bytes) : Prop :=
  arity = .optional → Args.skipsOptional value = false

private def StoredValues (arity : Args.FlagArity) (use : FlagUse) : Prop :=
  use.missingFirst = false ∧ use.values ≠ [] ∧ use.count = use.values.length ∧
    ∀ v ∈ use.values, CanTake arity v

private def ValidFlagUse (template : Bytes) (key : UInt8) (use : FlagUse)
    (following : Args.Flags) : Prop :=
  match Args.flagMode template key with
  | none => False
  | some .bare => use.missingFirst = false ∧ use.values = [] ∧ 0 < use.count
  | some (.argument .required) => StoredValues .required use
  | some (.argument .optional) =>
    if use.missingFirst then
      use.count = 1 ∧ use.values = [] ∧
        ((argumentBody following).head?.all fun word => Args.skipsOptional word.raw) = true
    else StoredValues .optional use

def ValidFlagUses (template : Bytes) : Args.Flags → Prop
  | [] => True
  | (key, use) :: rest => ValidFlagUse template key use rest ∧ ValidFlagUses template rest

def PositionalStart (flags : Args.Flags) (args : List Value) : Prop :=
  args.head?.any Args.isFlagWord = false ∨ lastOmission flags = some true

def Reparsable (table : Array Entry) : Cmd → Prop
  | .mk i _ _ flags args =>
    ∃ entry, table[i]? = some entry ∧ lookup table entry.name = .ok i ∧
      (entry.name ≠ [] ∧ entry.name.all Plain = true) ∧
      flags.Pairwise FlagBefore ∧ ValidFlagUses entry.template flags ∧
      TextOnly args ∧ PositionalStart flags args ∧
      Args.checkPositionals entry flags args = .ok ()

def replaceLocation (line group : Nat) : Cmd → Cmd
  | .mk i _ _ flags args => .mk i line group flags args

private theorem mode_alnum {template : Bytes} {key : UInt8} {mode : Args.FlagMode}
    (h : Args.flagMode template key = some mode) : Args.isAlnum key = true := by
  by_cases alnum : Args.isAlnum key = true
  · exact alnum
  · simp [Args.flagMode, alnum] at h

private theorem alnum_key (key : UInt8) (h : Args.isAlnum key = true) :
    (key == Args.ascii '?') = false ∧ (key == dash) = false ∧ Plain key = true := by
  simp only [Args.isAlnum, Args.isAlpha, Args.ascii, dash, Plain, Lex.letter, Lex.digit] at h ⊢
  change ((65 ≤ key && key ≤ 90) || (97 ≤ key && key ≤ 122) ||
    (48 ≤ key && key ≤ 57)) = true at h
  change (key == 63) = false ∧ (key == 45) = false ∧
    (((65 ≤ key && key ≤ 90) || (97 ≤ key && key ≤ 122)) ||
      (48 ≤ key && key ≤ 57) || key == 45 || key == 95 || key == 46 || key == 47 ||
        key == 58 || key == 64 || key == 43 || key == 44) = true
  have bounds : ((65 ≤ key.toNat ∧ key.toNat ≤ 90) ∨
      (97 ≤ key.toNat ∧ key.toNat ≤ 122)) ∨ (48 ≤ key.toNat ∧ key.toNat ≤ 57) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
    exact h
  have notFlagPunctuation (b : UInt8) (value : b.toNat = 45 ∨ b.toNat = 63) :
      (key == b) = false := by
    cases eq : key == b with
    | false => rfl
    | true =>
      have same := congrArg UInt8.toNat (beq_iff_eq.mp eq)
      rcases value with dashValue | helpValue <;>
        rcases bounds with (upper | lower) | digit <;> omega
  refine ⟨notFlagPunctuation 63 (Or.inr rfl), notFlagPunctuation 45 (Or.inl rfl), ?_⟩
  rw [h]
  rfl

private theorem scanCluster_bare_step {template : Bytes} {key : UInt8}
    (mode : Args.flagMode template key = some .bare) (flags : Args.Flags) (tail : Bytes) :
    Args.scanCluster template flags (key :: tail) =
      Args.scanCluster template (Args.insertFlag key false none flags) tail := by
  have h := mode_alnum mode
  simp [Args.scanCluster, h, (alnum_key key h).1, mode]

private theorem scanFlagWord {template : Bytes} {key : UInt8} {arity : Args.FlagArity}
    (mode : Args.flagMode template key = some (.argument arity))
    (flags : Args.Flags) (rest : List Value) :
    Args.scanFlags template flags none (.text (flagWord key) :: rest) =
      Args.scanFlags template flags (some (key, arity)) rest := by
  have h := mode_alnum mode
  have scan : Args.scanCluster template flags [key] = .ok (flags, some (key, arity)) := by
    simp [Args.scanCluster, h, (alnum_key key h).1, mode]
  have notDash : key ≠ Args.ascii '-' := by
    intro eq
    have hd := (alnum_key key h).2.1
    simp [dash, eq] at hd
  rw [Args.scanFlags]
  simp [flagWord, Args.isFlagWord, dash, notDash, scan]
  rfl

private theorem insertFlag_prefix (key : UInt8) (omitted : Bool) (value : Option Bytes)
    (pre suffix : Args.Flags) (lower : ∀ p ∈ pre, p.1 < key) :
    Args.insertFlag key omitted value (pre ++ suffix) =
      pre ++ Args.insertFlag key omitted value suffix := by
  induction pre with
  | nil => rfl
  | cons flag rest ih =>
    obtain ⟨k, use⟩ := flag
    have lt : k < key := lower (k, use) (by simp)
    change k.toNat < key.toNat at lt
    have ne : key ≠ k := by
      intro eq
      subst k
      omega
    have notLt : ¬ key < k := by
      intro reverse
      change key.toNat < k.toNat at reverse
      omega
    simp [Args.insertFlag, notLt, ne, ih (fun p mem => lower p (List.mem_cons_of_mem _ mem))]

private theorem insertFlag_fresh (key : UInt8) (omitted : Bool) (value : Option Bytes)
    (pre suffix : Args.Flags) (lower : ∀ p ∈ pre, p.1 < key)
    (higher : ∀ p ∈ suffix, key < p.1) :
    Args.insertFlag key omitted value (pre ++ suffix) =
      pre ++ (key, ⟨1, omitted, value.toList⟩) :: suffix := by
  rw [insertFlag_prefix key omitted value pre suffix lower]
  cases suffix with
  | nil => rfl
  | cons flag rest =>
    obtain ⟨k, use⟩ := flag
    simp [Args.insertFlag, higher (k, use) (by simp)]

private theorem insertFlag_known (key : UInt8) (omitted : Bool) (value : Option Bytes)
    (pre suffix : Args.Flags) (use : FlagUse) (lower : ∀ p ∈ pre, p.1 < key) :
    Args.insertFlag key omitted value (pre ++ (key, use) :: suffix) =
      pre ++ (key, { use with count := use.count + 1, values := value.toList ++ use.values }) ::
        suffix := by
  rw [insertFlag_prefix key omitted value pre _ lower]
  simp [Args.insertFlag]

private theorem scanBareRepeat {template : Bytes} {key : UInt8}
    (mode : Args.flagMode template key = some .bare) (pre suffix : Args.Flags)
    (lower : ∀ p ∈ pre, p.1 < key) (n count : Nat) (tail : Bytes) :
    Args.scanCluster template (pre ++ (key, ⟨count, false, []⟩) :: suffix)
      (List.replicate n key ++ tail) =
    Args.scanCluster template (pre ++ (key, ⟨count + n, false, []⟩) :: suffix) tail := by
  induction n generalizing count with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [scanCluster_bare_step mode, insertFlag_known key false none pre suffix _ lower]
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using ih (count + 1)

private theorem scanBare {template : Bytes} (flags pre : Args.Flags)
    (sorted : flags.Pairwise FlagBefore) (lower : PrefixBefore pre flags)
    (valid : ∀ f ∈ flags,
      Args.flagMode template f.1 = some .bare ∧
        f.2.missingFirst = false ∧ f.2.values = [] ∧ 0 < f.2.count) :
    Args.scanCluster template pre (flags.flatMap fun (key, use) => List.replicate use.count key) =
      .ok (pre ++ flags, none) := by
  induction flags generalizing pre with
  | nil => simp [Args.scanCluster]
  | cons flag rest ih =>
    obtain ⟨key, ⟨count, omitted, values⟩⟩ := flag
    obtain ⟨mode, hm, hv, positive⟩ := valid (key, ⟨count, omitted, values⟩) (by simp)
    dsimp at hm hv positive
    subst omitted
    subst values
    cases count with
    | zero => omega
    | succ n =>
      have before := List.pairwise_cons.mp sorted
      have lowerKey : ∀ p ∈ pre, p.1 < key := fun p hp => lower p hp (key, ⟨n + 1, false, []⟩) (by simp)
      have extended : PrefixBefore (pre ++ [(key, ⟨n + 1, false, []⟩)]) rest := by
        intro a ha b hb
        rcases List.mem_append.mp ha with old | new
        · exact lower a old b (List.mem_cons_of_mem _ hb)
        · have eq := List.mem_singleton.mp new
          subst a
          exact before.1 b hb
      simp only [List.flatMap_cons, List.replicate_succ, List.cons_append]
      have insert := insertFlag_fresh key false none pre [] lowerKey (by simp)
      rw [scanCluster_bare_step mode]
      rw [List.append_nil] at insert
      rw [insert]
      change Args.scanCluster template (pre ++ (key, ⟨1, false, []⟩) :: [])
        (List.replicate n key ++ _) = _
      rw [scanBareRepeat mode pre [] lowerKey]
      have finished := ih (pre ++ [(key, ⟨n + 1, false, []⟩)]) before.2 extended
        (fun f hf => valid f (List.mem_cons_of_mem _ hf))
      rw [List.append_assoc] at finished
      simpa only [Nat.add_comm 1 n, List.cons_append, List.nil_append] using finished

private theorem scanFlagWord_consume {template : Bytes} {key : UInt8} {arity : Args.FlagArity}
    (mode : Args.flagMode template key = some (.argument arity))
    (flags : Args.Flags) (value : Bytes) (allowed : CanTake arity value) (rest : List Value) :
    Args.scanFlags template flags none (.text (flagWord key) :: .text value :: rest) =
      Args.scanFlags template (Args.insertFlag key false (some value) flags) none rest := by
  rw [scanFlagWord mode, Args.scanFlags]
  have consumes : ¬ (arity = .optional ∧ Args.skipsOptional value = true) := by
    rintro ⟨optional, skip⟩
    simp [allowed optional] at skip
  simp [consumes]

private theorem scanFlagWord_omit {template : Bytes} {key : UInt8}
    (mode : Args.flagMode template key = some (.argument .optional))
    (flags : Args.Flags) (next : Bytes) (skip : Args.skipsOptional next = true) (rest : List Value) :
    Args.scanFlags template flags none (.text (flagWord key) :: .text next :: rest) =
      Args.scanFlags template (Args.insertFlag key true none flags) none (.text next :: rest) := by
  rw [scanFlagWord mode]
  conv => lhs; rw [Args.scanFlags]
  conv => rhs; rw [Args.scanFlags]
  simp [skip]

def typedWords (words : List PrintWord) : List Value :=
  words.map (Value.text ∘ PrintWord.raw)

private theorem scanValueRepeat {template : Bytes} {key : UInt8} {arity : Args.FlagArity}
    (mode : Args.flagMode template key = some (.argument arity))
    (pre suffix : Args.Flags) (lower : ∀ p ∈ pre, p.1 < key)
    (count : Nat) (stored values : List Bytes) (allowed : ∀ v ∈ values, CanTake arity v)
    (tail : List Value) :
    Args.scanFlags template (pre ++ (key, ⟨count, false, stored⟩) :: suffix) none
      (typedWords (valueWords key values) ++ tail) =
    Args.scanFlags template
      (pre ++ (key, ⟨count + values.length, false, values.reverse ++ stored⟩) :: suffix)
      none tail := by
  induction values generalizing count stored with
  | nil => rfl
  | cons value rest ih =>
    change Args.scanFlags template (pre ++ (key, ⟨count, false, stored⟩) :: suffix) none
      (.text (flagWord key) :: .text value :: (typedWords (valueWords key rest) ++ tail)) = _
    rw [scanFlagWord_consume mode _ _ (allowed value (by simp)),
      insertFlag_known key false (some value) pre suffix _ lower]
    simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1 rest.length] using
      ih (count + 1) (value :: stored) (fun v hv => allowed v (List.mem_cons_of_mem _ hv))

private theorem scanValueUses {template : Bytes} {key : UInt8} {arity : Args.FlagArity}
    (mode : Args.flagMode template key = some (.argument arity))
    (pre suffix : Args.Flags) (lower : ∀ p ∈ pre, p.1 < key)
    (higher : ∀ p ∈ suffix, key < p.1) (use : FlagUse) (valid : StoredValues arity use)
    (tail : List Value) :
    Args.scanFlags template (pre ++ suffix) none (typedWords (valueWords key use.values) ++ tail) =
      Args.scanFlags template
        (pre ++ (key, { use with values := use.values.reverse }) :: suffix) none tail := by
  obtain ⟨count, omitted, values⟩ := use
  obtain ⟨hm, hv, hc, allowed⟩ := valid
  dsimp at hm hv hc allowed
  subst omitted
  subst count
  cases values with
  | nil => exact False.elim (hv rfl)
  | cons value rest =>
    change Args.scanFlags template (pre ++ suffix) none
      (.text (flagWord key) :: .text value :: (typedWords (valueWords key rest) ++ tail)) = _
    rw [scanFlagWord_consume mode _ _ (allowed value (by simp)),
      insertFlag_fresh key false (some value) pre suffix lower higher]
    simpa [Nat.add_comm 1 rest.length] using
      scanValueRepeat mode pre suffix lower 1 [value] rest
        (fun v hv => allowed v (List.mem_cons_of_mem _ hv)) tail


private theorem validFlagUse_cases {template : Bytes} {key : UInt8} {use : FlagUse}
    {rest : Args.Flags} (valid : ValidFlagUse template key use rest) :
    (Args.flagMode template key = some .bare ∧
      use.missingFirst = false ∧ use.values = [] ∧ 0 < use.count) ∨
    (∃ arity, Args.flagMode template key = some (.argument arity) ∧ StoredValues arity use) ∨
    (Args.flagMode template key = some (.argument .optional) ∧
      use.missingFirst = true ∧ use.count = 1 ∧ use.values = [] ∧
        ((argumentBody rest).head?.all fun word => Args.skipsOptional word.raw) = true) := by
  unfold ValidFlagUse at valid
  cases mode : Args.flagMode template key with
  | none => simp [mode] at valid
  | some modeValue =>
    cases modeValue with
    | bare => exact .inl ⟨rfl, by simpa [mode] using valid⟩
    | argument arity =>
      cases arity with
      | required => exact .inr (.inl ⟨.required, rfl, by simpa [mode] using valid⟩)
      | optional =>
        cases missing : use.missingFirst
        · exact .inr (.inl ⟨.optional, rfl, by simpa [mode, missing] using valid⟩)
        · exact .inr (.inr ⟨rfl, rfl, by simpa [mode, missing] using valid⟩)

private theorem validBareUses {template : Bytes} (flags : Args.Flags)
    (valid : ValidFlagUses template flags) :
    ∀ f ∈ flags.filter isBareUse,
      Args.flagMode template f.1 = some .bare ∧
        f.2.missingFirst = false ∧ f.2.values = [] ∧ 0 < f.2.count := by
  induction flags with
  | nil => simp
  | cons flag rest ih =>
    obtain ⟨key, use⟩ := flag
    have ⟨head, tail⟩ := valid
    intro f mem
    obtain ⟨inList, bare⟩ := List.mem_filter.mp mem
    rcases List.mem_cons.mp inList with eq | inRest
    · subst f
      rcases validFlagUse_cases head with ok | ⟨_, _, hm, nonempty, _⟩ | ⟨_, hm, _⟩
      · exact ok
      · simp [isBareUse, hm, nonempty] at bare
      · simp [isBareUse, hm] at bare
    · exact ih tail f (List.mem_filter.mpr ⟨inRest, bare⟩)

private theorem bareKey_mem {flags : Args.Flags} {key : UInt8} (h : key ∈ bareKeys flags) :
    ∃ f ∈ flags.filter isBareUse, key = f.1 := by
  obtain ⟨⟨k, use⟩, mem, keyMem⟩ := List.mem_flatMap.mp h
  exact ⟨(k, use), mem, (List.mem_replicate.mp keyMem).2⟩

theorem scanClusterWords {template : Bytes} (flags : Args.Flags)
    (sorted : flags.Pairwise FlagBefore) (valid : ValidFlagUses template flags)
    (rest : List Value) :
    Args.scanFlags template [] none (typedWords (clusterWords flags) ++ rest) =
      Args.scanFlags template (flags.filter isBareUse) none rest := by
  have bareValid := validBareUses flags valid
  unfold clusterWords
  cases bare : flags.filter isBareUse with
  | nil => rfl
  | cons first tail =>
    have firstValid := bareValid first (by simp [bare])
    have nonempty : bareKeys flags ≠ [] := by
      obtain ⟨key, use⟩ := first
      have positive := firstValid.2.2.2
      cases count : use.count with
      | zero => simp [count] at positive
      | succ n => simp [bareKeys, bare, count]
    have notStop : bareKeys flags ≠ [dash] := by
      intro eq
      have member : dash ∈ bareKeys flags := by simp [eq]
      obtain ⟨f, inBare, fEq⟩ := bareKey_mem member
      have alpha := mode_alnum (bareValid f inBare).1
      have neq := (alnum_key f.1 alpha).2.1
      simp [← fEq] at neq
    have cluster := scanBare (flags.filter isBareUse) []
      (sorted.filter isBareUse) (by simp [PrefixBefore]) bareValid
    change Args.scanCluster template [] (bareKeys flags) = .ok (flags.filter isBareUse, none)
      at cluster
    have isFlag : Args.isFlagWord (.text (dash :: bareKeys flags)) = true := by
      cases h : bareKeys flags with
      | nil => exact False.elim (nonempty h)
      | cons _ _ => simp [Args.isFlagWord, dash]
    change Args.scanFlags template [] none (.text (dash :: bareKeys flags) :: rest) = _
    rw [Args.scanFlags]
    simp [isFlag, show bareKeys flags ≠ [Args.ascii '-'] from notStop, bare, cluster]
    rfl

private theorem bodyEmpty (flags : Args.Flags) :
    argumentBody flags = [] ↔ lastOmission flags = none := by
  induction flags with
  | nil => simp [argumentBody, lastOmission]
  | cons flag rest ih =>
    obtain ⟨key, use⟩ := flag
    cases omitted : use.missingFirst <;> cases values : use.values <;>
      cases last : lastOmission rest <;>
      simp_all [argumentBody, lastOmission, valueWords]

private theorem unprintedUses (flags : Args.Flags) (empty : argumentBody flags = []) :
    flags.filter isBareUse = Args.finishFlags flags := by
  induction flags with
  | nil => rfl
  | cons flag rest ih =>
    obtain ⟨key, use⟩ := flag
    cases omitted : use.missingFirst <;> cases values : use.values <;>
      simp_all [argumentBody, Args.finishFlags, valueWords, isBareUse]
    cases use
    simp_all

theorem typedWords_append (left right : List PrintWord) :
    typedWords (left ++ right) = typedWords left ++ typedWords right := by
  simp [typedWords]

private theorem scanPositionals {template : Bytes} (pre : Args.Flags) (args : List Value)
    (safe : args.head?.any Args.isFlagWord = false) :
    Args.scanFlags template pre none args = .ok (pre, args) := by
  cases args with
  | nil => rw [Args.scanFlags]
  | cons value rest =>
    have notFlag : Args.isFlagWord value = false := safe
    simp [Args.scanFlags, notFlag]

private theorem scanStopWord (template : Bytes) (flags : Args.Flags) (args : List Value) :
    Args.scanFlags template flags none (.text stopWord :: args) = .ok (flags, args) := by
  rw [Args.scanFlags]
  simp [stopWord, dash, Args.isFlagWord]

theorem scanArgumentWords {template : Bytes} (flags pre : Args.Flags)
    (sorted : flags.Pairwise FlagBefore) (before : PrefixBefore pre flags)
    (valid : ValidFlagUses template flags) (args : List Value)
    (start : PositionalStart flags args) :
    Args.scanFlags template (pre ++ flags.filter isBareUse) none
      (typedWords (argumentWords flags) ++ args) = .ok (pre ++ Args.finishFlags flags, args) := by
  induction flags generalizing pre with
  | nil =>
    have safe : args.head?.any Args.isFlagWord = false := by
      simpa [PositionalStart, lastOmission] using start
    simpa [argumentWords, argumentBody, lastOmission, typedWords, Args.finishFlags] using
      scanPositionals (template := template) pre args safe
  | cons flag rest ih =>
    obtain ⟨key, use⟩ := flag
    obtain ⟨head, tail⟩ := valid
    obtain ⟨higher, sortedRest⟩ := List.pairwise_cons.mp sorted
    have lowerKey : ∀ a ∈ pre, a.1 < key := fun a ha => before a ha (key, use) (by simp)
    have higherBare : ∀ b ∈ rest.filter isBareUse, key < b.1 :=
      fun b hb => higher b (List.mem_filter.mp hb).1
    have extend (updated : FlagUse) : PrefixBefore (pre ++ [(key, updated)]) rest := by
      intro a ha b hb
      rcases List.mem_append.mp ha with existing | added
      · exact before a existing b (List.mem_cons_of_mem _ hb)
      · have eq := List.mem_singleton.mp added
        subst a
        exact higher b hb
    have recur (updated : FlagUse) (safe : PositionalStart rest args) :
        Args.scanFlags template (pre ++ (key, updated) :: rest.filter isBareUse) none
          (typedWords (argumentWords rest) ++ args) =
            .ok (pre ++ (key, updated) :: Args.finishFlags rest, args) := by
      simpa [List.append_assoc] using
        ih (pre ++ [(key, updated)]) sortedRest (extend updated) tail safe
    have filterHead (bare : isBareUse (key, use) = false) :
        ((key, use) :: rest).filter isBareUse = rest.filter isBareUse := by
      simp [bare]
    rcases validFlagUse_cases head with ⟨_, hm, hv, _⟩ | ⟨arity, mode, stored⟩ |
      ⟨mode, hm, hc, hv, skip⟩
    · have endEq : lastOmission ((key, use) :: rest) = lastOmission rest := by
        cases h : lastOmission rest <;> simp [lastOmission, h, hm, hv]
      have words : argumentWords ((key, use) :: rest) = argumentWords rest := by
        simp [argumentWords, argumentBody, hm, hv, valueWords, endEq]
      have safe : PositionalStart rest args := by
        simpa [PositionalStart, endEq] using start
      have bare : isBareUse (key, use) = true := by simp [isBareUse, hm, hv]
      have rev : { use with values := use.values.reverse } = use := by
        cases use
        simp_all
      simpa only [words, List.filter_cons, bare, ite_true, Args.finishFlags, List.map_cons, rev]
        using recur use safe
    · have hm := stored.1
      have hv := stored.2.1
      have endEq : lastOmission ((key, use) :: rest) = some true ↔
          lastOmission rest = some true := by
        cases h : lastOmission rest <;> simp [lastOmission, h, hm]
      have words : argumentWords ((key, use) :: rest) =
          valueWords key use.values ++ argumentWords rest := by
        simp [argumentWords, argumentBody, hm, endEq, List.append_assoc]
      have safe : PositionalStart rest args := by
        simpa [PositionalStart, endEq] using start
      have bare : isBareUse (key, use) = false := by simp [isBareUse, hm, hv]
      rw [filterHead bare, words, typedWords_append, List.append_assoc,
        scanValueUses mode pre _ lowerKey higherBare use stored]
      simpa [Args.finishFlags] using recur { use with values := use.values.reverse } safe
    · have bare : isBareUse (key, use) = false := by simp [isBareUse, hm]
      have useEq : use = ⟨1, true, []⟩ := by cases use; simp_all
      rw [filterHead bare]
      cases body : argumentBody rest with
      | nil =>
        have last := (bodyEmpty rest).mp body
        have words : argumentWords ((key, use) :: rest) =
            [.literal (flagWord key), .literal stopWord] := by
          simp [argumentWords, argumentBody, hm, body, lastOmission, last]
        rw [words]
        change Args.scanFlags template (pre ++ rest.filter isBareUse) none
          (.text (flagWord key) :: .text stopWord :: args) = _
        rw [scanFlagWord_omit mode _ _ (by decide), insertFlag_fresh key true none pre _
          lowerKey higherBare, scanStopWord, unprintedUses rest body]
        simp [Args.finishFlags, useEq]
      | cons word words =>
        have endEq : lastOmission ((key, use) :: rest) = lastOmission rest := by
          cases h : lastOmission rest with
          | none =>
            have empty := (bodyEmpty rest).mpr h
            simp [body] at empty
          | some _ => simp [lastOmission, h]
        have allWords : argumentWords ((key, use) :: rest) =
            .literal (flagWord key) :: argumentWords rest := by
          simp [argumentWords, argumentBody, hm, endEq]
        have safe : PositionalStart rest args := by
          simpa [PositionalStart, endEq] using start
        have skipNext : Args.skipsOptional word.raw = true := by simpa [body] using skip
        have wordsRest : typedWords (argumentWords rest) =
            .text word.raw :: typedWords
              (words ++ if lastOmission rest = some true then [.literal stopWord] else []) := by
          simp [typedWords, argumentWords, body, Function.comp_def]
        rw [allWords]
        change Args.scanFlags template (pre ++ rest.filter isBareUse) none
          (.text (flagWord key) :: (typedWords (argumentWords rest) ++ args)) = _
        rw [wordsRest, List.cons_append, scanFlagWord_omit mode _ _ skipNext,
          insertFlag_fresh key true none pre _ lowerKey higherBare,
          ← List.cons_append, ← wordsRest]
        simpa [Args.finishFlags, useEq] using recur ⟨1, true, []⟩ safe

private theorem typedTextWords {args : List Value} (text : TextOnly args) :
    typedWords (textWords args) = args := by
  induction args with
  | nil => rfl
  | cons value rest ih =>
    cases value with
    | block _ => exact False.elim text
    | text value =>
      change .text value :: typedWords (textWords rest) = _
      rw [ih text]

theorem finishFlags_twice (flags : Args.Flags) :
    Args.finishFlags (Args.finishFlags flags) = flags := by
  induction flags with
  | nil => rfl
  | cons flag rest ih =>
    obtain ⟨key, ⟨count, missing, values⟩⟩ := flag
    simp [Args.finishFlags] at ih ⊢
    exact ih

theorem parseCmd_rawWords {table : Array Entry} {c : Cmd} (valid : Reparsable table c)
    (line group : Nat) :
    parseCmd table line group ((rawWords table c).map Value.text) =
      .ok (replaceLocation line group c) := by
  cases c with
  | mk i oldLine oldGroup flags args =>
    obtain ⟨entry, get, found, _, sorted, uses, text, start, positionals⟩ := valid
    have words : (rawWords table (.mk i oldLine oldGroup flags args)).map Value.text =
        .text entry.name ::
          (typedWords (clusterWords flags) ++ (typedWords (argumentWords flags) ++ args)) := by
      simp only [rawWords, commandWords, get, List.map_map]
      change .text entry.name :: typedWords (clusterWords flags ++ argumentWords flags ++
        textWords args) = _
      rw [typedWords_append, typedWords_append, typedTextWords text, List.append_assoc]
    have parsed : Args.parsePositionals entry
        (typedWords (clusterWords flags) ++ (typedWords (argumentWords flags) ++ args)) =
        .ok (flags, args) := by
      unfold Args.parsePositionals
      rw [scanClusterWords flags sorted uses]
      have scan := scanArgumentWords flags [] sorted (by simp [PrefixBefore]) uses args start
      simp only [List.nil_append] at scan
      rw [scan]
      change (do
        Args.checkPositionals entry (Args.finishFlags (Args.finishFlags flags)) args
        pure (Args.finishFlags (Args.finishFlags flags), args)) = _
      rw [finishFlags_twice, positionals]
      rfl
    rw [words, parseCmd, found]
    change (match table[i]? with
      | none => Except.error (bytes "unknown command: " ++ entry.name)
      | some e =>
        match Args.parsePositionals e _ with
        | .ok (flags, args) => Except.ok (Cmd.mk i line group flags args)
        | .error cause => Except.error (Args.commandError e cause)) = _
    simp [get, parsed, replaceLocation]


private theorem plainDash : Plain dash = true := by decide

private theorem plainFlagWord {key : UInt8} (plain : Plain key = true) :
    (PrintWord.literal (flagWord key)).PlainLiteral := by
  simp [PrintWord.PlainLiteral, flagWord, plainDash, plain]

private theorem flagUse_keyPlain {template : Bytes} {key : UInt8} {use : FlagUse}
    {rest : Args.Flags} (valid : ValidFlagUse template key use rest) : Plain key = true := by
  rcases validFlagUse_cases valid with ⟨mode, _⟩ | ⟨_, mode, _⟩ | ⟨mode, _⟩ <;>
    exact (alnum_key key (mode_alnum mode)).2.2

theorem clusterWords_plain {template : Bytes} {flags : Args.Flags}
    (valid : ValidFlagUses template flags) (word : PrintWord) (mem : word ∈ clusterWords flags) :
    word.PlainLiteral := by
  unfold clusterWords at mem
  split at mem
  · simp at mem
  · have eq := List.mem_singleton.mp mem
    subst word
    refine ⟨by simp, ?_⟩
    simp only [List.all_cons, plainDash, Bool.true_and]
    apply List.all_eq_true.mpr
    intro key hk
    obtain ⟨f, hf, rfl⟩ := bareKey_mem hk
    exact (alnum_key f.1 (mode_alnum (validBareUses flags valid f hf).1)).2.2

private theorem argumentBody_plain {template : Bytes} {flags : Args.Flags}
    (valid : ValidFlagUses template flags) (word : PrintWord) (mem : word ∈ argumentBody flags) :
    word.PlainLiteral := by
  induction flags with
  | nil => simp [argumentBody] at mem
  | cons flag rest ih =>
    obtain ⟨key, use⟩ := flag
    obtain ⟨head, tail⟩ := valid
    have plain := plainFlagWord (flagUse_keyPlain head)
    rw [argumentBody] at mem
    rcases List.mem_append.mp mem with here | later
    · split at here
      · simpa [List.mem_singleton.mp here] using plain
      · obtain ⟨value, _, hasWord⟩ := List.mem_flatMap.mp here
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hasWord
        rcases hasWord with rfl | rfl
        · exact plain
        · trivial
    · exact ih tail later

theorem argumentWords_plain {template : Bytes} {flags : Args.Flags}
    (valid : ValidFlagUses template flags) (word : PrintWord) (mem : word ∈ argumentWords flags) :
    word.PlainLiteral := by
  rcases List.mem_append.mp mem with inBody | atEnd
  · exact argumentBody_plain valid word inBody
  · split at atEnd
    · have eq := List.mem_singleton.mp atEnd
      subst word
      simp [PrintWord.PlainLiteral, stopWord, plainDash]
    · simp at atEnd

theorem reparsable_plainWords {table : Array Entry} {c : Cmd} (valid : Reparsable table c) :
    ∀ word ∈ commandWords table c, word.PlainLiteral := by
  cases c with
  | mk i line group flags args =>
    obtain ⟨entry, get, _, name, _, uses, _, _, _⟩ := valid
    intro word mem
    simp only [commandWords, get, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | (cluster | arguments) | positional
    · exact name
    · exact clusterWords_plain uses word cluster
    · exact argumentWords_plain uses word arguments
    · obtain ⟨value, _, emitted⟩ := List.mem_filterMap.mp positional
      cases value with
      | block _ => contradiction
      | text value =>
        have eq : PrintWord.escaped value = word := Option.some.inj emitted
        subst word
        trivial

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem table_name_plain : ∀ i : Fin table.size,
    table[i].name ≠ [] ∧ table[i].name.all Plain = true := by
  decide +kernel

private def observedFlags : Except Bytes Cmd → Option Args.Flags
  | .error _ => none
  | .ok (.mk _ _ _ flags _) => some flags

def repeatedOmission : Cmd :=
  .mk 56 0 0 [(Args.ascii 'D', ⟨2, true, [bytes "7"]⟩)] []

def dashedPositional : Cmd :=
  .mk 17 0 0 [] [.text (bytes "-p")]

private theorem excludesNonRoundTrip (c : Cmd)
    (differs : parseCmd table 0 0 ((rawWords table c).map Value.text) ≠
      .ok (replaceLocation 0 0 c)) :
    ¬ Reparsable table c := fun valid => differs (parseCmd_rawWords valid 0 0)

example :
    ¬ Reparsable table repeatedOmission ∧
    parseCmd table 0 0 ((rawWords table repeatedOmission).map Value.text) ≠
      .ok repeatedOmission := by
  have different :
      observedFlags (parseCmd table 0 0 ((rawWords table repeatedOmission).map Value.text)) ≠
        observedFlags (.ok repeatedOmission) := by decide +kernel
  have fails : parseCmd table 0 0 ((rawWords table repeatedOmission).map Value.text) ≠
      .ok repeatedOmission := fun eq => different (congrArg observedFlags eq)
  exact ⟨excludesNonRoundTrip _ fails, fails⟩

example :
    ¬ Reparsable table dashedPositional ∧
    parseCmd table 0 0 ((rawWords table dashedPositional).map Value.text) ≠
      .ok dashedPositional := by
  have different :
      observedFlags (parseCmd table 0 0 ((rawWords table dashedPositional).map Value.text)) ≠
        observedFlags (.ok dashedPositional) := by decide +kernel
  have fails : parseCmd table 0 0 ((rawWords table dashedPositional).map Value.text) ≠
      .ok dashedPositional := fun eq => different (congrArg observedFlags eq)
  exact ⟨excludesNonRoundTrip _ fails, fails⟩

end Tmuxspec.Parse
