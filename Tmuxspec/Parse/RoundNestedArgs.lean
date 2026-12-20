import Tmuxspec.Parse.RoundArgs

namespace Tmuxspec.Parse

def flagWords (flags : Args.Flags) : List PrintWord :=
  clusterWords flags ++ argumentWords flags

def ReparsableHead (entries : Array Entry) : Cmd → Prop
  | .mk i _ _ flags args =>
    ∃ entry, entries[i]? = some entry ∧ lookup entries entry.name = .ok i ∧
      (entry.name ≠ [] ∧ entry.name.all Plain = true) ∧
      flags.Pairwise FlagBefore ∧ ValidFlagUses entry.template flags ∧
      PositionalStart flags args ∧ Args.checkPositionals entry flags args = .ok ()

mutual
  def ReparsableDeep (entries : Array Entry) : Cmd → Prop
    | .mk i line group flags args =>
      ReparsableHead entries (.mk i line group flags args) ∧ ReparsablePositionals entries args

  def ReparsablePositionals (entries : Array Entry) : List Value → Prop
    | [] => True
    | .text _ :: rest => ReparsablePositionals entries rest
    | .block cs :: rest => ReparsableCommands entries cs ∧ ReparsablePositionals entries rest

  def ReparsableCommands (entries : Array Entry) : List Cmd → Prop
    | [] => True
    | c :: rest => ReparsableDeep entries c ∧ ReparsableCommands entries rest
end

inductive SamePositionals : List Value → List Value → Prop where
  | nil : SamePositionals [] []
  | text (word : Bytes) : SamePositionals rest moved →
      SamePositionals (.text word :: rest) (.text word :: moved)
  | block (cs ds : List Cmd) : SamePositionals rest moved →
      SamePositionals (.block cs :: rest) (.block ds :: moved)

private theorem samePositionals_length {args moved : List Value}
    (same : SamePositionals args moved) : args.length = moved.length := by
  induction same <;> simp_all

private theorem samePositionals_start {flags : Args.Flags} {args moved : List Value}
    (same : SamePositionals args moved) (start : PositionalStart flags args) :
    PositionalStart flags moved := by
  cases same <;> simp_all [PositionalStart, Args.isFlagWord]

private theorem samePositionals_types {policy : Option PosPolicy} {flags : Args.Flags}
    {args moved : List Value} (same : SamePositionals args moved) (index : Nat)
    (slot : Args.MenuSlot) :
    Args.checkTypes policy flags index slot moved = Args.checkTypes policy flags index slot args := by
  induction same generalizing index slot with
  | nil => rfl
  | text word same ih => simp only [Args.checkTypes, ih]
  | block cs ds same ih =>
    have advance : slot.advance (.block ds) = slot.advance (.block cs) := by cases slot <;> rfl
    have check : ∀ kind, Args.checkValue index kind (.block ds) =
        Args.checkValue index kind (.block cs) := by
      intro kind
      cases kind <;> rfl
    simp only [Args.checkTypes, advance, check, ih]

private theorem samePositionals_check {entry : Entry} {flags : Args.Flags} {args moved : List Value}
    (same : SamePositionals args moved) :
    Args.checkPositionals entry flags moved = Args.checkPositionals entry flags args := by
  simp only [Args.checkPositionals, samePositionals_types same, samePositionals_length same]

private theorem parseCmd_reparsableHead {entries : Array Entry} {i oldLine oldGroup : Nat}
    {flags : Args.Flags} {args moved : List Value} {entry : Entry}
    (valid : ReparsableHead entries (.mk i oldLine oldGroup flags args))
    (get : entries[i]? = some entry) (same : SamePositionals args moved)
    (line group : Nat) :
    parseCmd entries line group (.text entry.name :: (typedWords (flagWords flags) ++ moved)) =
      .ok (.mk i line group flags moved) := by
  obtain ⟨e, he, found, _, sorted, uses, start, types⟩ := valid
  have eq := Option.some.inj (he.symm.trans get)
  subst entry
  have parsed : Args.parsePositionals e (typedWords (flagWords flags) ++ moved) =
      .ok (flags, moved) := by
    unfold Args.parsePositionals flagWords
    rw [typedWords_append, List.append_assoc, scanClusterWords flags sorted uses]
    have scan := scanArgumentWords flags [] sorted (by simp [PrefixBefore]) uses moved
      (samePositionals_start same start)
    simp only [List.nil_append] at scan
    rw [scan]
    change (do
      Args.checkPositionals e (Args.finishFlags (Args.finishFlags flags)) moved
      pure (Args.finishFlags (Args.finishFlags flags), moved)) = _
    rw [finishFlags_twice, samePositionals_check same, types]
    rfl
  rw [parseCmd, found]
  change (match entries[i]? with
    | none => Except.error (bytes "unknown command: " ++ e.name)
    | some e =>
      match Args.parsePositionals e _ with
      | .ok (flags, args) => Except.ok (Cmd.mk i line group flags args)
      | .error cause => Except.error (Args.commandError e cause)) = _
  simp [he, parsed]

theorem parseCmd_blockValues {entries : Array Entry} {i oldLine oldGroup : Nat}
    {flags : Args.Flags} {args moved : List Value} {entry : Entry}
    (valid : ReparsableDeep entries (.mk i oldLine oldGroup flags args))
    (get : entries[i]? = some entry) (same : SamePositionals args moved)
    (line group : Nat) :
    parseCmd entries line group (.text entry.name :: (typedWords (flagWords flags) ++ moved)) =
      .ok (.mk i line group flags moved) := by
  rw [ReparsableDeep] at valid
  exact parseCmd_reparsableHead valid.1 get same line group

theorem flagWords_plain {template : Bytes} {flags : Args.Flags}
    (valid : ValidFlagUses template flags) (word : PrintWord) (mem : word ∈ flagWords flags) :
    word.PlainLiteral := by
  rcases List.mem_append.mp mem with cluster | argument
  · exact clusterWords_plain valid word cluster
  · exact argumentWords_plain valid word argument

end Tmuxspec.Parse
