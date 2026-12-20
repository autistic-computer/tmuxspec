import Tmuxspec.Parse.Lookup

namespace Tmuxspec.Parse

variable [Utf8Locale]

namespace Args

abbrev Flags := List (UInt8 × FlagUse)

def ascii (c : Char) : UInt8 := c.toNat.toUInt8

abbrev isAlpha (byte : UInt8) : Bool := Utf8Locale.letter byte

def isAlnum (byte : UInt8) : Bool :=
  isAlpha byte || (ascii '0' ≤ byte && byte ≤ ascii '9')

def isFlagWord : Value → Bool
  | .text (first :: _ :: _) => first == ascii '-'
  | .text _ | .block _ => false

def skipsOptional : Bytes → Bool
  | first :: second :: _ => first == ascii '-' && (second == ascii '-' || isAlpha second)
  | _ => false

inductive FlagArity where
  | required
  | optional
deriving DecidableEq

inductive FlagMode where
  | bare
  | argument (arity : FlagArity)
deriving DecidableEq

def flagMode (template : Bytes) (flag : UInt8) : Option FlagMode :=
  if isAlnum flag then
    match template.dropWhile (· != flag) with
    | [] => none
    | _ :: following =>
      if following.head? == some (ascii ':') then
        if (following.drop 1).head? == some (ascii ':') then some (.argument .optional)
        else some (.argument .required)
      else some .bare
  else none

def insertFlag (flag : UInt8) (omitted : Bool) (value : Option Bytes) :
    Flags → Flags
  | [] => [(flag, ⟨1, omitted, value.toList⟩)]
  | (key, use) :: rest =>
    if flag < key then (flag, ⟨1, omitted, value.toList⟩) :: (key, use) :: rest
    else if flag = key then
      (key, { use with count := use.count + 1, values := value.toList ++ use.values }) :: rest
    else (key, use) :: insertFlag flag omitted value rest

def finishFlags (flags : Flags) : Flags :=
  flags.map fun (key, use) => (key, { use with values := use.values.reverse })

private abbrev PendingFlag := UInt8 × FlagArity

def scanCluster (template : Bytes) (flags : Flags) :
    Bytes → Except (Option Bytes) (Flags × Option PendingFlag)
  | [] => .ok (flags, none)
  | key :: rest =>
    if key == ascii '?' then .error none
    else if !isAlnum key then .error (some (bytes "invalid flag -" ++ [key]))
    else
      match flagMode template key with
      | none => .error (some (bytes "unknown flag -" ++ [key]))
      | some .bare => scanCluster template (insertFlag key false none flags) rest
      | some (.argument arity) =>
        match rest with
        | [] => .ok (flags, some (key, arity))
        | _ :: _ => .ok (insertFlag key false (some rest) flags, none)

def scanFlags (template : Bytes) (flags : Flags) (pending : Option (UInt8 × FlagArity)) :
    List Value → Except (Option Bytes) (Flags × List Value)
  | [] =>
    match pending with
    | none => .ok (flags, [])
    | some (key, .optional) => .ok (insertFlag key true none flags, [])
    | some (key, .required) => .error (some ([ascii '-', key] ++ bytes " expects an argument"))
  | value :: rest =>
    let scanCurrent := fun flags =>
      if isFlagWord value then
        match value with
        | .text (_ :: cluster) =>
          if cluster == [ascii '-'] then .ok (flags, rest)
          else do
            let (flags, pending) ← scanCluster template flags cluster
            scanFlags template flags pending rest
        | .text [] | .block _ => .ok (flags, value :: rest)
      else .ok (flags, value :: rest)
    match pending with
    | none => scanCurrent flags
    | some (key, arity) =>
      match value with
      | .block _ => .error (some ([ascii '-', key] ++ bytes " argument must be a string"))
      | .text argument =>
        if arity = .optional ∧ skipsOptional argument then
          scanCurrent (insertFlag key true none flags)
        else scanFlags template (insertFlag key false (some argument) flags) none rest

inductive MenuSlot where
  | name
  | key
  | command

private def MenuSlot.kind : MenuSlot → PosKind
  | .name | .key => .string
  | .command => .either

def MenuSlot.advance (slot : MenuSlot) (value : Value) : MenuSlot :=
  match slot with
  | .name =>
    match value with
    | .text [] => .name
    | .text (_ :: _) | .block _ => .key
  | .key => .command
  | .command => .name

private def testPosition (flags : Flags) (index : Nat) : PosTest → Bool
  | .flagPresent flag => flags.any (fun (key, use) => key == flag && use.count != 0)
  | .indexIn indices => indices.contains index

private def positionKind (policy : Option PosPolicy) (flags : Flags)
    (index : Nat) (slot : MenuSlot) : PosKind :=
  match policy with
  | none => .string
  | some .menuItems => slot.kind
  | some (.rules rules fallback) =>
    match rules.find? (fun (test, _) => testPosition flags index test) with
    | some (_, kind) => kind
    | none => fallback

def checkValue (index : Nat) (kind : PosKind) (value : Value) :
    Except (Option Bytes) Unit :=
  let argument := bytes s!"argument {index + 1} must be "
  match kind, value with
  | .either, _ | .string, .text _ | .commands, .block _ => .ok ()
  | .string, .block _ => .error (some (argument ++ bytes "\"string\""))
  | .commands, .text _ => .error (some (argument ++ bytes "{ commands }"))
  | .invalid cause, _ => .error cause

def checkTypes (policy : Option PosPolicy) (flags : Flags)
    (index : Nat) (slot : MenuSlot) : List Value → Except (Option Bytes) Unit
  | [] => .ok ()
  | value :: rest => do
    checkValue index (positionKind policy flags index slot) value
    checkTypes policy flags (index + 1) (slot.advance value) rest

def checkPositionals (entry : Entry) (flags : Flags) (args : List Value) :
    Except (Option Bytes) Unit := do
  checkTypes entry.policy flags 0 .name args
  if args.length < entry.lower then
    .error (some (bytes s!"too few arguments (need at least {entry.lower})"))
  else
    match entry.upper with
    | some upper =>
      if upper < args.length then
        .error (some (bytes s!"too many arguments (need at most {upper})"))
      else .ok ()
    | none => .ok ()

def parsePositionals (entry : Entry) (values : List Value) :
    Except (Option Bytes) (Flags × List Value) := do
  let (collected, args) ← scanFlags entry.template [] none values
  let flags := finishFlags collected
  checkPositionals entry flags args
  return (flags, args)

def commandError (entry : Entry) : Option Bytes → Bytes
  | none => bytes "usage: " ++ entry.name ++ bytes " " ++ entry.usage
  | some cause => bytes "command " ++ entry.name ++ bytes ": " ++ cause

end Args

def parseCmd (table : Array Entry) (line group : Nat) (values : List Value) : Except Bytes Cmd :=
  match values with
  | .text name :: tail => do
    let index ← lookup table name
    match table[index]? with
    | none => .error (bytes "unknown command: " ++ name)
    | some entry =>
      match Args.parsePositionals entry tail with
      | .ok (flags, args) => .ok (.mk index line group flags args)
      | .error cause => .error (Args.commandError entry cause)
  | [] | .block _ :: _ => .error (bytes "no command")

end Tmuxspec.Parse
