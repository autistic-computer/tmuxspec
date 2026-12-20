namespace Tmuxspec.Parse

class inductive Utf8Locale where
  | glibc
  | darwin

instance : Utf8Locale := .glibc

def Utf8Locale.maxCodePoint [locale : Utf8Locale] : Nat :=
  match locale with
  | .glibc => 0x7fffffff
  | .darwin => 0x10ffff

def Utf8Locale.letter [locale : Utf8Locale] (b : UInt8) : Bool :=
  let ascii := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
  match locale with
  | .glibc => ascii
  | .darwin => ascii || b == 0xaa || b == 0xb5 || b == 0xba ||
      (0xc0 ≤ b && b ≤ 0xd6) || (0xd8 ≤ b && b ≤ 0xf6) || 0xf8 ≤ b

abbrev Bytes := List UInt8

@[irreducible] def bytes (s : String) : Bytes := s.toUTF8.data.toList

def Lex.cString (bs : Bytes) : Bytes := bs.takeWhile (· != 0)

inductive Token where
  | newline
  | semicolon
  | lbrace
  | rbrace
  | word (text : Bytes)
  | equals (text : Bytes)
  | format (text : Bytes)
  | hidden
  | ifStart
  | elif
  | otherwise
  | endif
  | error
  | eof
deriving DecidableEq, Repr, Inhabited

structure EnvEntry where
  name : Bytes
  value : Bytes
  hidden : Bool := false
deriving DecidableEq, Repr, Inhabited

structure Env where
  vars : List EnvEntry
deriving DecidableEq, Repr, Inhabited

namespace Env

def empty : Env := ⟨[]⟩

def get (env : Env) (name : Bytes) : Option Bytes :=
  (env.vars.find? fun entry => entry.name == name).map EnvEntry.value

def put (env : Env) (name value : Bytes) (hidden : Bool := false) : Env :=
  let name := Lex.cString name
  ⟨⟨name, Lex.cString value, hidden⟩ :: env.vars.filter fun entry => entry.name != name⟩

def hiddenNames (env : Env) : List Bytes :=
  ((env.vars.filter EnvEntry.hidden).map EnvEntry.name).mergeSort (fun a b => compare a b != .gt)

end Env

structure ParseFlags where
  parseOnly : Bool := false
  noAlias : Bool := false
  oneGroup : Bool := false
deriving DecidableEq, Repr, Inhabited

structure Ctx where
  home : Option Bytes := none
  userHomes : List (Bytes × Bytes) := []
  aliases : List (Bytes × Bytes) := []
  expand : Bytes → Bytes := id
  file : Option Bytes := none
  firstLine : Nat := 1
  flags : ParseFlags := {}

structure ParseError where
  line : Nat
  message : Bytes
deriving DecidableEq, Repr, Inhabited

inductive RawArg where
  | text (value : Bytes)
  | block (commands : List (Nat × List RawArg))
deriving Repr, Inhabited

abbrev RawCommand := Nat × List RawArg

structure Lexer (σ : Type) where
  next : Env → σ → Token × σ
  line : σ → Nat
  diagnostic : σ → Option Bytes

structure Parsed where
  commands : List RawCommand
  env : Env
  error : Option ParseError

inductive PosKind where
  | string
  | commands
  | either
  | invalid (cause : Option Bytes)
deriving DecidableEq, Repr, Inhabited

inductive PosTest where
  | flagPresent (flag : UInt8)
  | indexIn (indices : List Nat)
deriving DecidableEq, Repr, Inhabited

inductive PosPolicy where
  | rules (tests : List (PosTest × PosKind)) (fallback : PosKind)
  | menuItems
deriving DecidableEq, Repr, Inhabited

structure Entry where
  name : Bytes
  alias : Option Bytes
  template : Bytes
  lower : Nat
  upper : Option Nat
  usage : Bytes
  policy : Option PosPolicy
deriving DecidableEq, Repr, Inhabited

structure FlagUse where
  count : Nat
  missingFirst : Bool
  values : List Bytes
deriving DecidableEq, Repr, Inhabited

mutual
inductive Value where
  | text (value : Bytes)
  | block (commands : List Cmd)
inductive Cmd where
  | mk (entry line group : Nat) (flags : List (UInt8 × FlagUse)) (args : List Value)
end

instance : Inhabited Value := ⟨.text []⟩

instance : Inhabited Cmd := ⟨.mk 0 0 0 [] []⟩

end Tmuxspec.Parse
