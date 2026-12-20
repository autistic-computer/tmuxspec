namespace Tmuxspec.LayoutJson

abbrev Bytes := List UInt8

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def cInput (input : Bytes) : Bytes := input.takeWhile (· != 0)

def cSpace (b : UInt8) : Bool := b == 32 || (9 ≤ b && b ≤ 13)

def jsonSpace (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13

def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

def hex (b : UInt8) : Bool := digit b || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)

structure Error where
  message : Bytes
deriving Repr, DecidableEq

def Error.text (s : String) : Error := ⟨bytes s⟩

def failAt (input : Bytes) (reason : String) (offset : Nat) : Error :=
  let rest := input.drop offset
  if rest.isEmpty then .text reason
  else ⟨bytes (reason ++ ": ") ++ rest.take 8 ++ if 8 < rest.length then bytes "..." else []⟩

inductive Kind where
  | openObject | closeObject | openArray | closeArray | quote | colon | comma | value | eof
deriving Repr, DecidableEq, Inhabited

structure Token where
  kind : Kind
  offset : Nat
  raw : Bytes := []
deriving Repr, DecidableEq

def punctuation (b : UInt8) : Kind :=
  match b.toNat with
  | 123 => .openObject
  | 125 => .closeObject
  | 91 => .openArray
  | 93 => .closeArray
  | 34 => .quote
  | 58 => .colon
  | 44 => .comma
  | _ => .value

def stringScan : Bytes → Option (Bytes × Bytes)
  | [] => none
  | 34 :: rest => some ([], 34 :: rest)
  | 92 :: 117 :: a :: b :: c :: d :: rest => do
    if !(hex a && hex b && hex c && hex d) then none else
      let (raw, tail) ← stringScan rest
      return (92 :: 117 :: a :: b :: c :: d :: raw, tail)
  | 92 :: ch :: rest => do
    if !([34, 92, 47, 98, 102, 110, 114, 116] : Bytes).contains ch then none else
      let (raw, tail) ← stringScan rest
      return (92 :: ch :: raw, tail)
  | [92] => none
  | b :: rest => do
    if b < 32 then none else
      let (raw, tail) ← stringScan rest
      return (b :: raw, tail)
termination_by structural input => input

def bareDelimiter (b : UInt8) : Bool := b == 93 || b == 125 || b == 44 || cSpace b

def scanValue (prev : Kind) (input : Bytes) : Option (Bytes × Bytes) :=
  match prev, input with
  | .quote, _ => stringScan input
  | .colon, first :: rest =>
    let tail := rest.dropWhile (!bareDelimiter ·)
    if tail.isEmpty then none else some (first :: rest.takeWhile (!bareDelimiter ·), tail)
  | _, _ => none

def tokenize (input : Bytes) : Nat → Bytes → Nat → Nat → Bool → Kind →
    Except Error (List Token)
  | _, [], _, last, _, _ => .ok [⟨.eof, last, []⟩]
  | 0, _, pos, _, _, _ => .error (failAt input "tokenization error" pos)
  | fuel + 1, b :: rest, pos, _, quoted, prev => do
    if !quoted && jsonSpace b then
      tokenize input fuel rest (pos + 1) pos quoted prev
    else
      let kind := if quoted && b != 34 then .value else punctuation b
      if kind = .value then
        match scanValue prev (b :: rest) with
        | some (raw, tail) =>
          let tokens ← tokenize input fuel tail (pos + raw.length) pos quoted kind
          return ⟨kind, pos, raw⟩ :: tokens
        | none => .error (failAt input "tokenization error" pos)
      else
        let tokens ← tokenize input fuel rest (pos + 1) pos (quoted != (kind == .quote)) kind
        return ⟨kind, pos, []⟩ :: tokens

inductive Value where
  | str (raw : Bytes)
  | num (n : Int)
  | bool (b : Bool)
  | object (fields : List (Bytes × Value))
  | array (members : List Value)
deriving Repr

def atToken (input : Bytes) (reason : String) (tokens : List Token) : Error :=
  failAt input reason ((tokens.head?).map (·.offset) |>.getD input.length)

def begins (kind : Kind) (tokens : List Token) : Bool :=
  (tokens.head?).any (·.kind == kind)

def readQuoted (input : Bytes) (reason : String) (tokens : List Token) :
    Except Error (Bytes × List Token) :=
  match tokens with
  | ⟨.quote, _, _⟩ :: ⟨.value, _, raw⟩ :: ⟨.quote, _, _⟩ :: rest => .ok (raw, rest)
  | _ => .error (atToken input reason tokens)

def decimal (raw : Bytes) : Option Nat :=
  match raw with
  | [] => none
  | b :: bs =>
    if b == 48 && !bs.isEmpty then none
    else raw.foldlM (fun acc ch =>
      if digit ch then some (acc * 10 + (ch.toNat - 48)) else none) 0

def readBare (input : Bytes) (offset : Nat) (raw : Bytes) : Except Error Value := do
  let negative := raw.head? == some 45
  let magnitude := if negative then raw.drop 1 else raw
  if (magnitude.head?).any digit then
    match decimal magnitude with
    | some n =>
      if n ≤ (if negative then 9223372036854775808 else 9223372036854775807) then
        return .num (if negative then -(n : Int) else n)
      else .error (failAt input "invalid number" offset)
    | none => .error (failAt input "invalid number" offset)
  else if raw == bytes "true" then return .bool true
  else if raw == bytes "false" then return .bool false
  else .error (failAt input "invalid boolean" offset)

def afterEntry (input : Bytes) (close : Kind) (reason : String) (tokens : List Token) :
    Except Error (List Token) :=
  if begins .comma tokens then
    if begins close (tokens.drop 1) then .error (atToken input reason tokens)
    else .ok (tokens.drop 1)
  else if begins close tokens then .ok tokens
  else .error (atToken input reason tokens)

def readMembers (input : Bytes)
    (readObject : List Token → Except Error (Value × List Token)) :
    Nat → List Token → Except Error (List Value × List Token)
  | 0, tokens => .error (atToken input "invalid array member" tokens)
  | fuel + 1, tokens => do
    if begins .closeArray tokens then return ([], tokens.drop 1)
    if !begins .openObject tokens then
      .error (atToken input "invalid array member" tokens)
    else
      let (v, rest) ← readObject tokens
      let rest ← afterEntry input .closeArray "invalid array" rest
      let (vs, rest) ← readMembers input readObject fuel rest
      return (v :: vs, rest)

def readFieldValue (input : Bytes)
    (readObject : List Token → Except Error (Value × List Token)) :
    List Token → Except Error (Value × List Token)
  | tokens@(⟨.quote, _, _⟩ :: _) => do
    let (raw, tail) ← readQuoted input "invalid string" tokens
    return (.str raw, tail)
  | ⟨.value, offset, raw⟩ :: tail => do
    return (← readBare input offset raw, tail)
  | tokens@(⟨.openObject, _, _⟩ :: _) => readObject tokens
  | ⟨.openArray, _, _⟩ :: tail => do
    let (vs, tail) ← readMembers input readObject tail.length tail
    return (.array vs, tail)
  | tokens => .error (atToken input "unexpected value when parsing object" tokens)

def readFields (input : Bytes)
    (readObject : List Token → Except Error (Value × List Token)) :
    Nat → List Token → List Bytes → Except Error (List (Bytes × Value) × List Token)
  | 0, tokens, _ => .error (atToken input "invalid key" tokens)
  | fuel + 1, tokens, seen => do
    if begins .closeObject tokens then return ([], tokens.drop 1)
    let (key, rest) ← readQuoted input "invalid key" tokens
    if seen.contains key then .error (atToken input "duplicate key" rest)
    else if !begins .colon rest then .error (atToken input "missing colon" rest)
    else
      let (value, rest) ← readFieldValue input readObject (rest.drop 1)
      let rest ← afterEntry input .closeObject "invalid object" rest
      let (tail, rest) ← readFields input readObject fuel rest (key :: seen)
      return ((key, value) :: tail, rest)

def readObject (input : Bytes) : Nat → List Token → Except Error (Value × List Token)
  | 0, tokens => .error (atToken input "parse depth exceeded" tokens)
  | depth + 1, tokens => do
    let body := tokens.drop 1
    let (pairs, rest) ← readFields input (readObject input depth) body.length body []
    return (.object pairs, rest)
termination_by structural depth => depth

def readValue (raw : Bytes) : Except Error Value := do
  let input := cInput raw
  if input.isEmpty then .error (.text "empty input") else
    let tokens ← tokenize input input.length input 0 0 false .eof
    if !begins .openObject tokens then .error (atToken input "expected object" tokens)
    else
      let (value, rest) ← readObject input 200 tokens
      if begins .eof rest then .ok value
      else .error (atToken input "unexpected trailing data" rest)

end Tmuxspec.LayoutJson
