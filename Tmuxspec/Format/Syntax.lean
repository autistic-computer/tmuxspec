import Tmuxspec.Format.Types

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

def hashEscape (byte : UInt8) : Bool := (bytes ",#{}:").contains byte

def seek (ends : Bytes) : (depth : Int) → Bytes → Option Nat
  | _, [] => none
  | depth, 35 :: next :: rest =>
    if hashEscape next then
      (seek ends (if next == 123 then depth + 1 else depth) rest).map (· + 2)
    else if depth == 0 && ends.contains 35 then some 0
    else (seek ends depth (next :: rest)).map (· + 1)
  | depth, byte :: rest =>
    let depth := if byte == 125 then depth - 1 else depth
    if depth == 0 && ends.contains byte then some 0
    else (seek ends depth rest).map (· + 1)

def seekJob : Nat → Bytes → Option Nat
  | _, [] => none
  | n, 40 :: rest => (seekJob (n + 1) rest).map (· + 1)
  | n, 41 :: rest => if n == 1 then some 0 else (seekJob (n - 1) rest).map (· + 1)
  | n, _ :: rest => (seekJob n rest).map (· + 1)

def unescape : Int → Bytes → Bytes
  | _, [] => []
  | depth, 35 :: next :: rest =>
    let depth := if next == 123 then depth + 1 else depth
    if depth == 0 && hashEscape next then next :: unescape depth rest
    else 35 :: unescape depth (next :: rest)
  | depth, byte :: rest =>
    byte :: unescape (if byte == 125 then depth - 1 else depth) rest

def choose (body : Bytes) : Option (Bytes × Bytes) :=
  (seek [44] 0 body).map fun index => (body.take index, body.drop (index + 1))

def splitVisible (body : Bytes) : List Bytes :=
  match body with
  | [] => [[]]
  | _ :: tail =>
    match seek [44] 0 body with
    | none => [body]
    | some index => body.take index :: splitVisible (tail.drop index)
termination_by body.length
decreasing_by simp; omega

def containsTemplate : Bytes → Bool
  | 35 :: 123 :: _ => true
  | _ :: rest => containsTemplate rest
  | [] => false

structure Modifier where
  name : Bytes
  args : List Bytes := []
deriving DecidableEq, Repr

def modifierEnd (byte : UInt8) : Bool := byte == 58 || byte == 59

def punctuation (byte : UInt8) : Bool :=
  (33 ≤ byte && byte ≤ 47) || (58 ≤ byte && byte ≤ 64) ||
  (91 ≤ byte && byte ≤ 96) || (123 ≤ byte && byte ≤ 126)

def wrappedArgs (wrapper : UInt8) (input : Bytes) : List Bytes × Nat :=
  match input with
  | [] => ([], 0)
  | _ :: tail =>
    if modifierEnd (tail.headD 0) then ([], 1)
    else
      match seek [wrapper, 59, 58] 0 tail with
      | none => ([], 0)
      | some index =>
        let arg := tail.take index
        let after := tail.drop index
        if modifierEnd (after.headD 0) then ([arg], index + 1)
        else
          let (args, extra) := wrappedArgs wrapper after
          (arg :: args, index + 1 + extra)
termination_by input.length
decreasing_by simp; omega

def modifierStep (first : UInt8) (tail : Bytes) : Option (Modifier × Nat) :=
  let next := tail.headD 0
  if (bytes "labdnwETSWPOVL!<>A").contains first && modifierEnd next then
    some (⟨[first], []⟩, 0)
  else if (["||", "&&", "!!", "!=", "==", "<=", ">="].map bytes).contains [first, next] &&
      modifierEnd (tail.tail.headD 0) then
    some (⟨[first, next], []⟩, 1)
  else if (bytes "ImCLNPSOVst=pReqWcA").contains first then
    if modifierEnd next then some (⟨[first], []⟩, 0)
    else if punctuation next && next != 45 then
      let (args, consumed) := wrappedArgs next tail
      some (⟨[first], args⟩, consumed)
    else
      (seek [58, 59] 0 tail).map fun index => (⟨[first], [tail.take index]⟩, index)
  else
    none

inductive ModifierPrefix where
  | done (body : Bytes)
  | step (modifier : Modifier) (extra : Nat)
  | invalid

def modifierPrefix (first : UInt8) (tail : Bytes) : ModifierPrefix :=
  if first == 58 then .done tail
  else if first == 63 then .invalid
  else
    match modifierStep first tail with
    | some (modifier, extra) => .step modifier extra
    | none => .invalid

def modifierPass (first : UInt8) (tail : Bytes) : ModifierPrefix :=
  if first == 59 then
    match tail with
    | [] => .invalid
    | next :: after =>
      match modifierPrefix next after with
      | .step modifier extra => .step modifier (extra + 1)
      | other => other
  else modifierPrefix first tail

def parseModifiers (eval : Bytes → Result) (input : Bytes) :
    Except Reason (Option (List Modifier × Bytes)) :=
  match input with
  | [] => .ok none
  | first :: tail =>
    match modifierPass first tail with
    | .done body => .ok (some ([], body))
    | .invalid => .ok none
    | .step modifier extra => do
      let args ← modifier.args.mapM fun arg => eval (unescape 0 arg)
      let remaining ← parseModifiers eval (tail.drop extra)
      return remaining.map fun (modifiers, body) => (⟨modifier.name, args⟩ :: modifiers, body)
termination_by input.length
decreasing_by simp; omega

end Tmuxspec.Format
