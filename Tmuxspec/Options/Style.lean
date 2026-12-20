import Tmuxspec.Options.Colour

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)

namespace Style

def sequenceValid (separator : UInt8 → Bool) (valid : Bytes → Bool) (pending : Bytes) :
    Bytes → Bool
  | [] => pending.isEmpty || valid pending.reverse
  | byte :: rest =>
    if separator byte then
      (pending.isEmpty || valid pending.reverse) && sequenceValid separator valid [] rest
    else
      sequenceValid separator valid (byte :: pending) rest

def separator (byte : UInt8) : Bool :=
  byte == 32 || byte == 44 || byte == 10

private def inWords (word : Bytes) (words : List String) : Bool :=
  words.any (fun candidate => word == bytes candidate)

private def attributeSeparator (byte : UInt8) : Bool :=
  byte == 32 || byte == 44 || byte == 124

private def attributeValid (word : Bytes) : Bool :=
  inWords (word.map Colour.asciiLower)
    ["acs", "bright", "bold", "dim", "underscore", "blink", "reverse", "hidden",
     "italics", "strikethrough", "double-underscore", "curly-underscore",
     "dotted-underscore", "dashed-underscore", "overline"]

private def attributesValid (text : Bytes) : Bool :=
  !text.isEmpty &&
    !(text.head?.any attributeSeparator) &&
    !(text.getLast?.any attributeSeparator) &&
    (inWords (text.map Colour.asciiLower) ["none", "default"] ||
      sequenceValid attributeSeparator attributeValid [] text)

private def uintMax : Int := 4294967295

private def numberValid (text : Bytes) (upper : Int) : Bool :=
  (strtonum text 0 upper).toOption.isSome

private def withPercent (text : Bytes) (plainUpper : Int) : Bool :=
  if text.getLast? == some 37 then numberValid (text.take (text.length - 1)) 100
  else numberValid text plainUpper

private def rangeArgValid (kind : Bytes) (arg : Option Bytes) : Bool :=
  if inWords kind ["left", "right"] then arg.isNone
  else if kind == bytes "control" then arg.any (numberValid · 9)
  else if kind == bytes "pane" then
    arg.any fun
      | 37 :: rest => numberValid rest uintMax
      | _ => false
  else if kind == bytes "window" then arg.any (numberValid · uintMax)
  else if kind == bytes "session" then
    arg.any fun
      | 36 :: rest => numberValid rest uintMax
      | _ => false
  else if kind == bytes "user" then arg.isSome
  else true

private def rangeValid (text : Bytes) : Bool :=
  let kind := text.takeWhile (· != 124)
  let lower := kind.map Colour.asciiLower
  match text.drop kind.length with
  | [] => rangeArgValid lower none
  | [_] => false
  | _ :: arg => rangeArgValid lower (some arg)

private def assignmentValid (names : List (Bytes × Nat)) (key value : Bytes) : Bool :=
  if key == bytes "link" then true
  else if value.isEmpty then false
  else if key == bytes "list" then
    inWords (value.map Colour.asciiLower) ["on", "focus", "left-marker", "right-marker"]
  else if key == bytes "range" then rangeValid value
  else if key == bytes "align" then
    inWords (value.map Colour.asciiLower) ["left", "centre", "right", "absolute-centre"]
  else if inWords key ["fill", "fg", "bg", "us"] then (colourFromString names value).isSome
  else if key == bytes "dim" then withPercent value 100
  else if key == bytes "width" then withPercent value uintMax
  else if key == bytes "pad" then numberValid value uintMax
  else false

private def tokenValid (names : List (Bytes × Nat)) (token : Bytes) : Bool :=
  decide (token.length ≤ 255) &&
    let lower := token.map Colour.asciiLower
    if inWords lower ["default", "ignore", "noignore", "push-default", "pop-default",
      "set-default", "nolist", "norange", "noalign", "none"] then true
    else
      match Colour.stripPrefix (bytes "no") token with
      | some arg => inWords arg ["attr", "link"] || attributesValid arg
      | none =>
        let key := token.takeWhile (· != 61)
        match token.drop key.length with
        | [] => attributesValid token
        | _ :: value => assignmentValid names (key.map Colour.asciiLower) value

end Style

def styleValid (names : List (Bytes × Nat)) (text : Bytes) : Bool :=
  Style.sequenceValid Style.separator (Style.tokenValid names) [] text

def scrollbarDimensions (text : Bytes) : Nat × Nat :=
  (text.splitOnP Style.separator).foldl (fun (width, pad) token =>
    let key := (token.takeWhile (· != 61)).map Colour.asciiLower
    let raw := token.drop (key.length + 1)
    if key == bytes "width" then
      let percent := raw.getLast? == some 37
      let value := if percent then raw.dropLast else raw
      let number := (strtonum value 0 (if percent then 100 else 2147483647)).toOption.getD 1
      (max 1 number.toNat, pad)
    else if key == bytes "pad" then
      (width, ((strtonum raw 0 2147483647).toOption.getD 0).toNat)
    else (width, pad)) (1, 0)

end Tmuxspec.Options
