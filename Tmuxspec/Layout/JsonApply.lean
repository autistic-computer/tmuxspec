import Tmuxspec.Layout.JsonRead
import Tmuxspec.Layout.Empty

namespace Tmuxspec

namespace LayoutV2

open LayoutJson

inductive ApplyError where
  | rejected (cause : Error)
  | outside
  | undefined
deriving Repr, DecidableEq

def reject (reason : String) : ApplyError := .rejected (.text reason)

def bindPanes (indices panes : List Nat) : List (Nat × Nat) :=
  ((sortRanks (fun a b => a.1 ≤ b.1) indices.zipIdx).map (·.2)).zip panes

def assign (root : Cell) (bindings : List (Nat × Nat)) : Cell :=
  (root.assignIds ((sortRanks (fun a b => a.1 ≤ b.1) bindings).map (·.2))).1

def boundRecords (leaves : List Leaf) (indices : List Nat)
    (bindings : List (Nat × Nat)) : List (Leaf × Nat) :=
  bindings.filterMap fun (pos, id) => do
    let index ← indices[pos]?
    let leaf ← leaves.find? (·.index == index)
    return (leaf, id)

def applyFocus (f : Focus) (records : List (Leaf × Nat)) : Focus :=
  let active := ((records.find? (fun p => p.1.active == some true)).map (·.2)).getD f.active
  let ranked := records.filterMap fun (leaf, id) => leaf.last.map (·, id)
  { active, last := (sortRanks (fun a b => a.1 ≤ b.1) ranked).map (·.2) }

def prepareSelection (panes : Nat) (root : ParsedCell) (windowId : Nat) :
    Except ApplyError Cell := do
  let cell := root.toCell
  let count := LayoutV1.paneCount cell
  if panes = 0 then .error (reject s!"window @{windowId} has no panes")
  else if panes > count then .error (reject s!"have {panes} panes but need {count}")
  else if root.leaves.any (·.zindex.isSome) then .error .outside
  else
    match LayoutV1.trim (count - panes) cell with
    | none => .error .undefined
    | some trimmed =>
      let repaired := LayoutV1.repairRoot trimmed
      if repaired.wfb then .ok repaired
      else .error (reject "size mismatch after applying layout")

def apply (l : Layout) (f : Focus) (root : ParsedCell) (windowId : Nat := 0) :
    Except ApplyError (Layout × Focus) := do
  let ids := l.paneIds
  let prepared ← prepareSelection ids.length root windowId
  let indices := prepared.paneIds
  let bindings := bindPanes indices ids
  let records := boundRecords root.leaves indices bindings
  let after := assign prepared bindings
  let paneOrder := if after.paneIds == ids then l.paneOrder else some ids
  return ({ l with root := after, paneOrder }, applyFocus f records)

def isJsonBytes (input : Bytes) : Bool :=
  ((cInput input).dropWhile cSpace).head? == some 123

def isJson (input : String) : Bool := isJsonBytes (bytes input)

end LayoutV2

def selectLayoutV2Bytes (l : Layout) (f : Focus) (input : LayoutJson.Bytes) (windowId : Nat := 0) :
    Except LayoutV2.ApplyError (Layout × Focus) := do
  let root ← (LayoutV2.read input).mapError .rejected
  LayoutV2.apply l f root windowId

def selectLayoutV2 (l : Layout) (f : Focus) (input : String) (windowId : Nat := 0) :
    Except LayoutV2.ApplyError (Layout × Focus) :=
  selectLayoutV2Bytes l f (LayoutJson.bytes input) windowId

inductive LayoutStringResult where
  | done (layout : Layout) (focus : Focus) (emptySplit : Bool)
  | refused
  | rejected (cause : LayoutJson.Error)
  | outside
  | undefined

def selectLayoutStringBytes (l : Layout) (f : Focus) (input : LayoutJson.Bytes) : LayoutStringResult :=
  if LayoutV2.isJsonBytes input then
    match selectLayoutV2Bytes l f input with
    | .ok (l', f') => .done l' f' false
    | .error (.rejected cause) => .rejected cause
    | .error .outside => .outside
    | .error .undefined => .undefined
  else
    let input := String.ofList ((LayoutJson.cInput input).map (fun b => Char.ofNat b.toNat))
    match l.exec (.selectLayout input) with
    | .done l' =>
      let root := LayoutV1.retainSelectedEmpty input l.paneIds l'.root
      .done { l' with root } f root.hasEmptySplit
    | .noop => .refused
    | .undefined => .undefined

def selectLayoutString (l : Layout) (f : Focus) (input : String) : LayoutStringResult :=
  selectLayoutStringBytes l f (LayoutJson.bytes input)

def layoutErrorBytes (input : LayoutJson.Bytes) (cause : LayoutJson.Error) : LayoutJson.Bytes :=
  cause.message ++ LayoutJson.bytes ": " ++ LayoutJson.cInput input

def printWindowV2 (l : Layout) (f : Focus) (base : Nat) (emptySplit : Bool) : Option String :=
  if emptySplit then none else printV2 l f base

end Tmuxspec
