import Tmuxspec.Layout.Str
import Tmuxspec.Layout.Wf

namespace Tmuxspec

namespace Cell

def paneIds (c : Cell) : List Nat := (c.panes 0 0).map (·.1)

mutual
def assignIds (ids : List Nat) : Cell → Cell × List Nat
  | .pane id sx sy =>
    match ids with
    | [] => (.pane id sx sy, [])
    | next :: rest => (.pane next sx sy, rest)
  | .node d sx sy cs =>
    let assigned := assignIdsList ids cs
    (.node d sx sy assigned.1, assigned.2)
def assignIdsList (ids : List Nat) : List Cell → List Cell × List Nat
  | [] => ([], ids)
  | c :: cs =>
    let head := assignIds ids c
    let tail := assignIdsList head.2 cs
    (head.1 :: tail.1, tail.2)
end

end Cell

namespace LayoutV1

def giveSpace (d : Dir) (amount : Nat) : List Cell → List Cell
  | [] => []
  | c :: cs =>
    match removeEmpty c with
    | some c => c.grow d amount :: cs
    | none => c :: giveSpace d amount cs

def trimOne : Nat → Cell → Option (Option Cell)
  | 0, _ => none
  | _ + 1, .pane _ _ _ => some none
  | depth + 1, .node d sx sy cs =>
    match cs.reverse with
    | [] => none
    | c :: previous => do
      match ← trimOne depth c with
      | none =>
        some (some (collapse d sx sy (giveSpace d (c.sz d + 1) previous).reverse))
      | some c' =>
        let siblings :=
          if paneCount c' = 0 then giveSpace d (c.sz d + 1) previous else previous
        some (some (.node d sx sy (c' :: siblings).reverse))

def trim : Nat → Cell → Option Cell
  | 0, c => some c
  | extra + 1, c => do
    let remaining ← trimOne (maxDepth + 1) c
    trim extra (← remaining)

inductive Selection where
  | done (root : Cell)
  | refused
  | undefined

def prepare (panes : Nat) (root : Cell) : Selection :=
  let count := paneCount root
  if panes = 0 || panes > count then .refused
  else
    match trim (count - panes) root with
    | none => .undefined
    | some root =>
      match validate root with
      | none => .refused
      | some root => .done root

def select (input : String) (panes : List Nat) : Selection :=
  match construct input.toList with
  | none => .refused
  | some root =>
    match prepare panes.length root with
    | .done root => .done (root.assignIds panes).1
    | .refused => .refused
    | .undefined => .undefined

mutual
def TilingShape : Cell → Prop
  | .pane _ sx sy => 1 ≤ sx ∧ 1 ≤ sy
  | .node _ _ _ children => 2 ≤ children.length ∧ TilingShapeList children
def TilingShapeList : List Cell → Prop
  | [] => True
  | child :: rest => TilingShape child ∧ TilingShapeList rest
end

def PreparedShape (count : Nat) (parsed : Cell) : Prop :=
  ∀ trimmed compact,
    0 < count → count ≤ paneCount parsed →
    trim (paneCount parsed - count) parsed = some trimmed →
    removeEmpty trimmed = some compact →
    layoutCheck (repairRoot compact) = true →
    TilingShape compact

def SafeFor (input : String) (count : Nat) : Prop :=
  ∀ parsed, construct input.toList = some parsed → PreparedShape count parsed

def SafeInput (input : String) : Prop := ∀ count, SafeFor input count

mutual
def tilingShapeb : Cell → Bool
  | .pane _ sx sy => decide (1 ≤ sx) && decide (1 ≤ sy)
  | .node _ _ _ children => decide (2 ≤ children.length) && tilingShapeListb children
def tilingShapeListb : List Cell → Bool
  | [] => true
  | child :: rest => tilingShapeb child && tilingShapeListb rest
end

def rootSizesFit : Cell → Bool
  | .pane .. => true
  | .node d sx sy children =>
    children.getLast?.all fun last =>
      !(pick d sx sy == span d children && pick d.flip sx sy == last.sz d.flip + 1) &&
        layoutCheckList d (last.sz d.flip) children

def tilingCandidate (trimmed : Cell) : Bool :=
  (removeEmpty trimmed).all fun c => !rootSizesFit c || tilingShapeb c

def tilingPrefixes : Nat → Cell → Bool
  | 0, _ => true
  | fuel + 1, c =>
    tilingCandidate c && ((trimOne (maxDepth + 1) c).join).all (tilingPrefixes fuel)

def tilingInputFor (input : String) (count : Nat) : Bool :=
  (construct input.toList).all fun parsed =>
    if 0 < count ∧ count ≤ paneCount parsed then
      (trim (paneCount parsed - count) parsed).all tilingCandidate
    else true

def tilingInput (input : String) : Bool :=
  (construct input.toList).all fun parsed => tilingPrefixes (paneCount parsed) parsed

end LayoutV1

end Tmuxspec
