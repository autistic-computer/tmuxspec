import Tmuxspec.Layout.Str

namespace Tmuxspec

open Cell

def newPaneSize (extra previous : Nat) (c : Cell) (t : Dir) (size countLeft sizeLeft : Nat) : Nat :=
  if countLeft = 1 then sizeLeft
  else
    let available := check extra t c
    let floor := 2 * (countLeft - 1)
    let least := if floor < c.sz t - available then c.sz t - available else floor
    let scaled := c.sz t * size / previous
    let capped := if least ≤ sizeLeft ∧ sizeLeft - least < scaled then sizeLeft - least else scaled
    if capped < 1 then 1 else capped

namespace Cell

def tiledPart (c : Cell) : Cell := (LayoutV1.removeEmpty c).getD c

def isNode : Cell → Bool
  | pane _ _ _ => false
  | node _ _ _ _ => true

mutual
def refitTo (extra nsx nsy : Nat) : Cell → Option Cell
  | pane id _ _ => some (pane id nsx nsy)
  | node d _ _ cs =>
    (refitList extra d (pick d.flip nsx nsy) (span d cs - 1) (pick d nsx nsy) cs.length
      (pick d nsx nsy) cs).map (node d nsx nsy)
def refitList (extra : Nat) (d : Dir) (cross prev size : Nat) : Nat → Nat → List Cell → Option (List Cell)
  | _, _, [] => some []
  | countLeft, available, c :: cs =>
    let ns := newPaneSize extra prev c d size countLeft available
    if countLeft ≠ 1 ∧ available < ns + 1 then none
    else
      match
        (match d with
          | .lr => refitTo extra ns cross c
          | .tb => refitTo extra cross ns c),
        refitList extra d cross prev size (countLeft - 1) (available - (ns + 1)) cs with
      | some c', some cs' => some (c' :: cs')
      | _, _ => none
end

mutual
def sizeCheck (extra : Nat) (t : Dir) (size : Nat) : Cell → Bool
  | pane _ _ _ => decide (1 ≤ size)
  | node d sx sy cs =>
    if d = t then
      if cs.isEmpty || size < cs.length * 2 - 1 then false
      else sizeCheckSame extra t (pick t sx sy) size cs.length size cs
    else sizeCheckCross extra t size cs
def sizeCheckSame (extra : Nat) (t : Dir) (previous size : Nat) : Nat → Nat → List Cell → Bool
  | _, _, [] => true
  | countLeft, available, c :: cs =>
    let ns := newPaneSize extra previous c.tiledPart t size countLeft available
    let used := if countLeft = 1 then ns else ns + 1
    if available < used then false
    else sizeCheck extra t ns c && sizeCheckSame extra t previous size (countLeft - 1) (available - used) cs
def sizeCheckCross (extra : Nat) (t : Dir) (size : Nat) : List Cell → Bool
  | [] => true
  | c :: cs => (!c.isNode || sizeCheck extra t size c) && sizeCheckCross extra t size cs
end

def cells : Cell → List Cell
  | pane _ _ _ => []
  | node _ _ _ cs => cs

def dirIs (t : Dir) : Cell → Bool
  | pane _ _ _ => false
  | node d _ _ _ => d == t

end Cell

inductive FullSplit where
  | noSpace
  | undefined
  | done (c : Cell)

def splitFullWith (extra : Nat) (canFit : Nat → Bool) (restore : Cell → Cell)
    (new : Nat) (t : Dir) (before : Bool) (size : Option Size) (root : Cell) : FullSplit :=
  let ss := root.sz t
  if ss < 3 then .noSpace
  else
    let s := splitSizes ss (size.map (Size.resolve ss)) before
    let keep := if before then s.2 else s.1
    let fresh := if before then s.1 else s.2
    if !canFit keep then .noSpace
    else
      let added := (pane new root.sx root.sy).resz t (fun _ => fresh)
      match refitTo extra (pick t keep root.sx) (pick t root.sy keep) root with
      | none => .undefined
      | some fitted =>
        let old := restore fitted
        if root.dirIs t then
          .done (node t root.sx root.sy (if before then added :: old.cells else old.cells ++ [added]))
        else
          .done (node t root.sx root.sy (if before then [added, old] else [old, added]))

def splitFull (extra new : Nat) (t : Dir) (before : Bool) (size : Option Size) (root : Cell) : FullSplit :=
  splitFullWith extra (fun n => sizeCheck extra t n root) id new t before size root

end Tmuxspec
