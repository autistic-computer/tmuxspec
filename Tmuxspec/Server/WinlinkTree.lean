namespace Tmuxspec.Server

inductive WinlinkTree where
  | empty
  | node (red : Bool) (left : WinlinkTree) (key : Nat) (right : WinlinkTree)
deriving DecidableEq, Repr, Inhabited

namespace WinlinkTree

def red : WinlinkTree → Bool
  | .empty => false
  | .node color .. => color

def paint (color : Bool) : WinlinkTree → WinlinkTree
  | .empty => .empty
  | .node _ left key right => .node color left key right

def inorder : WinlinkTree → List Nat
  | .empty => []
  | .node _ left key right => left.inorder ++ key :: right.inorder

def balanceLeft (color : Bool) (left : WinlinkTree) (key : Nat) (right : WinlinkTree) :
    WinlinkTree :=
  match color, left with
  | false, .node true (.node true a x b) y c =>
    if right.red then .node true (left.paint false) key (right.paint false)
    else .node false (.node true a x b) y (.node true c key right)
  | false, .node true a x (.node true b y c) =>
    if right.red then .node true (left.paint false) key (right.paint false)
    else .node false (.node true a x b) y (.node true c key right)
  | _, _ => .node color left key right

def balanceRight (color : Bool) (left : WinlinkTree) (key : Nat) (right : WinlinkTree) :
    WinlinkTree :=
  match color, right with
  | false, .node true a y (.node true b z c) =>
    if left.red then .node true (left.paint false) key (right.paint false)
    else .node false (.node true left key a) y (.node true b z c)
  | false, .node true (.node true a y b) z c =>
    if left.red then .node true (left.paint false) key (right.paint false)
    else .node false (.node true left key a) y (.node true b z c)
  | _, _ => .node color left key right

def insertRaw (key : Nat) : WinlinkTree → WinlinkTree
  | .empty => .node true .empty key .empty
  | .node color left old right =>
    if key < old then balanceLeft color (insertRaw key left) old right
    else if old < key then balanceRight color left old (insertRaw key right)
    else .node color left old right

def insert (tree : WinlinkTree) (key : Nat) : WinlinkTree := (insertRaw key tree).paint false

def restoreLeftBlack (color : Bool) (left : WinlinkTree) (key : Nat) :
    WinlinkTree → Bool × WinlinkTree
  | .node _ inner sibling (.node true a outer b) =>
    (false, .node color (.node false left key inner) sibling (.node false a outer b))
  | .node _ (.node true a near b) sibling outer =>
    (false, .node color (.node false left key a) near (.node false b sibling outer))
  | right => (!color, .node false left key (right.paint true))

def restoreLeft (color : Bool) (left : WinlinkTree) (key : Nat) :
    WinlinkTree → Bool × WinlinkTree
  | .node true inner sibling outer =>
    let (_, left) := restoreLeftBlack true left key inner
    (false, .node false left sibling outer)
  | right => restoreLeftBlack color left key right

def restoreRightBlack (color : Bool) : WinlinkTree → Nat → WinlinkTree → Bool × WinlinkTree
  | .node _ (.node true a outer b) sibling inner, key, right =>
    (false, .node color (.node false a outer b) sibling (.node false inner key right))
  | .node _ outer sibling (.node true a near b), key, right =>
    (false, .node color (.node false outer sibling a) near (.node false b key right))
  | left, key, right => (!color, .node false (left.paint true) key right)

def restoreRight (color : Bool) : WinlinkTree → Nat → WinlinkTree → Bool × WinlinkTree
  | .node true outer sibling inner, key, right =>
    let (_, right) := restoreRightBlack true inner key right
    (false, .node false outer sibling right)
  | left, key, right => restoreRightBlack color left key right

def promote (color : Bool) (child : WinlinkTree) : Bool × WinlinkTree :=
  (!color && !child.red, if color then child else child.paint false)

def keepLeft (color deficit : Bool) (left : WinlinkTree) (key : Nat) (right : WinlinkTree) :
    Bool × WinlinkTree :=
  if deficit then restoreLeft color left key right else (false, .node color left key right)

def keepRight (color deficit : Bool) (left : WinlinkTree) (key : Nat) (right : WinlinkTree) :
    Bool × WinlinkTree :=
  if deficit then restoreRight color left key right else (false, .node color left key right)

def pullMinimum : WinlinkTree → Option (Nat × Bool × WinlinkTree)
  | .empty => none
  | .node color .empty key right =>
    let (deficit, rest) := promote color right
    some (key, deficit, rest)
  | .node color left key right => do
    let (minimum, deficit, rest) ← pullMinimum left
    let (deficit, tree) := keepLeft color deficit rest key right
    return (minimum, deficit, tree)

def eraseHere (color : Bool) (left : WinlinkTree) (key : Nat) (right : WinlinkTree) :
    Bool × WinlinkTree :=
  match left, right with
  | .empty, _ => promote color right
  | _, .empty => promote color left
  | _, _ =>
    match pullMinimum right with
    | none => (false, .node color left key right)
    | some (next, deficit, rest) => keepRight color deficit left next rest

def eraseRaw (key : Nat) : WinlinkTree → Bool × WinlinkTree
  | .empty => (false, .empty)
  | .node color left old right =>
    if key < old then
      let (deficit, rest) := eraseRaw key left
      keepLeft color deficit rest old right
    else if old < key then
      let (deficit, rest) := eraseRaw key right
      keepRight color deficit left old rest
    else eraseHere color left old right

def erase (tree : WinlinkTree) (key : Nat) : WinlinkTree := (eraseRaw key tree).2.paint false

def fromKeys (keys : List Nat) : WinlinkTree := keys.foldl insert .empty

def roots : Nat → WinlinkTree → List Nat
  | 0, _ | _, .empty => []
  | fuel + 1, .node color left key right =>
    key :: roots fuel ((eraseHere color left key right).2.paint false)

end WinlinkTree

end Tmuxspec.Server
