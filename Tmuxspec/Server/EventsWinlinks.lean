import Tmuxspec.Server.Types

namespace Tmuxspec.Server.Events

inductive LinkTree where
  | empty
  | node (red : Bool) (left : LinkTree) (link : Winlink) (right : LinkTree)

namespace LinkTree

def red : LinkTree → Bool
  | .empty => false
  | .node color .. => color

def paint (color : Bool) : LinkTree → LinkTree
  | .empty => .empty
  | .node _ left link right => .node color left link right

def appendRight (link : Winlink) : LinkTree → LinkTree
  | .empty => .node true .empty link .empty
  | .node color left root right =>
    match color, appendRight link right with
    | false, .node true middle parent (.node true inner child far) =>
      if left.red then
        .node true (left.paint false) root (.node false middle parent (.node true inner child far))
      else
        .node false (.node true left root middle) parent (.node true inner child far)
    | color, right => .node color left root right

def restoreLeftBlack (color : Bool) (left : LinkTree) (root : Winlink) :
    LinkTree → Bool × LinkTree
  | .node _ inner sibling (.node true a outer b) =>
    (false, .node color (.node false left root inner) sibling (.node false a outer b))
  | .node _ (.node true a near b) sibling outer =>
    (false, .node color (.node false left root a) near (.node false b sibling outer))
  | right => (!color, .node false left root (right.paint true))

def restoreLeft (color : Bool) (left : LinkTree) (root : Winlink) :
    LinkTree → Bool × LinkTree
  | .node true inner sibling outer =>
    let (_, left) := restoreLeftBlack true left root inner
    (false, .node false left sibling outer)
  | right => restoreLeftBlack color left root right

def restoreRightBlack (color : Bool) : LinkTree → Winlink → LinkTree → Bool × LinkTree
  | .node _ (.node true a outer b) sibling inner, root, right =>
    (false, .node color (.node false a outer b) sibling (.node false inner root right))
  | .node _ outer sibling (.node true a near b), root, right =>
    (false, .node color (.node false outer sibling a) near (.node false b root right))
  | left, root, right => (!color, .node false (left.paint true) root right)

def restoreRight (color : Bool) : LinkTree → Winlink → LinkTree → Bool × LinkTree
  | .node true outer sibling inner, root, right =>
    let (_, right) := restoreRightBlack true inner root right
    (false, .node false outer sibling right)
  | left, root, right => restoreRightBlack color left root right

def pullMinimum : LinkTree → Option (Winlink × Bool × LinkTree)
  | .empty => none
  | .node color .empty link right =>
    some (link, !color && !right.red, if color then right else right.paint false)
  | .node color left link right => do
    let (minimum, deficit, left) ← pullMinimum left
    let (deficit, tree) := if deficit then restoreLeft color left link right
      else (false, .node color left link right)
    return (minimum, deficit, tree)

def takeRoot : LinkTree → Option (Winlink × LinkTree)
  | .empty => none
  | .node _ .empty link right => some (link, right.paint false)
  | .node _ left link right =>
    match pullMinimum right with
    | none => some (link, left.paint false)
    | some (next, deficit, right) =>
      let tree := if deficit then (restoreRight false left next right).2
        else .node false left next right
      some (link, tree.paint false)

def roots : Nat → LinkTree → List Winlink
  | 0, _ => []
  | fuel + 1, tree =>
    match tree.takeRoot with
    | none => []
    | some (link, rest) => link :: roots fuel rest

end LinkTree

def ascendingWinlinkOrder (links : List Winlink) : List Winlink :=
  let tree := links.foldl (fun tree link => (tree.appendRight link).paint false) LinkTree.empty
  tree.roots links.length

end Tmuxspec.Server.Events
