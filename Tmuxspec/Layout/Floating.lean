import Tmuxspec.Layout.Json
import Tmuxspec.Layout.Str

namespace Tmuxspec.Floating

def rect (x y : Int) (w h : Nat) : Rect :=
  ⟨(x % 4294967296).toNat, (y % 4294967296).toNat, w, h⟩

def atX (r : Rect) : Int := signedOffset32 r.x

def atY (r : Rect) : Int := signedOffset32 r.y

def relocate (r : Rect) (x y : Int) : Rect := rect x y r.w r.h

inductive Tree where
  | pane (id : Nat) (geometry : Rect) (floating : Bool)
  | node (axis : Dir) (geometry : Rect) (children : List Tree)
deriving Repr, Inhabited

def Tree.geometry : Tree → Rect
  | .pane _ r _ | .node _ r _ => r

mutual
def Tree.fromCell (x y : Nat) : Cell → Tree
  | .pane id w h => .pane id ⟨x, y, w, h⟩ false
  | .node d w h cs => .node d ⟨x, y, w, h⟩ (fromCells d x y cs)
def Tree.fromCells (d : Dir) (x y : Nat) : List Cell → List Tree
  | [] => []
  | c :: cs => fromCell x y c :: fromCells d (stepX d x c) (stepY d y c) cs
end

mutual
def Tree.tiles : Tree → Option Cell
  | .pane id r floating => if floating then none else some (.pane id r.w r.h)
  | .node d r cs =>
    match tilesList cs with
    | [] => none
    | [c] => some c
    | cs => some (.node d r.w r.h cs)
def Tree.tilesList : List Tree → List Cell
  | [] => []
  | c :: cs => c.tiles.toList ++ tilesList cs
end

mutual
def Tree.leaves : Tree → List (Nat × (Rect × Bool))
  | .pane id r floating => [(id, r, floating)]
  | .node _ _ cs => leavesList cs
def Tree.leavesList : List Tree → List (Nat × (Rect × Bool))
  | [] => []
  | c :: cs => c.leaves ++ leavesList cs
end

def Tree.lookup (t : Tree) (id : Nat) : Option (Rect × Bool) :=
  t.leaves.lookup id

def Tree.isFloat (t : Tree) (id : Nat) : Bool :=
  (t.lookup id).any Prod.snd

mutual
def Tree.editFloat (t : Tree) (id : Nat) (f : Rect → Rect) : Tree :=
  match t with
  | .pane key r floating =>
    .pane key (if floating && key == id then f r else r) floating
  | .node dir r cs => .node dir r (editFloats cs id f)
def Tree.editFloats (cs : List Tree) (id : Nat) (f : Rect → Rect) : List Tree :=
  match cs with
  | [] => []
  | c :: cs => c.editFloat id f :: editFloats cs id f
end

mutual
def Tree.insertAfter (t : Tree) (anchor : Nat) (leaf : Tree) : Option Tree :=
  match t with
  | .pane id r _ =>
    if id == anchor then some (.node .tb r [t, leaf]) else none
  | .node d r cs => (insertAfterChild cs anchor leaf).map (.node d r)
def Tree.insertAfterChild (cs : List Tree) (anchor : Nat) (leaf : Tree) : Option (List Tree) :=
  match cs with
  | [] => none
  | c :: cs =>
    match c with
    | .pane id _ _ =>
      if id == anchor then some (c :: leaf :: cs)
      else (insertAfterChild cs anchor leaf).map (c :: ·)
    | .node _ _ _ =>
      match c.insertAfter anchor leaf with
      | some out => some (out :: cs)
      | none => (insertAfterChild cs anchor leaf).map (c :: ·)
end

mutual
def Tree.render (ids zOrder : List Nat) (focus : Focus) (base : Nat) : Tree → Option (List Char)
  | .pane id r floating => do
    let i ← ids.idxOf? id
    let z ← if floating then (zOrder.idxOf? id).map (fun rank =>
      ",\"z\":".toList ++ Nat.toDigits 10 rank) else some []
    return LayoutV2.header 'p' r ++ LayoutV2.renderMark (LayoutV2.paneMark focus id) ++
      ",\"i\":".toList ++ Nat.toDigits 10 (base + i) ++ z ++
      ",\"I\":\"%".toList ++ Nat.toDigits 10 id ++ "\"}".toList
  | .node d r cs =>
    if cs.isEmpty then none else do
      let children ← renderChildren ids zOrder focus base cs
      return LayoutV2.header (if d == .lr then 'h' else 'v') r ++
        ",\"c\":[".toList ++ children ++ "]}".toList
def Tree.renderChildren (ids zOrder : List Nat) (focus : Focus) (base : Nat) :
    List Tree → Option (List Char)
  | [] => some []
  | c :: cs => do
    let head ← c.render ids zOrder focus base
    let tail ← renderChildren ids zOrder focus base cs
    return head ++ (if cs.isEmpty then [] else [',']) ++ tail
end

def Tree.printV1 (t : Tree) : String :=
  t.tiles.elim "0000," LayoutV1.print

def Tree.printV2 (t : Tree) (ids zOrder : List Nat) (focus : Focus) (base : Nat) : Option String :=
  (t.render ids (zOrder.filter t.isFloat) focus base).map fun body =>
    String.ofList ("\"V\":2,\"L\":".toList ++ body ++ ['}'] |>.cons '{')

structure Layout where
  root : Tree
  width : Nat
  height : Nat
  zOrder : List Nat
  actual : List (Nat × Rect) := []
  modal : Option Nat := none
  modalLast : Option Nat := none
  overZoom : List Nat := []
  memory : List (Nat × Rect) := []
  live : Option (Nat × Tree) := none
  liveApplied : List (Nat × Rect) := []
deriving Repr, Inhabited

def Layout.rank (l : Layout) (id : Nat) : Nat :=
  ((l.zOrder.takeWhile (· != id)).filter l.root.isFloat).length

def adjustBorderStatus (status : Int) (r : Rect) : Rect :=
  { r with
    y := r.y + (if status == 1 then 1 else 0)
    h := if r.h > 1 then r.h - 1 else r.h }

mutual
def Tree.edgeTiled (top : Bool) : Tree → List Nat
  | .pane id _ floating => if floating then [] else [id]
  | .node dir _ children => edgeTiledChildren top dir children
def Tree.edgeTiledChildren (top : Bool) (dir : Dir) : List Tree → List Nat
  | [] => []
  | child :: rest =>
    if dir == .lr then child.edgeTiled top ++ edgeTiledChildren top dir rest
    else if top then
      let panes := child.edgeTiled top
      if panes.isEmpty then edgeTiledChildren top dir rest else panes
    else
      let panes := edgeTiledChildren top dir rest
      if panes.isEmpty then child.edgeTiled top else panes
end

def Layout.fix (l : Layout) : Layout :=
  { l with actual := l.root.leaves.map fun (key, geometry, _) => (key, geometry) }

def Layout.fixStatus (status : Int) (l : Layout) : Layout :=
  let bordered := if status == 1 || status == 2 then l.root.edgeTiled (status == 1) else []
  { l with actual := l.root.leaves.map fun (key, geometry, floating) =>
      (key, if !floating && bordered.contains key then adjustBorderStatus status geometry else geometry) }

def Layout.reorder (l : Layout) (order : List Nat) : Layout := { l with zOrder := order }

def Layout.edit (l : Layout) (id : Nat) (r : Rect) : Layout :=
  { l with root := l.root.editFloat id (fun _ => r) }

end Tmuxspec.Floating
