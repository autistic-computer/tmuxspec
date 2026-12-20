import Tmuxspec.Layout.FloatingGeometry

namespace Tmuxspec.Floating

def Tree.tiled (t : Tree) : Bool := t.tiles.isSome

def withSize (r : Rect) (d : Dir) (n : Nat) : Rect :=
  if d == .lr then { r with w := n } else { r with h := n }

def dimension (r : Rect) (d : Dir) : Nat := pick d r.w r.h

def Tree.resized (t : Tree) (r : Rect) : Tree :=
  match t with
  | .pane id _ f => .pane id r f
  | .node d _ cs => .node d r cs

mutual
def Tree.fixOffsets (t : Tree) (x y : Nat) : Tree :=
  match t with
  | .pane id r f =>
    if f then t else .pane id { r with x, y } false
  | .node d r cs => .node d { r with x, y } (fixChildren d cs x y)
def Tree.fixChildren (d : Dir) (cs : List Tree) (x y : Nat) : List Tree :=
  match cs with
  | [] => []
  | c :: cs =>
    if !c.tiled then c :: fixChildren d cs x y
    else c.fixOffsets x y :: fixChildren d cs
      (x + pick d (c.geometry.w + 1) 0) (y + pick d 0 (c.geometry.h + 1))
end

mutual
def Tree.mapIds (f : Nat → Nat) : Tree → Tree
  | .pane id r floating => .pane (f id) r floating
  | .node d r cs => .node d r (mapChildrenIds f cs)
def Tree.mapChildrenIds (f : Nat → Nat) : List Tree → List Tree
  | [] => []
  | c :: cs => c.mapIds f :: mapChildrenIds f cs
end

def Tree.isPane (id : Nat) : Tree → Bool
  | .pane key _ _ => key == id
  | .node .. => false

mutual
def Tree.grow (t : Tree) (d : Dir) (n : Nat) : Tree :=
  match t with
  | .pane id r f => .pane id (withSize r d (dimension r d + n)) f
  | .node axis r cs =>
    let count := (cs.filter Tree.tiled).length
    let same := axis == d
    .node axis (withSize r d (dimension r d + n))
      (growChildren cs d (if same then n / count else n) (if same then n % count else 0))
def Tree.growChildren (cs : List Tree) (d : Dir) (base remainder : Nat) : List Tree :=
  match cs with
  | [] => []
  | c :: cs =>
    if c.tiled then c.grow d (base + if remainder > 0 then 1 else 0) ::
      growChildren cs d base (remainder - 1)
    else c :: growChildren cs d base remainder
end

def Tree.growLeftmost : List Tree → Dir → Nat → Option (List Tree)
  | [], _, _ => none
  | c :: cs, d, n =>
    if c.tiled then some (c.grow d n :: cs) else (growLeftmost cs d n).map (c :: ·)

def Tree.redistribute (past next : List Tree) (d : Dir) (n : Nat) :
    Option (List Tree × List Tree) :=
  match growLeftmost next d n with
  | some cs => some (past, cs)
  | none => (growLeftmost past d n).map (·, next)

mutual
def Tree.extract (t : Tree) (id : Nat) (convert : Option Rect) (root : Bool := true) :
    Option Tree :=
  match t with
  | .pane key _ f =>
    if key == id && !f then convert.map fun r => .pane id r true else none
  | .node d r cs => do
    let (children, emptied) ← extractChildren cs [] d id convert
    return match children with
    | [only] => if convert.isNone && cs.any (Tree.isPane id) then only else .node d (if emptied && !root then ⟨0, 0, 0, 0⟩ else r) children
    | _ => .node d (if emptied && !root then ⟨0, 0, 0, 0⟩ else r) children
def Tree.extractChildren (cs past : List Tree) (d : Dir) (id : Nat)
    (convert : Option Rect) : Option (List Tree × Bool) :=
  match cs with
  | [] => none
  | c :: cs =>
    let release := fun replacement =>
      let room := c.tiled && !replacement.any Tree.tiled
      let amount := dimension c.geometry d + 1
      let possible := if room then redistribute past cs d amount else none
      let (past, rest) := possible.getD (past, cs)
      (past.reverse ++ replacement ++ rest, room && possible.isNone)
    if c.isPane id then
      if convert.isSome && !c.tiled then none
      else some (release ((convert.map fun r => .pane id r true).toList))
    else
      match c.extract id convert false with
      | some edited => some (release [edited])
      | none => extractChildren cs (c :: past) d id convert
end

def Tree.floatPane (t : Tree) (id : Nat) (rect : Rect) : Option Tree :=
  (t.extract id (some rect)).map (·.fixOffsets 0 0)

def Tree.close (t : Tree) (id : Nat) : Option Tree :=
  (t.extract id none).map (·.fixOffsets 0 0)

def Tree.splitLeaf (t : Tree) (id : Nat) (axis : Dir) (before : Bool)
    (size : Option Size) : Option (Tree × Tree) := do
  let .pane old r false := t | none
  let (w, h) := (r.w, r.h)
  let (first, second) ← Tmuxspec.splitLeaf id axis before size (.pane old w h)
  let located := fun (cell : Cell) (x y : Nat) => Tree.fromCell x y cell
  return (located first r.x r.y, located second (stepX axis r.x first)
    (stepY axis r.y first))

mutual
def Tree.splitTiled (t : Tree) (target new : Nat) (axis : Dir) (before : Bool)
    (size : Option Size) : Option Tree :=
  match t with
  | .pane id r _ => do
    if id != target then none else
      let (a, b) ← t.splitLeaf new axis before size
      return .node axis r [a, b]
  | .node d r cs => (splitTiledChildren cs d target new axis before size).map (.node d r)
def Tree.splitTiledChildren (cs : List Tree) (d : Dir) (target new : Nat)
    (axis : Dir) (before : Bool) (size : Option Size) : Option (List Tree) :=
  match cs with
  | [] => none
  | c :: cs =>
    if d == axis && c.isPane target then
      (c.splitLeaf new axis before size).map fun (a, b) => a :: b :: cs
    else match c.splitTiled target new axis before size with
      | some after => some (after :: cs)
      | none => (splitTiledChildren cs d target new axis before size).map (c :: ·)
end

mutual
def Tree.restoreTileSizes (t : Tree) (geometries : List (Nat × Rect)) : Tree :=
  match t with
  | .pane id r false => .pane id ((geometries.lookup id).getD r) false
  | .pane .. => t
  | .node d r cs =>
    let cs := restoreChildren cs geometries
    let tiles := cs.filter Tree.tiled
    match tiles with
    | [] => .node d r cs
    | first :: _ =>
      let extent := (tiles.foldl (fun k c => k + dimension c.geometry d + 1) 0) - 1
      .node d (withSize (withSize r d extent) d.flip (dimension first.geometry d.flip)) cs
def Tree.restoreChildren (cs : List Tree) (geometries : List (Nat × Rect)) : List Tree :=
  match cs with
  | [] => []
  | c :: cs => c.restoreTileSizes geometries :: restoreChildren cs geometries
end

def Tree.repairRoot (t : Tree) : Tree :=
  match t with
  | .pane .. => t
  | .node axis size cs =>
    let relevant := cs.filter Tree.tiled
    match relevant.getLast? with
    | none => t
    | some last =>
      let span := (relevant.foldl (fun extent c => extent + dimension c.geometry axis + 1) 0) - 1
      t.resized (withSize (withSize size axis span) axis.flip (dimension last.geometry axis.flip))

mutual
def Tree.geometryFits : Tree → Bool
  | .pane .. => true
  | .node axis size cs =>
    let tiled := cs.filter Tree.tiled
    tiled.isEmpty || ((tiled.foldl (fun span c => span + dimension c.geometry axis + 1) 0) - 1 ==
      dimension size axis && childrenGeometryFits cs axis (dimension size axis.flip))
def Tree.childrenGeometryFits (cs : List Tree) (axis : Dir) (cross : Nat) : Bool :=
  match cs with
  | [] => true
  | c :: rest =>
    (!c.tiled || (dimension c.geometry axis.flip == cross && c.geometryFits)) &&
      childrenGeometryFits rest axis cross
end

def Tree.trim : Nat → Tree → Option Tree
  | 0, t => some t
  | n + 1, t => do
    let leaf ← t.leaves.getLast?
    let shorter ← t.close leaf.1
    trim n shorter

def Tree.clampFloat (t : Tree) (width height : Nat) (pad : Nat → Nat) : Tree :=
  (t.leaves.filter (fun (_, _, floating) => floating)).foldl (fun root (id, r, _) =>
    let padding := pad id
    let clamp := fun extent size coordinate =>
      let size := max 1 (min size (extent - 2 * padding))
      let edge := (coordinate + size + padding) % 4294967296
      let coordinate := if edge > extent then
        if size + 2 * padding >= extent then padding else extent - size - padding
      else coordinate
      (coordinate, size)
    let (x, w) := clamp width r.w r.x
    let (y, h) := clamp height r.h r.y
    root.editFloat id (fun _ => ⟨x, y, w, h⟩)) t

end Tmuxspec.Floating
