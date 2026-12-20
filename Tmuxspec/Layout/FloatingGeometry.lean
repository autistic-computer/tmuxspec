import Tmuxspec.Layout.Floating

namespace Tmuxspec.Floating

def uint32 (n : Int) : Nat := (n % 4294967296).toNat

def cascadeAxis (explicit : Option Int) (previous step content pad limit : Int) : Int × Int :=
  match explicit with
  | some coordinate => (coordinate + pad, previous)
  | none =>
    let next := if previous == 0 || previous + step + content + pad > limit then step
      else previous + step
    (next, next)

def splitAxisClamp (low high pad offset size : Int) : Int :=
  min (max offset (low + pad)) (high - size - pad)

def splitAxisOverflow (low high pad oldOffset newOffset size : Int) :
    (Int × Int) × (Int × Int) :=
  if low > newOffset - pad then
    let space := oldOffset + size - low - 3 * pad + 1
    let half := space.tdiv 2
    let near := low + pad
    ((near + half + 2 * pad, half - (if space % 2 == 0 then 1 else 0)), (near, half))
  else if high < newOffset + size + pad then
    let space := high - oldOffset - 3 * pad + 1
    let half := space.tdiv 2
    ((oldOffset, half), (oldOffset + half + 2 * pad, half - (if space % 2 == 0 then 1 else 0)))
  else ((oldOffset, size), (newOffset, size))

def splitFloat (old : Rect) (width height : Nat) (axis : Dir)
    (pad : Int) (before full : Bool) : Option (Rect × Rect) := do
  let right : Int := Int.ofNat width - 3
  let bottom : Int := Int.ofNat height - 1
  let x := splitAxisClamp 3 right pad (atX old) old.w
  let y := splitAxisClamp 1 bottom pad (atY old) old.h
  let sign : Int := if before then -1 else 1
  let xx := if axis == .lr then x + sign * (old.w + 2 * pad) else x
  let yy := if axis == .tb then y + sign * (old.h + 2 * pad) else y
  let xOverflow := 3 > xx - pad || right < xx + Int.ofNat old.w + pad
  let ((x, w), (xx, ww)) := splitAxisOverflow 3 right pad x xx old.w
  let ((y, h), (yy, hh)) :=
    if xOverflow then ((y, Int.ofNat old.h), (yy, Int.ofNat old.h))
    else splitAxisOverflow 1 bottom pad y yy old.h
  let (xx, yy, ww, hh) :=
    if !full then (xx, yy, ww, hh)
    else if axis == .lr then
      if before then (3 + pad, 1 + pad, x - 3 - 3 * pad, bottom - 1 - 2 * pad)
      else (xx, 1 + pad, right - xx - pad, bottom - 1 - 2 * pad)
    else if before then (3 + pad, 1 + pad, right - 3 - 2 * pad, y - 1 - 3 * pad)
    else (3 + pad, yy, right - 3 - 2 * pad, bottom - yy - pad)
  if [w, h, ww, hh].any (fun dim => uint32 dim == 0) then none
  else some (rect x y (uint32 w) (uint32 h), rect xx yy (uint32 ww) (uint32 hh))

def namedPosition (width height : Nat) (r : Rect) (pad : Int) (name : String) : Option (Int × Int) := do
  let dx := Int.ofNat width - r.w
  let dy := Int.ofNat height - r.h
  let raw := name.replace "centre" "center"
  let (x, y) ← match raw with
    | "top-left" => some (pad, pad)
    | "top-center" => some (dx.tdiv 2, pad)
    | "top-right" => some (dx - pad, pad)
    | "center-left" => some (pad, dy.tdiv 2)
    | "center" => some (dx.tdiv 2, dy.tdiv 2)
    | "center-right" => some (dx - pad, dy.tdiv 2)
    | "bottom-left" => some (pad, dy - pad)
    | "bottom-center" => some (dx.tdiv 2, dy - pad)
    | "bottom-right" => some (dx - pad, dy - pad)
    | "top-left-center" => some (Int.ofNat (width / 4) - r.w / 2, Int.ofNat (height / 4) - r.h / 2)
    | "top-right-center" => some (Int.ofNat (3 * width / 4) - r.w / 2, Int.ofNat (height / 4) - r.h / 2)
    | "bottom-left-center" => some (Int.ofNat (width / 4) - r.w / 2, Int.ofNat (3 * height / 4) - r.h / 2)
    | "bottom-right-center" => some (Int.ofNat (3 * width / 4) - r.w / 2, Int.ofNat (3 * height / 4) - r.h / 2)
    | _ => none
  return (x, y)

def moveInOrder (xs : List Nat) (id pos : Nat) : List Nat :=
  let rest := xs.erase id
  rest.take pos ++ id :: rest.drop pos

def Layout.insertRank (l : Layout) (id index : Nat) : List Nat :=
  let rest := l.zOrder.erase id
  let pos := ((rest.takeWhile l.root.isFloat).take index).length
  moveInOrder l.zOrder id pos

def Layout.namedOrder (l : Layout) (id : Nat) (name : String) : Option (List Nat) :=
  let index := l.zOrder.idxOf id
  let canBackward := l.zOrder[index + 1]?.any l.root.isFloat
  match name with
  | "front" => some (moveInOrder l.zOrder id 0)
  | "back" => some (l.insertRank id l.zOrder.length)
  | "forward" => some (moveInOrder l.zOrder id (index - 1))
  | "forward-loop" =>
    some (if index == 0 then l.insertRank id l.zOrder.length else moveInOrder l.zOrder id (index - 1))
  | "backward" => some (if canBackward then moveInOrder l.zOrder id (index + 1) else l.zOrder)
  | "backward-loop" => some (moveInOrder l.zOrder id (if canBackward then index + 1 else 0))
  | _ => none

def rankPosition (isFloat isShown : Nat → Bool) (index : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, n =>
    if !isFloat x then 0
    else if !isShown x then 1 + rankPosition isFloat isShown index xs n
    else if n >= index then 0
    else 1 + rankPosition isFloat isShown index xs (n + 1)

def Layout.insertRankWith (l : Layout) (visible : Tree) (id index : Nat) : List Nat :=
  let rest := l.zOrder.erase id
  let pos := rankPosition l.root.isFloat (fun x => (visible.lookup x).isSome) index rest 0
  moveInOrder l.zOrder id pos

def Layout.namedOrderWith (l : Layout) (visible : Tree) (id : Nat) (name : String) :
    Option (List Nat) :=
  let isShown := fun x => (visible.lookup x).isSome
  let index := l.zOrder.idxOf id
  let prevPos := ((l.zOrder.take index).zipIdx.filter (fun (x, _) => isShown x)).getLast?.map Prod.snd
  let nextPos := ((l.zOrder.drop (index + 1)).zipIdx.filter (fun (x, _) => isShown x)).head?.bind
    fun (x, off) => if visible.isFloat x then some (index + 1 + off) else none
  match name with
  | "front" => some (moveInOrder l.zOrder id 0)
  | "back" => some (l.insertRank id l.zOrder.length)
  | "forward" => some (prevPos.elim l.zOrder (moveInOrder l.zOrder id))
  | "forward-loop" => some (prevPos.elim (l.insertRank id l.zOrder.length) (moveInOrder l.zOrder id))
  | "backward" => some (nextPos.elim l.zOrder (moveInOrder l.zOrder id))
  | "backward-loop" => some (moveInOrder l.zOrder id (nextPos.getD 0))
  | _ => none

end Tmuxspec.Floating
