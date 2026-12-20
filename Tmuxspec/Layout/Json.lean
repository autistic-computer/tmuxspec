import Tmuxspec.Layout.Focus

namespace Tmuxspec

namespace LayoutV2

inductive PaneMark where
  | active
  | last (rank : Nat)
  | unmarked
deriving Repr, DecidableEq

structure Pane where
  id : Nat
  index : Nat
  mark : PaneMark
deriving Repr

inductive Snapshot where
  | pane (rect : Rect) (data : Pane)
  | node (dir : Dir) (rect : Rect) (children : List Snapshot)
deriving Repr

def paneMark (focus : Focus) (id : Nat) : PaneMark :=
  if id = focus.active then .active
  else match focus.last.idxOf? id with
    | some rank => .last rank
    | none => .unmarked

mutual
def snapshot (panes : List Nat) (focus : Focus) (base x y : Nat) : Cell → Option Snapshot
  | .pane id sx sy => do
    let index ← panes.idxOf? id
    return .pane ⟨x, y, sx, sy⟩ ⟨id, base + index, paneMark focus id⟩
  | .node dir sx sy children => do
    if children.isEmpty then none
    else
      let children ← snapshotList panes focus base dir x y children
      return .node dir ⟨x, y, sx, sy⟩ children
def snapshotList (panes : List Nat) (focus : Focus) (base : Nat) (dir : Dir) (x y : Nat) :
    List Cell → Option (List Snapshot)
  | [] => some []
  | child :: rest => do
    let first ← snapshot panes focus base x y child
    let tail ← snapshotList panes focus base dir (stepX dir x child) (stepY dir y child) rest
    return first :: tail
end

mutual
def Snapshot.leaves : Snapshot → List Pane
  | .pane _ data => [data]
  | .node _ _ children => leavesList children
def Snapshot.leavesList : List Snapshot → List Pane
  | [] => []
  | child :: rest => child.leaves ++ leavesList rest
end

def signedDigits : Int → List Char
  | .ofNat n => Nat.toDigits 10 n
  | .negSucc n => '-' :: Nat.toDigits 10 (n + 1)

def header (kind : Char) (r : Rect) : List Char :=
  "{\"t\":\"".toList ++ [kind] ++ "\",\"w\":".toList ++ Nat.toDigits 10 r.w ++
    ",\"h\":".toList ++ Nat.toDigits 10 r.h ++ ",\"x\":".toList ++ signedDigits (signedOffset32 r.x) ++
    ",\"y\":".toList ++ signedDigits (signedOffset32 r.y)

def renderMark : PaneMark → List Char
  | .active => ",\"a\":true".toList
  | .last rank => ",\"l\":".toList ++ Nat.toDigits 10 rank
  | .unmarked => []

mutual
def Snapshot.render : Snapshot → List Char
  | .pane r p =>
    header 'p' r ++ renderMark p.mark ++ ",\"i\":".toList ++ Nat.toDigits 10 p.index ++
      ",\"I\":\"%".toList ++ Nat.toDigits 10 p.id ++ "\"}".toList
  | .node dir r children =>
    header (match dir with | .lr => 'h' | .tb => 'v') r ++
      ",\"c\":[".toList ++ renderList children ++ "]}".toList
def Snapshot.renderList : List Snapshot → List Char
  | [] => []
  | child :: rest =>
    child.render ++ (if rest.isEmpty then [] else [',']) ++ renderList rest
end

def prepare (l : Layout) (f : Focus) (paneBaseIndex : Nat) : Option Snapshot :=
  snapshot l.paneIds f paneBaseIndex 0 0 l.root

def printChars (l : Layout) (f : Focus) (paneBaseIndex : Nat) : Option (List Char) :=
  (prepare l f paneBaseIndex).map fun root => "{\"V\":2,\"L\":".toList ++ root.render ++ ['}']

end LayoutV2

def printV2 (l : Layout) (f : Focus) (paneBaseIndex : Nat) : Option String :=
  (LayoutV2.printChars l f paneBaseIndex).map String.ofList

end Tmuxspec
