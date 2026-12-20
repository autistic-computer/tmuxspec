import Tmuxspec.Layout.Cell

namespace Tmuxspec

mutual
def Cell.mapBorderHeight (top : Bool) (height : Nat → Nat) : Cell → Cell
  | .pane id sx sy => .pane id sx (height sy)
  | .node d sx sy cells => .node d sx (height sy) (mapBorderHeights top height d cells)
def Cell.mapBorderHeights (top : Bool) (height : Nat → Nat) (d : Dir) : List Cell → List Cell
  | [] => []
  | c :: cs =>
    if d == .lr then mapBorderHeight top height c :: mapBorderHeights top height d cs
    else if top then mapBorderHeight top height c :: cs
    else if cs.isEmpty then [mapBorderHeight top height c]
    else c :: mapBorderHeights top height d cs
end

open Cell

structure Rect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
deriving Repr, DecidableEq, Inhabited

def Rect.has (r : Rect) (p : Nat × Nat) : Bool :=
  decide (r.x ≤ p.1 ∧ p.1 < r.x + r.w ∧ r.y ≤ p.2 ∧ p.2 < r.y + r.h)

def stepX (d : Dir) (x : Nat) (c : Cell) : Nat := x + pick d (c.sx + 1) 0

def stepY (d : Dir) (y : Nat) (c : Cell) : Nat := y + pick d 0 (c.sy + 1)

def sepRect (d : Dir) (cross x y : Nat) (c : Cell) : Rect :=
  match d with
  | .lr => ⟨x + c.sx, y, 1, cross⟩
  | .tb => ⟨x, y + c.sy, cross, 1⟩

def signedOffset32 (n : Nat) : Int :=
  let offset := n % 4294967296
  if offset < 2147483648 then offset else (offset : Int) - 4294967296

namespace Cell

mutual
def panes (x y : Nat) : Cell → List (Nat × Rect)
  | pane id sx sy => [(id, ⟨x, y, sx, sy⟩)]
  | node d _ _ cs => panesList d x y cs
def panesList (d : Dir) (x y : Nat) : List Cell → List (Nat × Rect)
  | [] => []
  | c :: cs => panes x y c ++ panesList d (stepX d x c) (stepY d y c) cs
end

mutual
def borders (x y : Nat) : Cell → List Rect
  | pane _ _ _ => []
  | node d sx sy cs => bordersList d (pick d.flip sx sy) x y cs
def bordersList (d : Dir) (cross x y : Nat) : List Cell → List Rect
  | [] => []
  | c :: cs =>
    borders x y c ++
      (match cs with
        | [] => []
        | _ :: _ => [sepRect d cross x y c]) ++
      bordersList d cross (stepX d x c) (stepY d y c) cs
end

def layoutHeader (sx sy x y : Nat) : List Char :=
  Nat.toDigits 10 sx ++ 'x' :: Nat.toDigits 10 sy ++ ',' ::
    Nat.toDigits 10 x ++ ',' :: Nat.toDigits 10 y

def layoutOpen : Dir → Char
  | .lr => '{'
  | .tb => '['

def layoutClose : Dir → Char
  | .lr => '}'
  | .tb => ']'

mutual
def dumpChars (x y : Nat) : Cell → List Char
  | pane id sx sy => layoutHeader sx sy x y ++ ',' :: Nat.toDigits 10 id
  | node d sx sy cs => layoutHeader sx sy x y ++ layoutOpen d :: dumpCharsList d x y cs ++
      [layoutClose d]
def dumpCharsList (d : Dir) (x y : Nat) : List Cell → List Char
  | [] => []
  | c :: cs => dumpChars x y c ++ (match cs with | [] => [] | _ :: _ => [',']) ++
      dumpCharsList d (stepX d x c) (stepY d y c) cs
end

def dump (x y : Nat) (c : Cell) : String := String.ofList (c.dumpChars x y)

def dumpList (d : Dir) (x y : Nat) (cs : List Cell) : String :=
  String.ofList (dumpCharsList d x y cs)

end Cell

end Tmuxspec
