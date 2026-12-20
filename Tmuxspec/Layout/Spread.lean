import Tmuxspec.Layout.Adjust

namespace Tmuxspec

open Cell

def wrap32 (n : Nat) : Nat := n % 4294967296

def sub32 (a b : Nat) : Nat := wrap32 (a + 4294967296 - wrap32 b)

def axisPane (d : Dir) (size cross id : Nat) : Cell :=
  pane id (pick d size cross) (pick d cross size)

def axisNode (d : Dir) (size cross : Nat) (cs : List Cell) : Cell :=
  node d (pick d size cross) (pick d cross size) cs

namespace Cell

mutual
def hasPane : Cell → Bool
  | pane _ _ _ => true
  | node _ _ _ cs => anyPane cs
def anyPane : List Cell → Bool
  | [] => false
  | c :: cs => hasPane c || anyPane cs
end

def spreadTo (d : Dir) (size : Nat) (c : Cell) (extra : Nat := 0) : Cell :=
  if c.sz d ≤ size then c.grow d (size - c.sz d) else c.shrink extra d (c.sz d - size)

end Cell

def liveCount : List Cell → Nat
  | [] => 0
  | c :: cs => if c.hasPane then liveCount cs + 1 else liveCount cs

def spreadSizes (d : Dir) (each rest : Nat) (cs : List Cell) (extra : Nat := 0) : List Cell :=
  match rest, cs with
  | _, [] => []
  | rest, c :: cs =>
    if c.hasPane then
      c.spreadTo d (each + min rest 1) extra :: spreadSizes d each (rest - 1) cs extra
    else c :: spreadSizes d each rest cs extra

def spreadOverflow (d : Dir) (each : Nat) : Nat → List Cell → Bool
  | _, [] => false
  | rest, c :: cs =>
    if c.hasPane then
      (d == .lr && rest > 0 && sub32 each (c.sz d) == 2147483647) ||
        spreadOverflow d each (rest - 1) cs
    else spreadOverflow d each rest cs

inductive SpreadResult (α : Type) where
  | missing
  | unchanged
  | changed (value : α)
  | undefined

def spreadPlan (d : Dir) (size : Nat) (cs : List Cell) (extra : Nat := 0) : Option (List Cell) :=
  let count := wrap32 (liveCount cs)
  let size := wrap32 size
  let available := size - (count - 1)
  let each := available / count
  let rest := available % count
  if count ≤ 1 ∨ each = 0 then some cs
  else if spreadOverflow d each rest cs then none
  else some (spreadSizes d each rest cs extra)

def spreadCell (d : Dir) (size : Nat) (cs : List Cell) (extra : Nat := 0) :
    SpreadResult (List Cell) :=
  match spreadPlan d size cs extra with
  | none => .undefined
  | some balanced =>
    if balanced.map (sz d) = cs.map (sz d) then .unchanged else .changed balanced

mutual
def spreadOut (target : Nat) (c : Cell) (extra : Nat := 0) : SpreadResult Cell :=
  match c with
  | pane id _ _ => if target = id then .unchanged else .missing
  | node d sx sy cs =>
    match spreadOutList target cs extra with
    | .missing => .missing
    | .changed cs' => .changed (node d sx sy cs')
    | .undefined => .undefined
    | .unchanged =>
      match spreadCell d (pick d sx sy) cs extra with
      | .changed cs' => .changed (node d sx sy cs')
      | .undefined => .undefined
      | _ => .unchanged
def spreadOutList (target : Nat) (cs : List Cell) (extra : Nat := 0) : SpreadResult (List Cell) :=
  match cs with
  | [] => .missing
  | c :: cs =>
    match spreadOut target c extra with
    | .unchanged => .unchanged
    | .undefined => .undefined
    | .changed c' => .changed (c' :: cs)
    | .missing =>
      match spreadOutList target cs extra with
      | .changed cs' => .changed (c :: cs')
      | .missing => .missing
      | .unchanged => .unchanged
      | .undefined => .undefined
end

end Tmuxspec
