import Tmuxspec.Layout.Adjust

namespace Tmuxspec

open Cell

inductive Size where
  | cells (n : Nat)
  | percent (n : Nat)
deriving Repr, Inhabited

def Size.resolve (cur : Nat) : Size → Nat
  | cells n => n
  | percent n => cur * n / 100

def paneMaximum : Nat := 10000

def Size.resizeTooLarge (cur : Nat) (s : Size) : Bool :=
  (match s with | .percent n => n > 1000 | .cells _ => false) || s.resolve cur > paneMaximum

def clampSplit (ss s2 : Nat) : Nat :=
  if s2 < 1 then 1 else if ss - 2 < s2 then ss - 2 else s2

def splitSizes (ss : Nat) (size : Option Nat) (before : Bool) : Nat × Nat :=
  let s2 :=
    match size with
    | none => clampSplit ss ((ss + 1) / 2 - 1)
    | some n =>
      if before then
        if ss < n + 1 then ss - 2 else clampSplit ss (ss - n - 1)
      else clampSplit ss n
  (ss - 1 - s2, s2)

def splitLeaf (new : Nat) (t : Dir) (before : Bool) (size : Option Size) :
    Cell → Option (Cell × Cell)
  | pane id sx sy =>
    let ss := pick t sx sy
    if ss < 3 then none
    else
      let s := splitSizes ss (size.map (Size.resolve ss)) before
      some
        ((pane (if before then new else id) sx sy).resz t (fun _ => s.1),
          (pane (if before then id else new) sx sy).resz t (fun _ => s.2))
  | node _ _ _ _ => none

mutual
def split (new target : Nat) (t : Dir) (before : Bool) (size : Option Size) : Cell → Option Cell
  | pane id sx sy =>
    if id = target then
      (splitLeaf new t before size (pane id sx sy)).map fun p => node t sx sy [p.1, p.2]
    else none
  | node d sx sy cs => (splitList new target t before size d cs).map (node d sx sy)
def splitList (new target : Nat) (t : Dir) (before : Bool) (size : Option Size) (d : Dir) :
    List Cell → Option (List Cell)
  | [] => none
  | c :: cs =>
    if d = t ∧ c.isPane target = true then
      (splitLeaf new t before size c).map fun p => p.1 :: p.2 :: cs
    else
      match split new target t before size c with
      | some c' => some (c' :: cs)
      | none => (splitList new target t before size d cs).map (c :: ·)
end

def killChild (target : Nat) (d : Dir) : List Cell → Option (List Cell)
  | [] => none
  | [_] => none
  | a :: b :: rest =>
    if a.isPane target = true then some (grow d (a.sz d + 1) b :: rest)
    else if rest = [] ∧ b.isPane target = true then some [grow d (b.sz d + 1) a]
    else (killChild target d (b :: rest)).map (a :: ·)

def collapse (d : Dir) (sx sy : Nat) : List Cell → Cell
  | [c] => c
  | cs => node d sx sy cs

mutual
def kill (target : Nat) : Cell → Option Cell
  | pane _ _ _ => none
  | node d sx sy cs =>
    match killChild target d cs with
    | some cs' => some (collapse d sx sy cs')
    | none => (killList target cs).map (node d sx sy)
def killList (target : Nat) : List Cell → Option (List Cell)
  | [] => none
  | c :: cs =>
    match kill target c with
    | some c' => some (c' :: cs)
    | none => (killList target cs).map (c :: ·)
end

inductive Amount where
  | rel (change : Int)
  | abs (size : Nat)
deriving Repr, Inhabited

def roomAt (extra : Nat) (t : Dir) (cs : List Cell) (j : Nat) : Nat :=
  match cs[j]? with
  | some c => check extra t c
  | none => 0

def findUp (extra : Nat) (t : Dir) (cs : List Cell) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, lo => if 0 < roomAt extra t cs lo then some lo else findUp extra t cs n (lo + 1)

def findDown (extra : Nat) (t : Dir) (cs : List Cell) : Nat → Option Nat
  | 0 => if 0 < roomAt extra t cs 0 then some 0 else none
  | hi + 1 => if 0 < roomAt extra t cs (hi + 1) then some (hi + 1) else findDown extra t cs hi

def transfer (extra : Nat) (t : Dir) (s i j : Nat) (cs : List Cell) : List Cell :=
  modAt (shrink extra t s) j (modAt (grow t s) i cs)

def findRemove (extra : Nat) (t : Dir) (i : Nat) (cs : List Cell) : Option Nat :=
  match findUp extra t cs (cs.length - (i + 1)) (i + 1) with
  | some j => some j
  | none =>
    match i with
    | 0 => none
    | i' + 1 => findDown extra t cs i'

def growStep (extra : Nat) (t : Dir) (i needed : Nat) (cs : List Cell) : Nat × List Cell :=
  match findRemove extra t i cs with
  | none => (0, cs)
  | some j =>
    let s := min (roomAt extra t cs j) needed
    (s, transfer extra t s i j cs)

def shrinkStep (extra : Nat) (t : Dir) (i needed : Nat) (cs : List Cell) : Nat × List Cell :=
  match findDown extra t cs i with
  | none => (0, cs)
  | some j =>
    if i + 1 < cs.length then
      let s := min (roomAt extra t cs j) needed
      (s, transfer extra t s (i + 1) j cs)
    else (0, cs)

def resizeStep (extra : Nat) (t : Dir) (up : Bool) (i needed : Nat) (cs : List Cell) : Nat × List Cell :=
  if up then growStep extra t i needed cs else shrinkStep extra t i needed cs

def resizeLoop (extra : Nat) (t : Dir) (up : Bool) (i : Nat) : Nat → Nat → List Cell → List Cell
  | 0, _, cs => cs
  | fuel + 1, needed, cs =>
    if needed = 0 then cs
    else
      let r := resizeStep extra t up i needed cs
      if r.1 = 0 then r.2 else resizeLoop extra t up i fuel (needed - r.1) r.2

def Amount.change (t : Dir) (i : Nat) (cs : List Cell) : Amount → Int
  | rel c => c
  | abs n =>
    match cs[i]? with
    | some c => if i + 1 = cs.length then (c.sz t : Int) - n else (n : Int) - c.sz t
    | none => 0

def resizeAt (extra : Nat) (t : Dir) (amount : Amount) (i : Nat) (cs : List Cell) : List Cell :=
  let change := amount.change t i cs
  if i + 1 = cs.length ∧ i = 0 then cs
  else
    let i' := if i + 1 = cs.length then i - 1 else i
    if 0 < change then resizeLoop extra t true i' change.toNat change.toNat cs
    else resizeLoop extra t false i' (-change).toNat (-change).toNat cs

inductive Found where
  | missing
  | pending
  | done (c : Cell)

inductive FoundList where
  | missing
  | pending (i : Nat)
  | done (cs : List Cell)

mutual
def resize (extra : Nat) (target : Nat) (t : Dir) (amount : Amount) : Cell → Found
  | pane id _ _ => if id = target then .pending else .missing
  | node d sx sy cs =>
    match resizeList extra target t amount cs with
    | .missing => .missing
    | .done cs' => .done (node d sx sy cs')
    | .pending i =>
      if d = t then .done (node d sx sy (resizeAt extra t amount i cs)) else .pending
def resizeList (extra : Nat) (target : Nat) (t : Dir) (amount : Amount) : List Cell → FoundList
  | [] => .missing
  | c :: cs =>
    match resize extra target t amount c with
    | .done c' => .done (c' :: cs)
    | .pending => .pending 0
    | .missing =>
      match resizeList extra target t amount cs with
      | .missing => .missing
      | .pending i => .pending (i + 1)
      | .done cs' => .done (c :: cs')
end

def fitAxis (extra : Nat) (t : Dir) (size : Nat) (c : Cell) : Cell :=
  if c.sz t ≤ size then grow t (size - c.sz t) c
  else shrink extra t (min (c.sz t - size) (check extra t c)) c

def resizeWindow (extra sx sy : Nat) (c : Cell) : Cell :=
  fitAxis extra .tb sy (fitAxis extra .lr sx c)

end Tmuxspec
