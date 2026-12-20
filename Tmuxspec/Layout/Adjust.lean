import Tmuxspec.Layout.Cell

namespace Tmuxspec

namespace Cell

def leafMin (extra : Nat) : Dir → Nat
  | .lr => 1 + extra
  | .tb => 1

mutual
def check (extra : Nat) (t : Dir) : Cell → Nat
  | pane _ sx sy => pick t sx sy - leafMin extra t
  | node d _ _ cs => if d = t then checkSum extra t cs else checkMin extra t cs
def checkSum (extra : Nat) (t : Dir) : List Cell → Nat
  | [] => 0
  | c :: cs => check extra t c + checkSum extra t cs
def checkMin (extra : Nat) (t : Dir) : List Cell → Nat
  | [] => 0
  | c :: cs =>
    match cs with
    | [] => check extra t c
    | _ :: _ => min (check extra t c) (checkMin extra t cs)
end

mutual
def grow1 (t : Dir) : Cell → Cell
  | pane id sx sy => (pane id sx sy).resz t (· + 1)
  | node d sx sy cs =>
    (node d sx sy (if d = t then growFirst t cs else growAll t cs)).resz t (· + 1)
def growFirst (t : Dir) : List Cell → List Cell
  | [] => []
  | c :: cs => grow1 t c :: cs
def growAll (t : Dir) : List Cell → List Cell
  | [] => []
  | c :: cs => grow1 t c :: growAll t cs
end

mutual
def shrink1 (extra : Nat) (t : Dir) : Cell → Cell
  | pane id sx sy => (pane id sx sy).resz t (· - 1)
  | node d sx sy cs =>
    (node d sx sy (if d = t then shrinkFirst extra t cs else shrinkAll extra t cs)).resz t (· - 1)
def shrinkFirst (extra : Nat) (t : Dir) : List Cell → List Cell
  | [] => []
  | c :: cs => if 0 < check extra t c then shrink1 extra t c :: cs else c :: shrinkFirst extra t cs
def shrinkAll (extra : Nat) (t : Dir) : List Cell → List Cell
  | [] => []
  | c :: cs => shrink1 extra t c :: shrinkAll extra t cs
end

end Cell

open Cell

def growPass (t : Dir) : Nat → List Cell → Nat × List Cell
  | 0, cs => (0, cs)
  | k + 1, [] => (k + 1, [])
  | k + 1, c :: cs =>
    let r := growPass t k cs
    (r.1, grow1 t c :: r.2)

def growLoop (t : Dir) : Nat → Nat → List Cell → List Cell
  | 0, _, cs => cs
  | fuel + 1, k, cs =>
    let r := growPass t k cs
    if r.1 = k then r.2 else growLoop t fuel r.1 r.2

def shrinkPass (extra : Nat) (t : Dir) : Nat → List Cell → Nat × List Cell
  | 0, cs => (0, cs)
  | k + 1, [] => (k + 1, [])
  | k + 1, c :: cs =>
    if 0 < check extra t c then
      let r := shrinkPass extra t k cs
      (r.1, shrink1 extra t c :: r.2)
    else
      let r := shrinkPass extra t (k + 1) cs
      (r.1, c :: r.2)

def shrinkLoop (extra : Nat) (t : Dir) : Nat → Nat → List Cell → List Cell
  | 0, _, cs => cs
  | fuel + 1, k, cs =>
    let r := shrinkPass extra t k cs
    if r.1 = k then r.2 else shrinkLoop extra t fuel r.1 r.2

namespace Cell

mutual
def grow (t : Dir) (k : Nat) : Cell → Cell
  | pane id sx sy => (pane id sx sy).resz t (· + k)
  | node d sx sy cs =>
    (node d sx sy (if d = t then growLoop t k k cs else growEach t k cs)).resz t (· + k)
def growEach (t : Dir) (k : Nat) : List Cell → List Cell
  | [] => []
  | c :: cs => grow t k c :: growEach t k cs
end

mutual
def shrink (extra : Nat) (t : Dir) (k : Nat) : Cell → Cell
  | pane id sx sy => (pane id sx sy).resz t (· - k)
  | node d sx sy cs =>
    (node d sx sy (if d = t then shrinkLoop extra t k k cs else shrinkEach extra t k cs)).resz t (· - k)
def shrinkEach (extra : Nat) (t : Dir) (k : Nat) : List Cell → List Cell
  | [] => []
  | c :: cs => shrink extra t k c :: shrinkEach extra t k cs
end

end Cell

end Tmuxspec
