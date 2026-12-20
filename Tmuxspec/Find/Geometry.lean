import Tmuxspec.Find.Types

namespace Tmuxspec.Find

namespace Geometry

def asciiLower (byte : UInt8) : UInt8 :=
  if 65 ≤ byte && byte ≤ 90 then byte + 32 else byte

def asciiBytes (text : String) : Bytes := text.toList.map fun c => c.toNat.toUInt8

def positionTable : List (Bytes × (Window → Int × Int)) :=
  let midX (w : Window) : Int := (w.sx / 2 : Nat)
  let midY (w : Window) : Int := (w.sy / 2 : Nat)
  let right (w : Window) : Int := (w.sx : Int) - 1
  let top (w : Window) : Int := if w.status = .top then 1 else 0
  let bottom (w : Window) : Int := (w.sy : Int) - (if w.status = .bottom then 2 else 1)
  [(asciiBytes "top", fun w => (midX w, top w)),
   (asciiBytes "bottom", fun w => (midX w, bottom w)),
   (asciiBytes "left", fun w => (0, midY w)),
   (asciiBytes "right", fun w => (right w, midY w)),
   (asciiBytes "top-left", fun w => (0, top w)),
   (asciiBytes "top-right", fun w => (right w, top w)),
   (asciiBytes "bottom-left", fun w => (0, bottom w)),
   (asciiBytes "bottom-right", fun w => (right w, bottom w))]

def positionWords : List Bytes := positionTable.map Prod.fst

def paneById (w : Window) (id : Nat) : Option Pane :=
  w.panes.find? (fun p => p.id == id)

def unsignedLE (a b : Int) : Bool :=
  let modulus : Int := 2 ^ 32
  a % modulus ≤ b % modulus

def contains (status : Border) (x y : Int) (p : Pane) : Bool :=
  let r := p.full
  let right := r.x + (r.sx : Int)
  let bottom := r.y + (r.sy : Int)
  p.visible &&
    if p.floating && p.borderless then
      r.x ≤ x && x < right && r.y ≤ y && y < bottom
    else
      let left := if p.floating then r.x - 1 else r.x
      let top := if p.floating || status == .top then r.y - 1 else r.y
      left ≤ x && unsignedLE x right && top ≤ y && unsignedLE y bottom

def topStatusHit (x y : Int) (p : Pane) : Bool :=
  let r := p.full
  p.visible && !p.floating && r.x ≤ x && unsignedLE x (r.x + (r.sx : Int)) && y == r.y - 1

def activeAt (w : Window) (x y : Int) : Option Pane :=
  match w.modal with
  | some id => (paneById w id).filter (contains .off x y)
  | none =>
    let panes := w.zIndex.filterMap (paneById w)
    let floating := panes.find? (fun p => p.floating && contains .off x y p)
    floating.orElse fun () =>
      let statusLine := if w.status = .top then panes.find? (topStatusHit x y) else none
      statusLine.orElse fun () => panes.find? (contains w.status x y)

def crossMatches (lo hi start last : Int) : Bool :=
  (start < lo && hi < last) || (lo ≤ start && start ≤ hi) || (lo ≤ last && last ≤ hi)

def adjacent (w : Window) (p : Pane) (d : Direction) : Pane → Bool :=
  let r := p.full
  match d with
  | .up =>
    let firstRow : Int := if w.status = .top then 1 else 0
    let wrapEdge := (w.sy : Int) + (if w.status = .bottom then 0 else 1)
    let edge := if r.y = firstRow then wrapEdge else r.y
    fun candidate =>
      let c := candidate.full
      c.y + (c.sy : Int) + 1 == edge &&
        crossMatches r.x (r.x + (r.sx : Int)) c.x (c.x + (c.sx : Int) - 1)
  | .down =>
    let nextRow := r.y + (r.sy : Int) + 1
    let pastLast := (w.sy : Int) - (if w.status = .bottom then 1 else 0)
    let firstRow : Int := if w.status = .top then 1 else 0
    let edge := if pastLast ≤ nextRow then firstRow else nextRow
    fun candidate =>
      let c := candidate.full
      c.y == edge &&
        crossMatches p.raw.x (p.raw.x + (p.raw.sx : Int)) c.x (c.x + (c.sx : Int) - 1)
  | .left =>
    let edge := if r.x = 0 then (w.sx : Int) + 1 else r.x
    fun candidate =>
      let c := candidate.full
      c.x + (c.sx : Int) + 1 == edge &&
        crossMatches r.y (r.y + (r.sy : Int)) c.y (c.y + (c.sy : Int) - 1)
  | .right =>
    let nextColumn := r.x + (r.sx : Int) + 1
    let edge := if (w.sx : Int) ≤ nextColumn then 0 else nextColumn
    fun candidate =>
      let c := candidate.full
      c.x == edge &&
        crossMatches p.raw.y (p.raw.y + (p.raw.sy : Int)) c.y (c.y + (c.sy : Int) - 1)

def preferActive (best candidate : Pane) : Pane :=
  if best.activePoint < candidate.activePoint then candidate else best

def chooseBest : List Pane → Option Pane
  | [] => none
  | p :: rest => some (rest.foldl preferActive p)

end Geometry

open Geometry in
def position (w : Window) (text : Bytes) : Option Nat :=
  let word := text.map asciiLower
  (positionTable.find? (fun entry => entry.1 == word)).bind fun (_, point) =>
    let atPoint := point w
    (activeAt w atPoint.1 atPoint.2).map Pane.id

open Geometry in
def neighbor (w : Window) (source : Nat) (d : Direction) : Option Nat :=
  let chosen := (paneById w source).bind fun p =>
    let isAdjacent := adjacent w p d
    chooseBest (w.panes.filter fun candidate => candidate.id != source && isAdjacent candidate)
  chosen.map Pane.id

end Tmuxspec.Find
