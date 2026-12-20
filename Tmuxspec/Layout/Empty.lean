import Tmuxspec.Layout.Run

namespace Tmuxspec

namespace Cell

mutual
def hasEmptySplit : Cell → Bool
  | .pane .. => false
  | .node _ _ _ cs => cs.isEmpty || hasEmptySplitList cs
def hasEmptySplitList : List Cell → Bool
  | [] => false
  | c :: cs => c.hasEmptySplit || hasEmptySplitList cs
end

mutual
def zeroEmpty : Cell → Cell
  | .pane id w h => .pane id w h
  | .node d w h cs =>
    let kids := zeroEmptyList cs
    if LayoutV1.paneCountList cs = 0 then .node d 0 0 kids else .node d w h kids
def zeroEmptyList : List Cell → List Cell
  | [] => []
  | c :: cs => zeroEmpty c :: zeroEmptyList cs
end

mutual
def retainEmpty : Cell → Cell → Cell
  | .node _ _ _ old, .node d w h cs => .node d w h (retainEmptyList old cs)
  | _, c => c
def retainEmptyList : List Cell → List Cell → List Cell
  | [], visible => visible
  | old :: more, visible =>
    if LayoutV1.paneCount old = 0 then old :: retainEmptyList more visible
    else
      match visible with
      | [] => []
      | c :: cs => retainEmpty old c :: retainEmptyList more cs
end

def growTiledNeighbour (d : Dir) (amount : Nat) : List Cell → Option (List Cell)
  | [] => none
  | c :: cs =>
    match LayoutV1.removeEmpty c with
    | some tiled => some (c.retainEmpty (tiled.grow d amount) :: cs)
    | none => (growTiledNeighbour d amount cs).map (c :: ·)

def releaseTiledSpace (d : Dir) (amount : Nat) (beforeRev removed after : List Cell) :
    List Cell :=
  match growTiledNeighbour d amount after with
  | some grown => beforeRev.reverse ++ removed ++ grown
  | none => ((growTiledNeighbour d amount beforeRev).getD beforeRev).reverse ++ removed ++ after

mutual
def killRetained (target : Nat) : Cell → Option Cell
  | .pane .. => none
  | .node d w h cs =>
    (killRetainedList target d [] cs).map fun (children, direct) =>
      let new := if direct then collapse d w h children else .node d w h children
      if LayoutV1.paneCount new = 0 then new.zeroEmpty else new
def killRetainedList (target : Nat) (d : Dir) (beforeRev : List Cell) :
    List Cell → Option (List Cell × Bool)
  | [] => none
  | c :: cs =>
    if c.isPane target then some (releaseTiledSpace d (c.sz d + 1) beforeRev [] cs, true)
    else
      match killRetained target c with
      | none => killRetainedList target d (c :: beforeRev) cs
      | some next =>
        if LayoutV1.paneCount next = 0 then
          some (releaseTiledSpace d (c.sz d + 1) beforeRev [next] cs, false)
        else some (beforeRev.reverse ++ next :: cs, false)
end

end Cell

namespace LayoutV1

def retainSelectedEmpty (input : String) (panes : List Nat) (tiled : Cell) : Cell :=
  let raw := do
    let original ← construct input.toList
    trim (paneCount original - panes.length) original
  match raw with
  | some original =>
    if original.hasEmptySplit then original.zeroEmpty.retainEmpty tiled else tiled
  | none => tiled

end LayoutV1

namespace Layout

def tiledPart (l : Layout) : Layout := { l with root := l.root.tiledPart }

def refitRetained (l : Layout) : Layout :=
  if l.root.hasEmptySplit && l.manual.isSome then
    { l with root := l.root.retainEmpty l.tiledPart.refit.root }
  else l.refit

def execRetained (l : Layout) (cmd : Cmd) : Outcome :=
  if !l.root.hasEmptySplit then l.execCommand cmd
  else
    match cmd with
    | .split .. | .swap .. | .rotate .. => l.exec cmd
    | .kill target =>
      if l.paneIds.length ≤ 1 then .noop
      else ofOption ((l.root.killRetained target).map fun r =>
        { l with root := r, paneOrder := some (l.paneIds.filter (· != target)) })
    | .splitFull t before size =>
      let root := l.root
      match splitFullWith 0 (fun n => root.sizeCheck 0 t n) root.retainEmpty
          l.next t before size root.tiledPart with
      | .noSpace => .noop
      | .undefined => .undefined
      | .done r => .done { l with
          root := r
          next := l.next + 1
          paneOrder := some (if before then l.next :: l.paneIds else l.paneIds ++ [l.next]) }
    | _ =>
      match l.tiledPart.execCommand cmd with
      | .done l' =>
        match cmd with
        | .preset _ => if 1 < l.paneIds.length then .done l'
          else .done { l' with root := l.root.retainEmpty l'.root }
        | .selectLayout _ => .done l'
        | _ => .done { l' with root := l.root.retainEmpty l'.root }
      | .noop => .noop
      | .undefined => .undefined

def protocolError (l : Layout) (cmd : Cmd) (result : Outcome) : Option String :=
  match result, cmd with
  | .noop, .resizeTo _ t size => l.resizeToError t size
  | .noop, .splitFull .. => some "no space for a new pane"
  | _, _ => none

def stepRetained (l : Layout) (c : Cmd) (outcome : Outcome) : Layout :=
  match outcome with
  | .done after => after.refitRetained
  | .noop =>
    match c with
    | .window .. => l
    | _ => l.refitRetained
  | .undefined => l.refitRetained

end Layout

end Tmuxspec
