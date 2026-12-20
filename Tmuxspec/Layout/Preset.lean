import Tmuxspec.Layout.Spread
import Tmuxspec.Layout.Ops

namespace Tmuxspec

open Cell

inductive Preset where
  | evenHorizontal
  | evenVertical
  | mainHorizontal
  | mainHorizontalMirrored
  | mainVertical
  | mainVerticalMirrored
  | tiled
deriving DecidableEq, Repr, Inhabited

namespace Preset

structure Options where
  mainWidth : Option Size := some (.cells 80)
  mainHeight : Option Size := some (.cells 24)
  otherWidth : Option Size := some (.cells 0)
  otherHeight : Option Size := some (.cells 0)
  maxColumns : Nat := 0
deriving Repr, Inhabited

def all : List Preset :=
  [.evenHorizontal, .evenVertical, .mainHorizontal, .mainHorizontalMirrored,
    .mainVertical, .mainVerticalMirrored, .tiled]

def name : Preset → String
  | .evenHorizontal => "even-horizontal"
  | .evenVertical => "even-vertical"
  | .mainHorizontal => "main-horizontal"
  | .mainHorizontalMirrored => "main-horizontal-mirrored"
  | .mainVertical => "main-vertical"
  | .mainVerticalMirrored => "main-vertical-mirrored"
  | .tiled => "tiled"

def lookup (s : String) : Option Preset :=
  match all.find? (fun p => p.name == s) with
  | some p => some p
  | none =>
    match all.filter (fun p => p.name.startsWith s) with
    | [p] => some p
    | _ => none

def next (last : Option Preset) : Preset :=
  match last with
  | none => .evenHorizontal
  | some p => ((all.dropWhile (· != p)).drop 1).headD .evenHorizontal

def previous (last : Option Preset) : Preset :=
  match last with
  | none => .tiled
  | some p => ((all.reverse.dropWhile (· != p)).drop 1).headD .tiled

def minimumSpan (count : Nat) : Nat := sub32 (2 * count) 1

def arrangeLeaves (d : Dir) (size cross initial : Nat) (ids : List Nat) : Option Cell :=
  let cs := ids.map (axisPane d initial cross)
  (spreadPlan d size cs).map (axisNode d size cross)

def even (d : Dir) (root : Cell) (ids : List Nat) : Option Cell :=
  arrangeLeaves d (max (minimumSpan ids.length) (root.sz d)) (root.sz d.flip) (root.sz d) ids

def resolveSize (available : Nat) (setting : Option Size) : Option Nat := do
  let size ← setting
  let amount := size.resolve available
  if amount ≤ available then
    match size with
    | .cells _ => some amount
    | .percent percent => if percent ≤ 1000 then some amount else none
  else none

def mainSizes (d : Dir) (size : Nat) (options : Options) : Nat × Nat :=
  let available := sub32 size 1
  let primarySetting := match d with
    | .lr => options.mainWidth
    | .tb => options.mainHeight
  let primary := (resolveSize available primarySetting).getD (pick d 80 24)
  if primary + 1 ≥ available then
    (if available ≤ 2 then 1 else available - 1, 1)
  else
    let secondarySetting := match d with
      | .lr => options.otherWidth
      | .tb => options.otherHeight
    let secondary := (resolveSize available secondarySetting).getD 0
    if secondary = 0 ∨ available < secondary ∨ available - secondary < primary then
      (primary, available - primary)
    else (available - secondary, secondary)

inductive MainSide where
  | first
  | last

def mainOther (d : Dir) (cross secondary : Nat) : List Nat → Option Cell
  | [other] => some (axisPane d secondary cross other)
  | others => arrangeLeaves d.flip cross secondary 1 others

def mainChildren (side : MainSide) (major minor : Cell) : List Cell :=
  match side with
  | .first => [major, minor]
  | .last => [minor, major]

def main (d : Dir) (side : MainSide) (root : Cell) (id : Nat) (others : List Nat)
    (options : Options) : Option Cell :=
  let sizes := mainSizes d (root.sz d) options
  let cross := max (minimumSpan others.length) (root.sz d.flip)
  let major := axisPane d sizes.1 cross id
  (mainOther d cross sizes.2 others).map fun minor =>
    axisNode d (wrap32 (sizes.1 + sizes.2 + 1)) cross (mainChildren side major minor)

def grid (count maxColumns : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, rows, columns => (rows, columns)
  | fuel + 1, rows, columns =>
    if count ≤ wrap32 (rows * columns) then (rows, columns)
    else
      let rows := rows + 1
      let columns :=
        if wrap32 (rows * columns) < count ∧ (maxColumns = 0 ∨ columns < maxColumns) then
          columns + 1
        else columns
      grid count maxColumns fuel rows columns

def shape (ids : List Nat) (options : Options) : Nat × Nat :=
  grid (wrap32 ids.length) options.maxColumns ids.length 1 1

def gridSize (size count : Nat) : Nat :=
  max 1 (sub32 size (count - 1) / count)

def gridSpan (size count : Nat) : Nat :=
  sub32 ((size + 1) * count) 1

def gridPanes (width lastWidth height : Nat) : List Nat → List Cell
  | [] => []
  | [id] => [pane id lastWidth height]
  | id :: next :: rest => pane id width height :: gridPanes width lastWidth height (next :: rest)

def gridRow (sx width height : Nat) (ids : List Nat) : Cell :=
  match ids with
  | [id] => pane id sx height
  | _ =>
    let used := gridSpan width ids.length
    let lastWidth := wrap32 (width + (sx - used))
    node .lr sx height (gridPanes width lastWidth height ids)

def gridRows (sx width height lastHeight columns : Nat) : Nat → List Nat → List Cell
  | 0, _ => []
  | _, [] => []
  | remaining + 1, ids@(_ :: _) =>
    let tail := ids.drop columns
    let h := if tail.isEmpty ∨ remaining = 0 then lastHeight else height
    gridRow sx width h (ids.take columns) ::
      gridRows sx width height lastHeight columns remaining tail

def tiledGrid (root : Cell) (ids : List Nat) (options : Options) : Cell :=
  let (rows, columns) := shape ids options
  let width := gridSize root.sx columns
  let height := gridSize root.sy rows
  let sx := max root.sx (gridSpan width columns)
  let sy := max root.sy (gridSpan height rows)
  let lastHeight := wrap32 (height + (root.sy - gridSpan height rows))
  node .tb sx sy (gridRows root.sx width height lastHeight columns rows ids)

def select (preset : Preset) (root : Cell) (ids : List Nat) (options : Options := {}) : Option Cell :=
  match ids with
  | id :: other :: rest =>
    match preset with
    | .evenHorizontal => even .lr root ids
    | .evenVertical => even .tb root ids
    | .mainHorizontal => main .tb .first root id (other :: rest) options
    | .mainHorizontalMirrored => main .tb .last root id (other :: rest) options
    | .mainVertical => main .lr .first root id (other :: rest) options
    | .mainVerticalMirrored => main .lr .last root id (other :: rest) options
    | .tiled =>
      let dims := shape ids options
      if dims.2 - 1 ≤ root.sx ∧ dims.1 - 1 ≤ root.sy then some (tiledGrid root ids options)
      else none
  | _ => some root

end Preset

end Tmuxspec
