import Tmuxspec.Server.PanesGroups
import Tmuxspec.Layout.FloatingEdit
import Tmuxspec.Layout.MinWidthRetile

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

def floatingTargetView (g : Given) (st : State) (view : Find.Window) (unzoomed : Bool := false) : Find.Window :=
  match windowById st view.id with
  | none => view
  | some w =>
    match w.floating with
    | some l =>
      let ctx := zoomContext g
      let bars := Formats.optionNumber ctx st (.window w.id) "pane-scrollbars" == 2
      let panes := view.panes.map fun p =>
        let pane := paneIn w p.id
        let r := pane >>= fun pane =>
          if unzoomed && w.zoom.isSome then
            (l.live.bind fun (_, live) => match live.lookup pane.id with
              | some (r, true) => some r | _ => none).orElse fun _ =>
              Formats.unzoomedPaneRect ctx st w pane
          else Formats.paneRect ctx st w pane
        let frozen := !unzoomed && pane.any (Formats.zoomHidden w ·)
        let kept := pane.bind (Formats.keptRect st w ·)
        let r := if kept.isSome then kept
          else if bars && !frozen then (pane.bind fun q => r.bind (ScrollbarGeometry.project ctx st w q)).or r
          else r
        let r := r.map fun rect =>
          ({ x := Floating.atX rect, y := Floating.atY rect, sx := rect.w, sy := rect.h } : Find.Rect)
        let full := if bars then (pane.bind fun q => r.map (ScrollbarGeometry.widen ctx st w q)).or r else r
        { p with full := full.getD p.full, raw := r.getD p.raw
                 visible := (unzoomed && w.zoom.isSome) || ((Formats.floatingWindowRoot w l true).lookup p.id).isSome
                 floating := Formats.paneIsFloating w p.id
                 borderless := number g st (.pane p.id) "pane-border-lines" == 6 }
      { view with panes, sx := l.width, sy := l.height, zIndex := l.zOrder, modal := l.modal }
    | none => zoomView g st view unzoomed

def floatingTargetGiven (g : Given) (st : State) (cmd : Command) : Given :=
  { g with
    find := { g.find with
      position := fun w text => g.find.position (floatingTargetView g st w) text
      neighbor := fun w id dir => g.find.neighbor (floatingTargetView g st w) id dir }
    direction := if textOf (entryName cmd) == "select-pane" && (direction cmd).isSome then
        some fun w id dir =>
          let w' := floatingTargetView g st w true
          if (windowById st w.id).any (·.floating.isSome) then
            g.paneDirection w' id dir else g.paneDirection (zoomView g st w true) id dir
      else some fun w id dir => g.paneDirection (floatingTargetView g st w) id dir }

def floatLayoutOf (g : Given) (st : State) (w : Window) : Floating.Layout :=
  w.floating.getD {
    root := Floating.Tree.fromCell 0 0 w.layout.root
    width := w.layout.root.sx
    height := w.layout.root.sy
    zOrder := tiledStack w
    actual := w.panes.filterMap fun p =>
      (Formats.unzoomedPaneRect (zoomContext g) st w p).map (p.id, ·)
    overZoom := (w.panes.map Pane.id).filter st.floatOverZoom.contains
  }

def mixedZoomTarget (w : Window) : Nat :=
  (w.floating.bind fun l => l.live.map Prod.fst).getD w.focus.active

def mixedZoom (g : Given) (st : State) (w : Window) (l : Floating.Layout) (id : Nat)
    (kept : List (Nat × Rect) := []) : Window :=
  if w.panes.length ≤ 1 then w else
    let full := Floating.Tree.pane id ⟨0, 0, l.width, l.height⟩ false
    let overlays := (w.panes.map Pane.id).filter (fun p => p != id && l.overZoom.contains p)
    let root := overlays.foldl (fun tree p =>
      match l.root.lookup p with
      | some (r, true) => (tree.insertAfter id (.pane p r true)).getD tree
      | _ => tree) full
    let zOrder := if l.root.isFloat id then l.zOrder.erase id ++ [id] else l.zOrder
    { w with zoom := some (zoomRects g st w none (zoomBars (zoomContext g) st w) kept),
             floating := some { l with live := some (id, root), liveApplied := [], zOrder } }

def mixedUnzoom (w : Window) (l : Floating.Layout) : Window :=
  if !w.zoom.isSome then w else
  let root := match l.live with
    | none => l.root
    | some (_, live) => live.leaves.foldl (fun root (id, rect, floating) =>
        if floating then root.editFloat id (fun _ => rect) else root) l.root
  let id := mixedZoomTarget w
  let zOrder := if l.root.isFloat id then
    if w.focus.active == id then id :: l.zOrder.erase id else l.insertRank id l.zOrder.length
    else l.zOrder
  { w with zoom := none, floating := some ({ l with root, live := none, liveApplied := [], zOrder }).fix }

def fixWindowStatus (g : Given) (st : State) (w : Window) : Window :=
  { w with floating := w.floating.map (·.fixStatus (Formats.paneStatus (zoomContext g) st w)) }

def editActual (l : Floating.Layout) (id : Nat) (r : Rect) : Floating.Layout :=
  { l.edit id r with actual := (id, r) :: l.actual.filter (·.1 != id), liveApplied := [] }

def viewportEvents (g : Given) (st : State) (before after : Window) : List Bytes :=
  if before.zoom.isSome && after.zoom.isNone then
    zoomSizeEvents g st before after ++ ["window-unzoomed", "window-layout-changed"].map bytes
  else if before.zoom.isNone && after.zoom.isSome then
    enterZoomEvents g st before after
  else []

def floatBorder (g : Given) (st : State) (id : Nat) : Int :=
  if number g st (.pane id) "pane-border-lines" == 6 then 0 else 1

def addFloatingSlot (w : Window) (id : Nat) (order : List Nat) : Layout :=
  let root := w.layout.root
  { w.layout with
    root := .node .tb root.sx (root.sy + 2) [root, .pane id root.sx 1]
    next := id + 1
    paneOrder := some order }

def floatArg (g : Given) (st : State) (inv : Invocation) (t : Find.FindState)
    (raw : Option Bytes) (reference : Nat) (lo hi : Int) : Option (Except Bytes (Option Int)) := do
  let some source := raw | return .ok none
  let value ← g.expand st inv t source
  return (percentage value reference lo hi).map some

def newFloatRect (g : Given) (st : State) (inv : Invocation) (t : Find.FindState)
    (cmd : Command) (l : Floating.Layout) (prev : Int × Int) (pad : Int)
    (memory : Option Rect := none) : Option (Except Bytes Rect × (Int × Int)) := do
  let argument := fun key limit low high => floatArg g st inv t (flag cmd key) limit low high
  let width ← argument 'x' l.width 0 10000
  let .ok width := width | return (.error (bytes "position " ++ (errorValue width).getD []), prev)
  let height ← argument 'y' l.height 0 10000
  let .ok height := height | return (.error (bytes "position " ++ (errorValue height).getD []), prev)
  let w := (width.map (· - 2 * pad)).getD ((memory.map (·.w)).getD (l.width / 2))
  let h := (height.map (· - 2 * pad)).getD ((memory.map (·.h)).getD (l.height / 4))
  let x ← argument 'X' l.width (-w) l.width
  let .ok x := x | return (.error (bytes "position " ++ (errorValue x).getD []), prev)
  let y ← argument 'Y' l.height (-h) l.height
  let .ok y := y | return (.error (bytes "position " ++ (errorValue y).getD []), prev)
  let prev := if l.zOrder.any l.root.isFloat then prev else (0, 0)
  let (x, lastX) := match x, memory with
    | none, some r => (Floating.atX r, prev.1)
    | _, _ => Floating.cascadeAxis x prev.1 4 w pad l.width
  let (y, lastY) := match y, memory with
    | none, some r => (Floating.atY r, prev.2)
    | _, _ => Floating.cascadeAxis y prev.2 2 h pad l.height
  return (if w < 1 || w > 10000 then .error (bytes "invalid width")
    else if h < 1 || h > 10000 then .error (bytes "invalid height")
    else .ok (Floating.rect x y w.toNat h.toNat), (lastX, lastY))

def floatSpawnOrder (cmd : Command) (tiled : Bool) (target id : Nat) (ids : List Nat) : List Nat :=
  if has cmd 'f' then if has cmd 'b' then id :: ids else ids ++ [id]
  else if has cmd 'b' || tiled then Layout.insertPane target id (has cmd 'b') ids
  else ids ++ [id]

def floatSpawnStack (l : Floating.Layout) (tiled : Bool) (id : Nat) : List Nat :=
  if tiled then l.zOrder ++ [id]
  else if let some existing := l.modal then Layout.insertPane existing id false l.zOrder
  else id :: l.zOrder

def floatedWindow (w : Window) (l : Floating.Layout) (cmd : Command) (tiled : Bool)
    (target : Nat) (pane : Pane) (cascade : Int × Int) : Window :=
  let order := floatSpawnOrder cmd tiled target pane.id (w.panes.map Pane.id)
  let layout := addFloatingSlot w pane.id order
  let panes := orderedPanes layout (pane :: w.panes)
  { w with layout, panes, zoom := none, floating := some l, floatCascade := cascade, tiledZOrder := none, tiledOrderValid := by simp }

def installMixedPane (g : Given) (st : State) (w : Window) (l : Floating.Layout)
    (cmd : Command) (tiled : Bool) (target : Nat) (pane : Pane) (cascade : Int × Int)
    (detached restore : Bool) (zoomTarget : Window → Nat) : State × Window :=
  let pending := floatedWindow w l cmd tiled target pane cascade
  let ready := (freshPane st).2
  let unfitted : List (Nat × Rect) := if has cmd 'Z' then [(pane.id, ⟨0, 0, l.width, l.height⟩)] else []
  let (next, changed) := if detached then (ready, pending) else activate ready pending pane.id
  let changed := if restore then mixedZoom g next changed l (zoomTarget changed) unfitted else changed
  let floatOverZoom := if !tiled && (has cmd 'A' || has cmd 'O') then pane.id :: next.floatOverZoom
    else next.floatOverZoom
  let next := replaceWindow { next with options := Options.addPane next.options pane.id w.id, floatOverZoom } changed
  ({ next with keptRects := unfitted ++ next.keptRects }, changed)

def finishMixedSpawn (g : Given) (st : State) (inv : Invocation) (cmd : Command) (t : Find.FindState)
    (w changed : Window) (next : State) (restore : Bool) : Step := Id.run do
  let id := st.nextPane
  let detached := has cmd 'd'
  let mut next := splitStyleOptions next cmd id
  let mut events := ["pane-created"]
  if changed.focus.active != w.focus.active then events := events ++ ["window-pane-changed"]
  events := events ++ ["window-layout-changed"]
  if let some format := flag cmd 'T' then
    let some title := g.expand (g.recordStyles next) inv t format | return outside st "split title format"
    if let some title := cleanTitle title then
      next := replaceWindow next (modifyPane changed id fun p => { p with title })
    events := events ++ ["pane-title-changed"]
  let target := paneTarget t id
  let result := setCurrent (success next (events ++ ["after-split-window"])) detached target
  let zoomed := if restore then enterZoomEvents g next (unzoom changed) changed else []
  let orderedEvents := leaveZoomEvents g st w ++ placeZoomEvents "split-window" result.events zoomed
  return printResult g st inv cmd target { result with events := orderedEvents }

def mixedSpawnRestoresZoom (cmd : Command) (w : Window) (l : Floating.Layout)
    (target : Nat) (tiled : Bool) : Bool :=
  (has cmd 'Z' && (tiled || !(has cmd 'A' || has cmd 'O'))) ||
    (w.zoom.isSome &&
      (entryName cmd != bytes "split-window" ||
        ((Formats.floatingWindowRoot w (w.floating.getD l) true).lookup target).isSome) &&
      (has cmd 'A' || has cmd 'O' ||
        (l.overZoom.contains w.focus.active && Formats.paneIsFloating w w.focus.active)))

def spawnMixed (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (target : Nat) (tiled : Bool)
    (l : Floating.Layout) (root : Floating.Tree) (cascade : Int × Int) : Step := Id.run do
  let id := st.nextPane
  let restore := mixedSpawnRestoresZoom cmd w l target tiled
  let oldTarget := mixedZoomTarget w
  let args := positionals cmd
  let raw := if has cmd 'E' || args == [[]] then ({ id } : Pane) else paneWithProcess g id
  let pane := { raw with startCommand := (bytes " ").intercalate ((splitArgv g st t args).map Parse.escape)
                         startPath := splitRequestedPath g st inv cmd t }
  let modal := if has cmd 'O' then some id else l.modal
  let modalLast := if has cmd 'O' then some w.focus.active else l.modalLast
  let zOrder := floatSpawnStack l tiled id
  let overZoom := if !tiled && (has cmd 'A' || has cmd 'O') then id :: l.overZoom else l.overZoom
  let joined := { l with root, zOrder, modal, modalLast, overZoom, live := none }
  let fitted := joined.fixStatus (Formats.paneStatus (zoomContext g) st w)
  let initialRect : Rect := ⟨0, 0, l.width, l.height⟩
  let joined := if has cmd 'Z' then
    { fitted with actual := (id, initialRect) :: fitted.actual.filter (·.1 != id) }
    else fitted
  let detached := has cmd 'd'
  let keepFocus := (detached && !has cmd 'O') || (modal.isSome && modal != some id)
  let zoomTarget := fun (updated : Window) =>
    if has cmd 'A' || has cmd 'O' ||
        (joined.overZoom.contains updated.focus.active && joined.root.isFloat updated.focus.active) then
      oldTarget
    else updated.focus.active
  let (next, changed) := installMixedPane g st w joined cmd tiled target pane cascade
    keepFocus restore zoomTarget
  return finishMixedSpawn g st inv cmd t w changed next restore

def floatCascadeStart (w : Window) (l : Floating.Layout) : Int × Int :=
  if (Formats.floatingWindowRoot w l true).leaves.any (·.2.2) then w.floatCascade else (0, 0)

def floatCreate (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (target : Nat) (isSplit : Bool) : Step := Id.run do
  let raw := floatLayoutOf g st w
  let l := (mixedUnzoom w raw).floating.getD raw
  if has cmd 'O' && l.modal.isSome then
    return message st (bytes "window already has a modal pane")
  if has cmd 'M' then return success st
  if has cmd 'O' && ['K', 'C', 'D'].any (has cmd) then
    return outside st "floating modal input"
  if has cmd 'I' || has cmd 'W' then return outside st "floating stdin/wait"
  if (!isSplit && (flag cmd 'c').any Format.containsTemplate) ||
      (splitSpawnRequest g st inv cmd t).isNone then
    return outside st "floating cwd/environment"
  let argv := positionals cmd
  if has cmd 'E' && !argv.isEmpty && argv != [[]] then
    return message st (bytes "command cannot be given for empty pane")
  if (flag cmd 'B').any (fun v => (splitBorder st st.nextPane v).isNone) then
    return message st (bytes "pane-border-lines unknown value: " ++ (flag cmd 'B').getD [])
  let pad : Int := if let some border := flag cmd 'B' then
      if border == bytes "none" then 0 else 1
    else if number g st (.window w.id) "pane-border-lines" == 6 then 0 else 1
  if isSplit then
    let some (old, _) := l.root.lookup target | return silentError st
    let some (reduced, created) := Floating.splitFloat old l.width l.height
      (axis cmd) pad (has cmd 'b') (has cmd 'f')
      | return message st (bytes "no space for a new pane")
    let updated := l.edit target reduced
    let some root := updated.root.insertAfter target (.pane st.nextPane created true)
      | return outside st "missing floating anchor"
    return spawnMixed g st inv cmd t w target false updated root w.floatCascade
  else
    let some (geometry, cascade) := newFloatRect g st inv t cmd l (floatCascadeStart w raw) pad
      | return outside st "floating geometry format"
    let .ok geometry := geometry
      | return message (replaceWindow st { w with floatCascade := cascade }) ((errorValue geometry).getD [])
    let some root := l.root.insertAfter target (.pane st.nextPane geometry true)
      | return outside st "missing floating anchor"
    return spawnMixed g st inv cmd t w target false l root cascade

mutual
def mixedResizeSpace (axis : Dir) (edges : List Nat) (extra : Nat := 0) : Floating.Tree → Nat
  | .pane id r floating =>
    if floating then 0
    else Floating.dimension r axis - (if axis == .lr then 1 + extra else if edges.contains id then 2 else 1)
  | .node dir _ children =>
    let spaces := mixedChildResizeSpaces axis edges extra children
    if dir == axis then spaces.sum else spaces.min?.getD 0
def mixedChildResizeSpaces (axis : Dir) (edges : List Nat) (extra : Nat := 0) : List Floating.Tree → List Nat
  | [] => []
  | child :: rest =>
    if child.tiled then mixedResizeSpace axis edges extra child :: mixedChildResizeSpaces axis edges extra rest
    else mixedChildResizeSpaces axis edges extra rest
end

def mixedNewPaneSize (axis : Dir) (edges : List Nat) (extra previous extent count remaining : Nat)
    (child : Floating.Tree) : Nat :=
  if count == 1 then remaining else
  let old := Floating.dimension child.geometry axis
  let minimum := max (2 * (count - 1)) (old - mixedResizeSpace axis edges extra child)
  let scaled := old * extent / previous
  max 1 (if minimum ≤ remaining then min scaled (remaining - minimum) else scaled)

mutual
def mixedSizeCheck (axis : Dir) (edges : List Nat) (extra extent : Nat) : Floating.Tree → Bool
  | .pane .. => decide (extent ≥ 1)
  | .node dir rect children =>
    if dir == axis then
      !children.isEmpty && decide (extent ≥ children.length * 2 - 1) &&
        mixedSizeCheckChildren axis edges extra (some (Floating.dimension rect axis, extent))
          extent children.length children
    else mixedSizeCheckChildren axis edges extra none extent children.length children
def mixedSizeCheckChildren (axis : Dir) (edges : List Nat) (extra : Nat) (span : Option (Nat × Nat))
    (remaining count : Nat) : List Floating.Tree → Bool
  | [] => true
  | child :: rest =>
    match span with
    | none =>
      (match child with | .pane .. => true | .node .. => mixedSizeCheck axis edges extra remaining child) &&
        mixedSizeCheckChildren axis edges extra none remaining (count - 1) rest
    | some (previous, extent) =>
      let size := mixedNewPaneSize axis edges extra previous extent count remaining child
      let used := size + if count == 1 then 0 else 1
      decide (used ≤ remaining) && mixedSizeCheck axis edges extra size child &&
        mixedSizeCheckChildren axis edges extra span (remaining - used) (count - 1) rest
end

mutual
def refitMixedTree (edges : List Nat) (extra : Nat) (rect : Rect) : Floating.Tree → Floating.Tree
  | .pane id old floating => .pane id (if floating then old else rect) floating
  | .node axis _ children =>
    let tiled := children.filter Floating.Tree.tiled
    let previous := (tiled.map (fun t => Floating.dimension t.geometry axis + 1)).sum - 1
    let extent := Floating.dimension rect axis
    .node axis rect (refitMixedChildren edges extra axis rect previous extent tiled.length children)
def refitMixedChildren (edges : List Nat) (extra : Nat) (axis : Dir) (rect : Rect)
    (previous remaining count : Nat) : List Floating.Tree → List Floating.Tree
  | [] => []
  | child :: rest =>
    if child.tiled then
      let size := mixedNewPaneSize axis edges extra previous (Floating.dimension rect axis) count remaining child
      refitMixedTree edges extra (Floating.withSize rect axis size) child ::
        refitMixedChildren edges extra axis rect previous (remaining - (size + 1)) (count - 1) rest
    else child :: refitMixedChildren edges extra axis rect previous remaining count rest
end

def splitFullMixed (root : Floating.Tree) (axis : Dir) (border : Option Bool)
    (new : Nat) (before : Bool) (size : Option Size)
    (activeExtra : Nat := 0) (targetExtra : Nat := 0) : Option Floating.Tree := do
  let rect := root.geometry
  let extent := Floating.dimension rect axis
  let minimum :=
    if axis == .lr then max 3 (2 + targetExtra)
    else if border.isSome then 4 else 3
  if extent < minimum then none else
    let (first, second) := splitSizes extent (size.map (Size.resolve extent)) before
    let retained := if before then second else first
    let inserted := if before then first else second
    let edges := (border.bind fun top => root.tiles.map (Formats.horizontalEdgePanes top)).getD []
    if !mixedSizeCheck axis edges activeExtra retained root then none else
      let old := refitMixedTree edges activeExtra (Floating.withSize rect axis retained) root
      let pane := Floating.Tree.pane new (Floating.withSize rect axis inserted) false
      let children := match old with
        | .node dir _ children => if dir == axis then children else [old]
        | .pane .. => [old]
      return (Floating.Tree.node axis rect (if before then pane :: children else children ++ [pane])).fixOffsets 0 0

def mixedSplitReference (cmd : Command) (l : Floating.Layout) (localSize : Nat) : Nat :=
  if has cmd 'f' then pick (axis cmd) l.width l.height else localSize

def reserveMixedTile (g : Given) (st : State) (w : Window) (cmd : Command)
    (tree : Floating.Tree) (target new : Nat) (size : Option Size) : Option Floating.Tree :=
  if has cmd 'f' then
    splitFullMixed tree (axis cmd) (paneBorder g st w) new (has cmd 'b') size
      (scrollbarExtra g st w) (scrollbarExtra g st w target)
  else
    if axis cmd == .lr &&
        ((tree.lookup target).map (fun (r, _) => r.w)).getD 0 < max 3 (2 + scrollbarExtra g st w target) then
      none
    else tree.splitTiled target new (axis cmd) (has cmd 'b') size

def mixedTileCreate (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (l : Floating.Layout) (id : Nat) : Step := Id.run do
  if has cmd 'I' || has cmd 'W' then return outside st "mixed tiled stdin/wait"
  if (splitSpawnRequest g st inv cmd t).isNone then return outside st "mixed tiled cwd/environment"
  let args := positionals cmd
  if has cmd 'E' && !args.isEmpty && args != [[]] then
    return message st (bytes "command cannot be given for empty pane")
  if (flag cmd 'B').any (fun v => (splitBorder st st.nextPane v).isNone) then
    return message st (bytes "pane-border-lines unknown value: " ++ (flag cmd 'B').getD [])
  let l := (mixedUnzoom w l).floating.getD l
  let .some (r, false) := l.root.lookup id | return message st (bytes "can't split a floating pane")
  let some parsed := splitSize g st inv cmd t (mixedSplitReference cmd l (Floating.dimension r (axis cmd)))
    | return outside st "mixed tiled split size format"
  let .ok size := parsed
    | return message st (bytes "invalid tiled geometry " ++ (errorValue parsed).getD [])
  if !scrollbarExtraReady g st w id then return outside st ScrollbarGeometry.missingReason
  let some root := reserveMixedTile g st w cmd l.root id st.nextPane size
    | return message st (bytes "no space for a new pane")
  return spawnMixed g st inv cmd t w id true l root w.floatCascade

def updateFloatingWindow (st : State) (w : Window) (l : Floating.Layout) : State :=
  replaceWindow st { w with floating := some l }

def floatMoveFlags : List Char := ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R']

def floatOffset (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (l : Floating.Layout) (r : Rect) (pad : Int) :
    Option (Except Bytes (Int × Int)) := do
  let x ← floatArg g st inv t (flag cmd 'X') l.width (-(Int.ofNat l.width)) l.width
  let .ok x := x | return .error (bytes "position " ++ (errorValue x).getD [])
  let y ← floatArg g st inv t (flag cmd 'Y') l.height (-(Int.ofNat l.height)) l.height
  let .ok y := y | return .error (bytes "position " ++ (errorValue y).getD [])
  return do
    let startX := (x.map (· + pad)).getD (Floating.atX r)
    let startY := (y.map (· + pad)).getD (Floating.atY r)
    let (x, y) ← ['U', 'D', 'L', 'R'].foldlM (fun (x, y) c => do
      if !has cmd c then return (x, y)
      let amount ← (Options.strtonumCause ((flag cmd c).getD (bytes "1")) (-2147483648) intMax)
        |>.mapError (bytes "offset " ++ ·)
      return match c with
        | 'U' => (x, y - amount)
        | 'D' => (x, y + amount)
        | 'L' => (x - amount, y)
        | _ => (x + amount, y)) (startX, startY)
    return (x, y)

def updateLiveFloating (st : State) (w : Window) (l current : Floating.Layout) : State :=
  updateFloatingWindow st w
    (if w.zoom.isSome then
      { l with live := some (mixedZoomTarget w, current.root), liveApplied := current.liveApplied,
               zOrder := current.zOrder }
      else current)

def moveFloating (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (l : Floating.Layout) (id : Nat) : Step := Id.run do
  let active := { l with root := Formats.floatingWindowRoot w l true }
  let some (r, true) := active.root.lookup id | return message st (bytes "pane is not floating")
  let commit := updateLiveFloating st w l
  let pad := floatBorder g st id
  let move := fun changed => editActual (active.fixStatus (Formats.paneStatus (zoomContext g) st w)) id changed
  if let some name := flag cmd 'P' then
    if let some order := l.namedOrderWith active.root id (textOf name) then
      return success (commit (active.reorder order)) ["window-layout-changed"]
    let some (x, y) := Floating.namedPosition l.width l.height r pad (textOf name)
      | return message st (bytes "unknown position: " ++ name)
    let changed := Floating.relocate r x y
    let next := if changed == r then active else move changed
    return success (commit next) ["window-layout-changed"]
  if let some raw := flag cmd 'z' then
    let parsed := Options.strtonumCause raw 0 4294967295
    let .ok rank := parsed | return message st (bytes "z-index " ++ (errorValue parsed).getD [])
    return success (commit (active.reorder (l.insertRankWith active.root id rank.toNat)))
      ["window-layout-changed"]
  let some parsed := floatOffset g st inv cmd t l r pad | return outside st "floating coordinate format"
  let .ok (x, y) := parsed | return message st ((errorValue parsed).getD [])
  let changed := Floating.relocate r x y
  if changed == r then return success st
  return success (commit (move changed)) ["window-layout-changed"]

def floatResizeArgs (g : Given) (st : State) (w : Window) (l : Floating.Layout)
    (cmd : Command) (id : Nat) : List (Except Bytes (Dir × Int × Bool × Bool)) :=
  let absolute := fun (c : Char) (dim : Nat) (d : Dir) (label : String) (extra : Int) =>
    if has cmd c then
      [((percentage ((flag cmd c).getD []) dim 0 10000).mapError (bytes label ++ ·)).map
        fun amount => (d, amount + extra, true, false)]
    else []
  let status := Formats.paneStatus (zoomContext g) st w
  let extra := if (l.actual.lookup id).any (fun r =>
      (status == 1 && r.y == 1) ||
      (status == 2 && Floating.atY r + Int.ofNat r.h == Int.ofNat (l.height - 1))) then 1 else 0
  let relative := fun (c : Char) (d : Dir) (opposite : Bool) =>
    if has cmd c then
      let raw := ((flag cmd c).or (positionals cmd).head?).getD (bytes "1")
      [((Options.strtonumCause raw (-2147483648) intMax).mapError (bytes "adjustment " ++ ·)).map
        fun amount => (d, amount, false, opposite)]
    else []
  absolute 'x' l.width .lr "width " 0 ++ absolute 'y' l.height .tb "height " extra ++
    relative 'U' .tb true ++ relative 'D' .tb false ++ relative 'L' .lr true ++ relative 'R' .lr false

def floatResizeLength (r : Rect) (d : Dir) (amount pad : Int) (absolute : Bool) : Int :=
  if absolute then
    if amount >= 3 then amount - 2 * pad else amount
  else Int.ofNat (pick d r.w r.h) + amount

def floatResizeOne (r : Rect) (d : Dir) (amount pad : Int) (absolute opposite : Bool) :
    Except Bytes Rect :=
  if !absolute && amount == 0 then .ok r else
  let length := floatResizeLength r d amount pad absolute
  if length < 1 || length > 10000 then
    .error (bytes (if absolute then "size size is too big or too small"
      else "adjustment change is too big or too small"))
  else
    let offset := if !absolute && opposite then amount else 0
    .ok (if d == .lr then Floating.rect (Floating.atX r - offset) (Floating.atY r) length.toNat r.h
         else Floating.rect (Floating.atX r) (Floating.atY r - offset) r.w length.toNat)

def floatResized (pad : Int) (r : Rect) (opposite : Bool) :
    List (Except Bytes (Dir × Int × Bool × Bool)) → Rect × Option Bytes
  | [] => (r, none)
  | .error err :: _ => (r, some err)
  | .ok (d, amount, absolute, edge) :: rest =>
    let opposite := opposite || edge
    match floatResizeOne r d amount pad absolute opposite with
    | .error err => (r, some err)
    | .ok changed => floatResized pad changed opposite rest

def overZoomResizeInput (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (tree : Floating.Tree) (id : Nat) : Option (Rect × (Rect × Option Bytes)) := do
  let (r, true) ← tree.lookup id | none
  let active := { l with actual := [(id, (l.liveApplied.lookup id).getD r)] }
  return (r, floatResized (floatBorder g st id) r false (floatResizeArgs g st w active cmd id))

def resizeOverZoomFloating (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) : Step := Id.run do
  let some (_, tree) := l.live | return silentError st
  let some (old, changed, error) := overZoomResizeInput g st cmd w l tree id | return silentError st
  let edited := tree.editFloat id (fun _ => changed)
  if let some err := error then
    if changed == old then return message st err
    let applied := (l.liveApplied.lookup id).getD old
    let liveApplied := (id, applied) :: l.liveApplied.filter (·.1 != id)
    return message (updateLiveFloating st w l { l with root := edited, liveApplied }) err
  let current := { l with root := edited.fixOffsets 0 0, liveApplied := [] }
  let next := updateLiveFloating st w l current
  let resized := (windowById next w.id).toList.flatMap (zoomSizeEvents g st w)
  return { success next with
    events := resized ++ ["window-layout-changed", "after-resize-pane"].map bytes }

def resizeFloating (g : Given) (st : State) (cmd : Command) (w : Window) (l : Floating.Layout)
    (id : Nat) : Step :=
  let plain := mixedUnzoom w l
  let l' := plain.floating.getD l
  match l'.root.lookup id with
  | some (r, true) =>
    let (changed, error) := floatResized (floatBorder g st id) r false (floatResizeArgs g st plain l' cmd id)
    let leaving := leaveZoomEvents g st w
    let layout := l'.edit id changed
    match error with
    | some err => { message (updateFloatingWindow st plain layout) err with events := leaving }
    | none =>
      let next := { layout with root := layout.root.fixOffsets 0 0 }.fixStatus
        (Formats.paneStatus (zoomContext g) st plain)
      let resized := plain.panes.filterMap fun p =>
        let dimensions := fun (r : Rect) => (r.w, r.h)
        if (l'.actual.lookup p.id).map dimensions == (next.actual.lookup p.id).map dimensions
        then none else some (bytes "pane-resized")
      { success (updateFloatingWindow st plain next) with
        events := leaving ++ resized ++ ["window-layout-changed", "after-resize-pane"].map bytes }
  | _ => silentError st

def resizeMixedTile (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) : Step := Id.run do
  let some tile := l.root.tiles | return silentError st
  if (scrollbarExtraOption g st w).isNone then return outside st ScrollbarGeometry.missingReason
  let plain := mixedUnzoom w l
  let l' := plain.floating.getD l
  let before := { w.layout with root := tile, manual := none }
  let target := { w with layout := before }
  let mut layout := before
  let mut next := plain
  for argument in paneResizeArguments g st target cmd id do
    match argument with
    | .error err => return message (replaceWindow st next) err
    | .ok operation =>
      layout := resizeBorderStep (paneBorder g st w) layout operation (scrollbarExtra g st w)
      let root := (l'.root.restoreTileSizes (layout.root.panes 0 0)).fixOffsets 0 0
      next := { next with floating := some { l' with root } }
  let geometry := (next.floating.getD l').fixStatus (Formats.paneStatus (zoomContext g) st plain)
  let events := leaveZoomEvents g st w ++ ["window-layout-changed", "after-resize-pane"].map bytes
  return { success (updateFloatingWindow st next geometry) with events }

def floatWindowWith (w : Window) (l : Floating.Layout) : Window :=
  { w with floating := some l }

def raiseSelectedFloat (root : Floating.Tree) (l : Floating.Layout) (id : Nat) : Floating.Layout :=
  if root.isFloat id then l.reorder (id :: l.zOrder.erase id) else l

def floatEditSelect (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (w : Window) (l : Floating.Layout) (select : Bool) : Step := Id.run do
  let effective := withoutFlags cmd [Parse.Args.ascii 'Z']
  if select && !has cmd 'l' && (has cmd 'm' || has cmd 'M') then
    let targetId := (zoomTarget g st inv effective 't' .pane).bind (·.1.pane)
    if has cmd 'm' && w.zoom.isSome &&
        targetId.any (fun tid => ((Formats.floatingWindowRoot w l true).lookup tid).isNone) then
      return success st
    let result := selectPane g st inv effective
    let some tid := targetId | return result
    let some updated := windowById result.state w.id | return result
    if Formats.paneIsFloating w tid && tid != updated.focus.active &&
        l.modal.all (· == tid) && (paneIn updated tid).isSome then
      let (st', focused) := activate result.state updated tid
      let next := l.reorder (tid :: l.zOrder.erase tid)
      return { result with
        state := updateFloatingWindow st' focused next
        events := result.events ++ [bytes "window-pane-changed"] }
    return result
  let result := (if select then selectPane else lastPane) g st inv effective
  let some updated := windowById result.state w.id | return result
  let id := updated.focus.active
  let cycle := select && !has cmd 'l' && !has cmd 'g' && (direction cmd).isSome && w.zoom.isSome
  let rezoomed := if cycle then
      let plain := fixWindowStatus g st (mixedUnzoom w l)
      let base := mixedZoom g st plain (plain.floating.getD l) (mixedZoomTarget w)
      (base, viewportEvents g st w plain ++ viewportEvents g st plain base)
    else (w, [])
  let base := rezoomed.1
  let layout := base.floating.getD l
  let cycleEv := rezoomed.2
  if id == w.focus.active then
    let state := if cycle then updateFloatingWindow result.state { updated with zoom := base.zoom } layout
      else result.state
    return { result with state, events := cycleEv ++ result.events }
  if l.modal.isSome && l.modal != some id then
    let state := if cycle then
        match windowById st w.id with
        | none => st
        | some old => updateFloatingWindow st { old with zoom := base.zoom } layout
      else st
    return { success state with events := cycleEv }
  let updated := { updated with zoom := base.zoom }
  let visible := Formats.floatingWindowRoot base layout true
  if !base.zoom.isSome || (visible.lookup id).isSome then
    let next := raiseSelectedFloat visible layout id
    return { result with state := updateFloatingWindow result.state updated next, events := cycleEv ++ result.events }
  let unzoomed := (mixedUnzoom base layout).floating.getD layout
  let next := raiseSelectedFloat unzoomed.root unzoomed id
  let restored := fixWindowStatus g result.state { updated with zoom := none, floating := some next }
  let restored := if has cmd 'Z' then mixedZoom g result.state restored
    (restored.floating.getD next) id else restored
  let popEv := if has cmd 'Z' && restored.zoom.isSome then
    [bytes "window-zoomed", bytes "window-layout-changed"] else []
  return { result with
    state := replaceWindow result.state restored
    events := cycleEv ++ leaveZoomEvents g st base ++ result.events ++ popEv }

def rememberFloat (l : Floating.Layout) (id : Nat) (r : Rect) : Floating.Layout :=
  { l with memory := (id, r) :: l.memory.filter (·.1 != id) }

def floatActivateStep (st : State) (cmd : Command) (w : Window) (l : Floating.Layout)
    (id : Nat) : Step :=
  let w := floatWindowWith w l
  let (st, updated) :=
    if has cmd 'd' || l.modal.any (· != id) then (st, w) else activate st w id
  let events := if w.focus.active == updated.focus.active then [] else ["window-pane-changed"]
  success (replaceWindow st updated) (events ++ ["window-layout-changed"])

def convertToFloat (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Step :=
  withTarget g st inv cmd 's' .pane {} fun t =>
  withTarget g st inv cmd 't' .window { windowIndex := true } fun _ => Id.run do
    let some w := targetWindow st t | return silentError st
    let some id := t.pane | return silentError st
    let l := floatLayoutOf g st w
    if l.modal == some id then return message st (bytes "pane is modal")
    if !w.zoom.isSome && l.root.isFloat id then return message st (bytes "pane is already floating")
    if w.zoom.isSome then return message st (bytes "can't float a pane while window is zoomed")
    let pad : Int := if number g st (.window w.id) "pane-border-lines" == 6 then 0 else 1
    let some (geometry, cascade) := newFloatRect g st inv t cmd l w.floatCascade pad (l.memory.lookup id)
      | return outside st "float conversion format"
    let w := { w with floatCascade := cascade }
    let .ok geometry := geometry
      | return message (replaceWindow st w) (bytes "failed to float pane: " ++ (errorValue geometry).getD [])
    let some root := l.root.floatPane id geometry | return silentError st
    let next := { l with root, zOrder := id :: l.zOrder.erase id }
    return floatActivateStep st cmd w
      (rememberFloat (next.fixStatus (Formats.paneStatus (zoomContext g) st w)) id geometry) id

def retileFloating (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) : Step := Id.run do
  let some (geometry, true) := l.root.lookup id
    | return message st (bytes "pane is not floating")
  if (scrollbarExtraOption g st w).isNone ||
      !(l.root.retileNeighbourPane id).all (fun pid => (scrollbarExtraOption g st w pid).isSome) then
    return outside st ScrollbarGeometry.missingReason
  let l := rememberFloat l id geometry
  let some root := l.root.retile (fun pid => scrollbarExtra g st w pid) (scrollbarExtra g st w) id l.width l.height
    | return message (updateFloatingWindow st (unzoom w) { l with live := none }) (bytes "no space for a new pane")
  let next := { l with root := root.fixOffsets 0 0, zOrder := l.zOrder.erase id ++ [id], live := none }
  let result := floatActivateStep st cmd (unzoom w)
    (next.fixStatus (Formats.paneStatus (zoomContext g) st w)) id
  return { result with events := leaveZoomEvents g st w ++ result.events }

def removeFloatMetadata (l : Floating.Layout) (id : Nat) : Option Floating.Layout := do
  let root ← l.root.close id
  return { l with root, zOrder := l.zOrder.erase id, actual := (l.actual.filter (·.1 != id))
                  modal := l.modal.filter (· != id)
                  modalLast := if l.modal == some id then none else l.modalLast.filter (· != id)
                  overZoom := l.overZoom.erase id, memory := l.memory.filter (·.1 != id)
                  live := none }

def removeFromMixed (st : State) (w : Window) (l : Floating.Layout) (id : Nat)
    (status : Int := 0) : Option (State × List String) := do
  let base := (mixedUnzoom w l).floating.getD l
  let l' ← removeFloatMetadata base id
  let (next, events) ← killFromWindow st w id
  let changed ← windowById next w.id
  let changed := if l.modal == some id then
      match l.modalLast with
      | some old =>
        if (paneIn changed old).isSome then
          { changed with focus := ⟨old, changed.focus.last.erase old⟩ }
        else changed
      | none => changed
    else changed
  return (updateFloatingWindow next (unzoom changed) (l'.fixStatus status), events)

def popZoomTarget (w : Window) (l : Floating.Layout) (saved : Option Nat) : Nat :=
  if !l.overZoom.contains w.focus.active || !l.root.isFloat w.focus.active then
    w.focus.active
  else match saved with
    | some target => if w.panes.any (·.id == target) then target else w.focus.active
    | none => w.focus.active

def unzoomMixedAt (g : Given) (st : State) (wid : Nat) : State :=
  match windowById st wid with
  | some w =>
    if w.zoom.isSome then
      w.floating.elim st (fun l => replaceWindow st (fixWindowStatus g st (mixedUnzoom w l)))
    else st
  | none => st

@[simp] theorem unzoomMixedAt_sessions (g : Given) (st : State) (wid : Nat) :
    (unzoomMixedAt g st wid).sessions = st.sessions := by
  unfold unzoomMixedAt
  split
  · next w _ =>
    split
    · cases w.floating <;> rfl
    · rfl
  · rfl

@[simp] theorem unzoomMixedAt_clients (g : Given) (st : State) (wid : Nat) :
    (unzoomMixedAt g st wid).clients = st.clients := by
  unfold unzoomMixedAt
  split
  · next w _ =>
    split
    · cases w.floating <;> rfl
    · rfl
  · rfl

@[simp] theorem unzoomMixedAt_clock (g : Given) (st : State) (wid : Nat) :
    (unzoomMixedAt g st wid).clock = st.clock := by
  unfold unzoomMixedAt
  split
  · next w _ =>
    split
    · cases w.floating <;> rfl
    · rfl
  · rfl

def killMixedStart (g : Given) (st : State) (cmd : Command) (wid : Nat) : State :=
  if has cmd 'a' then unzoomMixedAt g st wid else st

@[simp] theorem killMixedStart_sessions (g : Given) (st : State) (cmd : Command) (wid : Nat) :
    (killMixedStart g st cmd wid).sessions = st.sessions := by
  unfold killMixedStart
  split <;> simp

@[simp] theorem killMixedStart_clients (g : Given) (st : State) (cmd : Command) (wid : Nat) :
    (killMixedStart g st cmd wid).clients = st.clients := by
  unfold killMixedStart
  split <;> simp

@[simp] theorem killMixedStart_clock (g : Given) (st : State) (cmd : Command) (wid : Nat) :
    (killMixedStart g st cmd wid).clock = st.clock := by
  unfold killMixedStart
  split <;> simp

def killMixed (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (id : Nat) (dispose : Option Groups.Dispose := none) : Step := Id.run do
  if has cmd 'f' && !has cmd 'a' then return message st (bytes "-f only valid with -a")
  if w.panes.length == 1 then return killPaneForGroups dispose g st inv cmd
  let targets := if has cmd 'a' then w.panes.filter (·.id != id) else w.panes.filter (·.id == id)
  let mut next := killMixedStart g st cmd w.id
  let mut events := []
  for p in targets do
    let passes ← if let some format := flag cmd 'f' then
      match g.expand next { inv with client := none } (paneTarget t p.id) format with
      | some value => pure (formatTrue value)
      | none => return outside st "kill-pane filter format"
      else pure true
    if passes then
      let some old := windowById next w.id | return silentError st
      let some layout := old.floating | return silentError st
      let some (updated, notes) := removeFromMixed next old layout p.id
        (Formats.paneStatus (zoomContext g) next old)
        | return outside st "kill mixed layout"
      next := updated
      events := events ++ notes
  let before := w.floating.bind (·.live)
  let pushFlag := has cmd 'a' == false && w.floating.any (·.overZoom.contains id)
  let (final, rezoomed) := if pushFlag && w.zoom.isSome then
    match windowById next w.id with
    | some changed =>
      match changed.floating with
      | some l =>
        let zoomed := mixedZoom g next changed l (popZoomTarget changed l (before.map Prod.fst))
        (replaceWindow next zoomed, zoomed.zoom.isSome)
      | none => (next, false)
    | none => (next, false)
    else (next, false)
  let popEvents := if rezoomed then ["window-zoomed", "window-layout-changed"] else []
  let result := success final (events ++ popEvents ++ ["after-kill-pane"])
  return { result with events := leaveZoomEvents g st w ++ result.events }

def breakPassedShuffle (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (dispose : Option Groups.Dispose) : Bool := Id.run do
  let .found source := resolveTarget g st inv (flag cmd 's') .pane {} | return false
  let .found target := resolveTarget g st inv (flag cmd 't') .window { windowIndex := true } | return false
  let some w := targetWindow st source | return false
  let some _ := source.pane >>= paneIn w | return false
  let some _ := source.session.bind (sessionById st) | return false
  let some dst := target.session.bind (sessionById st) | return false
  if has cmd 'W' || (flag cmd 'n').any (fun name => (cleanTitle name).isNone) then return false
  return if dispose.isSome || st.sessions.any (·.group.isSome) then
    (breakIndexGrouped st dst source target cmd).isSome
  else (breakIndex st dst source target cmd).isSome

def unzoomMixedBreakError (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (w : Window) (dispose : Option Groups.Dispose) (result : Step) : Step :=
  if result.status == .error && w.zoom.isSome && breakPassedShuffle g st inv cmd dispose then
    { result with state := unzoomMixedAt g result.state w.id
                  events := leaveZoomEvents g st w ++ result.events }
  else result

theorem unzoomMixedBreakError_property (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (w : Window) (dispose : Option Groups.Dispose) (result : Step) (P : State → Prop)
    (before : P result.state) (unzoomed : P (unzoomMixedAt g result.state w.id)) :
    P (unzoomMixedBreakError g st inv cmd w dispose result).state := by
  unfold unzoomMixedBreakError
  split
  · exact unzoomed
  · exact before

def breakMixed (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (w : Window) (l : Floating.Layout) (id : Nat) (dispose : Option Groups.Dispose := none) : Step := Id.run do
  if l.modal == some id then return message st (bytes "pane is modal")
  let result := breakPaneForGroups dispose g st inv (withoutFlags cmd [Parse.Args.ascii 'P'])
  if result.status != .ok then return unzoomMixedBreakError g st inv cmd w dispose result
  let printed := fun (step : Step) =>
    withTarget g st inv cmd 't' .window { windowIndex := true } fun target =>
      match target.session.bind (sessionById step.state), paneById step.state id with
      | some session, some (owner, _) =>
        match session.links.find? (·.window == owner.id) with
        | some link => printResult g st inv cmd (linkTarget session link id) step
        | none => step
      | _, _ => step
  if w.panes.length == 1 then return printed result
  let some changed := windowById result.state w.id | return result
  let some created := windowById result.state st.nextWindow | return result
  let base := (mixedUnzoom w l).floating.getD l
  let some layout := removeFloatMetadata base id | return outside st "break mixed layout"
  let root := .pane id l.width l.height
  let final := replaceWindow (updateFloatingWindow result.state (unzoom changed)
    (layout.fixStatus (Formats.paneStatus (zoomContext g) st w)))
    { created with layout := { created.layout with root } }
  return printed { result with state := final, events := leaveZoomEvents g st w ++ result.events }

def swapFloatTree (l : Floating.Layout) (rename : Nat → Nat) : Floating.Layout :=
  { l with root := l.root.mapIds rename
           zOrder := l.zOrder.map rename
           memory := l.memory.map (fun (key, value) => (rename key, value)) }

def rezoomTarget (old w : Window) (l : Floating.Layout) : Nat :=
  let was := mixedZoomTarget old
  if l.overZoom.contains w.focus.active && l.root.isFloat w.focus.active &&
      w.panes.any (·.id == was) then
    was
  else w.focus.active

def swapUnzoom (w : Window) (l : Floating.Layout) : Window :=
  if w.floating.isSome then mixedUnzoom w l else unzoom w

def swapMixed (g : Given) (st : State) (cmd : Command)
    (src dst : Window) (source target : Pane) : Step := Id.run do
  let left := floatLayoutOf g st src
  let right := floatLayoutOf g st dst
  if left.modal == some source.id || right.modal == some target.id then return message st (bytes "pane is modal")
  let directional := has cmd 'D' || has cmd 'U'
  if directional && right.root.isFloat target.id then
    let error := if has cmd 'D' then "cannot swap down on floating pane"
      else "cannot swap up on floating pane"
    let plain := swapUnzoom dst right
    let unzoomed := (mixedUnzoom dst right).floating.getD { right with live := none }
    let overZoom := (dst.panes.map Pane.id).filter fun i =>
      st.floatOverZoom.contains i || left.overZoom.contains i || right.overZoom.contains i
    let refit := (swapFloatTree { unzoomed with live := none, overZoom } id).fixStatus
      (Formats.paneStatus (zoomContext g) st dst)
    let fitted := unzoom (floatWindowWith dst refit)
    let next := if has cmd 'Z' then
        if dst.zoom.isSome then replaceWindow st (mixedZoom g st fitted refit (rezoomTarget dst fitted refit))
        else st
      else replaceWindow st plain
    let events := viewportEvents g st dst plain ++ (if has cmd 'Z' && dst.zoom.isSome then
      enterZoomEvents g st plain dst else [])
    return { message next (bytes error) with events }
  let src := if directional then dst else src
  let source := if directional then
      let tiles := (dst.panes.map Pane.id).filter fun i => !right.root.isFloat i
      (paneIn dst (adjacentId tiles target.id (has cmd 'D'))).getD source
    else source
  if source.id == target.id then
    let keepZoom := has cmd 'Z'
    let plain := swapUnzoom dst right
    if dst.zoom.isNone || !keepZoom || dst.floating.isNone then
      let next := if keepZoom || dst.zoom.isNone then st else replaceWindow st plain
      return { success next with events := viewportEvents g st dst plain }
    let unzoomed := (mixedUnzoom dst right).floating.getD { right with live := none }
    let overZoom := (dst.panes.map Pane.id).filter fun i =>
      st.floatOverZoom.contains i || left.overZoom.contains i || right.overZoom.contains i
    let swapped := (swapFloatTree { unzoomed with live := none, overZoom } id).fixStatus
      (Formats.paneStatus (zoomContext g) st dst)
    let fitted := unzoom (floatWindowWith dst swapped)
    let again := mixedZoom g st fitted swapped (rezoomTarget dst fitted swapped)
    return { success (replaceWindow st again) with
      events := viewportEvents g st dst plain ++ enterZoomEvents g st plain again }
  let rename := Cell.swapId source.id target.id
  let result := applySwap st src dst source target (has cmd 'd')
  let used := if src.id == dst.id then [(dst, right)] else [(dst, right), (src, left)]
  let next := used.foldl (fun acc (old, data) =>
    match windowById acc old.id with
    | none => acc
    | some w =>
      let plain := (mixedUnzoom old data).floating.getD { data with live := none }
      let overZoom := (w.panes.map Pane.id).filter fun i =>
        st.floatOverZoom.contains i || left.overZoom.contains i || right.overZoom.contains i
      let swapped := (swapFloatTree { plain with live := none, overZoom } rename).fixStatus
        (Formats.paneStatus (zoomContext g) acc w)
      let w := unzoom (floatWindowWith w swapped)
      let w := if old.zoom.isSome && has cmd 'Z' then
          mixedZoom g acc w swapped (rezoomTarget old w swapped)
        else w
      replaceWindow acc w) result.state
  return { result with state := next, events := used.flatMap (fun (w, _) => leaveZoomEvents g st w) ++
    result.events ++ (used.reverse.flatMap fun (old, _) =>
      ((windowById next old.id).filter (·.zoom.isSome)).toList.flatMap fun w =>
        enterZoomEvents g next (unzoom w) w) }

def rotateMixedLayout (l : Floating.Layout) (rename : Nat → Nat) : Floating.Layout :=
  { l with root := l.root.mapIds rename, live := none
           actual := l.actual.map (fun (id, r) => (rename id, r))
           memory := l.memory.map (fun (id, r) => (rename id, r)) }

def rotateMixed (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (w : Window) (l : Floating.Layout) : Step := Id.run do
  let dir := if has cmd 'D' then RotateDir.down else RotateDir.up
  let effective := withoutFlags cmd [Parse.Args.ascii 'Z']
  let result := rotateWindow g st inv effective
  let some updated := windowById result.state w.id | return result
  let modalBlocked := l.modal.any (· != updated.focus.active)
  let updated := if modalBlocked then { updated with focus := w.focus } else updated
  let baseEvents := if modalBlocked then
      result.events.filter (· != bytes "window-pane-changed")
    else result.events
  let rename := Cell.rotateId dir (w.panes.map Pane.id)
  let plain := (mixedUnzoom w l).floating.getD { l with live := none }
  let actual := if w.zoom.isSome then (plain.fixStatus (Formats.paneStatus (zoomContext g) st w)).actual
    else plain.actual
  let keptRects := copiedRects g st (floatWindowWith (unzoom w) { plain with actual }) rename
  let layout := rotateMixedLayout { plain with actual } rename
  let rotated := unzoom (floatWindowWith updated layout)
  let rotated := if w.zoom.isSome && has cmd 'Z' then
      mixedZoom g result.state rotated layout (rezoomTarget w rotated layout) keptRects
    else rotated
  let state := { replaceWindow result.state rotated with keptRects }
  let events := leaveZoomEvents g st w ++ baseEvents ++
    (if rotated.zoom.isSome then enterZoomEvents g state (unzoom rotated) rotated else [])
  return { result with state, events }

def fitMixed (g : Given) (st : State) (l : Floating.Layout) (width height : Nat)
    (border : Option Bool := none) (extra : Nat := 0) :
    Floating.Layout :=
  let clamped := l.root.clampFloat width height (fun id => (floatBorder g st id).toNat)
  match clamped.tiles with
  | none =>
    match clamped with
    | .node d r cs =>
      let w := max width r.w
      let h := max height r.h
      { l with root := .node d ⟨0, 0, w, h⟩ cs, width := w, height := h }
    | .pane .. => { l with root := clamped, width, height }
  | some tiled =>
    let adjusted := Tmuxspec.resizeWindowBorder border extra width height tiled
    let root := (clamped.restoreTileSizes (adjusted.panes 0 0)).fixOffsets 0 0
    { l with root, width := adjusted.sx, height := adjusted.sy }

def manualRefitMixed (g : Given) (st : State) (w : Window) (l : Floating.Layout) : Floating.Layout :=
  match w.layout.manual with
  | none => l
  | some (sx, sy) =>
    if number g st (.window w.id) "window-size" != 2 then l
    else
      let (cx, cy) := Sessions.boundSize ((Sessions.linkedWindowSize g st w).getD (sx, sy))
      fitMixed g st l cx cy (paneBorder g st w) (scrollbarExtra g st w)

def joinMixed (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (src dst : Window) (p : Pane) (id : Nat) (dispose : Option Groups.Dispose := none) : Step := Id.run do
  let dest := floatLayoutOf g st dst
  let origin := floatLayoutOf g st src
  if origin.modal == some p.id || dest.modal == some id then return message st (bytes "pane is modal")
  let same := src.id == dst.id
  let dstPlain := if dst.floating.isSome then mixedUnzoom dst dest else unzoom dst
  let srcPlain := if same then dstPlain else if src.floating.isSome then mixedUnzoom src origin else unzoom src
  let unzoomed := replaceWindow st dstPlain
  let unzoomed := if same then unzoomed else replaceWindow unzoomed srcPlain
  let leaving := leaveZoomEvents g st dst ++ (if same then [] else leaveZoomEvents g st src)
  let dest := dstPlain.floating.getD dest
  let origin := srcPlain.floating.getD origin
  if p.id == id then
    if dest.root.isFloat id then
      let step := retileFloating g unzoomed cmd dstPlain dest id
      return { step with events := leaving ++ step.events }
    else
      return { message unzoomed (bytes "source and target panes must be different") with
        events := leaving }
  if dest.root.isFloat id then
    return { message unzoomed (bytes "size or position can't split a floating pane") with
      events := leaving }
  let reference := mixedSplitReference cmd dest
    (((dest.root.lookup id).map (fun (r, _) => Floating.dimension r (axis cmd))).getD 0)
  let some parsed := splitSize g unzoomed inv cmd t reference | return outside st "move size format"
  let .ok size := parsed
    | return { message unzoomed (bytes "size or position invalid tiled geometry " ++ (errorValue parsed).getD []) with
        events := leaving }
  if !scrollbarExtraReady g unzoomed dstPlain id then
    return outside st ScrollbarGeometry.missingReason
  let some root := reserveMixedTile g unzoomed dstPlain cmd dest.root id st.nextPane size
    | return { message unzoomed (bytes "size or position no space for a new pane") with
        events := leaving }
  let backed := addFloatingSlot dstPlain st.nextPane (Layout.insertPane id st.nextPane (has cmd 'b') dstPlain.layout.paneIds)
  let result := transferPaneForGroups g unzoomed cmd t srcPlain dstPlain p id backed dispose
  if result.status != .ok then return { result with events := leaving ++ result.events }
  let next := result.state
  let some target := windowById next dst.id | return silentError st
  let dest := { dest with root }
  let dest := if same then removeFloatMetadata dest p.id else some dest
  let some dest := dest | return outside st "mixed transfer removal"
  let destOver := if (st.floatOverZoom.contains p.id || origin.overZoom.contains p.id) &&
      !dest.overZoom.contains p.id then p.id :: dest.overZoom else dest.overZoom
  let dest := { dest with root := (dest.root.mapIds (fun i => if i == st.nextPane then p.id else i)).fixOffsets 0 0
                          zOrder := Layout.insertPane id p.id (has cmd 'b') dest.zOrder
                          overZoom := destOver, live := none }
  let next := updateFloatingWindow next (unzoom target)
    (dest.fixStatus (Formats.paneStatus (zoomContext g) next target))
  let next := if same then next else
    match windowById next src.id, removeFloatMetadata origin p.id with
    | some changed, some l =>
      let l := manualRefitMixed g next changed l
      updateFloatingWindow next (unzoom changed)
        (l.fixStatus (Formats.paneStatus (zoomContext g) next changed))
    | _, _ => next
  let events := leaving ++ result.events
  return { result with state := next, events }

def resizeMixedWindow (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (session : Option Nat) : Step := Id.run do
  let parsed := Options.strtonumCause ((positionals cmd).head?.getD (bytes "1")) 1 intMax
  let .ok adjust := parsed | return message st (bytes "adjustment " ++ (errorValue parsed).getD [])
  let measure := fun key previous =>
    if has cmd key then (numeric (flag cmd key) 1 10000).map Int.toNat else .ok previous
  let x := measure 'x' l.width
  let y := measure 'y' l.height
  let .ok x := x | return message st (bytes "width " ++ (errorValue x).getD [])
  let .ok y := y | return message st (bytes "height " ++ (errorValue y).getD [])
  let n := adjust.toNat
  let (x, y) := if has cmd 'L' then (if x >= n then x - n else x, y)
    else if has cmd 'R' then (x + n, y)
    else if has cmd 'U' then (x, if y >= n then y - n else y)
    else if has cmd 'D' then (x, y + n)
    else (x, y)
  let manual := requestedWindowSize g st w session cmd (x, y)
  if (scrollbarExtraOption g st w).isNone then return outside st ScrollbarGeometry.missingReason
  let plain := mixedUnzoom w l
  let layout := fitMixed g st (plain.floating.getD l) manual.1 manual.2 (paneBorder g st w) (scrollbarExtra g st w)
  let fixed := layout.fixStatus (Formats.paneStatus (zoomContext g) st plain)
  let resized := { plain with floating := some fixed, layout := { w.layout with manual := some manual } }
  let styled := setNumber st (.window w.id) "window-size" 2
  let updated := if w.zoom.isSome then mixedZoom g styled resized fixed (mixedZoomTarget w) else resized
  let next := replaceWindow styled updated
  let events := leaveZoomEvents g st w ++
    (if updated.zoom.isSome then enterZoomEvents g next resized updated else []) ++
    ["window-layout-changed", "after-resize-window"].map bytes
  return { success next with events }

mutual
def parsedMixedTree (assign : Nat → Nat) : LayoutV2.ParsedCell → Floating.Tree
  | .pane r p => .pane (assign p.index) (Floating.rect r.x r.y r.w r.h) p.zindex.isSome
  | .node d r cs => .node d (Floating.rect r.x r.y r.w r.h) (parsedMixedChildren assign cs)
def parsedMixedChildren (assign : Nat → Nat) : List LayoutV2.ParsedCell → List Floating.Tree
  | [] => []
  | c :: cs => parsedMixedTree assign c :: parsedMixedChildren assign cs
end

def arrangeMixedJson (g : Given) (st saved : State) (w shell : Window)
    (l : Floating.Layout) (raw : Bytes) : Step := Id.run do
  let failed := fun error =>
    { message (replaceWindow st shell) error with events := leaveZoomEvents g st w }
  let outcome := LayoutV2.read raw
  let .ok parsed := outcome | return match outcome with
    | .error e => failed (layoutErrorBytes raw e)
    | .ok _ => silentError (replaceWindow st shell)
  let records := parsed.leaves
  let all := w.panes.map Pane.id
  if all.length > records.length then
    return failed (bytes s!"have {all.length} panes but need {records.length}: " ++ raw)
  let initial := parsedMixedTree id parsed
  let some trimmed := initial.trim (records.length - all.length)
    | return outside st "trimmed mixed JSON"
  let leaves := records.filter fun entry => (trimmed.lookup entry.index).isSome
  let ordered := LayoutV2.sortRanks (fun a b : LayoutV2.Leaf => a.index ≤ b.index) leaves
  let bindings := ordered.zip all
  let byIndex := (bindings.map fun (leaf, id) => (leaf.index, id))
  let root := trimmed.repairRoot.mapIds (fun i => (byIndex.lookup i).getD i)
  let ranks := bindings.filterMap fun (p, id) => p.zindex.map (·, id)
  let zOrder := (LayoutV2.sortRanks (fun a b => a.1 ≤ b.1) ranks).map Prod.snd ++
    l.zOrder.filter (fun id => !root.isFloat id)
  let tiles := root.tiles
  if !root.geometryFits then return failed (bytes "size mismatch after applying layout: " ++ raw)
  let width := (tiles.map Cell.sx).getD l.width
  let height := (tiles.map Cell.sy).getD l.height
  let fixed := root.fixOffsets 0 0
  let l := ({ l with root := fixed, zOrder, width, height, live := none }).fixStatus
    (Formats.paneStatus (zoomContext g) st w)
  let focus := LayoutV2.applyFocus w.focus bindings
  let (next, changed) := stampFocus saved w { floatWindowWith shell l with focus }
  let events := leaveZoomEvents g st w ++
    (if changed.focus.active != w.focus.active then [bytes "window-pane-changed"] else []) ++
    ["window-layout-changed", "after-select-layout"].map bytes
  return { success (replaceWindow next changed) with events }

def appendLayoutFloats (root : Floating.Tree) (floats : List Floating.Tree) : Floating.Tree :=
  if floats.isEmpty then root else
    match root with
    | .node d r children => .node d r (children ++ floats)
    | .pane _ r _ => .node .tb r (root :: floats)

def interleaveLayoutFloats (paneIds : List Nat) (oldRoot : Floating.Tree)
    (children : List Floating.Tree) (skip : Option Nat) : List Floating.Tree :=
  paneIds.filterMap fun id =>
    if some id == skip then none
    else match oldRoot.lookup id with
      | some (r, true) => some (.pane id r true)
      | _ => children.find? fun child =>
        match child with
        | .pane pid _ false => pid == id
        | _ => false

def placeLayoutFloats (choice : Cmd) (paneIds : List Nat) (oldRoot : Floating.Tree)
    (tiled : Floating.Tree) : Floating.Tree :=
  let floats := paneIds.filterMap fun id =>
    match oldRoot.lookup id with
    | some (r, true) => some (Floating.Tree.pane id r true)
    | _ => none
  if floats.isEmpty then tiled else
    let firstTiled := paneIds.find? fun id => !oldRoot.isFloat id
    match choice, tiled with
    | .preset .evenHorizontal, .node d r children
    | .preset .evenVertical, .node d r children =>
      .node d r (interleaveLayoutFloats paneIds oldRoot children none)
    | .preset .mainHorizontal, .node d r [cmain, .node d2 r2 others]
    | .preset .mainVertical, .node d r [cmain, .node d2 r2 others] =>
      .node d r [cmain, .node d2 r2 (interleaveLayoutFloats paneIds oldRoot others firstTiled)]
    | .preset .mainHorizontalMirrored, .node d r [.node d1 r1 others, cmain]
    | .preset .mainVerticalMirrored, .node d r [.node d1 r1 others, cmain] =>
      .node d r [.node d1 r1 (interleaveLayoutFloats paneIds oldRoot others firstTiled), cmain]
    | _, _ => appendLayoutFloats tiled floats

def arrangeMixedChoice (mode : LayoutSelection) (st : State) (cmd : Command)
    (t : Find.FindState) (w : Window) : Option Cmd :=
  let raw := (positionals cmd).head?.or (if has cmd 'o' then oldLayout st w else none)
  if mode == .next || has cmd 'n' then some (.preset (Preset.next w.layout.lastPreset))
  else if mode == .previous || has cmd 'p' then some (.preset (Preset.previous w.layout.lastPreset))
  else if has cmd 'E' then t.pane.map Cmd.spread
  else match raw with
    | none => w.layout.lastPreset.map Cmd.preset
    | some raw =>
      if has cmd 'o' then some (.selectLayout (textOf raw))
      else some ((Preset.lookup (textOf raw)).elim (.selectLayout (textOf raw)) Cmd.preset)

def arrangeMixedStep (g : Given) (st saved : State) (hook : String)
    (w shell : Window) (l : Floating.Layout) (choice : Cmd) : Step := Id.run do
  let root := l.root
  let leaving := leaveZoomEvents g st w
  if let .selectLayout raw := choice then
    if LayoutV2.isJson raw then return arrangeMixedJson g st saved w shell l (bytes raw)
  let some tiles := root.tiles |
    match choice with
    | .selectLayout raw =>
      let cause := if (LayoutV1.parse raw).isSome then "window @" ++ toString w.id ++ " has no panes"
        else classicError raw 0
      return { message (replaceWindow st shell) (bytes (cause ++ ": " ++ raw)) with events := leaving }
    | _ => return { success saved ["window-layout-changed", hook] with
        events := leaving ++ ["window-layout-changed", hook].map bytes }
  let ids := (w.panes.map Pane.id).filter fun id => !root.isFloat id
  let input := { w.layout with root := tiles, paneOrder := some ids, presetOptions := presetOptions g st w }
  if (scrollbarExtraOption g st w).isNone then
    match input.exec choice (scrollbarExtra g st w) with
    | .done _ => return outside st ScrollbarGeometry.missingReason
    | _ =>
      if let .selectLayout raw := choice then
        let failed := message (replaceWindow st shell) (bytes (classicError raw ids.length ++ ": " ++ raw))
        return { failed with events := leaving }
      return outside st ScrollbarGeometry.missingReason
  let next := match input.exec choice (scrollbarExtra g st w) with
    | .done after => some (after.refitBorder (paneBorder g st w) (scrollbarExtra g st w))
    | .noop => none
    | .undefined => none
  if let .selectLayout raw := choice then
    if next.isNone then
      let failed := message (replaceWindow st shell) (bytes (classicError raw ids.length ++ ": " ++ raw))
      return { failed with events := leaving }
  let after := next.getD input
  let rebuilt := fun () =>
    placeLayoutFloats choice (w.panes.map Pane.id) root (Floating.Tree.fromCell 0 0 after.root)
  let changed := match choice with
    | .spread _ => (root.restoreTileSizes (after.root.panes 0 0)).fixOffsets 0 0
    | .preset _ => if ids.length ≤ 1 then root else rebuilt ()
    | _ => rebuilt ()
  let data := { l with root := changed, width := after.root.sx, height := after.root.sy, live := none }
  let status := Formats.paneStatus (zoomContext g) st w
  let fixed := match choice with
    | .spread _ => if next.isSome then data.fixStatus status else data
    | .preset _ => if ids.length ≤ 1 then data else data.fixStatus status
    | _ => data.fixStatus status
  let updated := { floatWindowWith shell fixed with layout := { shell.layout with lastPreset := after.lastPreset } }
  return { success (replaceWindow saved updated) ["window-layout-changed", hook] with
    events := leaving ++ ["window-layout-changed", hook].map bytes }

def arrangeMixed (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (mode : LayoutSelection) (t : Find.FindState) (w : Window) (l : Floating.Layout) : Step :=
  let hook := match mode with
    | .select => "after-select-layout"
    | .next => "after-next-layout"
    | .previous => "after-previous-layout"
  let shell := if w.zoom.isSome then fixWindowStatus g st (mixedUnzoom w l) else mixedUnzoom w l
  let l := shell.floating.getD l
  let old := Formats.renderFloatingWindow (zoomContext g) st
    { creator := inv.client.bind (fun i => st.clients[i]?) } shell l false
  let saved := match old with
    | .text raw => setOption st (.window w.id) undoName (.string raw)
    | _ => st
  let saved := replaceWindow saved shell
  match arrangeMixedChoice mode st cmd t w with
  | none => { success saved [hook] with events := leaveZoomEvents g st w ++ [bytes hook] }
  | some choice => arrangeMixedStep g st saved hook w shell l choice

def floatTransition (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (dispose : Option Groups.Dispose := none) :
    Option Step := do
  let name := textOf (entryName cmd)
  let given := floatingTargetGiven g st cmd
  if name == "new-pane" then
    return withWindow given st inv cmd .pane fun t w =>
      match t.pane with
      | none => silentError st
      | some id =>
        if has cmd 'L' then
          if has cmd 'O' then message st (bytes "modal pane must be floating")
          else if w.floating.any (fun l => l.root.isFloat id) then
            message st (bytes "can't split a floating pane")
          else if let some l := w.floating then mixedTileCreate given st inv cmd t w l id
          else if w.zoom.isSome || has cmd 'Z' then
            let synthetic := match cmd with
              | .mk _ line group flags args =>
                .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args
            (runUnchecked given st inv synthetic).getD (silentError st)
          else splitWindow given st inv cmd
        else floatCreate given st inv cmd t w id false
  if name == "break-pane" then
    if has cmd 'W' then return convertToFloat given st inv cmd
    let (source, w) ← zoomTarget given st inv cmd 's' .pane
    let l ← w.floating
    let id ← source.pane
    return breakMixed given st inv cmd w l id dispose
  if !["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
      "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
      "previous-layout"].contains name then none
  else
    let kind := if ["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains name
      then Find.FindType.window else .pane
    let (t, w) ← zoomTarget given st inv cmd 't' kind
    let id := t.pane.getD w.focus.active
    if name == "swap-pane" || name == "join-pane" ||
        (name == "move-pane" && !has cmd 'M' && !floatMoveFlags.any (has cmd)) then
      let (source, src) ← zoomTarget given st inv cmd 's' .pane { defaultMarked := true }
      let pane ← source.pane >>= paneIn src
      if src.floating.isNone && w.floating.isNone then none
      else if name == "swap-pane" then
        let target ← paneIn w id
        return swapMixed given st cmd src w pane target
      else return joinMixed given st inv cmd t src w pane id dispose
    if name == "select-layout" && w.floating.isNone && (positionals cmd).head?.any LayoutV2.isJsonBytes then
      let raw ← (positionals cmd).head?
      let .ok parsed := LayoutV2.read raw | none
      if parsed.leaves.any (·.zindex.isSome) then
        return arrangeMixed given st inv cmd .select t w (floatLayoutOf given st w)
      else none
    else
      let l ← w.floating
      if name == "split-window" then
        return if l.root.isFloat id then floatCreate given st inv cmd t w id true
          else mixedTileCreate given st inv cmd t w l id
      else if name == "resize-pane" then
        if has cmd 'T' || has cmd 'M' then none
        else if has cmd 'Z' then
          if w.zoom.isSome then
            let changed := fixWindowStatus given st (mixedUnzoom w l)
            return { success (replaceWindow st changed) with
              events := viewportEvents given st w changed ++ [bytes "after-resize-pane"] }
          else if w.panes.length ≤ 1 then return success st ["after-resize-pane"]
          else
            let keepFocus := l.modal.any (· != id) ||
              (l.overZoom.contains w.focus.active && l.root.isFloat w.focus.active)
            let selected := if keepFocus then success st else selectId st t w id false
            let next := (windowById selected.state w.id).getD w
            let changed := mixedZoom given selected.state next l id st.keptRects
            return { success (replaceWindow selected.state changed) with
              events := selected.events ++ viewportEvents given st next changed ++ [bytes "after-resize-pane"] }
        else if w.zoom.isSome && Formats.paneIsFloating w id then
          return resizeOverZoomFloating given st cmd w l id
        else return if l.root.isFloat id then resizeFloating given st cmd w l id
          else resizeMixedTile given st cmd w l id
      else if name == "move-pane" && !has cmd 'M' && floatMoveFlags.any (has cmd) then
        return withTarget given st inv cmd 's' .pane { defaultMarked := true } fun _ =>
          moveFloating given st inv cmd t w l id
      else if name == "kill-pane" then return killMixed given st inv cmd t w id dispose
      else if name == "rotate-window" then return rotateMixed given st inv cmd w l
      else if name == "resize-window" then return resizeMixedWindow given st cmd w l t.session
      else if name == "select-layout" then return arrangeMixed given st inv cmd .select t w l
      else if name == "next-layout" then return arrangeMixed given st inv cmd .next t w l
      else if name == "previous-layout" then return arrangeMixed given st inv cmd .previous t w l
      else if name == "select-pane" || name == "last-pane" then
        return floatEditSelect given st inv cmd w l (name == "select-pane")
      else none

def finishFloating (st : State) (name : String) (step : Step) : Step :=
  if step.status == .error && ["swap-pane", "join-pane", "move-pane", "new-pane", "select-layout"].contains name then
    { step with events := step.events ++ [bytes "command-error"] }
  else finish st name step

def runFloatingUnchecked (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (dispose : Option Groups.Dispose := none) : Option Step :=
  (floatTransition g st inv cmd dispose).map (finishFloating st (textOf (entryName cmd)))

def runWithFloatingUnchecked (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Option Step :=
  (runFloatingUnchecked g st inv cmd).orElse fun _ => runWithGroupsUnchecked (floatingTargetGiven g st cmd) st inv cmd

def runWithFloating (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Option Step :=
  (runFloatingUnchecked g st inv cmd).orElse fun _ => runWithGroups (floatingTargetGiven g st cmd) st inv cmd

end Tmuxspec.Server.Panes
