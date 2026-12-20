import Tmuxspec.Server.Sessions
import Tmuxspec.Server.ClientsFormats
import Tmuxspec.Parse.Parser
import Tmuxspec.Layout.JsonApply
import Tmuxspec.Layout.Wf
import Tmuxspec.Layout.IdsThm
import Tmuxspec.Layout.Run

namespace Tmuxspec.Server.Sizes

open Clients (clientHas)

def noSize (c : Client) : Bool :=
  c.accessExit.isSome || ["dead", "suspended", "exit"].any (clientHas c)

def sizeEligible (st : State) (c : Client) : Bool :=
  c.session.isSome && !noSize c &&
    (!clientHas c "ignore-size" || !st.clients.any (fun other =>
      other.session.isSome && !noSize other && !clientHas other "ignore-size")) &&
    (!c.control || c.sizeChanged || c.windowSizeChanged)

def relevantSizeClients (st : State) (w : Window) : List (Session × Client) :=
  st.clients.filterMap fun c => do
    if !sizeEligible st c then none
    else
      let s ← c.session.bind (sessionById st)
      if s.links.any (·.window == w.id) then some (s, c) else none

def minimumSize (a b : Nat × Nat) : Nat × Nat := (min a.1 b.1, min a.2 b.2)

def clientDimensions (g : Given) (st : State) (c : Client) (window : Nat) : Nat × Nat :=
  let status := (c.session.map (fun id =>
    Sessions.optionNumber g st (.session id) "status")).getD 0
  let lines := if c.control || c.height ≤ status.toNat then 0 else status.toNat
  (c.windowSizes.lookup window).getD (c.width, c.height - lines)

def latestClientName (g : Given) (_st : State) (w : Window) : Option Bytes :=
  g.latestWindowClient w.id

def sizeForMode (g : Given) (st : State) (w : Window) (mode : Int) (aggressive : Bool) :
    Except String (Option (Nat × Nat)) := do
  let eligible := relevantSizeClients st w
  let candidates := (eligible.filter fun (s, _) =>
    !aggressive || (linkAt s s.current).any (·.window == w.id)).map Prod.snd
  if w.panes.isEmpty then return none
  let sized := if mode == 3 && eligible.length > 1 then
    candidates.filter (fun c => latestClientName g st w == some c.name)
    else candidates
  let size := if mode == 2 then w.layout.manual
    else Sessions.combineSizes mode (sized.map (fun c => clientDimensions g st c w.id))
  return candidates.foldl (fun size c =>
    if c.windowSizeChanged then
      (c.windowSizes.lookup w.id).elim size (fun cap =>
        some (size.elim cap (minimumSize cap)))
    else size) size

end Tmuxspec.Server.Sizes

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

abbrev Command := Parse.Cmd
abbrev Executor := Given → State → Invocation → Command → Step

def entryName : Command → Bytes
  | .mk index _ _ _ _ => (Parse.table[index]?.map (·.name)).getD []

def positionals : Command → List Bytes
  | .mk _ _ _ _ args => args.map fun
    | .text value => value
    | .block cmds => Parse.printList Parse.table cmds

def flagUse : Command → Char → Option Parse.FlagUse
  | .mk _ _ _ flags _, flag =>
    (flags.find? fun entry => entry.1 == Parse.Args.ascii flag).map Prod.snd

def has (cmd : Command) (flag : Char) : Bool :=
  (flagUse cmd flag).any (·.count != 0)

def flag (cmd : Command) (name : Char) : Option Bytes :=
  (flagUse cmd name).bind (·.values.getLast?)

def message (st : State) (error : Bytes) : Step :=
  { state := st, status := .error, error := some error }

def silentError (st : State) : Step :=
  { state := st, status := .error }

def outside (st : State) (reason : String) : Step :=
  { state := st, status := .outside (bytes reason) }

def success (st : State) (events : List String := []) : Step :=
  { state := st, events := events.map bytes }

def failedTarget (st : State) (error : Bytes) (reported : Bool) : Step :=
  if reported then message st error else silentError st

def withTarget (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (key : Char) (type : Find.FindType) (flags : Find.Flags)
    (next : Find.FindState → Step) : Step :=
  match resolveTarget g st inv (flag cmd key) type flags with
  | .found t => next t
  | .failed err reported _ => failedTarget st err reported
  | .fatal => outside st "target resolution"

def targetWindow (st : State) (t : Find.FindState) : Option Window :=
  t.window.bind (windowById st)

def withWindow (g : Given) (st : State) (inv : Invocation) (cmd : Command) (type : Find.FindType)
    (next : Find.FindState → Window → Step) : Step :=
  withTarget g st inv cmd 't' type {} fun t =>
    match targetWindow st t with
    | some w => next t w
    | none => silentError st

def paneTarget (t : Find.FindState) (id : Nat) : Find.FindState :=
  { t with pane := some id }

def linkTarget (s : Session) (l : Winlink) (id : Nat) : Find.FindState :=
  { session := some s.id, link := some ⟨s.id, l.index⟩, window := some l.window, pane := some id }

def setCurrent (result : Step) (detached : Bool) (target : Find.FindState) : Step :=
  if detached then result else { result with current := some target }

def setOption (st : State) (node : Options.Node) (name : Bytes) (value : Options.Scalar) : State :=
  let options := Options.options_replace (Options.options_remove st.options node name)
    node ⟨name, .scalar value⟩
  { st with options }

def setString (st : State) (node : Options.Node) (name : String) (value : Bytes) : State :=
  setOption st node (bytes name) (.string value)

def setNumber (st : State) (node : Options.Node) (name : String) (value : Int) : State :=
  setOption st node (bytes name) (.number value)

def number (g : Given) (st : State) (node : Options.Node) (name : String) : Int :=
  (Options.options_get_number g.catalog st.options node (bytes name)).toOption.getD 0

def assignStyle (st : State) (id : Nat) (value : Bytes) : State :=
  setString (setString st (.pane id) "window-style" value) (.pane id) "window-active-style" value

def modifyPane (w : Window) (id : Nat) (f : Pane → Pane) : Window :=
  let panes := w.panes.map fun p => if p.id == id then { f p with id := p.id } else p
  have same : panes.map Pane.id = w.panes.map Pane.id := by
    simp only [panes, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro p _
    split <;> rfl
  { w with panes, tiledOrderValid := fun order stored => same.symm ▸ w.tiledOrderValid order stored }

def activate (st : State) (w : Window) (id : Nat) : State × Window :=
  if id == w.focus.active then (st, w) else
    let (point, st) := freshActivePoint st
    let w := modifyPane w id fun p => { p with activePoint := point }
    (st, { w with focus := w.focus.select id })

def stampFocus (st : State) (before after : Window) : State × Window :=
  if before.focus.active == after.focus.active then (st, after) else
    let (point, st) := freshActivePoint st
    (st, modifyPane after after.focus.active fun p => { p with activePoint := point })

def orderedPanes (layout : Layout) (panes : List Pane) : List Pane :=
  layout.paneIds.filterMap fun id => panes.find? (·.id == id)

def insertNatSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNatSorted x ys

def sortNatIds : List Nat → List Nat
  | [] => []
  | x :: xs => insertNatSorted x (sortNatIds xs)

def tiledStack (w : Window) : List Nat :=
  match w.tiledZOrder with
  | some stack => stack
  | none => sortNatIds (w.panes.map Pane.id)

theorem insertNatSorted_perm (x : Nat) (xs : List Nat) : (insertNatSorted x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insertNatSorted
    split
    · exact .refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem sortNatIds_perm (xs : List Nat) : (sortNatIds xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (insertNatSorted_perm x _).trans (ih.cons x)

theorem tiledStack_perm (w : Window) : (tiledStack w).Perm (w.panes.map Pane.id) := by
  cases stored : w.tiledZOrder with
  | none => simpa only [tiledStack, stored] using sortNatIds_perm (w.panes.map Pane.id)
  | some stack => simpa only [tiledStack, stored] using w.tiledOrderValid stack stored

def orderTiledPanes (preferred : List Nat) (ids : List Nat) (exactOrder : preferred.Perm ids) :
    { order : List Nat // order.Perm ids } :=
  ⟨preferred, exactOrder⟩

def withLayout (w : Window) (layout : Layout) (focus : Focus) : Window :=
  { w with layout, focus, zoom := none }

def withPaneOrder (w : Window) (layout : Layout) (panes : List Pane) (focus : Focus)
    (order : { stack : List Nat // stack.Perm (panes.map Pane.id) }) : Window :=
  { w with
    layout := layout
    panes := panes
    focus := focus
    zoom := none
    tiledZOrder := some order.val
    tiledOrderValid := fun _ stored => Option.some.inj stored ▸ order.property }

def insertPaneRecord (target : Nat) (pane : Pane) (before : Bool) : List Pane → List Pane
  | [] => [pane]
  | first :: rest =>
    if first.id = target then (if before then [pane, first] else [first, pane]) ++ rest
    else first :: insertPaneRecord target pane before rest

theorem insertPaneRecord_ids (target : Nat) (pane : Pane) (before : Bool) (panes : List Pane) :
    (insertPaneRecord target pane before panes).map Pane.id =
      Layout.insertPane target pane.id before (panes.map Pane.id) := by
  induction panes with
  | nil => rfl
  | cons head tail ih =>
    by_cases h : head.id = target
    · cases before <;> simp [insertPaneRecord, Layout.insertPane, h]
    · simp [insertPaneRecord, Layout.insertPane, h, ih]

def splitPaneRecords (w : Window) (pane : Pane) (cmd : Command) (target : Nat) : List Pane :=
  if has cmd 'f' then
    if has cmd 'b' then pane :: w.panes else w.panes ++ [pane]
  else insertPaneRecord target pane (has cmd 'b') w.panes

theorem splitPaneRecords_perm (w : Window) (pane : Pane) (cmd : Command) (target : Nat) :
    ((splitPaneRecords w pane cmd target).map Pane.id).Perm (pane.id :: w.panes.map Pane.id) := by
  unfold splitPaneRecords
  split
  · split <;> simp
  · rw [insertPaneRecord_ids]
    exact insertPane_perm _ _ _ _

def withSplitLayout (w : Window) (layout : Layout) (pane : Pane) (focus : Focus)
    (cmd : Command) (target : Nat) : Window :=
  let panes := splitPaneRecords w pane cmd target
  withPaneOrder w layout panes focus (orderTiledPanes (tiledStack w ++ [pane.id]) _
    ((List.perm_append_singleton _ _).trans
      (((tiledStack_perm w).cons _).trans (splitPaneRecords_perm w pane cmd target).symm)))

def withRemovedLayout (w : Window) (layout : Layout) (id : Nat) (focus : Focus) : Window :=
  let keep := fun i : Nat => i != id
  let panes := w.panes.filter fun p => keep p.id
  withPaneOrder w layout panes focus (orderTiledPanes ((tiledStack w).filter keep) _ (by
    simpa only [panes, List.filter_map, Function.comp_def] using (tiledStack_perm w).filter keep))

def rotatePaneRecords (dir : RotateDir) (panes : List Pane) : List Pane :=
  match dir, panes with
  | _, [] => []
  | .up, head :: tail => tail ++ [head]
  | .down, _ :: _ => panes.getLast?.toList ++ panes.dropLast

theorem rotatePaneRecords_perm (dir : RotateDir) (panes : List Pane) :
    (rotatePaneRecords dir panes).Perm panes := by
  cases panes with
  | nil => cases dir <;> rfl
  | cons head tail =>
    cases dir with
    | up => exact List.perm_append_singleton _ _
    | down =>
      have nonempty : head :: tail ≠ [] := by simp
      rw [rotatePaneRecords, List.getLast?_eq_some_getLast nonempty, Option.toList_some]
      exact (List.perm_append_singleton _ _).symm.trans
        (List.Perm.of_eq (List.dropLast_concat_getLast nonempty))

theorem rotatePaneRecords_ids (dir : RotateDir) (panes : List Pane) :
    (rotatePaneRecords dir panes).map Pane.id = Cell.rotateOrder dir (panes.map Pane.id) := by
  cases panes with
  | nil => cases dir <;> rfl
  | cons head tail =>
    cases dir with
    | up => simp [rotatePaneRecords, Cell.rotateOrder]
    | down =>
      change (((head :: tail).getLast?.toList ++ (head :: tail).dropLast).map Pane.id) =
        ((head :: tail).map Pane.id).getLast?.toList ++ ((head :: tail).map Pane.id).dropLast
      simp only [List.map_append, List.getLast?_map, List.map_dropLast, Option.toList_map]

def withRotatedLayout (w : Window) (layout : Layout) (dir : RotateDir) (focus : Focus) : Window :=
  let panes := rotatePaneRecords dir w.panes
  withPaneOrder w layout panes focus (orderTiledPanes (tiledStack w) _
    ((tiledStack_perm w).trans ((rotatePaneRecords_perm dir w.panes).map _).symm))

def swapPaneRecord (source target pane : Pane) : Pane :=
  if pane.id = source.id then target else if pane.id = target.id then source else pane

theorem swapPaneRecord_id (source target pane : Pane) :
    (swapPaneRecord source target pane).id = Cell.swapId source.id target.id pane.id := by
  simp only [swapPaneRecord, Cell.swapId]
  split <;> (first | rfl | split <;> rfl)

@[simp] theorem swapPaneRecords_ids (source target : Pane) (panes : List Pane) :
    (panes.map (swapPaneRecord source target)).map Pane.id =
      (panes.map Pane.id).map (Cell.swapId source.id target.id) := by
  simp [List.map_map, Function.comp_def, swapPaneRecord_id]

def withSwappedLayout (w : Window) (layout : Layout) (source target : Pane) : Window :=
  let rename := Cell.swapId source.id target.id
  let panes := w.panes.map (swapPaneRecord source target)
  withPaneOrder w layout panes w.focus (orderTiledPanes ((tiledStack w).map rename) _ (by
    simpa only [panes, swapPaneRecords_ids] using
      (tiledStack_perm w).map rename))

def exchangePaneRecords (going incoming : Pane) (panes : List Pane) : List Pane :=
  panes.map fun p => if p.id == going.id then incoming else p

@[simp] theorem exchangePaneRecords_ids (going incoming : Pane) (panes : List Pane) :
    (exchangePaneRecords going incoming panes).map Pane.id =
      (panes.map Pane.id).map (fun id => if id == going.id then incoming.id else id) := by
  simp only [exchangePaneRecords, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p _
  split <;> rfl

def exchangeLayoutPane (w : Window) (going incoming : Pane) : Window :=
  let rename := fun id => if id == going.id then incoming.id else id
  let layout := { w.layout with
    root := w.layout.root.mapPaneIds rename
    paneOrder := some (w.layout.paneIds.map rename) }
  let panes := exchangePaneRecords going incoming w.panes
  withPaneOrder w layout panes w.focus (orderTiledPanes ((tiledStack w).map rename) _ (by
    simpa only [panes, exchangePaneRecords_ids] using (tiledStack_perm w).map rename))

def transferLayoutPane (w : Window) (layout : Layout) (pane : Pane) (target : Nat)
    (before : Bool) : Window :=
  let keep := fun id : Nat => id != pane.id
  let panes := insertPaneRecord target pane before (w.panes.filter fun p => keep p.id)
  let layout := { layout with paneOrder := some (panes.map Pane.id) }
  let stack := Layout.insertPane target pane.id before ((tiledStack w).filter keep)
  withPaneOrder w layout panes w.focus (orderTiledPanes stack _ (by
    simp only [panes, insertPaneRecord_ids]
    rw [show (w.panes.filter fun p => keep p.id).map Pane.id = (w.panes.map Pane.id).filter keep
      from (List.filter_map (f := Pane.id) (p := keep) (l := w.panes)).symm]
    exact (insertPane_perm _ _ _ _).trans
      ((((tiledStack_perm w).filter keep).cons _).trans (insertPane_perm _ _ _ _).symm)))

@[simp] theorem transferLayoutPane_ids (w : Window) (layout : Layout) (pane : Pane)
    (target : Nat) (before : Bool) :
    (transferLayoutPane w layout pane target before).panes.map Pane.id =
      Layout.insertPane target pane.id before ((w.panes.map Pane.id).filter (· != pane.id)) := by
  simp only [transferLayoutPane, withPaneOrder, insertPaneRecord_ids]
  rw [List.filter_map]
  rfl

def selectSessionLink (s : Session) (index : Nat) : Session :=
  if index == s.current then s
  else { s with current := index, lastWindows := s.current :: (s.lastWindows.erase index).erase s.current }

def clearPaneMark (st : State) (pane : Nat) : State :=
  { st with
    marked := st.marked.filter (·.pane != pane)
    displacedMark := st.displacedMark.filter (·.pane != pane) }

def remapLinks (s : Session) (mapping : Nat → Nat) : Session :=
  { s with
    links := s.links.map fun l => { l with index := mapping l.index }
    current := mapping s.current, lastWindows := s.lastWindows.map mapping
    winlinkTree := some (Sessions.shuffledTree s mapping)
    linkBirths := s.links.map fun l => (mapping l.index, winlinkBirth s l.index) }

def dropLinksOnce (s : Session) (keep : Winlink → Bool) : Option Session := do
  let links := s.links.filter keep
  let first ← links.head?
  let present := fun i => links.any (·.index == i)
  let lastWindows := s.lastWindows.filter present
  let current :=
    if present s.current then s.current
    else lastWindows.head?.getD
      (((links.filter (·.index < s.current)).getLast?.getD (links.getLast?.getD first)).index)
  let tree := (s.links.filter fun l => !keep l).foldl
    (fun tree l => tree.erase l.index) (Sessions.liveWinlinkTree s)
  return { s with links, current, lastWindows := lastWindows.erase current, winlinkTree := some tree }

def dropListedLinks : List Winlink → Session → Option Session
  | [], s => some s
  | l :: rest, s => (dropLinksOnce s (· != l)).bind (dropListedLinks rest)

def dropLinks (s : Session) (keep : Winlink → Bool) : Option Session :=
  dropListedLinks (s.links.filter fun l => !keep l) s

def reconcileLinks (st : State) (sessions : List Session) : State :=
  let live := fun id => sessions.any (·.id == id)
  let fallback := (sessions.foldl (fun best s =>
    match best with
    | none => some s
    | some old => if old.activity < s.activity then some s else best) none).map Session.id
  let clients := st.clients.map fun c =>
    if c.session.any (fun id => !live id) then { c with session := fallback } else c
  let options := { st.options with sessions := st.options.sessions.filter (live ∘ Prod.fst) }
  let marked := st.marked.filter fun m =>
    sessions.any fun s => s.id == m.session && s.links.any (·.index == m.index)
  { st with sessions, clients, options, marked }

def renumberLinks (g : Given) (st : State) (s : Session) : Session × (Nat → Nat) :=
  let node := Options.Node.session s.id
  if number g st node "renumber-windows" == 0 then (s, id) else
    let base := (number g st node "base-index").toNat
    let indices := s.links.map Winlink.index
    let mapping := fun i => base + indices.idxOf i
    ({ remapLinks s mapping with winlinkTree := some (WinlinkTree.fromKeys (indices.map mapping)) }, mapping)

def destroyWindow (g : Given) (st : State) (w : Window) : State :=
  let users := fun s : Session => s.links.any (·.window == w.id)
  let changes := st.sessions.filterMap fun s =>
    if users s then (dropLinks s (·.window != w.id)).map (renumberLinks g st)
    else some (s, id)
  let marked := st.marked.bind fun m => do
    let old ← sessionById st m.session
    let removed ← linkAt old m.index
    if removed.window == w.id then none else
      let (_, mapping) ← changes.find? (fun pair => pair.1.id == m.session)
      some { m with index := mapping m.index }
  let opts := (w.panes.map Pane.id).foldl (fun o p => Options.options_free o (.pane p))
    (Options.options_free st.options (.window w.id))
  reconcileLinks { removeWindow st w.id with options := opts, marked } (changes.map Prod.fst)

def printableTarget := "#{session_name}:#{window_index}.#{pane_index}"

def printResult (g : Given) (original : State) (inv : Invocation) (cmd : Command)
    (target : Find.FindState) (result : Step) : Step :=
  if has cmd 'P' then
    match g.expand (g.recordStyles result.state) inv target ((flag cmd 'F').getD (bytes printableTarget)) with
    | none => outside original "print format"
    | some line => { result with lines := [line] }
  else result

def asString (raw : Bytes) : Option String :=
  if raw.all (· < 128) then some (String.ofList (raw.map fun b => Char.ofNat b.toNat))
  else String.fromUTF8? (ByteArray.mk raw.toArray)

def textOf (raw : Bytes) : String :=
  (asString raw).getD ""

def cleanTitle (raw : Bytes) : Option Bytes := do
  let _ ← asString raw
  return raw.flatMap fun b =>
    match b with
    | 7 => bytes "\\a"
    | 8 => bytes "\\b"
    | 9 => bytes "\\t"
    | 10 => bytes "\\n"
    | 11 => bytes "\\v"
    | 12 => bytes "\\f"
    | 13 => bytes "\\r"
    | _ =>
      if b < 32 || b == 127 then
        [92, UInt8.ofNat (48 + b.toNat / 64), UInt8.ofNat (48 + b.toNat / 8 % 8),
          UInt8.ofNat (48 + b.toNat % 8)]
      else [b]

def intMax : Int := 2147483647

def bounds (value lo hi : Int) : Except Bytes Int :=
  if value < lo then .error (bytes "too small")
  else if value > hi then .error (bytes "too large")
  else .ok value

def errorValue : Except ε α → Option ε
  | .error value => some value
  | .ok _ => none

def numeric (raw : Option Bytes) (lo hi : Int) : Except Bytes Int :=
  match raw with
  | some value => Options.strtonumCause value lo hi
  | none => .error (bytes "missing")

def percentage (raw : Bytes) (reference : Nat) (lo hi : Int) : Except Bytes Int := do
  if raw.isEmpty then throw (bytes "empty")
  if raw.getLast? == some 37 then
    let p ← Options.strtonumCause raw.dropLast 0 1000
    bounds (Int.ofNat reference * p / 100) lo hi
  else Options.strtonumCause raw lo hi

def percentPrefix (raw : Bytes) : Bytes × Bool :=
  if raw.getLast? == some 37 then (raw.dropLast, true) else (raw, false)

def formatTrue (value : Bytes) : Bool :=
  !value.isEmpty && value != [48]

def axis (cmd : Command) : Dir :=
  if has cmd 'h' then .lr else .tb

def splitSize (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (reference : Nat) : Option (Except Bytes (Option Size)) := do
  if has cmd 'l' then
    let some raw := flag cmd 'l' | return .error (bytes "missing")
    let (leading, percent) := percentPrefix raw
    let expanded ← g.expand st inv t leading
    return (do
      let n ← if percent then do
        let p ← Options.strtonumCause expanded 0 1000
        bounds (Int.ofNat reference * p / 100) 0 intMax
      else Options.strtonumCause expanded 0 intMax
      return some (.cells n.toNat))
  else if has cmd 'p' then
    let some raw := flag cmd 'p' | return .error (bytes "missing")
    let expanded ← g.expand st inv t raw
    return (Options.strtonumCause expanded 0 100).map fun n => some (.cells (reference * n.toNat / 100))
  else return .ok none

def splitReference (g : Given) (st : State) (w : Window) (cmd : Command) (id : Nat) : Nat :=
  let d := axis cmd
  if has cmd 'f' then w.layout.root.sz d else
    let win := findWindow g st w
    match win.panes.find? (·.id == id) with
    | some p => match d with
      | .lr => p.raw.sx
      | .tb => p.raw.sy
    | none => 0

def zoomContext (g : Given) : Formats.Context :=
  { catalog := g.catalog, convert := g.convert, environment := {} }

def scrollbarExtraOption (g : Given) (st : State) (w : Window) (paneId : Nat := w.focus.active) : Option Nat :=
  ScrollbarGeometry.extraOption (zoomContext g) st w paneId

def scrollbarExtra (g : Given) (st : State) (w : Window) (paneId : Nat := w.focus.active) : Nat :=
  ScrollbarGeometry.extra (zoomContext g) st w paneId

def scrollbarExtraReady (g : Given) (st : State) (w : Window) (paneId : Nat := w.focus.active) : Bool :=
  (scrollbarExtraOption g st w paneId).isSome && (scrollbarExtraOption g st w).isSome

def splitHasSpace (g : Given) (st : State) (w : Window) (cmd : Command) (id : Nat) : Bool :=
  let root := w.layout.root
  let rect :=
    if has cmd 'f' then ⟨0, 0, root.sx, root.sy⟩
    else ((root.panes 0 0).find? (fun p => p.1 == id)).map Prod.snd |>.getD default
  let status := (findWindow g st w).status
  let border := (status == .top && rect.y == 0) || (status == .bottom && rect.y + rect.h == root.sy)
  if axis cmd == .lr then decide (max 3 (2 + scrollbarExtra g st w id) ≤ rect.w)
  else decide ((if border then 4 else 3) ≤ rect.h)

def splitCommand (cmd : Command) (id : Nat) (size : Option Size) : Cmd :=
  if has cmd 'f' then .splitFull (axis cmd) (has cmd 'b') size
  else .split id (axis cmd) (has cmd 'b') size

def splitBorder (st : State) (id : Nat) (value : Bytes) : Option State :=
  let choices := ["single", "double", "heavy", "simple", "number", "spaces", "none"].map bytes
  if choices.contains value then
    some (setNumber st (.pane id) "pane-border-lines" (choices.idxOf value))
  else none

def splitStyleOptions (st : State) (cmd : Command) (id : Nat) : State :=
  let st := (flag cmd 's').elim st (assignStyle st id)
  let st := (flag cmd 'S').elim st (setString st (.pane id) "pane-active-border-style")
  let st := (flag cmd 'R').elim st (setString st (.pane id) "pane-border-style")
  let st := (flag cmd 'B').elim st (fun v => (splitBorder st id v).getD st)
  let st := if has cmd 'k' || has cmd 'm' then setNumber st (.pane id) "remain-on-exit" 3 else st
  (flag cmd 'm').elim st (setString st (.pane id) "remain-on-exit-format")

def splitStartPath (st : State) (inv : Invocation) (t : Find.FindState) : Bytes :=
  let client := inv.client.bind (fun i => st.clients[i]?)
  let caller := if (client.bind Client.session).isNone then inv.callerDirectory else none
  let session := (t.session.or (client.bind Client.session)).bind (sessionById st)
  (caller.or (session.map Session.cwd)).getD (inv.callerHome.getD (bytes "/"))

def splitSpawnRequest (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) : Option Sessions.SpawnRequest := do
  let path ← (Sessions.expandDirectory g st inv { session := t.session } (flag cmd 'c')).toOption
  let cwd := path.elim (splitStartPath st inv t) fun path =>
    Sessions.paneDirectory st inv (t.session.bind (sessionById st)) (some path)
  let argv := positionals cmd
  return {
    argv
    cwd := some cwd
    empty := has cmd 'E' || argv == [[]]
    home := inv.callerHome
    environment := Sessions.environmentAssignments ∅ cmd
    clientPath := Sessions.clientPath st inv }

def splitSpawnObservation (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (id : Nat) : Option Sessions.SpawnObservation := do
  let session ← t.session.bind (sessionById st)
  let request ← splitSpawnRequest g st inv cmd t
  Sessions.observeSpawn g st session request id

def splitRequestedPath (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) : Bytes :=
  ((splitSpawnRequest g st inv cmd t).bind (·.cwd)).getD []

def splitArgv (g : Given) (st : State) (t : Find.FindState) (args : List Bytes) : List Bytes :=
  match t.session.bind (sessionById st) with
  | some session => Sessions.spawnArgv g st session args
  | none => if !args.isEmpty || g.defaultCommand.isEmpty then args else [g.defaultCommand]

def splitGeometry (liveSize : Bool) (layout : Layout) (extra : Nat := 0) : Layout :=
  if liveSize then layout else layout.refit extra

def splitWindow : Executor := fun g st inv cmd =>
  withWindow g st inv cmd .pane fun t w => Id.run do
    if has cmd 'I' then return outside st "split-window -I"
    if has cmd 'W' then return outside st "split-window -W"
    if (splitSpawnRequest g st inv cmd t).isNone then return outside st "split directory format"
    let args := positionals cmd
    let empty := has cmd 'E' || args == [[]]
    if empty && !args.isEmpty && args != [[]] then
      return message st (bytes "command cannot be given for empty pane")
    if (flag cmd 'B').any (fun v => (splitBorder st st.nextPane v).isNone) then
      return message st (bytes "pane-border-lines unknown value: " ++ (flag cmd 'B').getD [])
    let some target := t.pane | return silentError st
    let some parsed := splitSize g st inv cmd t (splitReference g st w cmd target)
      | return outside st "split size format"
    let .ok size := parsed
      | return message st (bytes "invalid tiled geometry " ++ (errorValue parsed).getD [])
    if !scrollbarExtraReady g st w target then return outside st ScrollbarGeometry.missingReason
    if !splitHasSpace g st w cmd target then return message st (bytes "no space for a new pane")
    let (id, next) := freshPane st
    let before := { w.layout with next := id, paneOrder := some w.layout.paneIds }
    let command := splitCommand cmd target size
    match before.exec command (scrollbarExtra g st w) with
    | .undefined => return outside st "split layout"
    | .noop => return message st (bytes "no space for a new pane")
    | .done after =>
      let detached := has cmd 'd'
      let argv := splitArgv g st t args
      let pane := if empty then { id := id : Pane } else paneWithProcess g id
      let pane := { pane with
        startCommand := (bytes " ").intercalate (argv.map Parse.escape)
        startPath := splitRequestedPath g st inv cmd t }
      let after := splitGeometry g.deferWindowSizes after (scrollbarExtra g st w)
      let focus := w.focus.step before command detached after
      let w' := withSplitLayout w after pane focus cmd target
      let (next, w') := stampFocus next w w'
      let next := replaceWindow { next with options := Options.addPane next.options id w.id } w'
      let next := splitStyleOptions next cmd id
      let mut next := next
      let mut events := ["pane-created"]
      if !detached then events := events ++ ["window-pane-changed"]
      events := events ++ ["window-layout-changed"]
      if let some format := flag cmd 'T' then
        let some title := g.expand (g.recordStyles next) inv t format | return outside st "split title format"
        if let some title := cleanTitle title then
          next := replaceWindow next (modifyPane w' id fun p => { p with title })
        events := events ++ ["pane-title-changed"]
      let target := paneTarget t id
      let result := setCurrent (success next (events ++ ["after-split-window"])) detached target
      return printResult g st inv cmd target result

def removeTiledPane (w : Window) (id : Nat) : Option Window :=
  match w.layout.exec (.kill id) with
  | .done after =>
    some (withRemovedLayout w after id (w.focus.step w.layout (.kill id) false after))
  | _ => none

def killFromWindow (st : State) (w : Window) (id : Nat) : Option (State × List String) := do
  let after ← removeTiledPane w id
  let st := replaceWindow (clearPaneMark st id) after
  let events := ["window-layout-changed"] ++
    (if w.focus.active == id then ["window-pane-changed"] else [])
  return ({ st with options := Options.options_free st.options (.pane id) }, events)

def killOthers (g : Given) (original : State) (inv : Invocation) (t : Find.FindState)
    (w : Window) (keep : Nat) (filter : Option Bytes) : Step := Id.run do
  let mut st := original
  let mut events := []
  for pane in w.panes do
    if pane.id != keep then
      let passes ← match filter with
        | none => pure true
        | some f =>
          match g.expand st { inv with client := none } (paneTarget t pane.id) f with
          | some value => pure (formatTrue value)
          | none => return outside original "kill-pane filter format"
      if passes then
        let some current := windowById st w.id | return silentError st
        let some (next, added) := killFromWindow st current pane.id
          | return outside original "kill layout"
        st := next
        events := events ++ added
  return success st (events ++ ["after-kill-pane"])

def killPane : Executor := fun g st inv cmd =>
  withWindow g st inv cmd .pane fun t w =>
    if has cmd 'f' && !has cmd 'a' then message st (bytes "-f only valid with -a")
    else match t.pane with
    | none => message st (bytes "no active pane to kill")
    | some id =>
      if (paneIn w id).isNone then silentError st
      else if has cmd 'a' then killOthers g st inv t w id (flag cmd 'f')
      else if w.panes.length == 1 then
        let unlinks := st.sessions.flatMap fun s =>
          (s.links.filter (·.window == w.id)).map fun _ => "window-unlinked"
        let next := destroyWindow g st w
        let closed := (st.sessions.filter fun s => (sessionById next s.id).isNone).map fun _ =>
          "session-closed"
        let server := toFind g next
        let hook := Find.validState server inv.current || (Find.fromClient server inv.client {}).isSome
        success next (unlinks ++ closed ++ (if hook then ["after-kill-pane"] else []))
      else match killFromWindow st w id with
        | some (next, events) => success next (events ++ ["after-kill-pane"])
        | none => outside st "kill layout"

def inputControl (st : State) (w : Window) (cmd : Command) (id : Nat) : Option Step :=
  if has cmd 'e' || has cmd 'd' then
    some (success (replaceWindow st (modifyPane w id fun p => { p with inputOff := !has cmd 'e' })))
  else none

def selectId (st : State) (t : Find.FindState) (w : Window) (id : Nat) (hook : Bool)
    (clearZoom : Bool := false) : Step :=
  if id == w.focus.active then success st else
    let (st, w) := activate st w id
    let w := { w with zoom := if clearZoom then none else w.zoom }
    let events := ["window-pane-changed"] ++ (if hook then ["after-select-pane"] else [])
    { success (replaceWindow st w) events with current := some (paneTarget t id) }

def lastId (w : Window) : Option Nat :=
  w.focus.last.head?.or
    (if w.panes.length == 2 then (w.panes.find? (·.id != w.focus.active)).map Pane.id else none)

def lastSelection (st : State) (cmd : Command) (t : Find.FindState) (w : Window) : Step :=
  match lastId w with
  | none => message st (bytes "no last pane")
  | some id => (inputControl st w cmd id).getD (selectId st t w id false true)

def lastPane : Executor := fun g st inv cmd =>
  withWindow g st inv cmd .window fun t w =>
    lastSelection st cmd t w

def direction (cmd : Command) : Option Find.Direction :=
  if has cmd 'L' then some .left
  else if has cmd 'R' then some .right
  else if has cmd 'U' then some .up
  else if has cmd 'D' then some .down
  else none

def changeMark (st : State) (cmd : Command) (t : Find.FindState) (id : Nat) : Step :=
  match t.link with
  | none => silentError st
  | some link =>
    let target : Mark := ⟨link.session, link.index, id⟩
    let marked := if has cmd 'M' || (st.marked.orElse fun () => findDisplacedMark st) == some target then none else some target
    let next := { st with marked, displacedMark := none }
    if marked.isSome && (findMark next).isNone then silentError st
    else success next ["marked-pane-changed"]

def selectPane : Executor := fun g original inv cmd =>
  withWindow g original inv cmd .pane fun t w => Id.run do
    if has cmd 'l' then return lastSelection original cmd t w
    let some id := t.pane | return silentError original
    if has cmd 'm' || has cmd 'M' then return changeMark original cmd t id
    let st := (flag cmd 'P').elim original (assignStyle original id)
    if has cmd 'g' then
      let style := Options.options_get_string g.catalog st.options (.pane id) (bytes "window-style")
      return { success st with lines := [style.toOption.getD []] }
    let candidate := match direction cmd with
      | none => some id
      | some dir => g.paneDirection (findWindow g st w) id dir
    let some id := candidate | return success st
    if (paneIn w id).isNone then return success st
    if let some step := inputControl st w cmd id then return step
    if let some raw := flag cmd 'T' then
      let some expanded := g.expand st inv t raw | return outside original "pane title format"
      let some title := cleanTitle expanded | return success st
      return success (replaceWindow st (modifyPane w id fun p => { p with title })) ["pane-title-changed"]
    return selectId st t w id true true

def adjacentId (ids : List Nat) (id : Nat) (forward : Bool) : Nat :=
  let order := if forward then ids else ids.reverse
  ((order.dropWhile (· != id)).drop 1).headD (order.headD id)

def swapDetachedFor (w : Window) (detached : Bool) : Bool :=
  detached || w.floating.any (fun l => l.modal == some w.focus.active)

def displacePaneMark (st : State) (source target : Nat) : State :=
  let swapMark := fun m : Mark => m.pane == source || m.pane == target
  { st with
    marked := st.marked.filter fun m => !swapMark m
    displacedMark := ((st.marked.filter swapMark).bind (saveDisplacedMark st)).orElse
      fun () => st.displacedMark }

def applySwap (st : State) (src dst : Window) (source target : Pane) (detached : Bool) : Step :=
  if source.id == target.id then success st
  else if src.id == dst.id then
    let detached := swapDetachedFor src detached
    let before := { src.layout with paneOrder := some src.layout.paneIds }
    let after := match before.exec (.swap source.id target.id) with
      | .done l => l
      | _ => before
    let swapped := withSwappedLayout src after source target
    let (st, swapped, first) :=
      if !detached || swapped.focus.active == source.id then
        let (st, w) := activate st swapped target.id
        (st, w, if w.focus.active == src.focus.active then [] else ["window-pane-changed"])
      else (st, swapped, [])
    let (st, swapped, second) :=
      if detached && swapped.focus.active == target.id then
        let (st, w) := activate st swapped source.id
        (st, w, ["window-pane-changed"])
      else (st, swapped, [])
    success (replaceWindow st swapped) (first ++ second ++ ["window-layout-changed"])
  else
    let left := exchangeLayoutPane src source target
    let right := exchangeLayoutPane dst target source
    let (st, left) :=
      if !(swapDetachedFor left detached) || left.focus.active == source.id then activate st left target.id else (st, left)
    let (st, right) :=
      if !(swapDetachedFor right detached) || right.focus.active == target.id then activate st right source.id else (st, right)
    let events := (if left.focus.active == src.focus.active then [] else ["window-pane-changed"]) ++
      (if right.focus.active == dst.focus.active then [] else ["window-pane-changed"])
    let left := { left with focus := { left.focus with last := left.focus.last.erase source.id } }
    let right := { right with focus := { right.focus with last := right.focus.last.erase target.id } }
    let opts := Options.reparentPane (Options.reparentPane st.options source.id dst.id) target.id src.id
    success (replaceWindow (replaceWindow { displacePaneMark st source.id target.id with options := opts } left) right)
      (events ++ ["pane-moved", "pane-moved", "window-layout-changed", "window-layout-changed"])

def swapPane : Executor := fun g st inv cmd =>
  withTarget g st inv cmd 's' .pane { defaultMarked := true } fun s =>
  withWindow g st inv cmd .pane fun t dst =>
    if has cmd 'Z' then outside st "swap-pane -Z" else
    let found := do
      let to ← t.pane >>= paneIn dst
      let fromWindow ← targetWindow st s
      let origin ← s.pane >>= paneIn fromWindow
      if has cmd 'D' || has cmd 'U' then
        let id := adjacentId dst.layout.paneIds to.id (has cmd 'D')
        let origin ← paneIn dst id
        return (dst, origin, to)
      else return (fromWindow, origin, to)
    match found with
    | none => silentError st
    | some (src, source, target) => applySwap st src dst source target (has cmd 'd')

def unzoom (w : Window) : Window := { w with zoom := none }

def copiedRects (g : Given) (st : State) (w : Window) (rename : Nat → Nat) : List (Nat × Rect) :=
  (w.panes.filterMap fun p => (Formats.paneSizeRect (zoomContext g) st w p).map (rename p.id, ·)) ++
    st.keptRects.filter fun (id, _) => !w.panes.any (·.id == id)

def rotateWindow : Executor := fun g st inv cmd =>
  withWindow g st inv cmd .window fun t w =>
    let direction : RotateDir := if has cmd 'D' then .down else .up
    let before := { w.layout with paneOrder := some w.layout.paneIds }
    let command := Cmd.rotate direction
    let after := match before.exec command with
      | .done l => l
      | _ => before
    let focus := w.focus.step before command false after
    let keptRects := copiedRects g st (unzoom w) (Cell.rotateId direction w.layout.paneIds)
    let (st, w') := stampFocus st w (withRotatedLayout w after direction focus)
    { success { replaceWindow st w' with keptRects } (if focus.active == w.focus.active then [] else ["window-pane-changed"])
      with current := some (paneTarget t focus.active) }

def resizeHeight (g : Given) (st : State) (w : Window) (id : Nat) (height : Nat) : Nat :=
  let fitted := findWindow g st w
  match fitted.panes.find? (·.id == id) with
  | none => height
  | some p =>
    if (fitted.status == .top && p.raw.y == 1) ||
       (fitted.status == .bottom && p.raw.y + Int.ofNat p.raw.sy == Int.ofNat (fitted.sy - 1))
    then height + 1 else height

def paneResizeArguments (g : Given) (st : State) (w : Window) (cmd : Command) (id : Nat) :
    List (Except Bytes Cmd) :=
  let absolute := fun f dim leading d adjust =>
    if has cmd f then
      [(percentage ((flag cmd f).getD []) dim 0 10000).mapError (bytes leading ++ ·) |>.map
        (fun n => Cmd.resizeTo id d (.cells (adjust n.toNat)))]
    else []
  let relative := fun f d sign =>
    if has cmd f then
      let value := (flag cmd f).or (positionals cmd).head?
      let amount := Options.strtonumCause (value.getD (bytes "1")) (-2147483648) intMax
      [amount.mapError (bytes "adjustment " ++ ·) |>.map (fun n => Cmd.resize id d (sign * n))]
    else []
  absolute 'x' w.layout.root.sx "width " .lr idFunction ++
  absolute 'y' w.layout.root.sy "height " .tb (resizeHeight g st w id) ++
    relative 'U' .tb (-1) ++ relative 'D' .tb 1 ++ relative 'L' .lr (-1) ++ relative 'R' .lr 1
where
  idFunction (n : Nat) := n

def paneBorder (g : Given) (st : State) (w : Window) : Option Bool :=
  match number g st (.window w.id) "pane-border-status" with
  | 1 => some true
  | 2 => some false
  | _ => none

def adjustBorder (top : Bool) (height : Nat → Nat) (l : Layout) : Layout :=
  { l with
    root := l.root.mapBorderHeight top height
    manual := l.manual.map fun (sx, sy) => (sx, height sy) }

def preservePaneOrder (base candidate : Layout) : Layout :=
  if candidate.root.paneIds == base.root.paneIds && candidate.paneIds == base.paneIds
  then candidate else base

def resizeBorderStep (border : Option Bool) (layout : Layout) (command : Cmd) (extra : Nat := 0) : Layout :=
  let base := layout.step command extra
  match border with
  | none => base
  | some top =>
    let adjusted := match command with
      | .resizeTo id .tb (.cells height) =>
        let edge := Formats.horizontalEdgePanes top layout.root
        .resizeTo id .tb (.cells (if edge.contains id then height - 1 else height))
      | .window sx sy => .window sx (max 1 (sy - 1))
      | _ => command
    let content := adjustBorder top (· - 1) layout
    let candidate := adjustBorder top (· + 1) (content.step adjusted extra)
    { candidate with manual := base.manual }

def resizePane : Executor := fun g st inv cmd =>
  withWindow g st inv cmd .pane fun t w => Id.run do
    if has cmd 'T' then return success st ["after-resize-pane"]
    if has cmd 'M' then return success st ["after-resize-pane"]
    let some id := t.pane | return silentError st
    if (scrollbarExtraOption g st w).isNone then return outside st ScrollbarGeometry.missingReason
    let mut next := st
    let mut layout := w.layout
    for argument in paneResizeArguments g st w cmd id do
      match argument with
      | .error err => return message next err
      | .ok command =>
        layout := resizeBorderStep (paneBorder g st w) layout command (scrollbarExtra g st w)
        next := replaceWindow st { w with layout, zoom := none }
    return success next ["window-layout-changed", "after-resize-pane"]

def requestedWindowSize (g : Given) (st : State) (w : Window) (session : Option Nat)
    (cmd : Command) (adjusted : Nat × Nat) : Nat × Nat :=
  let size := if has cmd 'A' || has cmd 'a' then
    let mode := if has cmd 'A' then 0 else 1
    ((Sizes.sizeForMode g st w mode false).toOption.getD none).getD
      ((session.bind (sessionById st)).elim (80, 24) (Sessions.sizeFor g st))
    else adjusted
  (max 1 (min 10000 size.1), max 1 (min 10000 size.2))

def resizeWindow : Executor := fun g st inv cmd =>
  withWindow g st inv cmd .window fun t w => Id.run do
    let adjustment := Options.strtonumCause ((positionals cmd).head?.getD (bytes "1")) 1 intMax
    let .ok adjustment := adjustment
      | return message st (bytes "adjustment " ++ (errorValue adjustment).getD [])
    let dimension := fun key d =>
      if has cmd key then (numeric (flag cmd key) 1 10000).map Int.toNat else .ok (w.layout.root.sz d)
    let width := dimension 'x' .lr
    let .ok sx := width | return message st (bytes "width " ++ (errorValue width).getD [])
    let height := dimension 'y' .tb
    let .ok sy := height | return message st (bytes "height " ++ (errorValue height).getD [])
    let n := adjustment.toNat
    let (sx, sy) :=
      if has cmd 'L' then (if sx >= n then sx - n else sx, sy)
      else if has cmd 'R' then (sx + n, sy)
      else if has cmd 'U' then (sx, if sy >= n then sy - n else sy)
      else if has cmd 'D' then (sx, sy + n)
      else (sx, sy)
    let size := requestedWindowSize g st w t.session cmd (sx, sy)
    if (scrollbarExtraOption g st w).isNone then return outside st ScrollbarGeometry.missingReason
    let layout := resizeBorderStep (paneBorder g st w) w.layout (.window size.1 size.2) (scrollbarExtra g st w)
    let next := setNumber (replaceWindow st { w with layout, zoom := none }) (.window w.id) "window-size" 2
    return success next ["window-layout-changed", "after-resize-window"]

def undoName : Bytes := 0 :: bytes "old-layout"

def oldLayout (st : State) (w : Window) : Option Bytes := do
  let (_, entry) ← Options.options_get_only ⟨#[], []⟩ st.options (.window w.id) undoName
  match entry.value with
  | .scalar (.string raw) => some raw
  | _ => none

def saveLayout (st : State) (w : Window) (classic : Bool := false)
    (catalog : Options.Catalog := ⟨#[], []⟩) : State :=
  let base := ((Options.options_get_number catalog st.options (.window w.id)
    (bytes "pane-base-index")).toOption.getD 0).toNat
  let saved := if classic then none else printV2 w.layout w.focus base
  setOption st (.window w.id) undoName (.string (bytes (saved.getD (LayoutV1.print w.layout.root))))

def saveLayoutFor (g : Given) (st : State) (inv : Invocation) (w : Window) : State :=
  let inv := if g.deferWindowSizes then Sessions.withTargetClient g st inv else inv
  let classic := (inv.client.bind (fun i => st.clients[i]?)).any fun c =>
    c.control && !(c.flags.contains (bytes "new-layouts"))
  saveLayout st w classic g.catalog

def classicError (raw : String) (panes : Nat) : String :=
  let chars := raw.toList.dropWhile LayoutV1.isCWhitespace
  match chars with
  | a :: b :: c :: d :: ',' :: body =>
    match LayoutV1.scanHex [a, b, c, d] with
    | none => "malformed layout header"
    | some _ =>
      if (LayoutV1.frameBody chars).isNone then "invalid layout checksum"
      else
        match LayoutV1.readCell (LayoutV1.maxDepth + 1) body with
        | none => "invalid layout"
        | some (root, rest) =>
          if !rest.isEmpty then "trailing data"
          else if LayoutV1.paneCount root < panes then "have " ++ toString panes ++ " panes but need " ++ toString (LayoutV1.paneCount root)
          else "size mismatch after applying layout"
  | _ => "malformed layout header"

def presetOptions (g : Given) (st : State) (w : Window) : Preset.Options :=
  let get := fun key fallback =>
    match Options.options_get_string g.catalog st.options (.window w.id) (bytes key) with
    | .ok raw =>
      let (leading, percent) := percentPrefix raw
      match Options.strtonumCause leading 0 intMax with
      | .ok n => some (if percent then .percent n.toNat else .cells n.toNat)
      | .error _ => none
    | .error _ => fallback
  let old := w.layout.presetOptions
  { mainWidth := get "main-pane-width" old.mainWidth, mainHeight := get "main-pane-height" old.mainHeight
    otherWidth := get "other-pane-width" old.otherWidth, otherHeight := get "other-pane-height" old.otherHeight
    maxColumns := (Options.options_get_number g.catalog st.options (.window w.id)
      (bytes "tiled-layout-max-columns")).toOption.map Int.toNat |>.getD old.maxColumns }

inductive LayoutSelection where
  | select
  | next
  | previous
deriving DecidableEq, Inhabited

def borderArrangement (top : Bool) (before base : Layout) (choice : Cmd) (extra : Nat := 0) : Layout :=
  let balanced := fun () =>
    let content := adjustBorder top (· - 1) before
    adjustBorder top (· + 1) (content.step choice extra)
  match choice with
  | .spread _ => balanced ()
  | .preset .evenVertical =>
    let ids := before.paneIds
    if ids.length ≤ 1 then base
    else if before.root.sy ≤ Preset.minimumSpan ids.length then
      let children := ids.map fun id => Cell.pane id before.root.sx before.root.sy
      let root := Cell.node .tb before.root.sx (Preset.minimumSpan ids.length) children
      ({ base with root } : Layout).refit extra
    else balanced ()
  | .preset .mainVertical | .preset .mainVerticalMirrored =>
    let count := before.paneIds.length
    if count ≤ 1 || before.root.sy ≤ Preset.minimumSpan (count - 1) then base
    else balanced ()
  | _ => base

def balanceBorder (border : Option Bool) (before base : Layout) (choice : Cmd) (extra : Nat := 0) : Layout :=
  match border, choice with
  | some top, .spread _ | some top, .preset .evenVertical
  | some top, .preset .mainVertical | some top, .preset .mainVerticalMirrored =>
    preservePaneOrder base (borderArrangement top before base choice extra)
  | _, _ => base

def arrangeJson (st saved : State) (w : Window) (before : Layout)
    (raw hook : String) (border : Option Bool := none)
    (extra : Nat → Option Nat := fun _ => some 0) : Step :=
  match selectLayoutV2 before w.focus raw w.id with
  | .ok (after, focus) =>
    match extra focus.active with
    | none => outside st ScrollbarGeometry.missingReason
    | some e =>
      let (next, updated) := stampFocus saved w (withLayout w (after.refitBorder border e) focus)
      let events := if focus.active == w.focus.active then [] else ["window-pane-changed"]
      success (replaceWindow next updated) (events ++ ["window-layout-changed", hook])
  | .error (.rejected cause) => message st (layoutErrorBytes (bytes raw) cause)
  | .error .outside => outside st "floating JSON layout"
  | .error .undefined => outside st "undefined JSON layout selection"

def arrangeLayout (mode : LayoutSelection) : Executor := fun g st inv cmd =>
  withWindow g st inv cmd (if mode = .select then .pane else .window) fun t w => Id.run do
    let hook := match mode with
      | .select => "after-select-layout"
      | .next => "after-next-layout"
      | .previous => "after-previous-layout"
    let before := { w.layout with paneOrder := some w.layout.paneIds }
    let before := { before with presetOptions := presetOptions g st w }
    let choice :=
      if mode == .next || has cmd 'n' then some (.preset (Preset.next before.lastPreset))
      else if mode == .previous || has cmd 'p' then some (.preset (Preset.previous before.lastPreset))
      else if has cmd 'E' then t.pane.map Cmd.spread
      else
        let raw := (positionals cmd).head?.or (if has cmd 'o' then oldLayout st w else none)
        if has cmd 'o' then raw.map (Cmd.selectLayout ∘ textOf)
        else match raw with
          | none => before.lastPreset.map Cmd.preset
          | some text => some (match Preset.lookup (textOf text) with
            | some p => .preset p
            | none => .selectLayout (textOf text))
    let saved := saveLayoutFor g st inv w
    let some choice := choice | return success saved [hook]
    if let .selectLayout raw := choice then
      if (raw.toList.dropWhile LayoutV1.isCWhitespace).head? == some '{' then
        return arrangeJson st saved w before raw hook (paneBorder g st w) (fun pid => scrollbarExtraOption g st w pid)
    match before.exec choice (scrollbarExtra g st w) with
    | .undefined => return outside st "undefined layout selection"
    | .noop =>
      if let .selectLayout raw := choice then
        return message st (bytes (classicError raw before.paneIds.length ++ ": " ++ raw))
      if (scrollbarExtraOption g st w).isNone then return outside st ScrollbarGeometry.missingReason
      let after := balanceBorder (paneBorder g st w) before w.layout choice (scrollbarExtra g st w)
      return success (replaceWindow saved { w with layout := after, zoom := none }) ["window-layout-changed", hook]
    | .done after =>
      if (scrollbarExtraOption g st w).isNone then return outside st ScrollbarGeometry.missingReason
      let after := balanceBorder (paneBorder g st w) before
        (after.refitBorder (paneBorder g st w) (scrollbarExtra g st w)) choice (scrollbarExtra g st w)
      let w := withLayout w after w.focus
      return success (replaceWindow saved w) ["window-layout-changed", hook]

def selectLayout : Executor := arrangeLayout .select

def nextLayout : Executor := arrangeLayout .next

def previousLayout : Executor := arrangeLayout .previous

def firstFree (links : List Winlink) (start : Nat) : Nat :=
  (List.range (links.length + 1)).foldl
    (fun i _ => if links.any (·.index == i) then i + 1 else i) start

def breakIndex (st : State) (s : Session) (source target : Find.FindState) (cmd : Command) :
    Option (State × Session × Nat × Int) := do
  if has cmd 'a' || has cmd 'b' then
    let anchor := target.link.map Find.LinkRef.index |>.getD s.current
    let index := if has cmd 'b' then anchor else anchor + 1
    let free := firstFree s.links index
    if Int.ofNat anchor >= intMax || Int.ofNat free >= intMax then none else
      let mapping := fun i => if index <= i && i < free then i + 1 else i
      let s := remapLinks s mapping
      let marked := st.marked.map fun m =>
        if m.session == s.id then { m with index := mapping m.index } else m
      let sourceIndex := source.link.map Find.LinkRef.index |>.getD 0
      let sourceIndex := if source.session == some s.id then mapping sourceIndex else sourceIndex
      return (replaceSession { st with marked } s, s, sourceIndex, Int.ofNat index)
  else
    return (st, s, source.link.map Find.LinkRef.index |>.getD 0, target.index)

def attachLink (s : Session) (l : Winlink) (detached : Bool) : Session :=
  let s := { s with
    links := insertOrdered (fun a b : Winlink => a.index < b.index) l s.links
    winlinkTree := some ((Sessions.liveWinlinkTree s).insert l.index) }
  if detached then s else selectSessionLink s l.index

def synchronizeGroup (st : State) (s : Session) : State :=
  match s.group with
  | none => replaceSession st s
  | some group =>
    let sessions := st.sessions.map fun peer =>
      if peer.id == s.id then s
      else if peer.group == some group then
        let same := fun i => s.links.any (·.index == i)
        { peer with
          links := s.links
          current := if same peer.current then peer.current else s.current
          lastWindows := peer.lastWindows.filter same }
      else peer
    reconcileLinks st sessions

def detachLink (st : State) (s : Session) (index : Nat) : State :=
  match dropLinks s (·.index != index) with
  | some next => synchronizeGroup st next
  | none =>
    reconcileLinks st (st.sessions.filter fun p =>
      p.id != s.id && !(s.group.isSome && p.group == s.group))

def breakName (pane : Pane) (name : Option Bytes) : Bytes :=
  name.getD (if pane.startCommand.isEmpty then bytes "sh" else Sessions.parseWindowName pane.startCommand)

def relinkMark (mark : Option Mark) (source target fromIndex toIndex : Nat) : Option Mark :=
  mark.bind fun m =>
    if m.session == source && m.index == fromIndex then
      if source == target then some { m with index := toIndex } else none
    else some m

def relinkPaneMark (st : State) (source target fromIndex toIndex : Nat) : State :=
  let marked := relinkMark st.marked source target fromIndex toIndex
  let displacedMark :=
    if marked.isSome then st.displacedMark
    else
      let moving := (Sessions.trackedMark st).filter (·.link == ⟨source, fromIndex⟩)
      (moving.bind fun m => saveDisplacedLink st m.origin ⟨target, toIndex⟩ m.window m.pane).orElse
        fun () => st.displacedMark
  { st with marked, displacedMark }

def breakExisting (g : Given) (original st : State) (inv : Invocation) (cmd : Command)
    (src dst : Session) (sourceIndex index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes) : Step := Id.run do
  if src.id != dst.id && src.group.isSome && src.group == dst.group then
    return message st (bytes "sessions are grouped")
  if let some old := linkAt dst index then
    let leading := if old.window == w.id then "same index: " else "index in use: "
    return message st (bytes (leading ++ toString index))
  let some link := (sessionById st src.id).bind (fun s => linkAt s sourceIndex)
    | return silentError st
  if link.window != w.id then return silentError st
  let link : Winlink := ⟨index, w.id⟩
  let dst := attachLink dst link (has cmd 'd')
  let st := synchronizeGroup st dst
  let st := relinkPaneMark st src.id dst.id sourceIndex index
  let st := match name with
    | none => st
    | some name =>
      setNumber (replaceWindow st { w with name }) (.window w.id) "automatic-rename" 0
  let st := detachLink st ((sessionById st src.id).getD src) sourceIndex
  let some dst := sessionById st dst.id | return silentError st
  let some link := dst.links.find? (·.window == w.id) | return silentError st
  let events := ["window-linked", "window-unlinked"] ++
    (if (sessionById st src.id).isNone then ["session-closed"] else []) ++ ["pane-moved"]
  return printResult g original inv cmd (linkTarget dst link p.id) (success st events)

def breakNew (g : Given) (original st : State) (inv : Invocation) (cmd : Command)
    (dst : Session) (index : Nat) (w : Window) (p : Pane) (name : Option Bytes) : Step := Id.run do
  if (linkAt dst index).isSome then
    return message st (bytes ("index in use: " ++ toString index))
  let some remaining := removeTiledPane w p.id | return outside original "break layout"
  let (id, st) := freshWindow st
  let layout := { Layout.init w.layout.root.sx w.layout.root.sy with
    root := .pane p.id w.layout.root.sx w.layout.root.sy,
    next := st.nextPane }
  let new : Window :=
    { id, name := breakName p name, layout, panes := [p], focus := ⟨p.id, []⟩ }
  let windows := insertWindow (replaceWindow (clearPaneMark st p.id) remaining) new
  let opts := Options.reparentPane (Options.addWindow windows.options id) p.id id
  let windows := { windows with options := opts }
  let windows := if name.isSome then setNumber windows (.window id) "automatic-rename" 0 else windows
  let link : Winlink := ⟨index, id⟩
  let detached := has cmd 'd'
  let dst := attachLink dst link detached
  let next := synchronizeGroup windows dst
  let events := ["window-layout-changed"] ++
    (if w.focus.active == p.id then ["window-pane-changed"] else []) ++
    ["window-linked", "window-created", "pane-moved"]
  let current := linkTarget dst link p.id
  return printResult g original inv cmd current (setCurrent (success next events) detached current)

def breakPane : Executor := fun g original inv cmd =>
  withTarget g original inv cmd 's' .pane {} fun source =>
  withTarget g original inv cmd 't' .window { windowIndex := true } fun target => Id.run do
    if has cmd 'W' then return outside original "break-pane -W floating"
    let some w := targetWindow original source | return silentError original
    let some p := source.pane >>= paneIn w | return silentError original
    let some src := source.session >>= sessionById original | return silentError original
    let some dst := target.session >>= sessionById original | return silentError original
    let givenName := flag cmd 'n'
    let name := givenName >>= cleanTitle
    if givenName.isSome && name.isNone then
      return message original (bytes "invalid window name: " ++ givenName.getD [])
    let some (st, dst, old, requested) := breakIndex original dst source target cmd
      | return silentError original
    let start := (number g st (.session dst.id) "base-index").toNat
    let index := if requested < 0 then firstFree dst.links start else requested.toNat
    if w.panes.length == 1 then return breakExisting g original st inv cmd src dst old index w p name
    return breakNew g original st inv cmd dst index w p name

def manualRefit (g : Given) (st : State) (w : Window) (l : Layout) : Layout :=
  match l.manual with
  | none => l
  | some (sx, sy) =>
    if number g st (.window w.id) "window-size" != 2 then l
    else
      let (cx, cy) := (Sessions.linkedWindowSize g st w).getD (sx, sy)
      { l with root := Tmuxspec.resizeWindowBorder (paneBorder g st w) (scrollbarExtra g st w) cx cy l.root }

def transferKeepsFocus (cmd : Command) (dst : Window) (id : Nat) : Bool :=
  has cmd 'd' || dst.floating.any (fun l => l.modal.any (· != id))

def transferPane (g : Given) (st : State) (cmd : Command) (t : Find.FindState)
    (src dst : Window) (source : Pane) (target : Nat) (after : Layout) : Step := Id.run do
  let same := src.id == dst.id
  let paneOrder := Layout.insertPane target source.id (has cmd 'b')
    (dst.layout.paneIds.filter (· != source.id))
  let after := { after with paneOrder := some paneOrder }
  let some layout :=
    if same then
      match after.exec (.kill source.id) with
      | .done closed =>
        some { closed with root := closed.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i)
                           paneOrder := some paneOrder }
      | _ => none
    else
      some { after with root := after.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i) }
    | return outside st "move layout"
  let layout := { layout with next := dst.layout.next }
  let remaining := if same || src.panes.length == 1 then none else removeTiledPane src source.id
  if !same && remaining.isNone && src.panes.length != 1 then return outside st "move source layout"
  if let some old := remaining then
    if (scrollbarExtraOption g st old).isNone then return outside st ScrollbarGeometry.missingReason
  let remaining := remaining.map fun old => { old with layout := manualRefit g st old old.layout }
  let detached := has cmd 'd'
  let w := transferLayoutPane dst (manualRefit g st dst layout) source target (has cmd 'b')
  let keepFocus := transferKeepsFocus cmd dst source.id
  let (next, w) := if keepFocus then (st, w) else activate st w source.id
  let next := if same then next else clearPaneMark next source.id
  let next := replaceWindow next w
  let next := if same then next else
    match remaining with
    | none => destroyWindow g next { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
    | some old => replaceWindow next old
  let next := { next with options := Options.reparentPane next.options source.id dst.id }
  let mut current := none
  let mut next := next
  if !detached then
    if let some s := t.session >>= sessionById next then
      if let some l := s.links.find? (·.window == dst.id) then
        let l := ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).getD l
        next := replaceSession next (selectSessionLink s l.index)
        current := some (linkTarget s l w.focus.active)
  let events := ["window-layout-changed"] ++
    (if !same && remaining.isSome && src.focus.active == source.id then ["window-pane-changed"] else []) ++
    (if !keepFocus && dst.focus.active != source.id then ["window-pane-changed"] else []) ++ ["pane-moved"]
  let events := if !same && remaining.isNone then
    events ++ (st.sessions.flatMap fun s => (s.links.filter (·.window == src.id)).map fun _ => "window-unlinked") ++
      (st.sessions.filter fun s => (sessionById next s.id).isNone).map (fun _ => "session-closed")
    else events ++ ["window-layout-changed"]
  return { success next (events ++ ["window-layout-changed"]) with current }

def joinOrMove (move : Bool) : Executor := fun g st inv cmd =>
  withTarget g st inv cmd 's' .pane { defaultMarked := true } fun s =>
  withWindow g st inv cmd .pane fun t dst => Id.run do
    if move && has cmd 'M' then return success st
    if move && ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (has cmd) then
      return message st (bytes "pane is not floating")
    let some src := targetWindow st s | return silentError st
    let some source := s.pane >>= paneIn src | return silentError st
    let some target := t.pane | return silentError st
    if source.id == target then return message st (bytes "source and target panes must be different")
    let some parsed := splitSize g st inv cmd t (splitReference g st dst cmd target)
      | return outside st "move size format"
    let .ok size := parsed | return message st (bytes "size or position invalid tiled geometry " ++ (errorValue parsed).getD [])
    if !scrollbarExtraReady g st dst target then return outside st ScrollbarGeometry.missingReason
    if !splitHasSpace g st dst cmd target then
      return message st (bytes "size or position no space for a new pane")
    let before := { dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds }
    match before.exec (splitCommand cmd target size) (scrollbarExtra g st dst) with
    | .undefined => return outside st "move layout"
    | .noop => return message st (bytes "size or position no space for a new pane")
    | .done after => return transferPane g st cmd t src dst source target after

def joinPane : Executor := joinOrMove false

def movePane : Executor := joinOrMove true

inductive PaneSort where
  | activity
  | creation
  | index
  | title
  | order
  | size
  | z
deriving DecidableEq, Inhabited

def sortByName (name : Bytes) : Option PaneSort :=
  match (textOf name).toLower with
  | "activity" => some .activity
  | "creation" => some .creation
  | "index" | "key" => some .index
  | "modifier" | "title" | "name" => some .title
  | "order" => some .order
  | "size" => some .size
  | "z" => some .z
  | _ => none

def sortedPanes (g : Given) (st : State) (w : Window) (order : Option PaneSort) (reverse : Bool) :
    List Pane :=
  match order with
  | none => w.panes
  | some .order => if reverse then w.panes.reverse else w.panes
  | some criterion =>
    let geometry := findWindow g st w
    let key (p : Pane) : Nat :=
      match criterion with
      | .activity => p.activePoint
      | .creation => p.id
      | .index => (w.panes.map Pane.id).idxOf p.id
      | .size =>
        if w.zoom.isSome || w.floating.isSome then
          let context : Formats.Context := { catalog := g.catalog, convert := g.convert, environment := {} }
          ((Formats.paneRect context st w p).map (fun r => r.w * r.h)).getD 0
        else
          let rect := ((geometry.panes.find? (fun (candidate : Find.Pane) => candidate.id == p.id)).getD default).raw
          rect.sx * rect.sy
      | .z => Formats.floatingPaneRank w p.id
      | .title | .order => 0
    let cmp (a b : Pane) := (compare (key a) (key b)).then (compare a.title b.title)
    w.panes.mergeSort fun a b =>
      if reverse then cmp b a != .gt else cmp a b != .gt

def listTemplate (cmd : Command) : Bytes :=
  let leading := if has cmd 'a' then "#{session_name}:#{window_index}."
    else if has cmd 's' then "#{window_index}." else ""
  bytes (leading ++ "#{pane_index}: [#{pane_width}x#{pane_height}" ++
    "#{?pane_floating_flag, #{pane_x}#,#{pane_y}#,#{pane_z}}] [history " ++
    "#{history_size}/#{history_limit}, #{history_bytes} bytes] #{pane_id}" ++
    "#{?pane_active, (active),}#{?pane_dead, (dead),}")

def listLinks (st : State) (cmd : Command) (t : Find.FindState) : List (Session × Winlink) :=
  let links := fun (s : Session) => s.links.map (s, ·)
  if has cmd 'a' then st.sessions.flatMap links
  else match t.session >>= sessionById st with
    | none => []
    | some s =>
      if has cmd 's' then links s
      else ((t.link >>= fun l => linkAt s l.index).map (s, ·)).toList

def listPaneFormats (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (order : Option PaneSort) (format : Bytes)
    (render : State → Invocation → ListFormat → Except String (List Bytes)) :
    Except String (List Bytes) := do
  let windows ← (listLinks st cmd t).filterMapM fun (s, l) => do
    let some w := windowById st l.window | return none
    let rows := (sortedPanes g st w order (has cmd 'r')).map (fun p => linkTarget s l p.id)
    let lines ← render st inv ⟨some .panes, rows, flag cmd 'f', format, fun _ => w.panes.length⟩
    return some lines
  return windows.flatten

def listPanes : Executor := fun g st inv cmd =>
  withWindow g st inv cmd .window fun t _ => Id.run do
    let order := flag cmd 'O' >>= sortByName
    if has cmd 'O' && order.isNone then return message st (bytes "invalid sort order")
    let format := (flag cmd 'F').getD (listTemplate cmd)
    if let some render := g.listFormat then
      match listPaneFormats g st inv cmd t order format render with
      | .ok lines => return { success st ["after-list-panes"] with lines }
      | .error reason => return outside st reason
    let mut lines := []
    for (s, l) in listLinks st cmd t do
      if let some w := windowById st l.window then
        for p in sortedPanes g st w order (has cmd 'r') do
          let t := linkTarget s l p.id
          let inv := Sessions.withListLine inv w.panes.length
          let passes ← match flag cmd 'f' with
            | none => pure true
            | some filter =>
              match g.expand st inv t filter with
              | none => return outside st "list filter format"
              | some value => pure (formatTrue value)
          if passes then
            let some line := g.expand st inv t format | return outside st "list format"
            lines := line :: lines
    return { success st ["after-list-panes"] with lines := lines.reverse }

def displayTemplate : Bytes :=
  bytes "[#{session_name}] #{window_index}:#{window_name}, current pane #{pane_index} - (%H:%M %d-%b-%y)"

def displayMessage : Executor := fun g st inv cmd => Id.run do
  let outcome := resolveTarget g st inv (flag cmd 't') .pane { canFail := true }
  let target := match outcome with
    | .found t | .failed _ _ t => t
    | .fatal => {}
  let targetError := match outcome with
    | .failed err true _ => some err
    | _ => none
  if let .fatal := outcome then return outside st "target resolution"
  let argument := (positionals cmd).head?
  if has cmd 'F' && argument.isSome then
    return message st (bytes "only one of -F or argument must be given")
  if has cmd 'd' then
    if let .error err := numeric (flag cmd 'd') 0 4294967295 then
      return message st (bytes "delay " ++ err)
  let inv := match flag cmd 'c' with
    | none => inv
    | some name =>
      let i := (st.clients.map Client.name).idxOf name
      { inv with client := if i < st.clients.length then some i else none }
  let format := (argument.or (flag cmd 'F')).getD displayTemplate
  let formatInv := if target.session.isNone then { inv with client := none } else inv
  let expanded := if has cmd 'l' then some format else g.expand st formatInv target format
  let some line := expanded | return outside st (g.formatFailure st formatInv target format "display format")
  let server := toFind g st
  let hook := Find.validState server target || Find.validState server inv.current ||
    (Find.fromClient server inv.client {}).isSome
  let events := if hook then ["after-display-message"] else []
  return { success st events with
    error := targetError
    lines := if has cmd 'p' then [line] else [] }

def executor (name : String) : Option Executor :=
  match name with
  | "split-window" => some splitWindow
  | "kill-pane" => some killPane
  | "select-pane" => some selectPane
  | "last-pane" => some lastPane
  | "swap-pane" => some swapPane
  | "rotate-window" => some rotateWindow
  | "resize-pane" => some resizePane
  | "resize-window" => some resizeWindow
  | "select-layout" => some selectLayout
  | "next-layout" => some nextLayout
  | "previous-layout" => some previousLayout
  | "break-pane" => some breakPane
  | "join-pane" => some joinPane
  | "move-pane" => some movePane
  | "list-panes" => some listPanes
  | "display-message" => some displayMessage
  | "new-pane" => some fun _ st _ _ => outside st "new-pane floating or modal"
  | "respawn-pane" | "respawn-window" => some fun _ st _ _ => outside st "respawn"
  | _ => none

def errorMayChangeState (name : String) : Bool :=
  name == "break-pane" || name == "resize-pane"

def finish (st : State) (name : String) (result : Step) : Step :=
  match result.status with
  | .outside reason => { state := st, status := .outside reason }
  | .error =>
    let state := if errorMayChangeState name then result.state else st
    { result with state, events := result.events ++ [bytes "command-error"] }
  | .ok => result

def runPlain (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Option Step :=
  let name := textOf (entryName cmd)
  (executor name).map fun execute => finish st name (execute g st inv cmd)

def fullZoomRect (w : Window) : Rect :=
  ⟨0, 0, w.layout.root.sx, w.layout.root.sy⟩

abbrev ZoomBars := Option (Bool × List (Nat × Nat))

def zoomBars (ctx : Formats.Context) (st : State) (w : Window) : ZoomBars :=
  if Formats.optionNumber ctx st (.window w.id) "pane-scrollbars" != 2 then none
  else some (ScrollbarGeometry.onLeft ctx st w, w.panes.filterMap fun p =>
    (ScrollbarGeometry.cachedDimensions ctx st w p).map fun (width, pad) => (p.id, width + pad))

def zoomReserve (bars : ZoomBars) (id : Nat) (rect : Rect) : Rect :=
  match bars with
  | none => rect
  | some (left, taken) => ((taken.lookup id).map fun t => ScrollbarGeometry.reserve left t rect).getD rect

def fittedRectAt (status : Int) (w : Window) (p : Pane) : Option Rect :=
  (w.floating.bind fun l => l.actual.lookup p.id).orElse fun _ => Formats.unzoomedPaneRectAt status w p

def zoomRectsAt (status : Int) (w : Window) (unfitted : Option Nat := none) (bars : ZoomBars := none)
    (kept : List (Nat × Rect) := []) : List (Nat × Rect) :=
  w.panes.filterMap fun p =>
    if unfitted == some p.id && p.id != w.focus.active then
      some (p.id, fullZoomRect w)
    else match kept.lookup p.id with
      | some r => some (p.id, r)
      | none => (fittedRectAt status w p).map fun r => (p.id, zoomReserve bars p.id r)

def zoomRects (g : Given) (st : State) (w : Window) (unfitted : Option Nat := none)
    (bars : ZoomBars := none) (kept : List (Nat × Rect) := []) : List (Nat × Rect) :=
  zoomRectsAt (Formats.paneStatus (zoomContext g) st w) w unfitted bars kept

def zoom (g : Given) (st : State) (w : Window) (kept : List (Nat × Rect) := []) : Window :=
  if w.zoom.isSome || w.panes.length ≤ 1 then w
  else { w with zoom := some (zoomRects g st w none (zoomBars (zoomContext g) st w) kept) }

def zoomState (st : State) (metadata : Window → Option (List (Nat × Rect))) : State :=
  { st with windows := st.windows.map fun w => { w with zoom := metadata w } }

def zoomView (g : Given) (st : State) (view : Find.Window) (unzoomed : Bool := false) : Find.Window :=
  match windowById st view.id with
  | none => view
  | some w =>
    let ctx := zoomContext g
    let zoomed := w.zoom.isSome && !unzoomed
    let kept := w.panes.any fun p => (Formats.keptRect st w p).isSome
    if !zoomed && !kept && Formats.optionNumber ctx st (.window w.id) "pane-scrollbars" != 2 then view
    else
      let find := fun (rect : Rect) => ({ x := rect.x, y := rect.y, sx := rect.w, sy := rect.h } : Find.Rect)
      let panes := view.panes.map fun p =>
        match paneIn w p.id with
        | none => if zoomed then { p with visible := p.id == w.focus.active } else p
        | some q =>
          let r := if zoomed then Formats.paneRect ctx st w q else Formats.unzoomedPaneRect ctx st w q
          let raw := (Formats.keptRect st w q).orElse fun _ =>
            if zoomed && Formats.zoomHidden w q then r
            else (r.bind (ScrollbarGeometry.project ctx st w q)).or r
          let raw := (raw.map find).getD p.raw
          { p with full := ScrollbarGeometry.widen ctx st w q raw, raw, visible := !zoomed || p.id == w.focus.active }
      { view with panes }

def zoomTargetGiven (g : Given) (st : State) (cmd : Command) : Given :=
  { g with
    find := { g.find with
      position := fun w text => g.find.position (zoomView g st w) text
      neighbor := fun w id dir => g.find.neighbor (zoomView g st w) id dir }
    direction := if textOf (entryName cmd) == "select-pane" && (direction cmd).isSome then
        some fun w id dir => g.paneDirection (zoomView g st w true) id dir
      else some fun w id dir => g.paneDirection (zoomView g st w) id dir }

def withoutFlags (cmd : Command) (keys : List UInt8) : Command :=
  match cmd with
  | .mk index line group flags args =>
    .mk index line group (flags.filter fun p => !keys.contains p.1) args

def zoomArguments (cmd : Command) : Command :=
  if has cmd 'Z' then
    let keys := if textOf (entryName cmd) == "split-window" then ['Z', 'P'] else ['Z']
    withoutFlags cmd (keys.map Parse.Args.ascii)
  else cmd

def zoomTarget (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (key : Char) (kind : Find.FindType) (flags : Find.Flags := {}) :
    Option (Find.FindState × Window) := do
  let .found t := resolveTarget g st inv (flag cmd key) kind flags | none
  let w ← targetWindow st t
  return (t, w)

structure ZoomPlan where
  leave : List Window := []
  cycle : List Window := []
  resume : List Nat := []
  suppress : Bool := false
  rejectFloat : Bool := false
  successOnly : Bool := false
deriving Inhabited

def unzoomedFindWindow (g : Given) (st : State) (w : Window) : Find.Window :=
  let base := findWindow g st w
  match w.floating with
  | none => base
  | some l =>
    let panes := base.panes.map fun p =>
      let r := (paneIn w p.id >>= Formats.unzoomedPaneRect (zoomContext g) st w).map fun rect =>
        ({ x := Floating.atX rect, y := Floating.atY rect, sx := rect.w, sy := rect.h } : Find.Rect)
      { p with full := r.getD p.full, raw := r.getD p.raw }
    { base with panes, sx := l.width, sy := l.height }

def selectZoomPlan (g : Given) (st : State) (cmd : Command) (last : Bool)
    (t : Find.FindState) (w : Window) : ZoomPlan :=
  if !w.zoom.isSome then {}
  else if !last && (has cmd 'm' || has cmd 'M') then
    { suppress := has cmd 'm' && t.pane.any (· != w.focus.active) }
  else if !last && has cmd 'g' then {}
  else
    let dir := if last then none else direction cmd
    let candidate := if last then lastId w else
      t.pane.bind fun id => match dir with
        | none => some id
        | some d => g.paneDirection (unzoomedFindWindow g st w) id d
    let hidden := fun id => match w.floating with
      | none => id != w.focus.active
      | some l => l.modal.all (· == id) && ((Formats.floatingWindowRoot w l true).lookup id).isNone
    let change := !(has cmd 'e' || has cmd 'd' || (!last && has cmd 'T')) &&
      candidate.any (fun id => id != w.focus.active && hidden id && (paneIn w id).isSome)
    { cycle := if dir.isSome then [w] else []
      leave := if change then [w] else []
      resume := if change && has cmd 'Z' then [w.id] else [] }

def zoomPlan (g : Given) (st : State) (inv : Invocation) (cmd : Command) : ZoomPlan := Id.run do
  let name := textOf (entryName cmd)
  if name == "break-pane" then
    let some (source, w) := zoomTarget g st inv cmd 's' .pane | return {}
    let .found target := resolveTarget g st inv (flag cmd 't') .window { windowIndex := true } | return {}
    let some s := target.session.bind (sessionById st) | return {}
    if has cmd 'W' then return { rejectFloat := w.zoom.isSome }
    if (flag cmd 'n').any (fun n => (cleanTitle n).isNone) ||
        (breakIndex st s source target cmd).isNone then return {}
    return { leave := [w] }
  if !["resize-pane", "resize-window", "select-pane", "last-pane", "split-window",
       "swap-pane", "rotate-window", "kill-pane", "join-pane", "move-pane",
       "select-layout", "next-layout", "previous-layout"].contains name then return {}
  let kind := if ["rotate-window", "resize-window", "last-pane", "next-layout", "previous-layout"].contains name
    then Find.FindType.window else .pane
  let some (t, w) := zoomTarget g st inv cmd 't' kind | return {}
  if name == "select-pane" || name == "last-pane" then
    return selectZoomPlan g st cmd (name == "last-pane" || has cmd 'l') t w
  if name == "resize-pane" && (has cmd 'T' || has cmd 'M') then return {}
  if name == "kill-pane" && has cmd 'f' && !has cmd 'a' then return {}
  if name == "move-pane" && (has cmd 'M' || ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (has cmd)) then return {}
  if name == "swap-pane" || name == "join-pane" || name == "move-pane" then
    let some (_, src) := zoomTarget g st inv cmd 's' .pane { defaultMarked := true } | return {}
    let same := src.id == w.id || (name == "swap-pane" && (has cmd 'D' || has cmd 'U'))
    let leave := if same then [w] else [w, src]
    let resume := if name != "swap-pane" || !has cmd 'Z' then [] else
      (leave.reverse.filter (·.zoom.isSome)).map Window.id
    return { leave, resume }
  let resume := (name == "split-window" && has cmd 'Z') ||
    (w.zoom.isSome && (name == "resize-window" || (name == "rotate-window" && has cmd 'Z')))
  return { leave := [w], resume := if resume then [w.id] else [], successOnly := name == "resize-window" }

def zoomPaneSize (g : Given) (st : State) (w : Window) (p : Pane) : Option (Nat × Nat) :=
  let ctx := zoomContext g
  (((Formats.keptRect st w p).orElse fun _ => (Formats.paneRect ctx st w p).bind fun r =>
    if Formats.zoomHidden w p then some r else ScrollbarGeometry.project ctx st w p r)).map fun r => (r.w, r.h)

def zoomSizeEvents (g : Given) (st : State) (old new : Window)
    (unfitted : Option Nat := none) : List Bytes :=
  let dims := zoomPaneSize g st
  new.panes.filterMap fun p =>
    let before := if unfitted == some p.id then some (old.layout.root.sx, old.layout.root.sy)
      else dims old p
    if before != dims new p then some (bytes "pane-resized") else none

def enterZoomEvents (g : Given) (st : State) (old new : Window)
    (unfitted : Option Nat := none) : List Bytes :=
  zoomSizeEvents g st old new unfitted ++ [bytes "window-zoomed", bytes "window-layout-changed"]

def leaveZoomEvents (g : Given) (st : State) (w : Window) : List Bytes :=
  if w.zoom.isSome then
    zoomSizeEvents g st w (unzoom w) ++ [bytes "window-unzoomed", bytes "window-layout-changed"]
  else []

def zoomResultState (g : Given) (plan : ZoomPlan) (r : State) (unfitted : Option Nat)
    (kept : List (Nat × Rect) := []) : State :=
  zoomState r fun w =>
    if plan.resume.contains w.id && w.panes.length > 1 then
      some (zoomRects g r w unfitted (zoomBars (zoomContext g) r w) kept)
    else if plan.leave.any (·.id == w.id) then none
    else if plan.cycle.any (·.id == w.id) then (zoom g r (unzoom w)).zoom
    else w.zoom

def placeZoomEvents (name : String) (events zoomed : List Bytes) : List Bytes :=
  if zoomed.isEmpty then events
  else if name == "split-window" then
    let hook := events.partition (· != bytes "after-split-window")
    hook.1 ++ zoomed ++ hook.2
  else if name == "resize-window" then
    let hook := events.partition (· != bytes "after-resize-window")
    zoomed ++ hook.1 ++ [bytes "window-resized"] ++ hook.2
  else events ++ zoomed

def finishZoomPlan (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (plan : ZoomPlan) (r : Step) : Step :=
  match r.status with
  | .outside _ =>
    if plan.rejectFloat then
      finish st "break-pane" (message st (bytes "can't float a pane while window is zoomed"))
    else { r with state := st }
  | status =>
    if plan.suppress then success st
    else if plan.successOnly && status != .ok then r
    else Id.run do
      let name := textOf (entryName cmd)
      let unfitted := if name == "split-window" && has cmd 'Z' then some st.nextPane else none
      let plan := if status == .ok then plan else { plan with resume := [] }
      let next := zoomResultState g plan r.state unfitted (r.state.keptRects.filter (!st.keptRects.contains ·))
      let cycled := plan.cycle.flatMap fun w => leaveZoomEvents g st w ++
        enterZoomEvents g st (unzoom w) (zoom g st (unzoom w))
      let leaving := cycled ++ plan.leave.flatMap (leaveZoomEvents g st)
      let entered := plan.resume.flatMap fun id =>
        ((windowById next id).filter (·.zoom.isSome)).toList.flatMap fun w =>
          enterZoomEvents g next (unzoom w) w unfitted
      let result := { r with state := next, events := leaving ++ placeZoomEvents name r.events entered }
      if name == "split-window" && has cmd 'Z' && has cmd 'P' && status == .ok then
        let some (t, _) := zoomTarget g st inv cmd 't' .pane | return result
        return printResult g st inv cmd (paneTarget t st.nextPane) result
      return result

def runZoomToggle (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Step :=
  withWindow g st inv cmd .pane fun t w =>
    if w.zoom.isSome then
      let next := zoomState st (fun other => if other.id == w.id then none else other.zoom)
      { success next ["after-resize-pane"] with
        events := leaveZoomEvents g st w ++ [bytes "after-resize-pane"] }
    else if w.panes.length ≤ 1 then success st ["after-resize-pane"]
    else match t.pane.filter (fun id => (paneIn w id).isSome) with
    | none => silentError st
    | some id =>
      let selected := selectId st t w id false
      let next := zoomState selected.state fun other =>
        if other.id == w.id then (zoom g selected.state other st.keptRects).zoom else other.zoom
      let entered := (windowById next w.id).toList.flatMap fun new =>
        enterZoomEvents g next (unzoom new) new
      { success next with events := selected.events ++ entered ++ [bytes "after-resize-pane"] }

def isZoomToggle (cmd : Command) : Bool :=
  textOf (entryName cmd) == "resize-pane" && has cmd 'Z' && !(has cmd 'T' || has cmd 'M')

def zoomExecGiven (g : Given) (st : State) (cmd : Command) (plan : ZoomPlan) : Given :=
  let targets := zoomTargetGiven g st cmd
  { targets with
    expand := fun view inv target format =>
      let view := zoomState view fun w =>
        if plan.leave.any (·.id == w.id) then none
        else if plan.cycle.any (·.id == w.id) then (zoom g view (unzoom w)).zoom
        else w.zoom
      g.expand view inv target format }

def zoomFastPath (st : State) (cmd : Command) : Bool :=
  !has cmd 'Z' && st.windows.all (·.zoom.isNone)

def zoomReadOnly (cmd : Command) : Bool :=
  let name := textOf (entryName cmd)
  name == "list-panes" || name == "display-message"

def paneRunArgs (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    Given × Command :=
  if zoomFastPath st cmd then (g, cmd)
  else if zoomReadOnly cmd then (zoomTargetGiven g st cmd, cmd)
  else
    let plan := zoomPlan (zoomTargetGiven g st cmd) st inv cmd
    (zoomExecGiven g st cmd plan, zoomArguments cmd)

def decoratePaneStep (g : Given) (st : State) (inv : Invocation) (cmd : Command) (r : Step) :
    Step :=
  if zoomFastPath st cmd || zoomReadOnly cmd then r
  else
    let plan := zoomPlan (zoomTargetGiven g st cmd) st inv cmd
    finishZoomPlan (zoomTargetGiven g st cmd) st inv cmd plan r

def zoomStyleQuery (cmd : Command) : Bool :=
  textOf (entryName cmd) == "select-pane" && has cmd 'g' && (flag cmd 'P').isNone &&
    !(has cmd 'l' || has cmd 'm' || has cmd 'M')

def completePaneStep (_ : Given) (_ : Command) (r : Step) : Step := r

def paneTransition (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (execute : Executor) : Step :=
  let name := textOf (entryName cmd)
  if isZoomToggle cmd then finish st name (runZoomToggle (zoomTargetGiven g st cmd) st inv cmd)
  else
    let (given, args) := paneRunArgs g st inv cmd
    completePaneStep g cmd (decoratePaneStep g st inv cmd (finish st name (execute given st inv args)))

def runUnchecked (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Option Step :=
  (executor (textOf (entryName cmd))).map (paneTransition g st inv cmd)

def run (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Option Step :=
  (executor (textOf (entryName cmd))).map (paneTransition g st inv cmd)

end Tmuxspec.Server.Panes
