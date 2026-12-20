import Tmuxspec.Layout.MinWidthSizeThm
import Tmuxspec.Layout.FloatingOpsThm

namespace Tmuxspec

mutual
def Cell.shrinkFits (extra : Nat) (d : Dir) (k : Nat) : Cell → Bool
  | .pane _ sx sy => decide (1 ≤ pick d sx sy - k)
  | .node dir _ _ cs =>
    if dir = d then decide (k ≤ Cell.checkSum extra d cs)
    else Cell.shrinkFitsList extra d k cs
def Cell.shrinkFitsList (extra : Nat) (d : Dir) (k : Nat) : List Cell → Bool
  | [] => true
  | c :: cs => Cell.shrinkFits extra d k c && Cell.shrinkFitsList extra d k cs
end

theorem wf_shrink_of_fits (extra : Nat) (d : Dir) (k : Nat) (c : Cell) :
    WF c → Cell.shrinkFits extra d k c = true → WF (Cell.shrink extra d k c) := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro h hfits
    rw [wf_pane_iff] at h
    simp only [Cell.shrinkFits, decide_eq_true_eq] at hfits
    cases d <;> simp [Cell.shrink, Cell.resz, wf_pane_iff, pick] at hfits ⊢ <;> omega
  | hn dir sx sy cs ih =>
    intro h hfits
    by_cases hdt : dir = d
    · subst hdt
      simp only [Cell.shrinkFits, ↓reduceIte, decide_eq_true_eq] at hfits
      exact wf_shrink (extra := extra) dir k (.node dir sx sy cs) h (by simpa [Cell.check] using hfits)
    · have hfl := Dir.eq_flip_of_ne hdt
      subst hfl
      simp only [Cell.shrinkFits, hdt, ↓reduceIte] at hfits
      rw [wf_node_iff] at h
      obtain ⟨hlen, hfit, hspan⟩ := h
      rw [Cell.shrink]
      simp only [hdt, ↓reduceIte, shrinkEach_eq]
      have hall : ∀ x ∈ cs, Cell.shrinkFits extra dir.flip k x = true := by
        clear ih hfit hspan hlen
        induction cs with
        | nil => intro _ hx; cases hx
        | cons a rest ihl =>
          simp only [Cell.shrinkFitsList, Bool.and_eq_true] at hfits
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hfits.1
          · exact ihl hfits.2 x hx
      apply wf_resz_node
      · simpa using hlen
      · intro x hx
        obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hx
        have hc := hfit c hmem
        exact ⟨ih c hmem hc.1 (hall c hmem), by simp [hc.2]⟩
      · rw [span_map (by intro c _; simp)]
        simpa using hspan

end Tmuxspec

namespace Tmuxspec.Floating

mutual
def Tree.firstTiledPane : Tree → Option Nat
  | .pane id _ false => some id
  | .pane _ _ true => none
  | .node _ _ cs => firstTiledPaneList cs
def Tree.firstTiledPaneList : List Tree → Option Nat
  | [] => none
  | c :: cs => c.firstTiledPane.or (firstTiledPaneList cs)
end

mutual
def Tree.applyCellSizes (t : Tree) (c : Cell) : Tree :=
  match t with
  | .pane id r false => .pane id { r with w := c.sx, h := c.sy } false
  | .pane .. => t
  | .node d r cs =>
    match cs.filter Tree.tiled with
    | [] => .node d r cs
    | [_] => .node d { r with w := c.sx, h := c.sy } (applySingleTile cs c)
    | _ :: _ :: _ =>
      match c with
      | .node _ sx sy cells => .node d { r with w := sx, h := sy } (applyCellList cs cells)
      | _ => .node d { r with w := c.sx, h := c.sy } cs
def Tree.applySingleTile (cs : List Tree) (c : Cell) : List Tree :=
  match cs with
  | [] => []
  | child :: rest =>
    if child.tiled then child.applyCellSizes c :: rest
    else child :: applySingleTile rest c
def Tree.applyCellList (cs : List Tree) (cells : List Cell) : List Tree :=
  match cs with
  | [] => []
  | child :: rest =>
    if child.tiled then
      match cells with
      | [] => child :: applyCellList rest []
      | c :: cells => child.applyCellSizes c :: applyCellList rest cells
    else child :: applyCellList rest cells
end

def Tree.replaceTileSize (extra : Nat) (t : Tree) (d : Dir) (n : Nat) : Tree :=
  match t.tiles with
  | none => t
  | some cell =>
    let adjusted := if cell.sz d ≤ n then Cell.grow d (n - cell.sz d) cell
      else Cell.shrink extra d (cell.sz d - n) cell
    t.applyCellSizes adjusted

def Tree.retileMinSpan (minExtra : Nat → Nat) (neighbour : Tree) (d : Dir) : Nat :=
  if d == .lr then max 3 (2 + (neighbour.firstTiledPane.map minExtra).getD 0) else 3

mutual
def Tree.retileNeighbourPane (t : Tree) (id : Nat) : Option Nat :=
  match t with
  | .pane .. => none
  | .node d _ cs =>
    if t.tiled then retileNeighbourChildren cs [] d id
    else retileNeighbourUntiled cs id
def Tree.retileNeighbourChildren (cs past : List Tree) (d : Dir) (id : Nat) : Option Nat :=
  match cs with
  | [] => none
  | c :: cs =>
    if c.isPane id then
      if d == .lr then ((cs.find? Tree.tiled).or (past.find? Tree.tiled)).bind Tree.firstTiledPane
      else none
    else if c.tiled then
      if (c.lookup id).isSome then c.retileNeighbourPane id
      else retileNeighbourChildren cs (c :: past) d id
    else if (c.lookup id).isSome then
      if d == .lr then ((cs.find? Tree.tiled).or (past.find? Tree.tiled)).bind Tree.firstTiledPane
      else none
    else retileNeighbourChildren cs (c :: past) d id
def Tree.retileNeighbourUntiled (cs : List Tree) (id : Nat) : Option Nat :=
  match cs with
  | [] => none
  | c :: cs => (c.retileNeighbourPane id).or (retileNeighbourUntiled cs id)
end

def Tree.retileSplit (minExtra : Nat → Nat) (shrinkExtra : Nat) (t : Tree) (d : Dir)
    (reverse next : List Tree) : Option (Rect × (Tree → List Tree)) := do
  let some neighbour := (next.find? Tree.tiled).or (reverse.find? Tree.tiled) | none
  let n := dimension neighbour.geometry d
  if n < retileMinSpan minExtra neighbour d then none else
    let (first, second) := splitSizes n none false
    let cross := dimension t.geometry d.flip
    let geometry := withSize (withSize ⟨0, 0, 0, 0⟩ d first) d.flip cross
    let change := fun (cs : List Tree) =>
      let index := cs.findIdx? Tree.tiled
      index.map fun i => cs.modify i (·.replaceTileSize shrinkExtra d second)
    match change next with
    | some next => some (geometry, fun rep => reverse.reverse ++ rep :: next)
    | none => (change reverse).map fun past => (geometry, fun rep => past.reverse ++ rep :: next)

mutual
def Tree.retile (minExtra : Nat → Nat) (shrinkExtra : Nat) (t : Tree) (id width height : Nat) :
    Option Tree :=
  match t with
  | .pane key _ f =>
    if key == id && f then some (.pane id ⟨0, 0, width, height⟩ false) else none
  | .node d r cs =>
    if t.tiled then (retileChildren minExtra shrinkExtra cs [] t d id).map (.node d r)
    else (retileUntiled minExtra shrinkExtra cs [] id width height).map (.node d ⟨0, 0, width, height⟩)
def Tree.retileChildren (minExtra : Nat → Nat) (shrinkExtra : Nat) (cs past : List Tree)
    (parent : Tree) (d : Dir) (id : Nat) : Option (List Tree) :=
  match cs with
  | [] => none
  | c :: cs =>
    if c.isPane id then
      (retileSplit minExtra shrinkExtra parent d past cs).map fun (geometry, put) => put (.pane id geometry false)
    else if c.tiled then
      match c.retile minExtra shrinkExtra id c.geometry.w c.geometry.h with
      | some child => some (past.reverse ++ child :: cs)
      | none => retileChildren minExtra shrinkExtra cs (c :: past) parent d id
    else if (c.lookup id).isSome then
      match retileSplit minExtra shrinkExtra parent d past cs with
      | some (geometry, put) => (c.retile minExtra shrinkExtra id geometry.w geometry.h).map put
      | none => none
    else retileChildren minExtra shrinkExtra cs (c :: past) parent d id
def Tree.retileUntiled (minExtra : Nat → Nat) (shrinkExtra : Nat) (cs past : List Tree)
    (id width height : Nat) : Option (List Tree) :=
  match cs with
  | [] => none
  | c :: cs =>
    match c.retile minExtra shrinkExtra id width height with
    | some child => some (past.reverse ++ child :: cs)
    | none => retileUntiled minExtra shrinkExtra cs (c :: past) id width height
end

def Tree.retileSplitFits (minExtra : Nat → Nat) (shrinkExtra : Nat) (d : Dir)
    (reverse next : List Tree) : Bool :=
  match (next.find? Tree.tiled).or (reverse.find? Tree.tiled) with
  | none => true
  | some neighbour =>
    let n := dimension neighbour.geometry d
    if n < retileMinSpan minExtra neighbour d then true else
      match neighbour.tiles with
      | none => true
      | some cell =>
        let second := (splitSizes n none false).2
        if cell.sz d ≤ second then true else cell.shrinkFits shrinkExtra d (cell.sz d - second)

mutual
def Tree.retileFits (minExtra : Nat → Nat) (shrinkExtra : Nat) (t : Tree) (id : Nat) : Bool :=
  match t with
  | .pane .. => true
  | .node d _ cs =>
    if t.tiled then retileFitsChildren minExtra shrinkExtra cs [] d id else true
def Tree.retileFitsChildren (minExtra : Nat → Nat) (shrinkExtra : Nat) (cs past : List Tree)
    (d : Dir) (id : Nat) : Bool :=
  match cs with
  | [] => true
  | c :: cs =>
    if c.isPane id then retileSplitFits minExtra shrinkExtra d past cs
    else if c.tiled then
      if (c.lookup id).isSome then c.retileFits minExtra shrinkExtra id
      else retileFitsChildren minExtra shrinkExtra cs (c :: past) d id
    else if (c.lookup id).isSome then retileSplitFits minExtra shrinkExtra d past cs
    else retileFitsChildren minExtra shrinkExtra cs (c :: past) d id
end

mutual
theorem Tree.firstTiledPane_editFloat (t : Tree) (k : Nat) (f : Rect → Rect) :
    (t.editFloat k f).firstTiledPane = t.firstTiledPane := by
  cases t with
  | pane pid r fl =>
    cases fl with
    | false => rfl
    | true =>
      simp only [editFloat]
      split <;> rfl
  | node d r cs =>
    simp only [editFloat, firstTiledPane]
    exact firstTiledPaneList_editFloats cs k f
theorem Tree.firstTiledPaneList_editFloats (cs : List Tree) (k : Nat) (f : Rect → Rect) :
    firstTiledPaneList (editFloats cs k f) = firstTiledPaneList cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [editFloats, firstTiledPaneList, firstTiledPane_editFloat, firstTiledPaneList_editFloats]
end

theorem Tree.tiled_editFloat_local (t : Tree) (k : Nat) (f : Rect → Rect) :
    (t.editFloat k f).tiled = t.tiled := by
  simp [Tree.tiled, Tree.tiles_editFloat]

theorem Tree.geometry_editFloat_of_tiled (t : Tree) (k : Nat) (f : Rect → Rect)
    (ht : t.tiled = true) : (t.editFloat k f).geometry = t.geometry := by
  cases t with
  | pane pid r fl =>
    cases fl with
    | false => rfl
    | true => simp [Tree.tiled, Tree.tiles] at ht
  | node d r cs => rfl

theorem Tree.find?_tiled_editFloats (cs : List Tree) (k : Nat) (f : Rect → Rect) :
    (editFloats cs k f).find? Tree.tiled = (cs.find? Tree.tiled).map (·.editFloat k f) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [editFloats, List.find?_cons, tiled_editFloat_local]
    cases c.tiled with
    | true => rfl
    | false => exact ih

theorem Tree.retileSplitFits_editFloats (minExtra : Nat → Nat) (shrinkExtra : Nat) (d : Dir)
    (past rest : List Tree) (k : Nat) (f : Rect → Rect) :
    retileSplitFits minExtra shrinkExtra d (editFloats past k f) (editFloats rest k f) =
      retileSplitFits minExtra shrinkExtra d past rest := by
  unfold retileSplitFits
  rw [find?_tiled_editFloats, find?_tiled_editFloats]
  cases hf1 : rest.find? Tree.tiled with
  | some nb =>
    have hnb : nb.tiled = true := List.find?_some hf1
    simp [Option.map, retileMinSpan, geometry_editFloat_of_tiled nb k f hnb,
      firstTiledPane_editFloat, tiles_editFloat]
  | none =>
    cases hf2 : past.find? Tree.tiled with
    | some nb =>
      have hnb : nb.tiled = true := List.find?_some hf2
      simp [Option.map, retileMinSpan, geometry_editFloat_of_tiled nb k f hnb,
        firstTiledPane_editFloat, tiles_editFloat]
    | none => rfl

theorem Tree.isPane_editFloat_local (t : Tree) (id k : Nat) (f : Rect → Rect) :
    (t.editFloat k f).isPane id = t.isPane id := by
  cases t with
  | pane pid r fl =>
    cases fl with
    | false => rfl
    | true =>
      simp only [editFloat]
      split <;> rfl
  | node _ _ _ => rfl

theorem Tree.lookup_isSome_editFloat_local (t : Tree) (id k : Nat) (f : Rect → Rect) :
    ((t.editFloat k f).lookup id).isSome = (t.lookup id).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [← mem_owned_iff_lookup_isSome, ← mem_owned_iff_lookup_isSome,
    owned_eq_classes, owned_eq_classes, classes_editFloat]

mutual
theorem Tree.retileFits_editFloat (minExtra : Nat → Nat) (shrinkExtra : Nat)
    (t : Tree) (k id : Nat) (f : Rect → Rect) :
    (t.editFloat k f).retileFits minExtra shrinkExtra id = t.retileFits minExtra shrinkExtra id := by
  cases t with
  | pane pid r fl =>
    cases fl with
    | false => rfl
    | true =>
      simp only [editFloat]
      split <;> rfl
  | node d r cs =>
    have ht : (Tree.node d r (editFloats cs k f)).tiled = (Tree.node d r cs).tiled :=
      tiled_editFloat_local (.node d r cs) k f
    simp only [editFloat]
    unfold retileFits
    rw [ht]
    cases (Tree.node d r cs).tiled with
    | false => rfl
    | true => exact retileFitsChildren_editFloats minExtra shrinkExtra cs [] d k id f
theorem Tree.retileFitsChildren_editFloats (minExtra : Nat → Nat) (shrinkExtra : Nat)
    (cs past : List Tree) (d : Dir) (k id : Nat) (f : Rect → Rect) :
    retileFitsChildren minExtra shrinkExtra (editFloats cs k f) (editFloats past k f) d id =
      retileFitsChildren minExtra shrinkExtra cs past d id := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [editFloats]
    unfold retileFitsChildren
    rw [isPane_editFloat_local, tiled_editFloat_local, lookup_isSome_editFloat_local]
    cases c.isPane id with
    | true =>
      simp only [ite_true]
      exact retileSplitFits_editFloats minExtra shrinkExtra d past rest k f
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases c.tiled with
      | true =>
        simp only [ite_true]
        cases (c.lookup id).isSome with
        | true => exact retileFits_editFloat minExtra shrinkExtra c k id f
        | false =>
          have := retileFitsChildren_editFloats minExtra shrinkExtra rest (c :: past) d k id f
          simpa [editFloats] using this
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases (c.lookup id).isSome with
        | true => exact retileSplitFits_editFloats minExtra shrinkExtra d past rest k f
        | false =>
          have := retileFitsChildren_editFloats minExtra shrinkExtra rest (c :: past) d k id f
          simpa [editFloats] using this
end

mutual
theorem Tree.applyCellSizes_paneClasses (t : Tree) (c : Cell) :
    (t.applyCellSizes c).paneClasses = t.paneClasses := by
  cases t with
  | pane id r fl => cases fl <;> rfl
  | node d r cs =>
    simp only [applyCellSizes]
    cases cs.filter Tree.tiled with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => exact applySingleTile_paneClasses cs c
      | cons b rest =>
        cases c with
        | pane _ _ _ => rfl
        | node _ _ _ cells => exact applyCellList_paneClasses cs cells
private theorem Tree.applySingleTile_paneClasses (cs : List Tree) (c : Cell) :
    (leavesList (applySingleTile cs c)).map (fun (k, _, f) => (k, f)) =
      (leavesList cs).map (fun (k, _, f) => (k, f)) := by
  cases cs with
  | nil => rfl
  | cons child rest =>
    simp only [applySingleTile]
    split
    · simp only [leavesList, List.map_append]
      exact congrArg (· ++ _) (applyCellSizes_paneClasses child c)
    · simp only [leavesList, List.map_append, applySingleTile_paneClasses rest c]
private theorem Tree.applyCellList_paneClasses (cs : List Tree) (cells : List Cell) :
    (leavesList (applyCellList cs cells)).map (fun (k, _, f) => (k, f)) =
      (leavesList cs).map (fun (k, _, f) => (k, f)) := by
  cases cs with
  | nil => rfl
  | cons child rest =>
    simp only [applyCellList]
    split
    · cases cells with
      | nil => simp only [leavesList, List.map_append, applyCellList_paneClasses rest []]
      | cons c cells =>
        simp only [leavesList, List.map_append, applyCellList_paneClasses rest cells]
        exact congrArg (· ++ _) (applyCellSizes_paneClasses child c)
    · simp only [leavesList, List.map_append, applyCellList_paneClasses rest cells]
end

mutual
theorem Tree.applyCellSizes_bounded (t : Tree) (c : Cell) (b : t.Bounded) :
    (t.applyCellSizes c).Bounded := by
  cases t with
  | pane id r fl =>
    cases fl
    · intro p hp hf
      simp only [applyCellSizes, leaves, List.mem_singleton] at hp
      subst hp
      simp at hf
    · exact b
  | node d r cs =>
    simp only [applyCellSizes]
    cases cs.filter Tree.tiled with
    | nil => exact b
    | cons a tail =>
      cases tail with
      | nil => exact applySingleTile_bounded cs c b
      | cons b' rest =>
        cases c with
        | pane _ _ _ => exact b
        | node _ _ _ cells => exact applyCellList_bounded cs cells b
private theorem Tree.applySingleTile_bounded (cs : List Tree) (c : Cell)
    (b : ∀ p ∈ leavesList cs, p.2.2 = true →
      0 < p.2.1.w ∧ p.2.1.w < 4294967296 ∧ 0 < p.2.1.h ∧ p.2.1.h < 4294967296) :
    ∀ p ∈ leavesList (applySingleTile cs c), p.2.2 = true →
      0 < p.2.1.w ∧ p.2.1.w < 4294967296 ∧ 0 < p.2.1.h ∧ p.2.1.h < 4294967296 := by
  cases cs with
  | nil => exact b
  | cons child rest =>
    simp only [applySingleTile]
    split
    · intro p hp hf
      simp only [leavesList, List.mem_append] at hp
      rcases hp with h | h
      · exact applyCellSizes_bounded child c (fun q hq => b q (List.mem_append_left _ hq)) p h hf
      · exact b p (List.mem_append_right _ h) hf
    · intro p hp hf
      simp only [leavesList, List.mem_append] at hp
      rcases hp with h | h
      · exact b p (List.mem_append_left _ h) hf
      · exact applySingleTile_bounded rest c (fun q hq => b q (List.mem_append_right _ hq)) p h hf
private theorem Tree.applyCellList_bounded (cs : List Tree) (cells : List Cell)
    (b : ∀ p ∈ leavesList cs, p.2.2 = true →
      0 < p.2.1.w ∧ p.2.1.w < 4294967296 ∧ 0 < p.2.1.h ∧ p.2.1.h < 4294967296) :
    ∀ p ∈ leavesList (applyCellList cs cells), p.2.2 = true →
      0 < p.2.1.w ∧ p.2.1.w < 4294967296 ∧ 0 < p.2.1.h ∧ p.2.1.h < 4294967296 := by
  cases cs with
  | nil => exact b
  | cons child rest =>
    simp only [applyCellList]
    split
    · cases cells with
      | nil =>
        intro p hp hf
        simp only [leavesList, List.mem_append] at hp
        rcases hp with h | h
        · exact b p (List.mem_append_left _ h) hf
        · exact applyCellList_bounded rest [] (fun q hq => b q (List.mem_append_right _ hq)) p h hf
      | cons c cells =>
        intro p hp hf
        simp only [leavesList, List.mem_append] at hp
        rcases hp with h | h
        · exact applyCellSizes_bounded child c (fun q hq => b q (List.mem_append_left _ hq)) p h hf
        · exact applyCellList_bounded rest cells (fun q hq => b q (List.mem_append_right _ hq)) p h hf
    · intro p hp hf
      simp only [leavesList, List.mem_append] at hp
      rcases hp with h | h
      · exact b p (List.mem_append_left _ h) hf
      · exact applyCellList_bounded rest cells (fun q hq => b q (List.mem_append_right _ hq)) p h hf
end

mutual
theorem Tree.applyCellSizes_spec (t : Tree) (before after : Cell)
    (ht : t.tiles = some before) (shape : after.shape = before.shape) (wf : WF after) :
    (t.applyCellSizes after).tiles = some after ∧
      (t.applyCellSizes after).geometryFits = true ∧
      (t.applyCellSizes after).geometry.w = after.sx ∧
      (t.applyCellSizes after).geometry.h = after.sy := by
  cases t with
  | pane id r fl =>
    cases fl
    · simp only [tiles, Bool.false_eq_true, ite_false, Option.some.injEq] at ht
      subst before
      cases after with
      | node _ _ _ _ => simp [Cell.shape] at shape
      | pane aid aw ah =>
        simp only [Cell.shape, Shape.pane.injEq] at shape
        subst aid
        simp [applyCellSizes, tiles, geometryFits, geometry, Cell.sx, Cell.sy]
    · simp [tiles] at ht
  | node d r cs =>
    simp only [tiles] at ht
    cases hts : tilesList cs with
    | nil => simp [hts] at ht
    | cons b1 tail =>
      cases tail with
      | nil =>
        simp only [hts, Option.some.injEq] at ht
        subst before
        obtain ⟨t1, hfilt, ht1⟩ := tilesList_singleton_iff.mp hts
        obtain ⟨hfilt', hts', hfit1, hw1, hh1⟩ :=
          applySingleTile_spec cs t1 b1 after hfilt ht1 shape wf
        have hcgf : childrenGeometryFits (applySingleTile cs after) d (pick d.flip after.sx after.sy) = true := by
          rw [childrenGeometryFits_iff]
          intro c hc hct
          have hmem : c ∈ (applySingleTile cs after).filter Tree.tiled := List.mem_filter.mpr ⟨hc, hct⟩
          rw [hfilt', List.mem_singleton] at hmem
          subst c
          exact ⟨by cases d <;> simp [dimension, pick, Dir.flip, hw1, hh1], hfit1⟩
        have hsum : dimension (t1.applyCellSizes after).geometry d + 1 - 1 = pick d after.sx after.sy := by
          cases d <;> simp [dimension, pick, hw1, hh1]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [applyCellSizes, hfilt, tiles, hts']
        · simp only [applyCellSizes, hfilt, geometryFits, hfilt', List.isEmpty_cons, Bool.false_or,
            Bool.and_eq_true, beq_iff_eq, List.foldl_cons, List.foldl_nil, Nat.zero_add]
          refine ⟨?_, ?_⟩
          · cases d <;> simp [dimension, pick, hw1, hh1]
          · simpa [dimension, pick, Dir.flip] using hcgf
        · simp [applyCellSizes, hfilt, geometry]
        · simp [applyCellSizes, hfilt, geometry]
      | cons b2 brest =>
        simp only [hts, Option.some.injEq] at ht
        subst before
        cases after with
        | pane _ _ _ => simp [Cell.shape] at shape
        | node ad aw ah as =>
          simp only [Cell.shape, Shape.node.injEq] at shape
          obtain ⟨hd, hshapes⟩ := shape
          subst ad
          obtain ⟨hlen, hawf, haspan⟩ := wf_node_iff.mp wf
          have hfiltMany : ∃ u1 u2 urest, cs.filter Tree.tiled = u1 :: u2 :: urest := by
            cases hf : cs.filter Tree.tiled with
            | nil =>
              have := (tilesList_empty_iff cs).mpr hf
              rw [hts] at this; simp at this
            | cons u1 utail =>
              cases utail with
              | nil =>
                have hlenF : (tilesList cs).length = (cs.filter Tree.tiled).length := by
                  clear hts hf
                  induction cs with
                  | nil => rfl
                  | cons c cs ih =>
                    cases hc : c.tiles with
                    | none => simp [tilesList, tiled, hc, ih]
                    | some v => simp [tilesList, tiled, hc, ih]
                rw [hts, hf] at hlenF
                simp at hlenF
              | cons u2 urest => exact ⟨u1, u2, urest, rfl⟩
          obtain ⟨u1, u2, urest, hfilt⟩ := hfiltMany
          obtain ⟨hts', hfits', hdims'⟩ :=
            applyCellList_spec cs (b1 :: b2 :: brest) as hts hshapes (fun a ha => (hawf a ha).1)
          have hnonEmpty : (applyCellList cs as).filter Tree.tiled ≠ [] := by
            intro hnil
            have := (tilesList_empty_iff (applyCellList cs as)).mpr hnil
            rw [hts'] at this
            cases as <;> simp at hlen this
          obtain ⟨first, frest, hfiltEq⟩ := List.exists_cons_of_ne_nil hnonEmpty
          have hspanSum : ((applyCellList cs as).filter Tree.tiled).foldl
              (fun s c => s + dimension c.geometry d + 1) 0 = pick d aw ah + 1 := by
            rw [← tilesList_span_eq hdims', hts', haspan]
          have hcgf : childrenGeometryFits (applyCellList cs as) d (pick d.flip aw ah) = true := by
            rw [childrenGeometryFits_iff]
            intro c hc hct
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hct
            have haMem : a ∈ as := hts' ▸ tilesList_mem_iff.mpr ⟨c, hc, ha⟩
            have ⟨hwc, hhc⟩ := hdims' c hc a ha
            have hcc := (hawf a haMem).2
            refine ⟨?_, hfits' c hc hct⟩
            cases d <;> simp [dimension, Cell.sz, pick, Dir.flip, hwc, hhc] at hcc ⊢ <;> exact hcc
          have hcasesAs : (match as with | [] => none | [c] => some c | cs => some (.node d aw ah cs)) =
              some (.node d aw ah as) := by
            cases as with
            | nil => simp at hlen
            | cons a1 atail =>
              cases atail with
              | nil => simp at hlen
              | cons a2 arest => rfl
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [applyCellSizes, hfilt, tiles, hts']
            exact hcasesAs
          · simp only [applyCellSizes, hfilt, geometryFits, hfiltEq, List.isEmpty_cons, Bool.false_or,
              Bool.and_eq_true, beq_iff_eq]
            refine ⟨?_, ?_⟩
            · rw [← hfiltEq, hspanSum]
              cases d <;> simp [dimension, pick]
            · cases d <;> simpa [dimension, pick, Dir.flip] using hcgf
          · simp [applyCellSizes, hfilt, geometry, Cell.sx]
          · simp [applyCellSizes, hfilt, geometry, Cell.sy]
private theorem Tree.applySingleTile_spec (cs : List Tree) (t1 : Tree) (b1 after : Cell)
    (hfilt : cs.filter Tree.tiled = [t1]) (ht1 : t1.tiles = some b1)
    (shape : after.shape = b1.shape) (wf : WF after) :
    (applySingleTile cs after).filter Tree.tiled = [t1.applyCellSizes after] ∧
      tilesList (applySingleTile cs after) = [after] ∧
      (t1.applyCellSizes after).geometryFits = true ∧
      (t1.applyCellSizes after).geometry.w = after.sx ∧
      (t1.applyCellSizes after).geometry.h = after.sy := by
  cases cs with
  | nil => simp at hfilt
  | cons c rest =>
    cases hct : c.tiled with
    | false =>
      have hcn : c.tiles = none := by
        cases h : c.tiles with
        | none => rfl
        | some v => simp [tiled, h] at hct
      simp only [List.filter_cons, hct, Bool.false_eq_true, ite_false] at hfilt
      obtain ⟨hfr, htr, hfit, hw, hh⟩ := applySingleTile_spec rest t1 b1 after hfilt ht1 shape wf
      refine ⟨?_, ?_, hfit, hw, hh⟩
      · simp [applySingleTile, hct, hfr]
      · simp [applySingleTile, hct, tilesList, hcn, htr]
    | true =>
      simp only [List.filter_cons, hct, ite_true, List.cons.injEq] at hfilt
      obtain ⟨rfl, hrestNil⟩ := hfilt
      obtain ⟨hts1, hfit1, hw1, hh1⟩ := applyCellSizes_spec c b1 after ht1 shape wf
      have hct' : (c.applyCellSizes after).tiled = true := by simp [tiled, hts1]
      have hrestEmpty : tilesList rest = [] := (tilesList_empty_iff rest).mpr hrestNil
      refine ⟨?_, ?_, hfit1, hw1, hh1⟩
      · simp [applySingleTile, hct, hct', hrestNil]
      · simp [applySingleTile, hct, tilesList, hts1, hrestEmpty]
private theorem Tree.applyCellList_spec (cs : List Tree) (bs as : List Cell)
    (hts : tilesList cs = bs) (hshapes : Cell.shapes as = Cell.shapes bs)
    (hwf : ∀ a ∈ as, WF a) :
    tilesList (applyCellList cs as) = as ∧
      (∀ c ∈ applyCellList cs as, c.tiled = true → c.geometryFits = true) ∧
      (∀ c ∈ applyCellList cs as, ∀ a, c.tiles = some a → c.geometry.w = a.sx ∧ c.geometry.h = a.sy) := by
  cases cs with
  | nil =>
    simp only [tilesList] at hts
    subst bs
    cases as with
    | nil => simp [applyCellList, tilesList]
    | cons _ _ => simp [Cell.shapes] at hshapes
  | cons c rest =>
    cases hc : c.tiles with
    | none =>
      have hct : c.tiled = false := by simp [tiled, hc]
      simp only [tilesList, hc, Option.toList_none, List.nil_append] at hts
      obtain ⟨htr, hfr, hdm⟩ := applyCellList_spec rest bs as hts hshapes hwf
      refine ⟨?_, ?_, ?_⟩
      · simp [applyCellList, hct, tilesList, hc, htr]
      · intro x hx hxt
        simp only [applyCellList, hct, Bool.false_eq_true, ite_false, List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [hct] at hxt
        · exact hfr x hx hxt
      · intro x hx a ha
        simp only [applyCellList, hct, Bool.false_eq_true, ite_false, List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [hc] at ha
        · exact hdm x hx a ha
    | some b0 =>
      have hct : c.tiled = true := by simp [tiled, hc]
      simp only [tilesList, hc, Option.toList_some, List.singleton_append] at hts
      cases bs with
      | nil => simp at hts
      | cons b0' brest =>
        simp only [List.cons.injEq] at hts
        obtain ⟨rfl, htsRest⟩ := hts
        cases as with
        | nil => simp [Cell.shapes] at hshapes
        | cons a0 arest =>
          simp only [Cell.shapes, List.cons.injEq] at hshapes
          obtain ⟨hs0, hsRest⟩ := hshapes
          obtain ⟨ht0, hf0, hw0, hh0⟩ := applyCellSizes_spec c b0 a0 hc hs0 (hwf a0 (by simp))
          obtain ⟨htr, hfr, hdm⟩ :=
            applyCellList_spec rest brest arest htsRest hsRest (fun a ha => hwf a (by simp [ha]))
          refine ⟨?_, ?_, ?_⟩
          · simp [applyCellList, hct, tilesList, ht0, htr]
          · intro x hx hxt
            simp only [applyCellList, hct, ite_true, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hf0
            · exact hfr x hx hxt
          · intro x hx a ha
            simp only [applyCellList, hct, ite_true, List.mem_cons] at hx
            rcases hx with rfl | hx
            · rw [ht0] at ha; cases ha; exact ⟨hw0, hh0⟩
            · exact hdm x hx a ha
end

theorem Tree.replaceTileSize_spec {extra : Nat} {t : Tree} {d : Dir} {n : Nat} {cell : Cell}
    (ht : t.tiles = some cell) (fits : t.geometryFits = true) (pos : t.TiledPos)
    (bd : t.Bounded) (_nd : t.owned.Nodup)
    (hfit : (if cell.sz d ≤ n then true else cell.shrinkFits extra d (cell.sz d - n)) = true) :
    let out := t.replaceTileSize extra d n
    out.paneClasses = t.paneClasses ∧
      out.tiled = true ∧
      out.geometryFits = true ∧
      out.TiledPos ∧
      out.Bounded ∧
      dimension out.geometry d = n ∧
      dimension out.geometry d.flip = dimension t.geometry d.flip := by
  have hwf : WF cell := t.geometryFits_wf fits pos cell ht
  have hdims := t.geometryFits_dims fits cell ht
  let adj := if cell.sz d ≤ n then Cell.grow d (n - cell.sz d) cell
    else Cell.shrink extra d (cell.sz d - n) cell
  have hwf' : WF adj := by
    dsimp only [adj]
    by_cases hle : cell.sz d ≤ n
    · simp only [hle, ↓reduceIte]
      exact wf_grow d (n - cell.sz d) cell hwf
    · simp only [hle, ↓reduceIte] at hfit ⊢
      exact wf_shrink_of_fits extra d (cell.sz d - n) cell hwf hfit
  have hshape : adj.shape = cell.shape := by
    dsimp only [adj]
    split
    · exact Cell.shape_grow d _ cell
    · exact Cell.shape_shrink (extra := extra) d _ cell
  have hszD : adj.sz d = n := by
    dsimp only [adj]
    split <;> simp <;> omega
  have hszF : adj.sz d.flip = cell.sz d.flip := by
    dsimp only [adj]
    split <;> simp
  obtain ⟨ht', hfit', hw', hh'⟩ := t.applyCellSizes_spec cell adj ht hshape hwf'
  have hcls := t.applyCellSizes_paneClasses adj
  have hbd' := t.applyCellSizes_bounded adj bd
  have hpos' : (t.applyCellSizes adj).TiledPos :=
    wf_tiles_pos _ (fun c hc => by rw [ht'] at hc; cases hc; exact hwf')
  dsimp only [replaceTileSize]
  rw [ht]
  dsimp only
  refine ⟨hcls, ?_, hfit', hpos', hbd', ?_, ?_⟩
  · change (t.applyCellSizes adj).tiles.isSome = true
    rw [ht']; rfl
  · have : dimension (t.applyCellSizes adj).geometry d = adj.sz d := by
      cases d <;> simp [dimension, pick, Cell.sz, hw', hh']
    exact this.trans hszD
  · have h1 : dimension (t.applyCellSizes adj).geometry d.flip = adj.sz d.flip := by
      cases d <;> simp [dimension, pick, Dir.flip, Cell.sz, hw', hh']
    have h2 : dimension t.geometry d.flip = cell.sz d.flip := by
      cases d <;> simp [dimension, pick, Dir.flip, Cell.sz, hdims.1, hdims.2]
    rw [h1, hszF, ← h2]

theorem Tree.retileMinSpan_ge_three (minExtra : Nat → Nat) (nb : Tree) (d : Dir) :
    3 ≤ retileMinSpan minExtra nb d := by
  unfold retileMinSpan
  split <;> omega

private theorem List.find?_eq_some_of_findIdx? {α : Type} (p : α → Bool) (xs : List α) :
    (xs.findIdx? p).isSome = (xs.find? p).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findIdx?_cons, List.find?_cons]
    cases p x <;> simp [ih]

private theorem List.modify_findIdx?_spec {α : Type} (p : α → Bool) (f : α → α) (xs : List α)
    {i : Nat} {a : α} (hi : xs.findIdx? p = some i) (hf : xs.find? p = some a) :
    ∃ pre suf, xs = pre ++ a :: suf ∧
      (∀ x ∈ pre, p x = false) ∧ p a = true ∧
      xs.modify i f = pre ++ f a :: suf := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.findIdx?_cons] at hi
    simp only [List.find?_cons] at hf
    cases hpx : p x with
    | true =>
      simp only [hpx, ite_true, Option.some.injEq] at hi hf
      subst i; subst a
      exact ⟨[], xs, rfl, by simp, hpx, rfl⟩
    | false =>
      simp only [hpx, Bool.false_eq_true, ite_false] at hi hf
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨pre, suf, rfl, hpre, hpa, hmod⟩ := ih hj hf
      refine ⟨x :: pre, suf, rfl, ?_, hpa, ?_⟩
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hpx
        · exact hpre y hy
      · change x :: (pre ++ a :: suf).modify j f = x :: (pre ++ f a :: suf)
        rw [hmod]

private theorem rect_pos_of_dims {r : Rect} {d : Dir} (h1 : 1 ≤ dimension r d) (h2 : 1 ≤ dimension r d.flip) :
    1 ≤ r.w ∧ 1 ≤ r.h := by
  cases d with
  | lr => exact ⟨h1, h2⟩
  | tb => exact ⟨h2, h1⟩

theorem Tree.retileSplit_spec {minExtra : Nat → Nat} {shrinkExtra : Nat}
    {t : Tree} {d : Dir} {past next : List Tree} {geom : Rect} {put : Tree → List Tree}
    (hs : retileSplit minExtra shrinkExtra t d past next = some (geom, put))
    (hrFits : retileSplitFits minExtra shrinkExtra d past next = true)
    (hfitsP : ∀ x ∈ past, x.tiled = true → dimension x.geometry d.flip = dimension t.geometry d.flip ∧ x.geometryFits = true)
    (hfitsN : ∀ x ∈ next, x.tiled = true → dimension x.geometry d.flip = dimension t.geometry d.flip ∧ x.geometryFits = true)
    (hposP : ∀ x ∈ past, x.TiledPos) (hposN : ∀ x ∈ next, x.TiledPos)
    (hbdP : ∀ x ∈ past, x.Bounded) (hbdN : ∀ x ∈ next, x.Bounded)
    (hndP : ∀ x ∈ past, x.owned.Nodup) (hndN : ∀ x ∈ next, x.owned.Nodup) :
    1 ≤ geom.w ∧ 1 ≤ geom.h ∧
      dimension geom d.flip = dimension t.geometry d.flip ∧
      (∀ rep, rep.tiled = true → rep.geometryFits = true → rep.TiledPos → rep.Bounded →
        rep.geometry.w = geom.w → rep.geometry.h = geom.h →
        (put rep).map Tree.paneClasses = past.reverse.map Tree.paneClasses ++ rep.paneClasses :: next.map Tree.paneClasses ∧
        ((put rep).filter Tree.tiled).length = ((past.reverse ++ next).filter Tree.tiled).length + 1 ∧
        ((put rep).filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 =
          ((past.reverse ++ next).filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 ∧
        (∀ x ∈ put rep, x.tiled = true → dimension x.geometry d.flip = dimension t.geometry d.flip ∧ x.geometryFits = true) ∧
        (∀ x ∈ put rep, x.TiledPos) ∧
        (∀ x ∈ put rep, x.Bounded)) := by
  unfold retileSplit at hs
  unfold retileSplitFits at hrFits
  cases hfn : next.find? Tree.tiled with
  | some nb =>
    simp only [hfn, Option.some_or] at hs hrFits
    split at hs
    · cases hs
    · rename_i hgeMin
      have h3le := retileMinSpan_ge_three minExtra nb d
      have hn3 : 3 ≤ dimension nb.geometry d := by omega
      simp only [hgeMin, ite_false] at hrFits
      have hidxIsSome : (next.findIdx? Tree.tiled).isSome = true := by
        rw [List.find?_eq_some_of_findIdx?, hfn]; rfl
      obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hidxIsSome
      simp only [hidx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨pre, suf, rfl, _, hnbT, hmod⟩ := List.modify_findIdx?_spec Tree.tiled
        (·.replaceTileSize shrinkExtra d (splitSizes (dimension nb.geometry d) none false).2) next hidx hfn
      have hnbMem : nb ∈ pre ++ nb :: suf := by simp
      have hnbFits := hfitsN nb hnbMem hnbT
      have hnbTilesIsSome : nb.tiles.isSome = true := hnbT
      obtain ⟨cell, hcell⟩ := Option.isSome_iff_exists.mp hnbTilesIsSome
      rw [hcell] at hrFits
      obtain ⟨s2, hs2Pos, hs2Le, hsplitEq⟩ := splitSizes_eq (ss := dimension nb.geometry d) none false hn3
      have hs2Eq : (splitSizes (dimension nb.geometry d) none false).2 = s2 := by rw [hsplitEq]
      have hs1Eq : (splitSizes (dimension nb.geometry d) none false).1 = dimension nb.geometry d - 1 - s2 := by
        rw [hsplitEq]
      have hwfCell : WF cell := nb.geometryFits_wf hnbFits.2 (hposN nb hnbMem) cell hcell
      have hdimsNb := nb.geometryFits_dims hnbFits.2 cell hcell
      have hcrossPos : 1 ≤ dimension t.geometry d.flip := by
        rw [← hnbFits.1]
        have hpos := wf_sz_pos cell hwfCell d.flip
        cases d with
        | lr => simpa [dimension, pick, Dir.flip, Cell.sz, hdimsNb.2] using hpos
        | tb => simpa [dimension, pick, Dir.flip, Cell.sz, hdimsNb.1] using hpos
      have hgeomD : dimension (withSize (withSize ⟨0, 0, 0, 0⟩ d
          (splitSizes (dimension nb.geometry d) none false).1) d.flip (dimension t.geometry d.flip)) d =
          dimension nb.geometry d - 1 - s2 := by
        rw [hs1Eq]; cases d <;> rfl
      have hgeomF : dimension (withSize (withSize ⟨0, 0, 0, 0⟩ d
          (splitSizes (dimension nb.geometry d) none false).1) d.flip (dimension t.geometry d.flip)) d.flip =
          dimension t.geometry d.flip := by
        cases d <;> rfl
      have hgeomPos : 1 ≤ (withSize (withSize ⟨0, 0, 0, 0⟩ d
            (splitSizes (dimension nb.geometry d) none false).1) d.flip (dimension t.geometry d.flip)).w ∧
          1 ≤ (withSize (withSize ⟨0, 0, 0, 0⟩ d
            (splitSizes (dimension nb.geometry d) none false).1) d.flip (dimension t.geometry d.flip)).h :=
        rect_pos_of_dims (d := d) (by rw [hgeomD]; omega) (by rw [hgeomF]; exact hcrossPos)
      obtain ⟨hnbCls, hnbT', hnbFit', hnbPos', hnbBd', hnbDimD, hnbDimF⟩ :=
        nb.replaceTileSize_spec hcell hnbFits.2 (hposN nb hnbMem) (hbdN nb hnbMem) (hndN nb hnbMem) hrFits
      refine ⟨hgeomPos.1, hgeomPos.2, hgeomF, ?_⟩
      intro rep hrepT hrepFit hrepPos hrepBd hrepW hrepH
      rw [hmod]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hnbCls]
      · simp only [List.filter_append, List.filter_cons, hrepT, hnbT', hnbT, ite_true,
          List.length_append, List.length_cons]
        omega
      · have hrepDim : dimension rep.geometry d = dimension nb.geometry d - 1 - s2 := by
          rw [← hgeomD]; cases d <;> simp [dimension, pick, hrepW, hrepH]
        have hnbDimD' : dimension (nb.replaceTileSize shrinkExtra d (splitSizes (dimension nb.geometry d) none false).2).geometry d = s2 :=
          hnbDimD.trans hs2Eq
        simp only [List.filter_append, List.filter_cons, hrepT, hnbT', hnbT, ite_true,
          foldl_treeSpan_append, foldl_treeSpan_cons, hrepDim, hnbDimD']
        omega
      · intro x hx hxt
        rcases List.mem_append.mp hx with hx | hx
        · exact hfitsP x (List.mem_reverse.mp hx) hxt
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · refine ⟨?_, hrepFit⟩
            rw [← hgeomF]; cases d <;> simp [dimension, pick, Dir.flip, hrepW, hrepH]
          · rcases List.mem_append.mp hx with hx | hx
            · exact hfitsN x (List.mem_append_left _ hx) hxt
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact ⟨hnbDimF.trans hnbFits.1, hnbFit'⟩
              · exact hfitsN x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hxt
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hposP x (List.mem_reverse.mp hx)
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hrepPos
          · rcases List.mem_append.mp hx with hx | hx
            · exact hposN x (List.mem_append_left _ hx)
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hnbPos'
              · exact hposN x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hbdP x (List.mem_reverse.mp hx)
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hrepBd
          · rcases List.mem_append.mp hx with hx | hx
            · exact hbdN x (List.mem_append_left _ hx)
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hnbBd'
              · exact hbdN x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  | none =>
    simp only [hfn, Option.none_or] at hs hrFits
    have hidxNNone : next.findIdx? Tree.tiled = none := by
      have := List.find?_eq_some_of_findIdx? Tree.tiled next
      rw [hfn] at this
      cases h : next.findIdx? Tree.tiled <;> simp [h] at this ⊢
    cases hfp : past.find? Tree.tiled with
    | none => simp [hfp] at hs
    | some nb =>
      simp only [hfp] at hs hrFits
      split at hs
      · cases hs
      · rename_i hgeMin
        have h3le := retileMinSpan_ge_three minExtra nb d
        have hn3 : 3 ≤ dimension nb.geometry d := by omega
        simp only [hgeMin, ite_false] at hrFits
        have hidxIsSome : (past.findIdx? Tree.tiled).isSome = true := by
          rw [List.find?_eq_some_of_findIdx?, hfp]; rfl
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hidxIsSome
        simp only [hidxNNone, Option.map_none, hidx, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨pre, suf, rfl, _, hnbT, hmod⟩ := List.modify_findIdx?_spec Tree.tiled
          (·.replaceTileSize shrinkExtra d (splitSizes (dimension nb.geometry d) none false).2) past hidx hfp
        have hnbMem : nb ∈ pre ++ nb :: suf := by simp
        have hnbFits := hfitsP nb hnbMem hnbT
        have hnbTilesIsSome : nb.tiles.isSome = true := hnbT
        obtain ⟨cell, hcell⟩ := Option.isSome_iff_exists.mp hnbTilesIsSome
        rw [hcell] at hrFits
        obtain ⟨s2, hs2Pos, hs2Le, hsplitEq⟩ := splitSizes_eq (ss := dimension nb.geometry d) none false hn3
        have hs2Eq : (splitSizes (dimension nb.geometry d) none false).2 = s2 := by rw [hsplitEq]
        have hs1Eq : (splitSizes (dimension nb.geometry d) none false).1 = dimension nb.geometry d - 1 - s2 := by
          rw [hsplitEq]
        have hwfCell : WF cell := nb.geometryFits_wf hnbFits.2 (hposP nb hnbMem) cell hcell
        have hdimsNb := nb.geometryFits_dims hnbFits.2 cell hcell
        have hcrossPos : 1 ≤ dimension t.geometry d.flip := by
          rw [← hnbFits.1]
          have hpos := wf_sz_pos cell hwfCell d.flip
          cases d with
          | lr => simpa [dimension, pick, Dir.flip, Cell.sz, hdimsNb.2] using hpos
          | tb => simpa [dimension, pick, Dir.flip, Cell.sz, hdimsNb.1] using hpos
        have hgeomD : dimension (withSize (withSize ⟨0, 0, 0, 0⟩ d
            (splitSizes (dimension nb.geometry d) none false).1) d.flip (dimension t.geometry d.flip)) d =
            dimension nb.geometry d - 1 - s2 := by
          rw [hs1Eq]; cases d <;> rfl
        have hgeomF : dimension (withSize (withSize ⟨0, 0, 0, 0⟩ d
            (splitSizes (dimension nb.geometry d) none false).1) d.flip (dimension t.geometry d.flip)) d.flip =
            dimension t.geometry d.flip := by
          cases d <;> rfl
        have hgeomPos : 1 ≤ (withSize (withSize ⟨0, 0, 0, 0⟩ d
              (splitSizes (dimension nb.geometry d) none false).1) d.flip (dimension t.geometry d.flip)).w ∧
            1 ≤ (withSize (withSize ⟨0, 0, 0, 0⟩ d
              (splitSizes (dimension nb.geometry d) none false).1) d.flip (dimension t.geometry d.flip)).h :=
          rect_pos_of_dims (d := d) (by rw [hgeomD]; omega) (by rw [hgeomF]; exact hcrossPos)
        obtain ⟨hnbCls, hnbT', hnbFit', hnbPos', hnbBd', hnbDimD, hnbDimF⟩ :=
          nb.replaceTileSize_spec hcell hnbFits.2 (hposP nb hnbMem) (hbdP nb hnbMem) (hndP nb hnbMem) hrFits
        refine ⟨hgeomPos.1, hgeomPos.2, hgeomF, ?_⟩
        intro rep hrepT hrepFit hrepPos hrepBd hrepW hrepH
        rw [hmod]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hnbCls]
        · simp only [List.filter_append, List.filter_reverse, List.filter_cons, hrepT, hnbT', hnbT,
            ite_true, List.length_append, List.length_reverse, List.length_cons]
          omega
        · have hrepDim : dimension rep.geometry d = dimension nb.geometry d - 1 - s2 := by
            rw [← hgeomD]; cases d <;> simp [dimension, pick, hrepW, hrepH]
          have hnbDimD' : dimension (nb.replaceTileSize shrinkExtra d (splitSizes (dimension nb.geometry d) none false).2).geometry d = s2 :=
            hnbDimD.trans hs2Eq
          simp only [List.filter_append, List.filter_reverse, List.filter_cons, hrepT, hnbT', hnbT,
            ite_true, foldl_treeSpan_append, foldl_treeSpan_reverse, foldl_treeSpan_cons,
            hrepDim, hnbDimD']
          omega
        · intro x hx hxt
          rcases List.mem_append.mp hx with hx | hx
          · have hx' := List.mem_reverse.mp hx
            rcases List.mem_append.mp hx' with hx' | hx'
            · exact hfitsP x (List.mem_append_left _ hx') hxt
            · simp only [List.mem_cons] at hx'
              rcases hx' with rfl | hx'
              · exact ⟨hnbDimF.trans hnbFits.1, hnbFit'⟩
              · exact hfitsP x (List.mem_append_right _ (List.mem_cons_of_mem _ hx')) hxt
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · refine ⟨?_, hrepFit⟩
              rw [← hgeomF]; cases d <;> simp [dimension, pick, Dir.flip, hrepW, hrepH]
            · exact hfitsN x hx hxt
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · have hx' := List.mem_reverse.mp hx
            rcases List.mem_append.mp hx' with hx' | hx'
            · exact hposP x (List.mem_append_left _ hx')
            · simp only [List.mem_cons] at hx'
              rcases hx' with rfl | hx'
              · exact hnbPos'
              · exact hposP x (List.mem_append_right _ (List.mem_cons_of_mem _ hx'))
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hrepPos
            · exact hposN x hx
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · have hx' := List.mem_reverse.mp hx
            rcases List.mem_append.mp hx' with hx' | hx'
            · exact hbdP x (List.mem_append_left _ hx')
            · simp only [List.mem_cons] at hx'
              rcases hx' with rfl | hx'
              · exact hnbBd'
              · exact hbdP x (List.mem_append_right _ (List.mem_cons_of_mem _ hx'))
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hrepBd
            · exact hbdN x hx

mutual
theorem Tree.retile_has_pane {minExtra : Nat → Nat} {shrinkExtra : Nat}
    {t out : Tree} {id width height : Nat}
    (hr : t.retile minExtra shrinkExtra id width height = some out) : id ∈ t.owned := by
  cases t with
  | pane key r fl =>
    simp only [retile] at hr
    split at hr
    · rename_i hcond
      have hkey := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).1
      simp [owned, leaves, hkey]
    · cases hr
  | node d r cs =>
    simp only [retile] at hr
    split at hr
    · obtain ⟨_, hch, _⟩ := Option.map_eq_some_iff.mp hr
      exact retileChildren_has_pane hch
    · obtain ⟨_, hch, _⟩ := Option.map_eq_some_iff.mp hr
      exact retileUntiled_has_pane hch
theorem Tree.retileChildren_has_pane {minExtra : Nat → Nat} {shrinkExtra : Nat}
    {cs past out : List Tree} {parent : Tree} {d : Dir} {id : Nat}
    (hr : retileChildren minExtra shrinkExtra cs past parent d id = some out) :
    id ∈ (leavesList cs).map Prod.fst := by
  cases cs with
  | nil => simp [retileChildren] at hr
  | cons c cs =>
    simp only [retileChildren] at hr
    split at hr
    · rename_i his
      obtain ⟨_, _, rfl⟩ := isPane_true_iff.mp his
      simp [leavesList, leaves]
    · split at hr
      · cases hrec : c.retile minExtra shrinkExtra id c.geometry.w c.geometry.h with
        | some _ =>
          have hmem := retile_has_pane hrec
          simp only [leavesList, List.map_append]
          exact List.mem_append_left _ hmem
        | none =>
          simp only [hrec] at hr
          simp only [leavesList, List.map_append]
          exact List.mem_append_right _ (retileChildren_has_pane hr)
      · split at hr
        · rename_i hl
          have hmem := (mem_owned_iff_lookup_isSome c id).mpr hl
          simp only [leavesList, List.map_append]
          exact List.mem_append_left _ hmem
        · simp only [leavesList, List.map_append]
          exact List.mem_append_right _ (retileChildren_has_pane hr)
theorem Tree.retileUntiled_has_pane {minExtra : Nat → Nat} {shrinkExtra : Nat}
    {cs past out : List Tree} {id width height : Nat}
    (hr : retileUntiled minExtra shrinkExtra cs past id width height = some out) :
    id ∈ (leavesList cs).map Prod.fst := by
  cases cs with
  | nil => simp [retileUntiled] at hr
  | cons c cs =>
    simp only [retileUntiled] at hr
    cases hrec : c.retile minExtra shrinkExtra id width height with
    | some _ =>
      have hmem := retile_has_pane hrec
      simp only [leavesList, List.map_append]
      exact List.mem_append_left _ hmem
    | none =>
      simp only [hrec] at hr
      simp only [leavesList, List.map_append]
      exact List.mem_append_right _ (retileUntiled_has_pane hr)
end

mutual
theorem Tree.retile_spec {minExtra : Nat → Nat} {shrinkExtra : Nat}
    {t out : Tree} {id width height : Nat}
    (hr : t.retile minExtra shrinkExtra id width height = some out)
    (hfl : t.isFloat id = true)
    (hrFits : t.retileFits minExtra shrinkExtra id = true)
    (hw : 1 ≤ width) (hh : 1 ≤ height)
    (fits : t.geometryFits = true) (pos : t.TiledPos) (bd : t.Bounded) (nd : t.owned.Nodup) :
    out.owned = t.owned ∧
      out.tiled = true ∧
      out.geometryFits = true ∧
      out.TiledPos ∧
      out.Bounded ∧
      (t.tiled = true → out.geometry.w = t.geometry.w ∧ out.geometry.h = t.geometry.h) ∧
      (t.tiled = false → out.geometry.w = width ∧ out.geometry.h = height) := by
  cases t with
  | pane key r fl =>
    simp only [retile] at hr
    split at hr
    · rename_i hcond
      obtain ⟨hkey, hflT⟩ := Bool.and_eq_true_iff.mp hcond
      have hkid := beq_iff_eq.mp hkey
      subst hkid; subst hflT
      simp only [Option.some.injEq] at hr
      subst out
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
      · intro p hp _; simp [leaves] at hp; subst p; exact ⟨hw, hh⟩
      · intro p hp hpf; simp [leaves] at hp; subst p; cases hpf
      · intro ht; simp [tiled, tiles] at ht
    · cases hr
  | node d r cs =>
    simp only [retile] at hr
    have hposAll : ∀ x ∈ cs, x.TiledPos := fun x hx p hp hfl =>
      pos p (mem_leavesList_of_mem hx hp) hfl
    have hbdAll : ∀ x ∈ cs, x.Bounded := fun x hx p hp hfl =>
      bd p (mem_leavesList_of_mem hx hp) hfl
    have hndAll : (cs.map Tree.owned).flatten.Nodup := by
      simpa [owned, leaves, owned_eq_leavesList_fst] using nd
    have hflAll : ∀ x ∈ cs, id ∈ x.owned → x.isFloat id = true := by
      intro x hx hin
      have hlookApp : ∀ (a b : List (Nat × Rect × Bool)),
          (a ++ b).lookup id = (a.lookup id).or (b.lookup id) := by
        intro a b
        induction a with
        | nil => rfl
        | cons p rest ih =>
          simp only [List.cons_append, List.lookup]
          cases (id == p.1) <;> simp [ih]
      have aux : ∀ (ys : List Tree), (ys.map Tree.owned).flatten.Nodup →
          ∀ y ∈ ys, id ∈ y.owned →
          (leavesList ys).lookup id = y.leaves.lookup id := by
        intro ys
        induction ys with
        | nil => intro _ y hy; cases hy
        | cons z zs ih =>
          intro hndZ y hy hinY
          simp only [List.map_cons, List.flatten_cons] at hndZ
          have ⟨hnd1, hnd2, hdisj⟩ := List.nodup_append.mp hndZ
          simp only [leavesList, hlookApp]
          rcases List.mem_cons.mp hy with rfl | hy'
          · have hfound : (y.leaves.lookup id).isSome = true :=
              (mem_owned_iff_lookup_isSome y id).mp hinY
            obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp hfound
            rw [hentry]
            rfl
          · have hnot : id ∉ z.owned := by
              intro hz
              have hzs : id ∈ (zs.map Tree.owned).flatten :=
                List.mem_flatten.mpr ⟨y.owned, List.mem_map.mpr ⟨y, hy', rfl⟩, hinY⟩
              exact hdisj id hz id hzs rfl
            have hnone : z.leaves.lookup id = none := by
              cases hf : z.leaves.lookup id with
              | none => rfl
              | some e =>
                have : id ∈ z.owned := (mem_owned_iff_lookup_isSome z id).mpr (by simp [lookup, hf])
                exact absurd this hnot
            rw [hnone]
            exact ih hnd2 y hy' hinY
      have hfind := aux cs hndAll x hx hin
      unfold isFloat lookup at hfl ⊢
      simp only [leaves] at hfl
      rw [← hfind]
      exact hfl
    cases ht : (Tree.node d r cs).tiled with
    | true =>
      simp only [ht, ite_true] at hr
      simp only [retileFits, ht, ite_true] at hrFits
      obtain ⟨cs', hch, rfl⟩ := Option.map_eq_some_iff.mp hr
      have horigNe := (tiled_node_iff d r cs).mp ht
      have horigEmpty : (cs.filter Tree.tiled).isEmpty = false := by
        cases h : cs.filter Tree.tiled with
        | nil => exact absurd h horigNe
        | cons _ _ => rfl
      have hfits' : (cs.filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 - 1 =
          dimension r d ∧ childrenGeometryFits cs d (dimension r d.flip) = true := by
        simpa [geometryFits, horigEmpty] using fits
      have hspanOrig := hfits'.1
      have hcgf := (childrenGeometryFits_iff cs d (dimension r d.flip)).mp hfits'.2
      obtain ⟨hown, hne', hspan, hcross, hpos', hbd'⟩ :=
        retileChildren_spec (past := []) (parent := Tree.node d r cs) hch
          (by simpa using hflAll) hrFits (by simpa [geometry] using hcgf)
          (by simpa using hposAll) (by simpa using hbdAll) (by simpa using hndAll)
      have hnewEmpty : (cs'.filter Tree.tiled).isEmpty = false := by
        cases h : cs'.filter Tree.tiled with
        | nil => exact absurd h hne'
        | cons _ _ => rfl
      refine ⟨?_, (tiled_node_iff d r cs').mpr hne', ?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩,
        fun hf => by cases hf⟩
      · simpa [owned, leaves, owned_eq_leavesList_fst] using hown
      · simp only [geometryFits, hnewEmpty, Bool.false_or, Bool.and_eq_true, beq_iff_eq]
        exact ⟨by rw [hspan]; exact hspanOrig, (childrenGeometryFits_iff _ _ _).mpr hcross⟩
      · intro p hp hpf
        obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
        exact hpos' x hx p hpx hpf
      · intro p hp hpf
        obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
        exact hbd' x hx p hpx hpf
    | false =>
      simp only [ht, Bool.false_eq_true, ite_false] at hr
      obtain ⟨cs', hch, rfl⟩ := Option.map_eq_some_iff.mp hr
      have hcEmpty := (tiled_node_false_iff d r cs).mp ht
      have hallUntiled : ∀ x ∈ cs, x.tiled = false := by
        intro x hx
        cases hxt : x.tiled with
        | false => rfl
        | true =>
          have hmem : x ∈ cs.filter Tree.tiled := List.mem_filter.mpr ⟨hx, hxt⟩
          rw [hcEmpty] at hmem; cases hmem
      obtain ⟨hown, rep, hfiltEq, hrepFit, hrepW, hrepH, hpos', hbd'⟩ :=
        retileUntiled_spec (past := []) hch (by simpa using hflAll) hw hh
          (by simpa using hallUntiled) (by simpa using hposAll)
          (by simpa using hbdAll) (by simpa using hndAll)
      have hne' : cs'.filter Tree.tiled ≠ [] := by rw [hfiltEq]; simp
      refine ⟨?_, (tiled_node_iff d _ cs').mpr hne', ?_, ?_, ?_,
        (fun htr => by cases htr), fun _ => ⟨rfl, rfl⟩⟩
      · simpa [owned, leaves, owned_eq_leavesList_fst] using hown
      · simp only [geometryFits, hfiltEq, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true,
          beq_iff_eq, foldl_treeSpan_cons, List.foldl_nil]
        refine ⟨?_, ?_⟩
        · cases d <;> simp [dimension, pick, hrepW, hrepH]
        · rw [childrenGeometryFits_iff]
          intro x hx hxt
          have hmem : x ∈ cs'.filter Tree.tiled := List.mem_filter.mpr ⟨hx, hxt⟩
          rw [hfiltEq, List.mem_singleton] at hmem
          subst x
          refine ⟨?_, hrepFit⟩
          cases d <;> simp [dimension, pick, Dir.flip, hrepW, hrepH]
      · intro p hp hpf
        obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
        exact hpos' x hx p hpx hpf
      · intro p hp hpf
        obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
        exact hbd' x hx p hpx hpf
termination_by sizeOf t
decreasing_by all_goals (try clear hcMem); decreasing_tactic
theorem Tree.retileChildren_spec {minExtra : Nat → Nat} {shrinkExtra : Nat}
    {cs past out : List Tree} {parent : Tree} {d : Dir} {id : Nat}
    (hr : retileChildren minExtra shrinkExtra cs past parent d id = some out)
    (hflAll : ∀ x ∈ past.reverse ++ cs, id ∈ x.owned → x.isFloat id = true)
    (hrFits : retileFitsChildren minExtra shrinkExtra cs past d id = true)
    (hfits : ∀ x ∈ past.reverse ++ cs, x.tiled = true →
      dimension x.geometry d.flip = dimension parent.geometry d.flip ∧ x.geometryFits = true)
    (hpos : ∀ x ∈ past.reverse ++ cs, x.TiledPos)
    (hbd : ∀ x ∈ past.reverse ++ cs, x.Bounded)
    (hnd : ((past.reverse ++ cs).map Tree.owned).flatten.Nodup) :
    (out.map Tree.owned).flatten = ((past.reverse ++ cs).map Tree.owned).flatten ∧
      out.filter Tree.tiled ≠ [] ∧
      (out.filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 =
        ((past.reverse ++ cs).filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 ∧
      (∀ x ∈ out, x.tiled = true → dimension x.geometry d.flip = dimension parent.geometry d.flip ∧ x.geometryFits = true) ∧
      (∀ x ∈ out, x.TiledPos) ∧
      (∀ x ∈ out, x.Bounded) := by
  have hndEach : ∀ (xs : List Tree), (xs.map Tree.owned).flatten.Nodup → ∀ x ∈ xs, x.owned.Nodup := by
    intro xs
    induction xs with
    | nil => intro _ x hx; cases hx
    | cons y ys ih =>
      intro h x hx
      simp only [List.map_cons, List.flatten_cons] at h
      have ⟨h1, h2, _⟩ := List.nodup_append.mp h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact ih h2 x hx
  have hndP : ∀ x ∈ past, x.owned.Nodup := fun x hx =>
    hndEach past (nodup_of_reverse_append hnd).1 x hx
  have hndC : ∀ x ∈ cs, x.owned.Nodup := fun x hx =>
    hndEach cs (nodup_of_reverse_append hnd).2 x hx
  have hfitsP : ∀ x ∈ past, x.tiled = true →
      dimension x.geometry d.flip = dimension parent.geometry d.flip ∧ x.geometryFits = true :=
    fun x hx => hfits x (List.mem_append_left _ (List.mem_reverse.mpr hx))
  have hposP : ∀ x ∈ past, x.TiledPos := fun x hx =>
    hpos x (List.mem_append_left _ (List.mem_reverse.mpr hx))
  have hbdP : ∀ x ∈ past, x.Bounded := fun x hx =>
    hbd x (List.mem_append_left _ (List.mem_reverse.mpr hx))
  cases cs with
  | nil => simp [retileChildren] at hr
  | cons c rest =>
    have hfitsR : ∀ x ∈ rest, x.tiled = true →
        dimension x.geometry d.flip = dimension parent.geometry d.flip ∧ x.geometryFits = true :=
      fun x hx => hfits x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hposR : ∀ x ∈ rest, x.TiledPos := fun x hx =>
      hpos x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hbdR : ∀ x ∈ rest, x.Bounded := fun x hx =>
      hbd x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hndR : ∀ x ∈ rest, x.owned.Nodup := fun x hx => hndC x (List.mem_cons_of_mem _ hx)
    simp only [retileChildren] at hr
    simp only [retileFitsChildren] at hrFits
    split at hr
    · rename_i hisPane
      simp only [hisPane, ite_true] at hrFits
      obtain ⟨geom0, fl0, rfl⟩ := isPane_true_iff.mp hisPane
      have hfl0 : fl0 = true := by
        have h := hflAll (.pane id geom0 fl0) (List.mem_append_right _ (by simp)) (by simp [owned, leaves])
        cases fl0
        · simp [isFloat, lookup, leaves] at h
        · rfl
      subst hfl0
      obtain ⟨⟨geom, put⟩, hsplit, rfl⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨hgw, hgh, _, hput⟩ :=
        retileSplit_spec hsplit hrFits hfitsP hfitsR hposP hposR hbdP hbdR hndP hndR
      have hrepPos : (Tree.pane id geom false).TiledPos := by
        intro p hp _; simp [leaves] at hp; subst p; exact ⟨hgw, hgh⟩
      have hrepBd : (Tree.pane id geom false).Bounded := by
        intro p hp hpf; simp [leaves] at hp; subst p; cases hpf
      obtain ⟨hcls, hlen, hspan, hcross, hpos', hbd'⟩ :=
        hput (.pane id geom false) rfl rfl hrepPos hrepBd rfl rfl
      have hown : ((put (.pane id geom false)).map Tree.owned).flatten =
          ((past.reverse ++ Tree.pane id geom0 true :: rest).map Tree.owned).flatten := by
        have aux : ∀ (xs : List Tree), (xs.map Tree.owned).flatten =
            ((xs.map Tree.paneClasses).map (List.map Prod.fst)).flatten := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x xs ih => simp [owned_eq_classes, ih]
        rw [aux, hcls]
        simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
          ← aux]
        rfl
      refine ⟨hown, ?_, ?_, hcross, hpos', hbd'⟩
      · intro hemp
        rw [hemp, List.length_nil] at hlen
        omega
      · simpa [List.filter_append, List.filter_cons, tiled, tiles] using hspan
    · rename_i hnotPane
      simp only [hnotPane, Bool.false_eq_true, ite_false] at hrFits
      cases hct : c.tiled with
      | true =>
        simp only [hct, ite_true] at hr hrFits
        cases hrec : c.retile minExtra shrinkExtra id c.geometry.w c.geometry.h with
        | some child =>
          simp only [hrec, Option.some.injEq] at hr
          subst out
          have hinC : id ∈ c.owned := retile_has_pane hrec
          have hlC : (c.lookup id).isSome = true := (mem_owned_iff_lookup_isSome c id).mp hinC
          simp only [hlC, ite_true] at hrFits
          have hcMem : c ∈ past.reverse ++ c :: rest := List.mem_append_right _ (by simp)
          have hcf := hfits c hcMem hct
          have hcDims : 1 ≤ c.geometry.w ∧ 1 ≤ c.geometry.h := by
            obtain ⟨cell, hcell⟩ := Option.isSome_iff_exists.mp hct
            have hwf := c.geometryFits_wf hcf.2 (hpos c hcMem) cell hcell
            have hd := c.geometryFits_dims hcf.2 cell hcell
            exact ⟨hd.1 ▸ wf_sz_pos cell hwf .lr, hd.2 ▸ wf_sz_pos cell hwf .tb⟩
          obtain ⟨hchOwn, hchT, hchFit, hchPos, hchBd, hchDims, _⟩ :=
            retile_spec hrec (hflAll c hcMem hinC) hrFits hcDims.1 hcDims.2
              hcf.2 (hpos c hcMem) (hbd c hcMem) (hndC c (by simp))
          obtain ⟨hchW, hchH⟩ := hchDims hct
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [List.map_append, List.flatten_append, hchOwn]
          · simp [hchT]
          · have hdimEq : dimension child.geometry d = dimension c.geometry d := by
              cases d <;> simp [dimension, pick, hchW, hchH]
            simp [List.filter_append, hchT, hct, hdimEq]
          · intro x hx hxt
            rcases List.mem_append.mp hx with hx | hx
            · exact hfitsP x (List.mem_reverse.mp hx) hxt
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · have hflipEq : dimension x.geometry d.flip = dimension c.geometry d.flip := by
                  cases d <;> simp [dimension, pick, Dir.flip, hchW, hchH]
                exact ⟨hflipEq.trans hcf.1, hchFit⟩
              · exact hfitsR x hx hxt
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hposP x (List.mem_reverse.mp hx)
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hchPos
              · exact hposR x hx
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hbdP x (List.mem_reverse.mp hx)
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hchBd
              · exact hbdR x hx
        | none =>
          simp only [hrec] at hr
          have hinRest : id ∈ (leavesList rest).map Prod.fst := retileChildren_has_pane hr
          have hinRest' : id ∈ (rest.map Tree.owned).flatten := by
            rwa [owned_eq_leavesList_fst] at hinRest
          have hnotC : id ∉ c.owned := by
            intro hinC
            exact (not_mem_past_of_nodup hnd hinC).2 hinRest'
          have hlC : (c.lookup id).isSome = false := by
            cases hl : (c.lookup id).isSome with
            | false => rfl
            | true => exact absurd ((mem_owned_iff_lookup_isSome c id).mpr hl) hnotC
          simp only [hlC, Bool.false_eq_true, ite_false] at hrFits
          have hrew : (c :: past).reverse ++ rest = past.reverse ++ c :: rest := by
            simp [List.reverse_cons, List.append_assoc]
          have res := retileChildren_spec hr (by simpa [hrew] using hflAll) hrFits
            (by simpa [hrew] using hfits) (by simpa [hrew] using hpos)
            (by simpa [hrew] using hbd) (by simpa [hrew] using hnd)
          simpa [hrew] using res
      | false =>
        simp only [hct, Bool.false_eq_true, ite_false] at hr hrFits
        cases hlC : (c.lookup id).isSome with
        | true =>
          simp only [hlC, ite_true] at hr hrFits
          cases hsplit : retileSplit minExtra shrinkExtra parent d past rest with
          | none => simp [hsplit] at hr
          | some pair =>
            obtain ⟨geom, put⟩ := pair
            simp only [hsplit] at hr
            obtain ⟨rep, hrec, rfl⟩ := Option.map_eq_some_iff.mp hr
            obtain ⟨hgw, hgh, _, hput⟩ :=
              retileSplit_spec hsplit hrFits hfitsP hfitsR hposP hposR hbdP hbdR hndP hndR
            have hinC : id ∈ c.owned := (mem_owned_iff_lookup_isSome c id).mpr hlC
            have hcMem : c ∈ past.reverse ++ c :: rest := List.mem_append_right _ (by simp)
            have hcFits : c.geometryFits = true := untiled_geometryFits hct
            have hcRFits : c.retileFits minExtra shrinkExtra id = true := by
              cases c with
              | pane _ _ _ => rfl
              | node _ _ _ => simp [retileFits, hct]
            obtain ⟨hrepOwn, hrepT, hrepFit, hrepPos, hrepBd, _, hrepDims⟩ :=
              retile_spec hrec (hflAll c hcMem hinC) hcRFits hgw hgh hcFits
                (hpos c hcMem) (hbd c hcMem) (hndC c (by simp))
            obtain ⟨hrepW, hrepH⟩ := hrepDims hct
            obtain ⟨hcls, hlen, hspan, hcross, hpos', hbd'⟩ :=
              hput rep hrepT hrepFit hrepPos hrepBd hrepW hrepH
            have hown : ((put rep).map Tree.owned).flatten =
                ((past.reverse ++ c :: rest).map Tree.owned).flatten := by
              have aux : ∀ (xs : List Tree), (xs.map Tree.owned).flatten =
                  ((xs.map Tree.paneClasses).map (List.map Prod.fst)).flatten := by
                intro xs
                induction xs with
                | nil => rfl
                | cons x xs ih => simp [owned_eq_classes, ih]
              rw [aux, hcls]
              simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
                ← aux, ← owned_eq_classes, hrepOwn]
            refine ⟨hown, ?_, ?_, hcross, hpos', hbd'⟩
            · intro hemp
              rw [hemp, List.length_nil] at hlen
              omega
            · simpa [List.filter_append, List.filter_cons, hct] using hspan
        | false =>
          simp only [hlC, Bool.false_eq_true, ite_false] at hr hrFits
          have hrew : (c :: past).reverse ++ rest = past.reverse ++ c :: rest := by
            simp [List.reverse_cons, List.append_assoc]
          have res := retileChildren_spec hr (by simpa [hrew] using hflAll) hrFits
            (by simpa [hrew] using hfits) (by simpa [hrew] using hpos)
            (by simpa [hrew] using hbd) (by simpa [hrew] using hnd)
          simpa [hrew] using res
termination_by sizeOf cs
decreasing_by all_goals (try clear hcMem); decreasing_tactic
theorem Tree.retileUntiled_spec {minExtra : Nat → Nat} {shrinkExtra : Nat}
    {cs past out : List Tree} {id width height : Nat}
    (hr : retileUntiled minExtra shrinkExtra cs past id width height = some out)
    (hflAll : ∀ x ∈ past.reverse ++ cs, id ∈ x.owned → x.isFloat id = true)
    (hw : 1 ≤ width) (hh : 1 ≤ height)
    (hallUntiled : ∀ x ∈ past.reverse ++ cs, x.tiled = false)
    (hpos : ∀ x ∈ past.reverse ++ cs, x.TiledPos)
    (hbd : ∀ x ∈ past.reverse ++ cs, x.Bounded)
    (hnd : ((past.reverse ++ cs).map Tree.owned).flatten.Nodup) :
    (out.map Tree.owned).flatten = ((past.reverse ++ cs).map Tree.owned).flatten ∧
      ∃ rep, out.filter Tree.tiled = [rep] ∧
        rep.geometryFits = true ∧ rep.geometry.w = width ∧ rep.geometry.h = height ∧
        (∀ x ∈ out, x.TiledPos) ∧ (∀ x ∈ out, x.Bounded) := by
  have hndEach : ∀ (xs : List Tree), (xs.map Tree.owned).flatten.Nodup → ∀ x ∈ xs, x.owned.Nodup := by
    intro xs
    induction xs with
    | nil => intro _ x hx; cases hx
    | cons y ys ih =>
      intro h x hx
      simp only [List.map_cons, List.flatten_cons] at h
      have ⟨h1, h2, _⟩ := List.nodup_append.mp h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact ih h2 x hx
  cases cs with
  | nil => simp [retileUntiled] at hr
  | cons c rest =>
    simp only [retileUntiled] at hr
    cases hrec : c.retile minExtra shrinkExtra id width height with
    | some child =>
      simp only [hrec, Option.some.injEq] at hr
      subst out
      have hinC : id ∈ c.owned := retile_has_pane hrec
      have hcMem : c ∈ past.reverse ++ c :: rest := List.mem_append_right _ (by simp)
      have hct : c.tiled = false := hallUntiled c hcMem
      have hcFits : c.geometryFits = true := untiled_geometryFits hct
      have hcRFits : c.retileFits minExtra shrinkExtra id = true := by
        cases c with
        | pane _ _ _ => rfl
        | node _ _ _ => simp [retileFits, hct]
      have hcNd : c.owned.Nodup := hndEach (c :: rest) (nodup_of_reverse_append hnd).2 c (by simp)
      obtain ⟨hchOwn, hchT, hchFit, hchPos, hchBd, _, hchDims⟩ :=
        retile_spec hrec (hflAll c hcMem hinC) hcRFits hw hh hcFits
          (hpos c hcMem) (hbd c hcMem) hcNd
      obtain ⟨hchW, hchH⟩ := hchDims hct
      have hpFilt : past.reverse.filter Tree.tiled = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have := hallUntiled x (List.mem_append_left _ hx)
        simp [this]
      have hrFilt : rest.filter Tree.tiled = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have := hallUntiled x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        simp [this]
      refine ⟨by simp [List.map_append, List.flatten_append, hchOwn],
        child, by simp [List.filter_append, hpFilt, hrFilt, hchT], hchFit, hchW, hchH, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hpos x (List.mem_append_left _ hx)
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hchPos
          · exact hpos x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hbd x (List.mem_append_left _ hx)
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hchBd
          · exact hbd x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    | none =>
      simp only [hrec] at hr
      have hrew : (c :: past).reverse ++ rest = past.reverse ++ c :: rest := by
        simp [List.reverse_cons, List.append_assoc]
      have res := retileUntiled_spec hr (by simpa [hrew] using hflAll) hw hh
        (by simpa [hrew] using hallUntiled) (by simpa [hrew] using hpos)
        (by simpa [hrew] using hbd) (by simpa [hrew] using hnd)
      simpa [hrew] using res
termination_by sizeOf cs
decreasing_by all_goals (try clear hcMem); decreasing_tactic
end

theorem Tree.retile_wf {minExtra : Nat → Nat} {shrinkExtra : Nat}
    {t out : Tree} {id width height : Nat}
    (hr : t.retile minExtra shrinkExtra id width height = some out)
    (hfl : t.isFloat id = true)
    (hrFits : t.retileFits minExtra shrinkExtra id = true)
    (hw : 1 ≤ width) (hh : 1 ≤ height)
    (fits : t.geometryFits = true) (pos : t.TiledPos) (bd : t.Bounded) (nd : t.owned.Nodup) :
    out.owned = t.owned ∧
      out.geometryFits = true ∧
      out.TiledPos ∧
      out.Bounded ∧
      (∀ c, out.tiles = some c → WF c) := by
  obtain ⟨hown, _, hfit, hpos, hbd, _, _⟩ := retile_spec hr hfl hrFits hw hh fits pos bd nd
  exact ⟨hown, hfit, hpos, hbd, fun c hc => out.geometryFits_wf hfit hpos c hc⟩

theorem Tree.retile_narrow_breaks_wf :
    let tree : Tree := .node .lr ⟨0, 0, 3, 5⟩ [
      .pane 0 ⟨0, 0, 2, 2⟩ true,
      .node .tb ⟨0, 0, 3, 5⟩ [
        .node .lr ⟨0, 0, 3, 2⟩ [.pane 1 ⟨0, 0, 1, 2⟩ false, .pane 3 ⟨2, 0, 1, 2⟩ false],
        .pane 2 ⟨0, 3, 3, 2⟩ false
      ]
    ]
    tree.geometryFits = true ∧
      tree.retileFits (fun _ => 0) 0 0 = false ∧
      ∃ out c, tree.retile (fun _ => 0) 0 0 3 5 = some out ∧ out.tiles = some c ∧ ¬ WF c := by
  refine ⟨by decide, by decide, ?_⟩
  let out : Tree := .node .lr ⟨0, 0, 3, 5⟩ [
    .pane 0 ⟨0, 0, 1, 5⟩ false,
    .node .tb ⟨0, 0, 1, 5⟩ [
      .node .lr ⟨0, 0, 1, 2⟩ [.pane 1 ⟨0, 0, 1, 2⟩ false, .pane 3 ⟨2, 0, 1, 2⟩ false],
      .pane 2 ⟨0, 3, 1, 2⟩ false
    ]
  ]
  let c : Cell := .node .lr 3 5 [
    .pane 0 1 5,
    .node .tb 1 5 [
      .node .lr 1 2 [.pane 1 1 2, .pane 3 1 2],
      .pane 2 1 2
    ]
  ]
  refine ⟨out, c, rfl, rfl, ?_⟩
  intro hwf
  have htb := ((wf_node_iff.mp hwf).2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
  have hlr := ((wf_node_iff.mp htb).2.1 _ (List.mem_cons_self ..)).1
  have hspan := (wf_node_iff.mp hlr).2.2
  simp [span, Cell.sz, Cell.sx, pick] at hspan

end Tmuxspec.Floating
