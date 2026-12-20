import Tmuxspec.Layout.Geometry
import Tmuxspec.Layout.Wf

namespace Tmuxspec

inductive RotateDir where
  | up
  | down
deriving Repr, Inhabited

namespace Cell

mutual
def mapPaneIds (f : Nat → Nat) : Cell → Cell
  | .pane id sx sy => .pane (f id) sx sy
  | .node d sx sy cs => .node d sx sy (mapPaneIdsList f cs)
def mapPaneIdsList (f : Nat → Nat) : List Cell → List Cell
  | [] => []
  | c :: cs => mapPaneIds f c :: mapPaneIdsList f cs
end

def paneOrder (c : Cell) : List Nat := (c.panes 0 0).map Prod.fst

def swapId (source target id : Nat) : Nat :=
  if id = source then target else if id = target then source else id

def swapPanes (source target : Nat) (c : Cell) : Cell :=
  c.mapPaneIds (swapId source target)

def rotateOrder (dir : RotateDir) (order : List Nat) : List Nat :=
  match dir, order with
  | _, [] => []
  | .up, first :: rest => rest ++ [first]
  | .down, _ :: _ => order.getLast?.toList ++ order.dropLast

def rotateId (dir : RotateDir) (order : List Nat) (id : Nat) : Nat :=
  ((order.zip (rotateOrder dir order)).find? fun move => move.1 == id).map Prod.snd |>.getD id

def rotateWindow (dir : RotateDir) (c : Cell) : Cell :=
  c.mapPaneIds (rotateId dir c.paneOrder)

@[simp] theorem sx_mapPaneIds (f : Nat → Nat) (c : Cell) :
    (c.mapPaneIds f).sx = c.sx := by
  cases c <;> simp [mapPaneIds, sx]

@[simp] theorem sy_mapPaneIds (f : Nat → Nat) (c : Cell) :
    (c.mapPaneIds f).sy = c.sy := by
  cases c <;> simp [mapPaneIds, sy]

@[simp] theorem sz_mapPaneIds (f : Nat → Nat) (c : Cell) (d : Dir) :
    (c.mapPaneIds f).sz d = c.sz d := by simp [sz]

theorem mapPaneIdsList_eq (f : Nat → Nat) (cs : List Cell) :
    mapPaneIdsList f cs = cs.map (mapPaneIds f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [mapPaneIdsList, ih]

theorem span_mapPaneIds (d : Dir) (f : Nat → Nat) (cs : List Cell) :
    span d (cs.map (mapPaneIds f)) = span d cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih]

theorem mapPaneIds_wf (f : Nat → Nat) (c : Cell) (h : WF c) : WF (c.mapPaneIds f) := by
  induction c using Cell.induct with
  | hp id sx sy => exact WF.pane (wf_pane_iff.mp h).1 (wf_pane_iff.mp h).2
  | hn d sx sy cs ih =>
    obtain ⟨hlen, hchildren, hspan⟩ := wf_node_iff.mp h
    simp only [mapPaneIds, mapPaneIdsList_eq]
    refine WF.node (by simpa using hlen) ?_ ?_ (by simpa [span_mapPaneIds] using hspan)
    · intro child hchild
      obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hchild
      exact ih old hmem (hchildren old hmem).1
    · intro child hchild
      obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hchild
      simpa using (hchildren old hmem).2

mutual
theorem panes_mapPaneIds (f : Nat → Nat) (x y : Nat) (c : Cell) :
    (c.mapPaneIds f).panes x y = (c.panes x y).map (fun (id, r) => (f id, r)) := by
  cases c with
  | pane id sx sy => rfl
  | node d sx sy cs => exact panesList_mapPaneIds f d x y cs
theorem panesList_mapPaneIds (f : Nat → Nat) (d : Dir) (x y : Nat) (cs : List Cell) :
    panesList d x y (mapPaneIdsList f cs) =
      (panesList d x y cs).map (fun (id, r) => (f id, r)) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp [mapPaneIdsList, panesList, panes_mapPaneIds f x y c, stepX, stepY,
      panesList_mapPaneIds f d _ _ cs]
end

theorem paneRects_mapPaneIds (f : Nat → Nat) (x y : Nat) (c : Cell) :
    ((c.mapPaneIds f).panes x y).map Prod.snd = (c.panes x y).map Prod.snd := by
  rw [panes_mapPaneIds, List.map_map]
  rfl

theorem swapId_twice (source target id : Nat) :
    swapId source target (swapId source target id) = id := by
  by_cases hs : id = source
  · subst id
    by_cases ht : target = source <;> simp [swapId, ht]
  · by_cases ht : id = target
    · subst id
      simp [swapId, hs]
    · simp [swapId, hs, ht]

theorem mapPaneIds_twice (f : Nat → Nat) (hf : ∀ id, f (f id) = id) (c : Cell) :
    (c.mapPaneIds f).mapPaneIds f = c := by
  induction c using Cell.induct with
  | hp id sx sy => simp [mapPaneIds, hf]
  | hn d sx sy cs ih =>
    simp only [mapPaneIds, mapPaneIdsList_eq, List.map_map, Function.comp_def]
    exact congrArg (Cell.node d sx sy) (by
      induction cs with
      | nil => rfl
      | cons c cs hcs =>
        simp [ih c (by simp), hcs (fun child hmem => ih child (by simp [hmem]))])

theorem swapPanes_twice (source target : Nat) (c : Cell) :
    (c.swapPanes source target).swapPanes source target = c :=
  mapPaneIds_twice _ (swapId_twice source target) c

end Cell

end Tmuxspec
