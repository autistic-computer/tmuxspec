import Tmuxspec.Find.Geometry

namespace Tmuxspec.Find

open Geometry

variable {w : Window} {text : Bytes} {id source : Nat} {d : Direction}

private theorem paneById_mem {p : Pane} (h : paneById w id = some p) : p ∈ w.panes :=
  List.mem_of_find?_eq_some h

private theorem filter_some {input : Option Pane} {keep : Pane → Bool} {p : Pane}
    (h : input.filter keep = some p) : input = some p := by
  cases input with
  | none => simp [Option.filter] at h
  | some candidate =>
    simp only [Option.filter] at h
    split at h
    · exact h
    · contradiction

private theorem orElse_some {a b : Option Pane} {p : Pane}
    (h : a.orElse (fun () => b) = some p) : a = some p ∨ b = some p := by
  cases a with
  | none => exact Or.inr h
  | some pane => exact Or.inl h

private theorem activeAt_mem {x y : Int} {p : Pane} (h : activeAt w x y = some p) :
    p ∈ w.panes := by
  unfold activeAt at h
  split at h
  · exact paneById_mem (filter_some h)
  · have fromZ {keep : Pane → Bool}
        (hit : (w.zIndex.filterMap (paneById w)).find? keep = some p) : p ∈ w.panes := by
      obtain ⟨_, _, found⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hit)
      exact paneById_mem found
    rcases orElse_some h with hit | remaining
    · exact fromZ hit
    · rcases orElse_some remaining with statusHit | paneHit
      · split at statusHit
        · exact fromZ statusHit
        · contradiction
      · exact fromZ paneHit

theorem position_mem (h : position w text = some id) : id ∈ w.panes.map Pane.id := by
  obtain ⟨⟨_, point⟩, _, found⟩ := Option.bind_eq_some_iff.mp h
  have mapped : (activeAt w (point w).1 (point w).2).map Pane.id = some id := found
  obtain ⟨pane, hit, equalId⟩ := Option.map_eq_some_iff.mp mapped
  rw [← equalId]
  exact List.mem_map_of_mem (activeAt_mem hit)

private theorem preferActive_mem_fold (panes : List Pane) (best : Pane) :
    panes.foldl preferActive best ∈ best :: panes := by
  induction panes generalizing best with
  | nil => simp
  | cons pane rest ih =>
    by_cases newer : best.activePoint < pane.activePoint
    · have preference : preferActive best pane = pane := ite_eq_left newer
      rw [List.foldl_cons, preference]
      exact List.mem_cons_of_mem _ (ih pane)
    · have preference : preferActive best pane = best := ite_eq_right newer
      rw [List.foldl_cons, preference]
      rcases List.mem_cons.mp (ih best) with eq | tail
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)

private theorem chooseBest_mem {panes : List Pane} {p : Pane}
    (h : chooseBest panes = some p) : p ∈ panes := by
  cases panes with
  | nil => simp [chooseBest] at h
  | cons first rest =>
    have eq : rest.foldl preferActive first = p := Option.some.inj h
    rw [← eq]
    exact preferActive_mem_fold rest first

private theorem neighbor_found (h : neighbor w source d = some id) :
    ∃ p ∈ w.panes, p.id = id ∧ p.id ≠ source := by
  unfold neighbor at h
  obtain ⟨pane, found, equalId⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨origin, _, chosen⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨member, qualifies⟩ := List.mem_filter.mp (chooseBest_mem chosen)
  have distinct : pane.id ≠ source := by
    intro same
    simp [same] at qualifies
  exact ⟨pane, member, equalId, distinct⟩

theorem neighbor_mem (h : neighbor w source d = some id) : id ∈ w.panes.map Pane.id := by
  obtain ⟨pane, member, equalId, _⟩ := neighbor_found h
  rw [← equalId]
  exact List.mem_map_of_mem member

theorem neighbor_ne (h : neighbor w source d = some id) : id ≠ source := by
  obtain ⟨_, _, equalId, distinct⟩ := neighbor_found h
  exact equalId ▸ distinct

theorem position_unknown (h : text.map asciiLower ∉ positionWords) : position w text = none := by
  have absent : positionTable.find? (fun entry => entry.1 == text.map asciiLower) = none := by
    apply List.find?_eq_none.mpr
    intro entry member
    have known : entry.1 ∈ positionWords := List.mem_map_of_mem member
    have different : entry.1 ≠ text.map asciiLower := fun eq => h (eq ▸ known)
    simp [different]
  simp [position, absent]

private def pane (id : Nat) (rect : Rect) (activePoint : Nat := 0) : Pane :=
  { id, tty := [], hasPty := true, activePoint, raw := rect, full := rect, visible := true,
    floating := false, borderless := false }

private def grid (status : Border) : Window :=
  let y : Int := if status = .top then 1 else 0
  let height : Nat := if status = .top then 11 else 12
  { id := 0, name := [], sx := 80, sy := 24, active := some 1, lastPanes := [],
    zIndex := [1, 2, 3, 4], modal := none, paneBaseIndex := 0, status,
    panes := [pane 1 ⟨0, y, 39, height⟩, pane 2 ⟨40, y, 40, height⟩,
              pane 3 ⟨0, 13, 39, 11⟩, pane 4 ⟨40, 13, 40, 11⟩] }

private def gridPositions (status : Border) : List (Option Nat) :=
  let words := ["top", "BOTTOM", "left", "right", "Top-Left", "top-right", "bottom-left",
    "bottom-right"]
  words.map fun word => position (grid status) (asciiBytes word)

private def gridNeighbors (status : Border) : List (List (Option Nat)) :=
  [1, 2, 3, 4].map fun id =>
    [Direction.up, .down, .left, .right].map (neighbor (grid status) id)

private def expectedGridNeighbors : List (List (Option Nat)) :=
  [[some 3, some 3, some 2, some 2], [some 4, some 4, some 1, some 1],
   [some 1, some 1, some 4, some 4], [some 2, some 2, some 3, some 3]]

example : gridPositions .off = [some 2, some 4, some 1, some 2, some 1, some 2, some 3, some 4] ∧
    gridNeighbors .off = expectedGridNeighbors := by decide

example : gridPositions .top = [some 2, some 4, some 3, some 4, some 1, some 2, some 3, some 4] ∧
    gridNeighbors .top = expectedGridNeighbors := by decide

private def stacked (middleActivity : Nat) : Window :=
  let middle := { pane 2 ⟨5, 4, 70, 7⟩ middleActivity with floating := true }
  { id := 0, name := [], sx := 80, sy := 24, active := some 3, lastPanes := [],
    zIndex := [2, 1, 3], modal := none, paneBaseIndex := 0, status := .off,
    panes := [pane 1 ⟨0, 0, 80, 11⟩ 1, middle, pane 3 ⟨0, 12, 80, 12⟩ 8] }

example : neighbor (stacked 7) 3 .up = some 2 ∧
    neighbor (stacked 1) 3 .up = some 1 := by decide

end Tmuxspec.Find
