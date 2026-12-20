import Tmuxspec.Find.Geometry
import Tmuxspec.Layout.IdsThm
import Tmuxspec.Layout.Theorems

namespace Tmuxspec.Find

open Geometry
open Tmuxspec.Cell

structure WindowFields where
  id : Nat := 0
  name : Bytes := []
  active : Option Nat := none
  lastPanes : List Nat := []
  paneBaseIndex : Nat := 0
  tty : Nat → Bytes := fun _ => []
  hasPty : Nat → Bool := fun _ => true
  activePoint : Nat → Nat := fun _ => 0

private def paneOf (f : WindowFields) (q : Nat × Tmuxspec.Rect) : Pane :=
  let rect : Rect := ⟨q.2.x, q.2.y, q.2.w, q.2.h⟩
  { id := q.1, tty := f.tty q.1, hasPty := f.hasPty q.1, activePoint := f.activePoint q.1
    raw := rect, full := rect, visible := true, floating := false, borderless := false }

def windowOf (c : Cell) (f : WindowFields) : Window :=
  { id := f.id, name := f.name, sx := c.sx, sy := c.sy, active := f.active
    lastPanes := f.lastPanes, paneBaseIndex := f.paneBaseIndex, modal := none, status := .off
    panes := (c.panes 0 0).map (paneOf f), zIndex := c.paneOrder }

def PositionBounds (c : Cell) : Prop :=
  c.sx < 4294967296 ∧ c.sy < 4294967296

private def closedRect (r : Tmuxspec.Rect) : Tmuxspec.Rect :=
  { r with w := r.w + 1, h := r.h + 1 }

private def closedHits (p : Nat × Nat) (qs : List (Nat × Tmuxspec.Rect)) : Nat :=
  hits p (qs.map fun q => closedRect q.2)

private theorem rect_has_true (r : Tmuxspec.Rect) (p : Nat × Nat) :
    r.has p = true ↔ r.x ≤ p.1 ∧ p.1 < r.x + r.w ∧ r.y ≤ p.2 ∧ p.2 < r.y + r.h :=
  decide_eq_true_iff

private theorem closed_split (d : Dir) (c : Cell) (x y ext cross : Nat) (p : Nat × Nat)
    (hc : c.sz d.flip = cross) :
    ind (closedRect ⟨x, y, c.sx, c.sy⟩) p +
      ind (mkRect d (stepX d x c) (stepY d y c) ext (cross + 1)) p =
      ind (mkRect d x y (c.sz d + 1 + ext) (cross + 1)) p := by
  cases d <;>
    simp only [Cell.sz, Dir.flip, pick, mkRect, stepX, stepY, closedRect, ind, rect_has_true, Nat.add_zero] at hc ⊢ <;>
    split <;> split <;> split <;> omega

private theorem closed_tiling_list (d : Dir) (cross : Nat) (p : Nat × Nat) :
    ∀ (cs : List Cell) (x y : Nat),
      (∀ c ∈ cs, (∀ x y, closedHits p (c.panes x y) =
        ind (closedRect ⟨x, y, c.sx, c.sy⟩) p) ∧ c.sz d.flip = cross) →
      closedHits p (panesList d x y cs) = ind (mkRect d x y (span d cs) (cross + 1)) p
  | [], x, y, _ => by
    cases d <;> simp [closedHits, panesList, mkRect, ind, rect_has_true] <;> omega
  | c :: cs, x, y, hall => by
    have hc := hall c (by simp)
    have ht := closed_tiling_list d cross p cs (stepX d x c) (stepY d y c)
      (fun z hz => hall z (by simp [hz]))
    calc
      _ = closedHits p (c.panes x y) + closedHits p (panesList d (stepX d x c) (stepY d y c) cs) := by
        simp [panesList, closedHits]
      _ = _ := by rw [hc.1, ht, span_cons, closed_split d c x y _ cross p hc.2]

private theorem closed_tiling (p : Nat × Nat) (c : Cell) (h : WF c) (x y : Nat) :
    closedHits p (c.panes x y) = ind (closedRect ⟨x, y, c.sx, c.sy⟩) p := by
  induction c using Cell.induct generalizing x y with
  | hp id sx sy => simp [closedHits, panes, ind, Cell.sx, Cell.sy] <;> rfl
  | hn d sx sy cs ih =>
    obtain ⟨_, hfit, hspan⟩ := wf_node_iff.mp h
    rw [panes, closed_tiling_list d (pick d.flip sx sy) p cs x y
      (fun q hq => ⟨fun x y => ih q hq (hfit q hq).1 x y, (hfit q hq).2⟩), hspan]
    cases d <;> rfl

private theorem closed_hit_unique {p : Nat × Nat} {qs : List (Nat × Tmuxspec.Rect)}
    (h : closedHits p qs ≤ 1) {q r : Nat × Tmuxspec.Rect} (hq : q ∈ qs) (hr : r ∈ qs)
    (ha : (closedRect q.2).has p = true) (hb : (closedRect r.2).has p = true) : q = r := by
  induction qs with
  | nil => cases hq
  | cons s ss ih =>
    have hsum : closedHits p (s :: ss) = ind (closedRect s.2) p + closedHits p ss := rfl
    rw [hsum] at h
    rcases List.mem_cons.mp hq with eq | hqt
    · subst q
      rcases List.mem_cons.mp hr with eq | hrt
      · exact eq.symm
      · have ht : 1 ≤ closedHits p ss :=
          hits_pos_of_mem (List.mem_map_of_mem (f := fun q => closedRect q.2) hrt) hb
        simp [ind, ha] at h
        omega
    · rcases List.mem_cons.mp hr with eq | hrt
      · subst r
        have ht : 1 ≤ closedHits p ss :=
          hits_pos_of_mem (List.mem_map_of_mem (f := fun q => closedRect q.2) hqt) ha
        simp [ind, hb] at h
        omega
      · exact ih (by omega) hqt hrt

private def closedHas (r : Tmuxspec.Rect) (x y : Nat) : Prop :=
  r.x ≤ x ∧ x ≤ r.x + r.w ∧ r.y ≤ y ∧ y ≤ r.y + r.h

private theorem closed_has_iff (r : Tmuxspec.Rect) (x y : Nat) :
    (closedRect r).has (x, y) = true ↔ closedHas r x y := by
  simp only [rect_has_true, closedRect, closedHas]
  omega

private theorem closed_cover {c : Cell} (h : WF c) {x y : Nat}
    (hx : x ≤ c.sx) (hy : y ≤ c.sy) :
    ∃ q ∈ c.panes 0 0, closedHas q.2 x y := by
  have hwin : (closedRect c.window).has (x, y) = true := by
    apply (closed_has_iff ..).mpr
    simpa [Cell.window, closedHas] using And.intro hx hy
  have hn : 1 ≤ closedHits (x, y) (c.panes 0 0) := by
    rw [closed_tiling (x, y) c h 0 0]
    change 1 ≤ ind (closedRect c.window) (x, y)
    simp [ind, hwin]
  obtain ⟨r, hr, hp⟩ := exists_of_hits_pos hn
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  exact ⟨q, hq, (closed_has_iff ..).mp hp⟩

private theorem closed_unique {c : Cell} (h : WF c) {q r : Nat × Tmuxspec.Rect}
    (hq : q ∈ c.panes 0 0) (hr : r ∈ c.panes 0 0) {x y : Nat}
    (ha : closedHas q.2 x y) (hb : closedHas r.2 x y) : q = r := by
  apply closed_hit_unique _ hq hr ((closed_has_iff ..).mpr ha) ((closed_has_iff ..).mpr hb)
  rw [closed_tiling (x, y) c h 0 0]
  simp only [ind]
  split <;> decide

private theorem pane_inside {c : Cell} (h : WF c) {q : Nat × Tmuxspec.Rect}
    (hq : q ∈ c.panes 0 0) : q.2.x + q.2.w ≤ c.sx ∧ q.2.y + q.2.h ≤ c.sy := by
  let p := (q.2.x + q.2.w, q.2.y + q.2.h)
  have hhit : (closedRect q.2).has p = true :=
    (closed_has_iff ..).mpr ⟨by omega, Nat.le_refl _, by omega, Nat.le_refl _⟩
  have hn : 1 ≤ closedHits p (c.panes 0 0) :=
    hits_pos_of_mem (List.mem_map_of_mem (f := fun q => closedRect q.2) hq) hhit
  rw [closed_tiling p c h 0 0] at hn
  change 1 ≤ ind (closedRect c.window) p at hn
  by_cases hw : (closedRect c.window).has p = true
  · simpa [Cell.window, closedHas, p] using (closed_has_iff ..).mp hw
  · simp [ind, hw] at hn

private def pointOn (axis : Dir) (along across : Nat) : Nat × Nat :=
  match axis with
  | .lr => (along, across)
  | .tb => (across, along)

def rectStart (axis : Dir) (r : Tmuxspec.Rect) : Nat := pick axis r.x r.y

def rectEnd (axis : Dir) (r : Tmuxspec.Rect) : Nat := pick axis (r.x + r.w) (r.y + r.h)

private theorem rect_size_pos {c : Cell} (h : WF c) {q : Nat × Tmuxspec.Rect}
    (hq : q ∈ c.panes 0 0) (axis : Dir) : rectStart axis q.2 < rectEnd axis q.2 := by
  obtain ⟨hw, hh⟩ := panes_pos c h 0 0 q hq
  cases axis <;> simp [rectStart, rectEnd, pick] <;> omega

private theorem rect_end_le {c : Cell} (h : WF c) {q : Nat × Tmuxspec.Rect}
    (hq : q ∈ c.panes 0 0) (axis : Dir) : rectEnd axis q.2 ≤ c.sz axis := by
  cases axis
  · exact (pane_inside h hq).1
  · exact (pane_inside h hq).2

private theorem axis_hit (axis : Dir) (r : Tmuxspec.Rect) (along across : Nat) :
    closedHas r (pointOn axis along across).1 (pointOn axis along across).2 ↔
      (rectStart axis r ≤ along ∧ along ≤ rectEnd axis r) ∧
      (rectStart axis.flip r ≤ across ∧ across ≤ rectEnd axis.flip r) := by
  cases axis <;> simp only [closedHas, pointOn, rectStart, rectEnd, Dir.flip, pick] <;> omega

private theorem axis_cover {c : Cell} (h : WF c) (axis : Dir) {along across : Nat}
    (ha : along ≤ c.sz axis) (hb : across ≤ c.sz axis.flip) :
    ∃ q ∈ c.panes 0 0,
      (rectStart axis q.2 ≤ along ∧ along ≤ rectEnd axis q.2) ∧
      (rectStart axis.flip q.2 ≤ across ∧ across ≤ rectEnd axis.flip q.2) := by
  have covered : ∃ q ∈ c.panes 0 0,
      closedHas q.2 (pointOn axis along across).1 (pointOn axis along across).2 := by
    cases axis
    · exact closed_cover h ha hb
    · exact closed_cover h hb ha
  obtain ⟨q, hq, hp⟩ := covered
  exact ⟨q, hq, (axis_hit ..).mp hp⟩

private theorem axis_unique {c : Cell} (h : WF c) (axis : Dir) {q r : Nat × Tmuxspec.Rect}
    (hq : q ∈ c.panes 0 0) (hr : r ∈ c.panes 0 0) (along across : Nat)
    (qa : rectStart axis q.2 ≤ along ∧ along ≤ rectEnd axis q.2)
    (qb : rectStart axis.flip q.2 ≤ across ∧ across ≤ rectEnd axis.flip q.2)
    (ra : rectStart axis r.2 ≤ along ∧ along ≤ rectEnd axis r.2)
    (rb : rectStart axis.flip r.2 ≤ across ∧ across ≤ rectEnd axis.flip r.2) : q = r :=
  closed_unique h hq hr ((axis_hit ..).mpr ⟨qa, qb⟩) ((axis_hit ..).mpr ⟨ra, rb⟩)

private theorem rect_end_gap {c : Cell} (h : WF c) {q : Nat × Tmuxspec.Rect}
    (hq : q ∈ c.panes 0 0) (axis : Dir) :
    rectEnd axis q.2 = c.sz axis ∨ rectEnd axis q.2 + 2 ≤ c.sz axis := by
  have hbound := rect_end_le h hq axis
  by_cases hg : rectEnd axis q.2 = c.sz axis ∨ rectEnd axis q.2 + 2 ≤ c.sz axis
  · exact hg
  exfalso
  have hnext : rectEnd axis q.2 + 1 = c.sz axis := by omega
  let across := rectStart axis.flip q.2
  have hcross := rect_size_pos h hq axis.flip
  have hxb := rect_end_le h hq axis.flip
  obtain ⟨r, hr, ra, rb⟩ := axis_cover h axis (Nat.le_refl _) (show across ≤ c.sz axis.flip by
    dsimp [across]
    omega)
  have rp := rect_size_pos h hr axis
  have re := rect_end_le h hr axis
  have heq := axis_unique h axis hq hr (rectEnd axis q.2) across
    ⟨by have := rect_size_pos h hq axis; omega, Nat.le_refl _⟩
    ⟨Nat.le_refl _, Nat.le_of_lt hcross⟩ ⟨by omega, by omega⟩ rb
  cases heq
  omega

private theorem window_size_pos {c : Cell} (h : WF c) : 0 < c.sx ∧ 0 < c.sy := by
  obtain ⟨q, hq, _⟩ := closed_cover h (x := 0) (y := 0) (Nat.zero_le _) (Nat.zero_le _)
  have ⟨hw, hh⟩ := panes_pos c h 0 0 q hq
  have ⟨hx, hy⟩ := pane_inside h hq
  omega

inductive PositionWord where
  | top
  | bottom
  | left
  | right
  | corner (right bottom : Bool)
deriving DecidableEq, Repr

def PositionWord.bytes : PositionWord → Bytes
  | .top => asciiBytes "top"
  | .bottom => asciiBytes "bottom"
  | .left => asciiBytes "left"
  | .right => asciiBytes "right"
  | .corner false false => asciiBytes "top-left"
  | .corner true false => asciiBytes "top-right"
  | .corner false true => asciiBytes "bottom-left"
  | .corner true true => asciiBytes "bottom-right"

def PositionWord.point (c : Cell) : PositionWord → Nat × Nat
  | .top => (c.sx / 2, 0)
  | .bottom => (c.sx / 2, c.sy - 1)
  | .left => (0, c.sy / 2)
  | .right => (c.sx - 1, c.sy / 2)
  | .corner atRight atBottom => (if atRight then c.sx - 1 else 0, if atBottom then c.sy - 1 else 0)

private theorem position_at (c : Cell) (f : WindowFields) (word : PositionWord)
    (hx : 0 < c.sx) (hy : 0 < c.sy) :
    position (windowOf c f) word.bytes =
      (activeAt (windowOf c f) (word.point c).1 (word.point c).2).map Pane.id := by
  have hx' : (↑(c.sx - 1) : Int) = (c.sx : Int) - 1 := by omega
  have hy' : (↑(c.sy - 1) : Int) = (c.sy : Int) - 1 := by omega
  cases word with
  | corner right bottom =>
    cases right <;> cases bottom <;> simp [PositionWord.point]
    all_goals try rw [hx']
    all_goals try rw [hy']
    all_goals rfl
  | _ =>
    dsimp only [PositionWord.point]
    all_goals try rw [hx']
    all_goals try rw [hy']
    all_goals rfl

private theorem find_id {ps : List Pane} (h : (ps.map Pane.id).Nodup)
    {p : Pane} (hp : p ∈ ps) : ps.find? (fun q => q.id == p.id) = some p := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | ht
    · simp
    · have ⟨hn, hd⟩ := List.nodup_cons.mp h
      have he : q.id ≠ p.id := fun eq => hn (eq ▸ List.mem_map_of_mem ht)
      simp [he, ih hd ht]

private theorem pane_ids (c : Cell) (f : WindowFields) :
    (windowOf c f).panes.map Pane.id = c.paneIds := by
  simp [windowOf, Cell.paneIds, List.map_map, Function.comp_def, paneOf]

private theorem filterMap_id {α : Type} (ps : List α) (f : α → Option α)
    (h : ∀ p ∈ ps, f p = some p) : ps.filterMap f = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [h p (by simp), ih (fun q hq => h q (by simp [hq]))]

private theorem zIndex_panes (c : Cell) (f : WindowFields) (h : c.paneIds.Nodup) :
    (windowOf c f).zIndex.filterMap (Geometry.paneById (windowOf c f)) = (windowOf c f).panes := by
  let w := windowOf c f
  have hz : w.zIndex = w.panes.map Pane.id := (pane_ids c f).symm
  have hn : (w.panes.map Pane.id).Nodup := by simpa only [w, pane_ids] using h
  change w.zIndex.filterMap (Geometry.paneById w) = w.panes
  rw [hz, List.filterMap_map]
  exact filterMap_id _ _ (fun p hp => find_id hn hp)

private theorem no_floating_hit (c : Cell) (f : WindowFields) (x y : Int) :
    ((windowOf c f).zIndex.filterMap (Geometry.paneById (windowOf c f))).find?
      (fun p => p.floating && contains .off x y p) = none := by
  apply List.find?_eq_none.mpr
  intro p hp
  obtain ⟨_, _, hfound⟩ := List.mem_filterMap.mp hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfound)
  simp [paneOf]

private theorem active_at_z (c : Cell) (f : WindowFields) (x y : Int) :
    activeAt (windowOf c f) x y =
      ((windowOf c f).zIndex.filterMap (Geometry.paneById (windowOf c f))).find? (contains .off x y) := by
  simp only [activeAt, show (windowOf c f).modal = none from rfl,
    no_floating_hit c f x y, show (windowOf c f).status = .off from rfl]
  rfl

private theorem active_at_panes (c : Cell) (f : WindowFields) (h : c.paneIds.Nodup) (x y : Int) :
    activeAt (windowOf c f) x y = (windowOf c f).panes.find? (contains .off x y) := by
  rw [active_at_z, zIndex_panes c f h]

private theorem contains_iff {c : Cell} (h : WF c) (hb : PositionBounds c) (f : WindowFields)
    {q : Nat × Tmuxspec.Rect} (hq : q ∈ c.panes 0 0) {x y : Nat} (hx : x ≤ c.sx) (hy : y ≤ c.sy) :
    contains .off x y (paneOf f q) = true ↔ closedHas q.2 x y := by
  have ⟨hw, hh⟩ := pane_inside h hq
  obtain ⟨bw, bh⟩ := hb
  have bound (n : Nat) (hn : n < 4294967296) : (n : Int) % 4294967296 = n :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp [contains, unsignedLE, paneOf, closedHas, bound x (by omega), bound y (by omega),
    ← Int.natCast_add, bound (q.2.x + q.2.w) (by omega), bound (q.2.y + q.2.h) (by omega), and_assoc]

private theorem position_closed {c : Cell} (h : WF c) (hb : PositionBounds c)
    (hn : c.paneIds.Nodup) (f : WindowFields) (word : PositionWord) {q : Nat × Tmuxspec.Rect}
    (hq : q ∈ c.panes 0 0) (hit : closedHas q.2 (word.point c).1 (word.point c).2) :
    position (windowOf c f) word.bytes = some q.1 := by
  let x := (word.point c).1
  let y := (word.point c).2
  have ⟨sx, sy⟩ := window_size_pos h
  have ⟨wx, wy⟩ := pane_inside h hq
  have hx : x ≤ c.sx := by
    change closedHas q.2 x y at hit
    unfold closedHas at hit
    omega
  have hy : y ≤ c.sy := by
    unfold closedHas at hit
    change y ≤ c.sy
    omega
  rw [position_at c f word sx sy, active_at_panes c f hn]
  have hitSome : ∃ p, (windowOf c f).panes.find? (contains .off x y) = some p := by
    cases he : (windowOf c f).panes.find? (contains .off x y) with
    | some p => exact ⟨p, rfl⟩
    | none =>
      have mem : paneOf f q ∈ (windowOf c f).panes := List.mem_map_of_mem hq
      have yes := (contains_iff h hb f hq hx hy).mpr hit
      have no := List.find?_eq_none.mp he _ mem
      simp [yes] at no
  obtain ⟨p, hp⟩ := hitSome
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
  have rHit := (contains_iff h hb f hr hx hy).mp (List.find?_some hp)
  have eq := closed_unique h hq hr hit rHit
  change ((windowOf c f).panes.find? (contains .off x y)).map Pane.id = _
  rw [hp, ← eq]
  rfl

def CornerResult (c : Cell) (f : WindowFields) (right bottom : Bool) : Prop :=
  let word := PositionWord.corner right bottom
  let point := word.point c
  ∃ q ∈ c.panes 0 0, q.2.has point = true ∧
    (∀ r ∈ c.panes 0 0, r.2.has point = true → r = q) ∧
    position (windowOf c f) word.bytes = some q.1

theorem position_corner {c : Cell} (h : WF c) (hb : PositionBounds c)
    (hn : c.paneIds.Nodup) (f : WindowFields) (right bottom : Bool) :
    CornerResult c f right bottom := by
  let word := PositionWord.corner right bottom
  let point := word.point c
  have hx : point.1 ≤ c.sx := by cases right <;> simp [point, word, PositionWord.point]
  have hy : point.2 ≤ c.sy := by cases bottom <;> simp [point, word, PositionWord.point]
  obtain ⟨q, hq, hit⟩ := closed_cover h hx hy
  have ⟨hw, hh⟩ := panes_pos c h 0 0 q hq
  have gx := rect_end_gap h hq .lr
  have gy := rect_end_gap h hq .tb
  simp only [rectEnd, Cell.sz, pick] at gx gy
  have hpoint : q.2.has point = true := by
    unfold closedHas at hit
    rw [rect_has_true]
    cases right <;> cases bottom <;>
      simp [point, word, PositionWord.point] at hit ⊢ <;> omega
  refine ⟨q, hq, hpoint, ?_, position_closed h hb hn f word hq hit⟩
  intro r hr hhr
  change r.2.has point = true at hhr
  rw [rect_has_true] at hhr
  exact closed_unique h hr hq (show closedHas r.2 point.1 point.2 by unfold closedHas; omega) hit

theorem position_some {c : Cell} (h : WF c) (hb : PositionBounds c)
    (hn : c.paneIds.Nodup) (f : WindowFields) (word : PositionWord) :
    ∃ id, position (windowOf c f) word.bytes = some id := by
  have midX : c.sx / 2 ≤ c.sx := by omega
  have midY : c.sy / 2 ≤ c.sy := by omega
  have bound : (word.point c).1 ≤ c.sx ∧ (word.point c).2 ≤ c.sy := by
    cases word with
    | corner right bottom => cases right <;> cases bottom <;> simp [PositionWord.point]
    | _ => simp [PositionWord.point, midX, midY]
  obtain ⟨q, hq, hit⟩ := closed_cover h bound.1 bound.2
  exact ⟨q.1, position_closed h hb hn f word hq hit⟩

private theorem first_pane {c : Cell} (h : WF c) (x y : Nat) :
    ∃ id w height tail, c.panes x y = (id, ⟨x, y, w, height⟩) :: tail := by
  induction c using Cell.induct generalizing x y with
  | hp id w height => exact ⟨id, w, height, [], rfl⟩
  | hn d w height cs ih =>
    obtain ⟨hn, hfit, _⟩ := wf_node_iff.mp h
    cases cs with
    | nil => simp at hn
    | cons q qs =>
      obtain ⟨id, w', height', tail, eq⟩ := ih q (by simp) (hfit q (by simp)).1 x y
      refine ⟨id, w', height', tail ++ panesList d (stepX d x q) (stepY d y q) qs, ?_⟩
      rw [panes, panesList, eq]
      rfl

theorem position_top_left {c : Cell} (h : WF c) (f : WindowFields) :
    CornerResult c f false false := by
  obtain ⟨id, w, height, tail, first⟩ := first_pane h 0 0
  let q : Nat × Tmuxspec.Rect := (id, ⟨0, 0, w, height⟩)
  have hq : q ∈ c.panes 0 0 := by rw [first]; exact List.Mem.head _
  have ⟨hw, hh⟩ := panes_pos c h 0 0 q hq
  have hp : q.2.has (0, 0) = true := by
    rw [rect_has_true]
    simp [q] at hw hh ⊢
    omega
  refine ⟨q, hq, hp, ?_, ?_⟩
  · intro r hr hit
    change r.2.has (0, 0) = true at hit
    rw [rect_has_true] at hit
    have atOrigin : closedHas r.2 0 0 := by unfold closedHas; omega
    exact closed_unique h hr hq atOrigin (by simp [q, closedHas])
  · let word := PositionWord.corner false false
    change position (windowOf c f) word.bytes = some id
    have ⟨hx, hy⟩ := window_size_pos h
    rw [position_at c f word hx hy]
    change (activeAt (windowOf c f) 0 0).map Pane.id = some id
    rw [active_at_z]
    have order : (windowOf c f).zIndex = id :: tail.map Prod.fst := by
      simp [windowOf, Cell.paneOrder, first]
    have lookup : Geometry.paneById (windowOf c f) id = some (paneOf f q) := by
      simp [Geometry.paneById, windowOf, first, q, paneOf]
    have containsOrigin : contains .off 0 0 (paneOf f q) = true := by
      simp [contains, paneOf, unsignedLE, q, Int.emod_nonneg]
    simp [order, lookup, containsOrigin]
    rfl

private def oversized : Cell := .pane 0 4294967296 4294967296

theorem position_overflow_counterexample :
    WF oversized ∧ oversized.paneIds.Nodup ∧
      ([.top, .bottom, .left, .right, .corner true false, .corner false true, .corner true true] :
        List PositionWord).map (fun word => position (windowOf oversized {}) word.bytes) =
          [none, none, none, none, none, none, none] := by decide

private def duplicateIds : Cell := .node .lr 3 1 [.pane 0 1 1, .pane 0 1 1]

theorem duplicate_id_counterexample :
    WF duplicateIds ∧
      position (windowOf duplicateIds {}) (PositionWord.corner true false).bytes = none ∧
      neighbor (windowOf duplicateIds {}) 0 .right = none := by decide

def directionAxis : Direction → Dir
  | .left | .right => .lr
  | .up | .down => .tb

private def towardEnd : Direction → Bool
  | .up | .left => false
  | .down | .right => true

def NeighborEdges (c : Cell) (source target : Tmuxspec.Rect) (d : Direction) : Prop :=
  let axis := directionAxis d
  let extent := c.sz axis
  let across := axis.flip
  (if towardEnd d then
    (rectEnd axis source + 2 ≤ extent ∧ rectStart axis target = rectEnd axis source + 1) ∨
      (rectEnd axis source = extent ∧ rectStart axis target = 0)
   else
    (0 < rectStart axis source ∧ rectEnd axis target + 1 = rectStart axis source) ∨
      (rectStart axis source = 0 ∧ rectEnd axis target = extent)) ∧
    rectStart across target ≤ rectEnd across source ∧ rectStart across source < rectEnd across target

private theorem cross_matches {lo hi start last : Int} (hs : lo ≤ hi) (ht : start ≤ last) :
    crossMatches lo hi start last = true ↔ start ≤ hi ∧ lo ≤ last := by
  simp [crossMatches]
  omega

private theorem adjacent_iff {c : Cell} (h : WF c) (f : WindowFields)
    {q r : Nat × Tmuxspec.Rect} (hq : q ∈ c.panes 0 0) (hr : r ∈ c.panes 0 0)
    (d : Direction) :
    adjacent (windowOf c f) (paneOf f q) d (paneOf f r) = true ↔ NeighborEdges c q.2 r.2 d := by
  have ⟨qw, qh⟩ := panes_pos c h 0 0 q hq
  have ⟨rw, rh⟩ := panes_pos c h 0 0 r hr
  have gx := rect_end_gap h hq .lr
  have gy := rect_end_gap h hq .tb
  simp only [rectEnd, Cell.sz, pick] at gx gy
  have crossX := cross_matches (lo := (q.2.x : Int)) (hi := (q.2.x : Int) + q.2.w)
    (start := (r.2.x : Int)) (last := (r.2.x : Int) + r.2.w - 1) (by omega) (by omega)
  have crossY := cross_matches (lo := (q.2.y : Int)) (hi := (q.2.y : Int) + q.2.h)
    (start := (r.2.y : Int)) (last := (r.2.y : Int) + r.2.h - 1) (by omega) (by omega)
  cases d <;>
    simp [adjacent, windowOf, paneOf, NeighborEdges, directionAxis, towardEnd, Dir.flip,
      Cell.sz, pick, rectStart, rectEnd, crossX, crossY]
  all_goals
    first
    | split <;> omega
    | by_cases wrap : (c.sx : Int) ≤ (q.2.x : Int) + q.2.w + 1 <;> simp [wrap] <;> omega

private theorem chosen_mem {ps : List Pane} {p : Pane} (h : chooseBest ps = some p) :
    p ∈ ps := by
  have fold_mem (best : Pane) (rest : List Pane) : rest.foldl preferActive best ∈ best :: rest := by
    induction rest generalizing best with
    | nil => simp
    | cons q qs ih =>
      simp only [List.foldl_cons, preferActive]
      split
      · exact List.mem_cons_of_mem _ (ih q)
      · rcases List.mem_cons.mp (ih best) with eq | hm
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
  cases ps with
  | nil => cases h
  | cons q qs => exact (Option.some.inj h) ▸ fold_mem q qs

private theorem neighbor_at (c : Cell) (f : WindowFields) (hn : c.paneIds.Nodup)
    {q : Nat × Tmuxspec.Rect} (hq : q ∈ c.panes 0 0) (d : Direction) :
    neighbor (windowOf c f) q.1 d = (chooseBest ((windowOf c f).panes.filter fun p =>
      p.id != q.1 && adjacent (windowOf c f) (paneOf f q) d p)).map Pane.id := by
  have hp : paneOf f q ∈ (windowOf c f).panes := List.mem_map_of_mem hq
  have hfind : Geometry.paneById (windowOf c f) q.1 = some (paneOf f q) :=
    find_id (by simpa only [pane_ids] using hn) hp
  unfold neighbor
  rw [hfind]
  rfl

theorem neighbor_adjacent {c : Cell} (h : WF c) (hn : c.paneIds.Nodup) (f : WindowFields)
    {q : Nat × Tmuxspec.Rect} (hq : q ∈ c.panes 0 0) (d : Direction) {id : Nat}
    (hit : neighbor (windowOf c f) q.1 d = some id) :
    ∃ r ∈ c.panes 0 0, r.1 = id ∧ r.1 ≠ q.1 ∧ NeighborEdges c q.2 r.2 d := by
  rw [neighbor_at c f hn hq d] at hit
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨hm, ha⟩ := List.mem_filter.mp (chosen_mem hp)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  simp only [paneOf, Bool.and_eq_true, bne_iff_ne] at ha
  exact ⟨r, hr, he, ha.1, (adjacent_iff h f hq hr d).mp ha.2⟩

private theorem neighbor_of_edges {c : Cell} (h : WF c) (hn : c.paneIds.Nodup) (f : WindowFields)
    {q r : Nat × Tmuxspec.Rect} (hq : q ∈ c.panes 0 0) (hr : r ∈ c.panes 0 0)
    (d : Direction) (hd : r.1 ≠ q.1) (he : NeighborEdges c q.2 r.2 d) :
    ∃ id, neighbor (windowOf c f) q.1 d = some id := by
  rw [neighbor_at c f hn hq d]
  let candidates := (windowOf c f).panes.filter fun p =>
    p.id != q.1 && adjacent (windowOf c f) (paneOf f q) d p
  have ha := (adjacent_iff h f hq hr d).mpr he
  have hd' : (paneOf f r).id ≠ q.1 := hd
  have hm : paneOf f r ∈ candidates := List.mem_filter.mpr
    ⟨List.mem_map_of_mem hr, by simpa only [ha, Bool.and_true, bne_iff_ne] using hd'⟩
  change ∃ id, (chooseBest candidates).map Pane.id = some id
  cases hc : candidates with
  | nil => simp [hc] at hm
  | cons p ps => exact ⟨_, rfl⟩

private theorem id_eq_of_mem {qs : List (Nat × Tmuxspec.Rect)} (hn : (qs.map Prod.fst).Nodup)
    {q r : Nat × Tmuxspec.Rect} (hq : q ∈ qs) (hr : r ∈ qs) (he : q.1 = r.1) : q = r := by
  induction qs with
  | nil => cases hq
  | cons p ps ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hq with eq | hqt
    · subst q
      rcases List.mem_cons.mp hr with eq | hrt
      · exact eq.symm
      · exact (hn (he ▸ List.mem_map_of_mem hrt)).elim
    · rcases List.mem_cons.mp hr with eq | hrt
      · subst r
        exact (hn (he ▸ List.mem_map_of_mem hqt)).elim
      · exact ih ht hqt hrt

private theorem edges_of_not_spanning {c : Cell} (h : WF c) {q : Nat × Tmuxspec.Rect}
    (hq : q ∈ c.panes 0 0) (d : Direction)
    (hn : let axis := directionAxis d; rectStart axis q.2 ≠ 0 ∨ rectEnd axis q.2 ≠ c.sz axis) :
    ∃ r ∈ c.panes 0 0, r ≠ q ∧ NeighborEdges c q.2 r.2 d := by
  let axis := directionAxis d
  let across := axis.flip
  let sample := rectStart across q.2 + 1
  have qc : rectStart across q.2 ≤ sample ∧ sample ≤ rectEnd across q.2 := by
    have := rect_size_pos h hq across
    dsimp [sample]
    omega
  have sampleInside : sample ≤ c.sz across := Nat.le_trans qc.2 (rect_end_le h hq across)
  have qpos := rect_size_pos h hq axis
  have qend := rect_end_le h hq axis
  have qgap := rect_end_gap h hq axis
  change rectStart axis q.2 ≠ 0 ∨ rectEnd axis q.2 ≠ c.sz axis at hn
  have cross (r : Nat × Tmuxspec.Rect)
      (rb : rectStart across r.2 ≤ sample ∧ sample ≤ rectEnd across r.2) :
      rectStart across r.2 ≤ rectEnd across q.2 ∧ rectStart across q.2 < rectEnd across r.2 := by
    dsimp [sample] at rb
    omega
  by_cases fwd : towardEnd d = true
  · by_cases wrap : rectEnd axis q.2 = c.sz axis
    · obtain ⟨r, hr, ra, rb⟩ := axis_cover h axis (Nat.zero_le _) sampleInside
      have rs : rectStart axis r.2 = 0 := by omega
      refine ⟨r, hr, ?_, ?_⟩
      · intro eq
        rw [eq] at rs
        exact hn.elim (fun no => no rs) (fun no => no wrap)
      · simp only [NeighborEdges, fwd, ite_true]
        exact ⟨Or.inr ⟨wrap, rs⟩, cross r rb⟩
    · have room : rectEnd axis q.2 + 2 ≤ c.sz axis := by omega
      obtain ⟨r, hr, ra, rb⟩ := axis_cover h axis
        (show rectEnd axis q.2 + 1 ≤ c.sz axis by omega) sampleInside
      have diff : r ≠ q := by
        intro eq
        rw [eq] at ra
        omega
      have rs : rectStart axis r.2 = rectEnd axis q.2 + 1 := by
        by_cases close : rectStart axis r.2 ≤ rectEnd axis q.2
        · exact (diff (axis_unique h axis hr hq (rectEnd axis q.2) sample
            ⟨close, by omega⟩ rb ⟨by omega, Nat.le_refl _⟩ qc)).elim
        · omega
      refine ⟨r, hr, diff, ?_⟩
      simp only [NeighborEdges, fwd, ite_true]
      exact ⟨Or.inl ⟨room, rs⟩, cross r rb⟩
  · have rev : towardEnd d = false := Bool.eq_false_iff.mpr fwd
    by_cases wrap : rectStart axis q.2 = 0
    · obtain ⟨r, hr, ra, rb⟩ := axis_cover h axis (Nat.le_refl (c.sz axis)) sampleInside
      have re : rectEnd axis r.2 = c.sz axis := by
        have := rect_end_le h hr axis
        omega
      refine ⟨r, hr, ?_, ?_⟩
      · intro eq
        rw [eq] at re
        exact hn.elim (fun no => no wrap) (fun no => no re)
      · simp only [NeighborEdges, rev, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inr ⟨wrap, re⟩, cross r rb⟩
    · obtain ⟨r, hr, ra, rb⟩ := axis_cover h axis
        (show rectStart axis q.2 - 1 ≤ c.sz axis by omega) sampleInside
      have diff : r ≠ q := by
        intro eq
        rw [eq] at ra
        omega
      have re : rectEnd axis r.2 + 1 = rectStart axis q.2 := by
        by_cases close : rectStart axis q.2 ≤ rectEnd axis r.2
        · exact (diff (axis_unique h axis hr hq (rectStart axis q.2) sample
            ⟨by omega, close⟩ rb ⟨Nat.le_refl _, by omega⟩ qc)).elim
        · omega
      refine ⟨r, hr, diff, ?_⟩
      simp only [NeighborEdges, rev, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Or.inl ⟨Nat.pos_of_ne_zero wrap, re⟩, cross r rb⟩

theorem neighbor_some {c : Cell} (h : WF c) (hn : c.paneIds.Nodup) (f : WindowFields)
    {q : Nat × Tmuxspec.Rect} (hq : q ∈ c.panes 0 0) (d : Direction) :
    (∃ id, neighbor (windowOf c f) q.1 d = some id) ↔
      let axis := directionAxis d
      rectStart axis q.2 ≠ 0 ∨ rectEnd axis q.2 ≠ c.sz axis := by
  let axis := directionAxis d
  constructor
  · rintro ⟨id, hit⟩
    obtain ⟨r, hr, _, different, edges⟩ := neighbor_adjacent h hn f hq d hit
    change rectStart axis q.2 ≠ 0 ∨ rectEnd axis q.2 ≠ c.sz axis
    by_cases hs : rectStart axis q.2 = 0
    · right
      intro he
      obtain ⟨_, cross⟩ := edges
      let sample := max (rectStart axis.flip q.2) (rectStart axis.flip r.2)
      have rAlong := rect_size_pos h hr axis
      have rBound := rect_end_le h hr axis
      have qCross := rect_size_pos h hq axis.flip
      have rCross := rect_size_pos h hr axis.flip
      change rectStart axis.flip r.2 ≤ rectEnd axis.flip q.2 ∧
        rectStart axis.flip q.2 < rectEnd axis.flip r.2 at cross
      have same := axis_unique h axis hr hq (rectStart axis r.2) sample
        ⟨Nat.le_refl _, by omega⟩ (by dsimp [sample]; omega)
        ⟨by omega, by omega⟩ (by dsimp [sample]; omega)
      exact different (congrArg Prod.fst same)
    · exact Or.inl hs
  · intro part
    obtain ⟨r, hr, diff, edges⟩ := edges_of_not_spanning h hq d part
    exact neighbor_of_edges h hn f hq hr d (fun eq => diff (id_eq_of_mem hn hr hq eq)) edges

private def column : Cell := .node .tb 1 3 [.pane 0 1 1, .pane 1 1 1]

theorem neighbor_column_counterexample :
    WF column ∧ column.paneIds.Nodup ∧
      neighbor (windowOf column {}) 0 .left = none ∧
      neighbor (windowOf column {}) 0 .right = none := by decide

private def staggered : Cell :=
  .node .lr 3 4 [.node .tb 1 4 [.pane 0 1 2, .pane 1 1 1],
    .node .tb 1 4 [.pane 2 1 1, .pane 3 1 2]]

theorem neighbor_edge_overlap_counterexample :
    WF staggered ∧ staggered.paneIds.Nodup ∧
      (0, (⟨0, 0, 1, 2⟩ : Tmuxspec.Rect)) ∈ staggered.panes 0 0 ∧
      (3, (⟨2, 2, 1, 2⟩ : Tmuxspec.Rect)) ∈ staggered.panes 0 0 ∧
      neighbor (windowOf staggered { activePoint := fun id => id }) 0 .right = some 3 :=
  by decide

theorem run_position (sx sy : Nat) (hx : 1 ≤ sx) (hy : 1 ≤ sy) (cmds : List Cmd)
    (safe : (∀ cmd ∈ cmds, cmd.mayBreakTiling = false) ∨ (Layout.init sx sy).RunSafe cmds)
    (f : WindowFields) :
    let c := ((Layout.init sx sy).run cmds).root
    PositionBounds c →
      (∀ right bottom, CornerResult c f right bottom) ∧
        ∀ word : PositionWord, ∃ id, position (windowOf c f) word.bytes = some id := by
  intro c bounds
  have hw : WF c := safe.elim
    (fun h => Layout.run_wf cmds _ h (Layout.init_wf hx hy))
    (fun h => Layout.run_wf_of_safe _ cmds (Layout.init_wf hx hy) h)
  have hn : c.paneIds.Nodup := (run_ids_distinct sx sy cmds).1
  exact ⟨position_corner hw bounds hn f, position_some hw bounds hn f⟩

end Tmuxspec.Find
