import Tmuxspec.Layout.FloatingThm
import Tmuxspec.Layout.OpsWf
import Tmuxspec.Layout.Shape
import Tmuxspec.Layout.StrThm
import Tmuxspec.Layout.IdsFacts

namespace Tmuxspec.Floating

set_option maxHeartbeats 3000000

def Tree.TiledPos (t : Tree) : Prop :=
  ∀ p ∈ t.leaves, p.2.2 = false → 1 ≤ p.2.1.w ∧ 1 ≤ p.2.1.h

theorem pick_dim_eq {r : Rect} {sx sy : Nat} {d : Dir}
    (h1 : dimension r d = pick d sx sy) (h2 : dimension r d.flip = pick d.flip sx sy) :
    r.w = sx ∧ r.h = sy := by
  cases d <;> simp [dimension, pick, Dir.flip] at h1 h2 ⊢
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

theorem dimension_withSize_same (r : Rect) (d : Dir) (n : Nat) :
    dimension (withSize r d n) d = n := by
  cases d <;> rfl

theorem dimension_withSize_flip (r : Rect) (d : Dir) (n : Nat) :
    dimension (withSize r d n) d.flip = dimension r d.flip := by
  cases d <;> rfl

theorem withSize_dimension_eq (r : Rect) (d : Dir) (a b : Nat) :
    dimension (withSize (withSize r d a) d.flip b) d = a ∧
      dimension (withSize (withSize r d a) d.flip b) d.flip = b := by
  cases d <;> simp [dimension, withSize, pick, Dir.flip]

theorem foldl_treeSpan_shift (d : Dir) (init : Nat) (cs : List Tree) :
    cs.foldl (fun acc c => acc + dimension c.geometry d + 1) init =
      init + cs.foldl (fun acc c => acc + dimension c.geometry d + 1) 0 := by
  induction cs generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih (init + dimension c.geometry d + 1), ih (0 + dimension c.geometry d + 1)]
    omega

theorem foldl_treeSpan_cons (d : Dir) (c : Tree) (cs : List Tree) :
    (c :: cs).foldl (fun acc x => acc + dimension x.geometry d + 1) 0 =
      dimension c.geometry d + 1 + cs.foldl (fun acc x => acc + dimension x.geometry d + 1) 0 := by
  rw [List.foldl_cons, foldl_treeSpan_shift]
  omega

theorem foldl_treeSpan_append (d : Dir) (xs ys : List Tree) :
    (xs ++ ys).foldl (fun acc x => acc + dimension x.geometry d + 1) 0 =
      xs.foldl (fun acc x => acc + dimension x.geometry d + 1) 0 +
        ys.foldl (fun acc x => acc + dimension x.geometry d + 1) 0 := by
  rw [List.foldl_append, foldl_treeSpan_shift]

theorem childrenGeometryFits_iff (cs : List Tree) (axis : Dir) (cross : Nat) :
    Tree.childrenGeometryFits cs axis cross = true ↔
      ∀ c ∈ cs, c.tiled = true → dimension c.geometry axis.flip = cross ∧ c.geometryFits = true := by
  induction cs with
  | nil => simp [Tree.childrenGeometryFits]
  | cons c cs ih =>
    simp only [Tree.childrenGeometryFits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      intro ht
      cases h1 with
      | inl h => simp [ht] at h
      | inr h => exact h
    · intro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      cases ht : c.tiled
      · exact .inl rfl
      · exact .inr (h1 ht)

theorem tilesList_empty_iff (cs : List Tree) :
    Tree.tilesList cs = [] ↔ cs.filter Tree.tiled = [] := by
  induction cs with
  | nil => simp [Tree.tilesList]
  | cons c cs ih =>
    simp only [Tree.tilesList, List.filter_cons]
    cases hc : c.tiles <;> simp [Tree.tiled, hc, ih]

theorem tilesList_length (cs : List Tree) :
    (Tree.tilesList cs).length = (cs.filter Tree.tiled).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Tree.tilesList, List.filter_cons]
    cases hc : c.tiles <;> simp [Tree.tiled, hc, ih]

theorem tilesList_mem_iff {cs : List Tree} {cell : Cell} :
    cell ∈ Tree.tilesList cs ↔ ∃ c ∈ cs, c.tiles = some cell := by
  induction cs with
  | nil => simp [Tree.tilesList]
  | cons c cs ih =>
    simp only [Tree.tilesList, List.mem_append, Option.mem_toList, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨t, ht, eq⟩)
      · exact ⟨c, .inl rfl, h⟩
      · exact ⟨t, .inr ht, eq⟩
    · rintro ⟨t, rfl | ht, eq⟩
      · exact .inl eq
      · exact .inr ⟨t, ht, eq⟩

theorem tilesList_singleton_iff {cs : List Tree} {cell : Cell} :
    Tree.tilesList cs = [cell] ↔
      ∃ t, cs.filter Tree.tiled = [t] ∧ t.tiles = some cell := by
  induction cs with
  | nil => simp [Tree.tilesList]
  | cons c cs ih =>
    simp only [Tree.tilesList, List.filter_cons]
    cases hc : c.tiles with
    | none => simpa [Tree.tiled, hc] using ih
    | some c0 =>
      simp only [Tree.tiled, hc, Option.toList_some, List.singleton_append, Option.isSome_some,
        ite_true, List.cons.injEq]
      constructor
      · intro ⟨eq, empty⟩
        subst c0
        exact ⟨c, ⟨rfl, (tilesList_empty_iff cs).mp empty⟩, hc⟩
      · intro ⟨t, ⟨eq, nil⟩, ht⟩
        subst t
        rw [hc] at ht
        exact ⟨Option.some.inj ht, (tilesList_empty_iff cs).mpr nil⟩

theorem tilesList_span_eq {cs : List Tree} {d : Dir}
    (dims : ∀ c ∈ cs, ∀ cell, c.tiles = some cell → c.geometry.w = cell.sx ∧ c.geometry.h = cell.sy) :
    span d (Tree.tilesList cs) =
      (cs.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Tree.tilesList, List.filter_cons]
    cases hc : c.tiles with
    | none =>
      simpa [Tree.tiled, hc] using ih (fun x hx => dims x (List.mem_cons_of_mem _ hx))
    | some cell =>
      simp only [Tree.tiled, hc, Option.toList_some, List.singleton_append, Option.isSome_some,
        ite_true, span, foldl_treeSpan_cons]
      have ⟨hw, hh⟩ := dims c (by simp) cell hc
      have hsz : cell.sz d = dimension c.geometry d := by
        cases d <;> simp [Cell.sz, dimension, pick, hw, hh]
      rw [hsz, ih (fun x hx => dims x (List.mem_cons_of_mem _ hx))]

theorem leavesList_mem_of_mem {cs : List Tree} {x : Tree} {p : Nat × Rect × Bool}
    (hx : x ∈ cs) (hp : p ∈ x.leaves) : p ∈ Tree.leavesList cs := by
  induction cs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [Tree.leavesList, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact .inl hp
    · exact .inr (ih hmem)

mutual
theorem Tree.geometryFits_dims_wf (t : Tree) (fits : t.geometryFits = true)
    (pos : t.TiledPos) :
    ∀ c, t.tiles = some c → WF c ∧ t.geometry.w = c.sx ∧ t.geometry.h = c.sy := by
  cases t with
  | pane id r floating =>
    intro c hc
    cases floating
    · simp only [tiles, Bool.false_eq_true, ite_false, Option.some.injEq] at hc
      subst c
      have ⟨hw, hh⟩ := pos (id, r, false) (by simp [leaves]) rfl
      exact ⟨WF.pane hw hh, rfl, rfl⟩
    · simp [tiles] at hc
  | node d r cs =>
    intro c hc
    simp only [tiles] at hc
    simp only [geometryFits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at fits
    have posKids : ∀ x ∈ cs, x.TiledPos := fun x hx p hp =>
      pos p (leavesList_mem_of_mem hx hp)
    cases hts : tilesList cs with
    | nil => simp [hts] at hc
    | cons c1 tail =>
      have nonEmpty : (cs.filter Tree.tiled).isEmpty = false := by
        cases hf : cs.filter Tree.tiled with
        | nil =>
          have := (tilesList_empty_iff cs).mpr hf
          rw [hts] at this
          contradiction
        | cons _ _ => rfl
      have hfit := fits.resolve_left (by simp [nonEmpty])
      have hkids := (childrenGeometryFits_iff cs d (dimension r d.flip)).mp hfit.2
      have kidSpecs : ∀ x ∈ cs, ∀ cell, x.tiles = some cell →
          WF cell ∧ x.geometry.w = cell.sx ∧ x.geometry.h = cell.sy :=
        fun x hx cell hxt =>
          geometryFits_dims_wf_list cs x hx (hkids x hx (by simp [Tree.tiled, hxt])).2
            (posKids x hx) cell hxt
      cases tail with
      | nil =>
        simp only [hts, Option.some.injEq] at hc
        subst c
        obtain ⟨t1, hfilt, ht1⟩ := tilesList_singleton_iff.mp hts
        have ht1Mem : t1 ∈ cs := (List.mem_filter.mp (by rw [hfilt]; simp)).1
        have ⟨hwf, hw, hh⟩ := kidSpecs t1 ht1Mem c1 ht1
        have hcross : dimension t1.geometry d.flip = dimension r d.flip :=
          (hkids t1 ht1Mem (by simp [Tree.tiled, ht1])).1
        have hmain : dimension t1.geometry d = dimension r d := by
          have hsum := hfit.1
          rw [hfilt] at hsum
          simp only [List.foldl_cons, List.foldl_nil] at hsum
          omega
        have hdim1 : dimension r d = pick d c1.sx c1.sy := by
          rw [← hmain]; cases d <;> simp [dimension, pick, hw, hh]
        have hdim2 : dimension r d.flip = pick d.flip c1.sx c1.sy := by
          rw [← hcross]; cases d <;> simp [dimension, pick, Dir.flip, hw, hh]
        have ⟨rwEq, rhEq⟩ := pick_dim_eq hdim1 hdim2
        exact ⟨hwf, rwEq, rhEq⟩
      | cons c2 rest =>
        simp only [hts, Option.some.injEq] at hc
        subst c
        have hspan := tilesList_span_eq (d := d) (fun x hx cell hxt => (kidSpecs x hx cell hxt).2)
        rw [hts] at hspan
        have hsum := hfit.1
        rw [← hspan] at hsum
        have hposSpan : 1 ≤ span d (c1 :: c2 :: rest) := by
          simp only [span]
          omega
        refine ⟨WF.node (by simp) ?_ ?_ ?_, rfl, rfl⟩
        · intro cell hcell
          obtain ⟨x, hx, hxt⟩ := tilesList_mem_iff.mp (hts ▸ hcell)
          exact (kidSpecs x hx cell hxt).1
        · intro cell hcell
          obtain ⟨x, hx, hxt⟩ := tilesList_mem_iff.mp (hts ▸ hcell)
          have ⟨_, hw, hh⟩ := kidSpecs x hx cell hxt
          have hcross := (hkids x hx (by simp [Tree.tiled, hxt])).1
          cases d <;> simp [Cell.sz, dimension, pick, Dir.flip, hw, hh] at hcross ⊢ <;> exact hcross
        · have : span d (c1 :: c2 :: rest) = dimension r d + 1 := by omega
          simpa [dimension, pick] using this
theorem Tree.geometryFits_dims_wf_list (cs : List Tree) (x : Tree) (hx : x ∈ cs)
    (fits : x.geometryFits = true) (pos : x.TiledPos) :
    ∀ c, x.tiles = some c → WF c ∧ x.geometry.w = c.sx ∧ x.geometry.h = c.sy := by
  cases cs with
  | nil => cases hx
  | cons y ys =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact geometryFits_dims_wf x fits pos
    · exact geometryFits_dims_wf_list ys x hmem fits pos
end

theorem Tree.geometryFits_wf {t : Tree} (fits : t.geometryFits = true) (pos : t.TiledPos) :
    ∀ c, t.tiles = some c → WF c :=
  fun c hc => (t.geometryFits_dims_wf fits pos c hc).1

mutual
theorem Tree.geometryFits_dims (t : Tree) (fits : t.geometryFits = true) :
    ∀ c, t.tiles = some c → t.geometry.w = c.sx ∧ t.geometry.h = c.sy := by
  cases t with
  | pane id r floating =>
    intro c hc
    cases floating
    · simp only [tiles, Bool.false_eq_true, ite_false, Option.some.injEq] at hc
      subst c
      exact ⟨rfl, rfl⟩
    · simp [tiles] at hc
  | node d r cs =>
    intro c hc
    simp only [tiles] at hc
    simp only [geometryFits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at fits
    cases hts : tilesList cs with
    | nil => simp [hts] at hc
    | cons c1 tail =>
      cases tail with
      | nil =>
        simp only [hts, Option.some.injEq] at hc
        subst c
        obtain ⟨t1, hfilt, ht1⟩ := tilesList_singleton_iff.mp hts
        have nonEmpty : (cs.filter Tree.tiled).isEmpty = false := by simp [hfilt]
        have hfit := fits.resolve_left (by simp [nonEmpty])
        have hkids := (childrenGeometryFits_iff cs d (dimension r d.flip)).mp hfit.2
        have ht1Mem : t1 ∈ cs := (List.mem_filter.mp (by rw [hfilt]; simp)).1
        have h1 := hkids t1 ht1Mem (by simp [Tree.tiled, ht1])
        have ⟨hw, hh⟩ := geometryFits_dims_list cs t1 ht1Mem h1.2 c1 ht1
        have hmain : dimension t1.geometry d = dimension r d := by
          have hsum := hfit.1
          rw [hfilt] at hsum
          simp only [List.foldl_cons, List.foldl_nil] at hsum
          omega
        have hdim1 : dimension r d = pick d c1.sx c1.sy := by
          rw [← hmain]; cases d <;> simp [dimension, pick, hw, hh]
        have hdim2 : dimension r d.flip = pick d.flip c1.sx c1.sy := by
          rw [← h1.1]; cases d <;> simp [dimension, pick, Dir.flip, hw, hh]
        exact pick_dim_eq hdim1 hdim2
      | cons c2 rest =>
        simp only [hts, Option.some.injEq] at hc
        subst c
        exact ⟨rfl, rfl⟩
theorem Tree.geometryFits_dims_list (cs : List Tree) (x : Tree) (hx : x ∈ cs)
    (fits : x.geometryFits = true) :
    ∀ c, x.tiles = some c → x.geometry.w = c.sx ∧ x.geometry.h = c.sy := by
  cases cs with
  | nil => cases hx
  | cons y ys =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact geometryFits_dims x fits
    · exact geometryFits_dims_list ys x hmem fits
end

mutual
theorem Tree.wf_tiles_pos (t : Tree) (wf : ∀ c, t.tiles = some c → WF c) : t.TiledPos := by
  cases t with
  | pane id r floating =>
    intro p hp hf
    simp only [leaves, List.mem_singleton] at hp
    subst p
    simp only at hf
    subst floating
    have := wf (.pane id r.w r.h) rfl
    exact wf_pane_iff.mp this
  | node d r cs =>
    intro p hp hf
    exact wf_tiles_pos_list cs (by
      intro x hx c hxt
      have hmem : c ∈ tilesList cs := tilesList_mem_iff.mpr ⟨x, hx, hxt⟩
      cases hts : tilesList cs with
      | nil => rw [hts] at hmem; cases hmem
      | cons c1 tail =>
        cases tail with
        | nil =>
          rw [hts, List.mem_singleton] at hmem
          subst c
          exact wf c1 (by simp [tiles, hts])
        | cons c2 rest =>
          have hnode := wf (.node d r.w r.h (c1 :: c2 :: rest)) (by simp [tiles, hts])
          exact (wf_node_iff.mp hnode).2.1 c (hts ▸ hmem) |>.1) p hp hf
theorem Tree.wf_tiles_pos_list (cs : List Tree)
    (wf : ∀ x ∈ cs, ∀ c, x.tiles = some c → WF c) :
    ∀ p ∈ leavesList cs, p.2.2 = false → 1 ≤ p.2.1.w ∧ 1 ≤ p.2.1.h := by
  cases cs with
  | nil => simp [leavesList]
  | cons c cs =>
    intro p hp hf
    simp only [leavesList, List.mem_append] at hp
    rcases hp with h | h
    · exact wf_tiles_pos c (wf c (by simp)) p h hf
    · exact wf_tiles_pos_list cs (fun x hx => wf x (List.mem_cons_of_mem _ hx)) p h hf
end

theorem Tree.fromCell_tiled (cell : Cell) (a b : Nat) (hwf : WF cell) :
    (fromCell a b cell).tiled = true := by
  simp only [Tree.tiled, tiles_fromCell, LayoutV1.compat_wf hwf, Option.isSome_some]

theorem Tree.fromCells_mem_wf {cs : List Cell} {d : Dir} {a b w h : Nat} {t : Tree}
    (ht : t ∈ fromCells d a b cs)
    (hkids : ∀ c ∈ cs, WF c ∧ c.sz d.flip = pick d.flip w h) :
    ∃ cell a' b', t = fromCell a' b' cell ∧ WF cell := by
  induction cs generalizing a b with
  | nil => cases ht
  | cons c cs ih =>
    simp only [fromCells, List.mem_cons] at ht
    rcases ht with rfl | hrest
    · exact ⟨c, a, b, rfl, (hkids c (by simp)).1⟩
    · exact ih hrest (fun q hq => hkids q (List.mem_cons_of_mem _ hq))

theorem Tree.fromCells_span (cs : List Cell) (d : Dir) (a b : Nat) :
    (fromCells d a b cs).foldl (fun s t => s + dimension t.geometry d + 1) 0 = span d cs := by
  induction cs generalizing a b with
  | nil => rfl
  | cons c cs ih =>
    simp only [fromCells, foldl_treeSpan_cons, span]
    have hdim : dimension (fromCell a b c).geometry d = c.sz d := by
      cases c <;> cases d <;> rfl
    rw [hdim, ih]

mutual
theorem Tree.geometryFits_fromCell (c : Cell) (x y : Nat) (wf : WF c) :
    (fromCell x y c).geometryFits = true := by
  cases c with
  | pane id w h => rfl
  | node d w h cs =>
    obtain ⟨hlen, hkids, hspan⟩ := wf_node_iff.mp wf
    have allTiled : ∀ t ∈ fromCells d x y cs, t.tiled = true := by
      intro t ht
      obtain ⟨cell, a', b', eq, hwf⟩ := fromCells_mem_wf ht hkids
      rw [eq]
      exact fromCell_tiled cell a' b' hwf
    have hfilt : (fromCells d x y cs).filter Tree.tiled = fromCells d x y cs :=
      List.filter_eq_self.mpr allTiled
    have hnonEmpty : (fromCells d x y cs).isEmpty = false := by
      rw [fromCells_empty]
      cases cs with
      | nil => simp at hlen
      | cons _ _ => rfl
    simp only [fromCell, geometryFits, hfilt, hnonEmpty, Bool.false_or, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rw [fromCells_span, hspan]
      simp [dimension, pick]
    · rw [childrenGeometryFits_iff]
      intro t ht _
      exact fromCells_cross_fits cs d x y hkids t ht
theorem Tree.fromCells_cross_fits (cs : List Cell) (d : Dir) (a b : Nat) {w h : Nat}
    (hkids : ∀ c ∈ cs, WF c ∧ c.sz d.flip = pick d.flip w h) :
    ∀ t ∈ fromCells d a b cs,
      dimension t.geometry d.flip = pick d.flip w h ∧ t.geometryFits = true := by
  cases cs with
  | nil => simp [fromCells]
  | cons c cs =>
    intro t ht
    simp only [fromCells, List.mem_cons] at ht
    rcases ht with rfl | hrest
    · have ⟨hwf, hcross⟩ := hkids c (by simp)
      refine ⟨?_, geometryFits_fromCell c a b hwf⟩
      have hdim : dimension (fromCell a b c).geometry d.flip = c.sz d.flip := by
        cases c <;> cases d <;> rfl
      rw [hdim, hcross]
    · exact fromCells_cross_fits cs d (stepX d a c) (stepY d b c)
        (fun q hq => hkids q (List.mem_cons_of_mem _ hq)) t hrest
end

theorem Tree.geometry_editFloat (t : Tree) (id : Nat) (f : Rect → Rect)
    (ht : t.tiled = true) : (t.editFloat id f).geometry = t.geometry := by
  cases t with
  | pane key r floating =>
    cases floating
    · rfl
    · simp [tiled, tiles] at ht
  | node d r cs => rfl

mutual
theorem Tree.geometryFits_editFloat (t : Tree) (id : Nat) (f : Rect → Rect) :
    (t.editFloat id f).geometryFits = t.geometryFits := by
  cases t with
  | pane _ _ _ => rfl
  | node d r cs =>
    have hfilt : ((editFloats cs id f).filter Tree.tiled).map Tree.geometry =
        (cs.filter Tree.tiled).map Tree.geometry := by
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        simp only [editFloats, List.filter_cons]
        have ht : (c.editFloat id f).tiled = c.tiled := by simp [tiled, tiles_editFloat]
        rw [ht]
        cases hct : c.tiled
        · exact ih
        · simp only [ite_true, List.map_cons, ih, geometry_editFloat c id f hct]
    have hspan : ((editFloats cs id f).filter Tree.tiled).foldl
        (fun s c => s + dimension c.geometry d + 1) 0 =
        (cs.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0 := by
      have aux : ∀ (xs ys : List Tree), xs.map Tree.geometry = ys.map Tree.geometry →
          xs.foldl (fun s c => s + dimension c.geometry d + 1) 0 =
          ys.foldl (fun s c => s + dimension c.geometry d + 1) 0 := by
        intro xs ys hmap
        induction xs generalizing ys with
        | nil => cases ys <;> simp at hmap ⊢
        | cons x xs ih =>
          cases ys with
          | nil => simp at hmap
          | cons y ys =>
            simp only [List.map_cons, List.cons.injEq] at hmap
            rw [foldl_treeSpan_cons, foldl_treeSpan_cons, hmap.1, ih ys hmap.2]
      exact aux _ _ hfilt
    have hempty : ((editFloats cs id f).filter Tree.tiled).isEmpty = (cs.filter Tree.tiled).isEmpty := by
      have := congrArg List.length hfilt
      simp only [List.length_map] at this
      cases h1 : (editFloats cs id f).filter Tree.tiled <;>
        cases h2 : cs.filter Tree.tiled <;> simp_all
    simp only [editFloat, geometryFits, hempty, hspan,
      childrenGeometryFits_editFloats cs id f d (dimension r d.flip)]
theorem Tree.childrenGeometryFits_editFloats (cs : List Tree) (id : Nat) (f : Rect → Rect)
    (axis : Dir) (cross : Nat) :
    childrenGeometryFits (editFloats cs id f) axis cross = childrenGeometryFits cs axis cross := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    have ht : (c.editFloat id f).tiled = c.tiled := by simp [tiled, tiles_editFloat]
    simp only [editFloats, childrenGeometryFits, ht, childrenGeometryFits_editFloats cs id f axis cross]
    cases hct : c.tiled
    · rfl
    · simp only [Bool.not_true, Bool.false_or, geometry_editFloat c id f hct,
        geometryFits_editFloat c id f]
end

mutual
theorem Tree.insertAfter_geometryFits {t out : Tree} {id new : Nat} {r : Rect}
    (inserted : t.insertAfter id (.pane new r true) = some out) (fits : t.geometryFits = true) :
    out.geometryFits = true := by
  cases t with
  | pane key g floating =>
    simp only [insertAfter] at inserted
    split at inserted
    · cases inserted
      cases floating
      · simp [geometryFits, childrenGeometryFits, tiled, tiles, geometry, dimension, pick, Dir.flip]
      · simp [geometryFits, tiled, tiles]
    · contradiction
  | node d g cs =>
    simp only [insertAfter] at inserted
    cases res : insertAfterChild cs id (.pane new r true) with
    | none => simp [res] at inserted
    | some cs' =>
      simp only [res, Option.map_some, Option.some.injEq] at inserted
      subst out
      have ⟨hspan, hkids, hempty⟩ := insertAfterChild_fits res
      simp only [geometryFits] at fits ⊢
      rw [hempty, hspan, hkids]
      exact fits
theorem Tree.insertAfterChild_fits {cs out : List Tree} {id new : Nat} {r : Rect}
    (inserted : insertAfterChild cs id (.pane new r true) = some out) :
    (∀ d, (out.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0 =
      (cs.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0) ∧
    (∀ d cross, childrenGeometryFits out d cross = childrenGeometryFits cs d cross) ∧
    (out.filter Tree.tiled).isEmpty = (cs.filter Tree.tiled).isEmpty := by
  cases cs with
  | nil => simp [insertAfterChild] at inserted
  | cons c cs =>
    cases c with
    | pane key g floating =>
      simp only [insertAfterChild] at inserted
      split at inserted
      · cases inserted
        have nf : (Tree.pane new r true).tiled = false := rfl
        refine ⟨fun d => by simp [List.filter_cons, nf],
          fun d cross => by simp [childrenGeometryFits, nf],
          by simp [List.filter_cons, nf]⟩
      · cases rest : insertAfterChild cs id (.pane new r true) with
        | none => simp [rest] at inserted
        | some cs' =>
          simp only [rest, Option.map_some, Option.some.injEq] at inserted
          subst out
          have ⟨h1, h2, h3⟩ := insertAfterChild_fits rest
          refine ⟨fun d => ?_, fun d cross => by simp [childrenGeometryFits, h2 d cross], ?_⟩
          · simp only [List.filter_cons]
            cases ht : (Tree.pane key g floating).tiled
            · exact h1 d
            · simp only [ite_true, foldl_treeSpan_cons, h1 d]
          · simp only [List.filter_cons]
            cases ht : (Tree.pane key g floating).tiled
            · exact h3
            · simp
    | node d0 g0 kids =>
      simp only [insertAfterChild, insertAfter] at inserted
      cases inside : insertAfterChild kids id (.pane new r true) with
      | some kids' =>
        simp only [inside, Option.map_some, Option.some.injEq] at inserted
        subst out
        have ⟨h1, h2, h3⟩ := insertAfterChild_fits inside
        have ht : (Tree.node d0 g0 kids').tiled = (Tree.node d0 g0 kids).tiled := by
          simp [tiled, tiles, insertAfterChild_keeps_tiles inside]
        have hf : (Tree.node d0 g0 kids').geometryFits = (Tree.node d0 g0 kids).geometryFits := by
          simp only [geometryFits, h3, h1 d0, h2 d0 (dimension g0 d0.flip)]
        refine ⟨fun d => ?_, fun d cross => by simp [childrenGeometryFits, ht, hf, geometry], ?_⟩
        · simp only [List.filter_cons, ht]
          cases hct : (Tree.node d0 g0 kids).tiled
          · rfl
          · simp only [ite_true, foldl_treeSpan_cons]
            rfl
        · simp only [List.filter_cons, ht]
          cases (Tree.node d0 g0 kids).tiled <;> rfl
      | none =>
        cases rest : insertAfterChild cs id (.pane new r true) with
        | none => simp [inside, rest] at inserted
        | some cs' =>
          simp only [inside, rest, Option.map_none, Option.map_some, Option.some.injEq] at inserted
          subst out
          have ⟨h1, h2, h3⟩ := insertAfterChild_fits rest
          refine ⟨fun d => ?_, fun d cross => by simp [childrenGeometryFits, h2 d cross], ?_⟩
          · simp only [List.filter_cons]
            cases ht : (Tree.node d0 g0 kids).tiled
            · exact h1 d
            · simp only [ite_true, foldl_treeSpan_cons, h1 d]
          · simp only [List.filter_cons]
            cases (Tree.node d0 g0 kids).tiled
            · exact h3
            · simp
end

theorem Tree.fixOffsets_geometry_size (t : Tree) (x y : Nat) :
    (t.fixOffsets x y).geometry.w = t.geometry.w ∧
      (t.fixOffsets x y).geometry.h = t.geometry.h := by
  cases t with
  | pane id r f => cases f <;> simp [fixOffsets, geometry]
  | node d r cs => simp [fixOffsets, geometry]

mutual
theorem Tree.fixOffsets_tiles (t : Tree) (x y : Nat) :
    (t.fixOffsets x y).tiles = t.tiles := by
  cases t with
  | pane id r f => cases f <;> simp [fixOffsets, tiles]
  | node d r cs => simp [fixOffsets, tiles, fixChildren_tiles d cs x y]
theorem Tree.fixChildren_tiles (d : Dir) (cs : List Tree) (x y : Nat) :
    tilesList (fixChildren d cs x y) = tilesList cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [fixChildren]
    split
    · simp [tilesList, fixChildren_tiles]
    · simp [tilesList, fixOffsets_tiles, fixChildren_tiles]
end

mutual
theorem Tree.fixOffsets_leaves (t : Tree) (x y : Nat) :
    ((t.fixOffsets x y).leaves.map fun (id, r, f) => (id, r.w, r.h, f)) =
      t.leaves.map fun (id, r, f) => (id, r.w, r.h, f) := by
  cases t with
  | pane id r f => cases f <;> simp [fixOffsets, leaves]
  | node d r cs => exact fixChildren_leaves d cs x y
theorem Tree.fixChildren_leaves (d : Dir) (cs : List Tree) (x y : Nat) :
    ((leavesList (fixChildren d cs x y)).map fun (id, r, f) => (id, r.w, r.h, f)) =
      (leavesList cs).map fun (id, r, f) => (id, r.w, r.h, f) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [fixChildren]
    split
    · simp only [leavesList, List.map_append, fixChildren_leaves]
    · simp only [leavesList, List.map_append, fixOffsets_leaves, fixChildren_leaves]
end

theorem Tree.fixOffsets_paneClasses (t : Tree) (x y : Nat) :
    (t.fixOffsets x y).paneClasses = t.paneClasses := by
  have h := congrArg (List.map fun (a, _, _, f) => (a, f)) (t.fixOffsets_leaves x y)
  simpa [paneClasses, List.map_map, Function.comp_def] using h

theorem Tree.fixOffsets_bounded (t : Tree) (x y : Nat) (b : t.Bounded) :
    (t.fixOffsets x y).Bounded := by
  intro p hp hf
  have hmem : (p.1, p.2.1.w, p.2.1.h, p.2.2) ∈
      t.leaves.map fun (id, r, f) => (id, r.w, r.h, f) := by
    rw [← t.fixOffsets_leaves x y]
    exact List.mem_map_of_mem hp
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at eq
  obtain ⟨_, hw, hh, hfl⟩ := eq
  have hb := b q hq (hfl.trans hf)
  rw [← hw, ← hh]
  exact hb

theorem Tree.fixOffsets_tiledPos (t : Tree) (x y : Nat) (pos : t.TiledPos) :
    (t.fixOffsets x y).TiledPos := by
  intro p hp hf
  have hmem : (p.1, p.2.1.w, p.2.1.h, p.2.2) ∈
      t.leaves.map fun (id, r, f) => (id, r.w, r.h, f) := by
    rw [← t.fixOffsets_leaves x y]
    exact List.mem_map_of_mem hp
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at eq
  obtain ⟨_, hw, hh, hfl⟩ := eq
  have hb := pos q hq (hfl.trans hf)
  rw [← hw, ← hh]
  exact hb

mutual
theorem Tree.fixOffsets_geometryFits (t : Tree) (x y : Nat) :
    (t.fixOffsets x y).geometryFits = t.geometryFits := by
  cases t with
  | pane id r f => cases f <;> rfl
  | node d r cs =>
    have ⟨hspan, hkids, hempty⟩ := fixChildren_fits d cs x y
    have hdim1 : dimension { r with x, y } d = dimension r d := by cases d <;> rfl
    have hdim2 : dimension { r with x, y } d.flip = dimension r d.flip := by cases d <;> rfl
    simp only [fixOffsets, geometryFits, hempty, hspan d, hdim1, hdim2, hkids d (dimension r d.flip)]
theorem Tree.fixChildren_fits (d0 : Dir) (cs : List Tree) (x y : Nat) :
    (∀ d, ((fixChildren d0 cs x y).filter Tree.tiled).foldl
      (fun s c => s + dimension c.geometry d + 1) 0 =
      (cs.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0) ∧
    (∀ d cross, childrenGeometryFits (fixChildren d0 cs x y) d cross =
      childrenGeometryFits cs d cross) ∧
    ((fixChildren d0 cs x y).filter Tree.tiled).isEmpty = (cs.filter Tree.tiled).isEmpty := by
  cases cs with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl, rfl⟩
  | cons c cs =>
    simp only [fixChildren]
    cases hct : c.tiled
    · simp only [Bool.not_false, ite_true, List.filter_cons, hct, childrenGeometryFits]
      exact fixChildren_fits d0 cs x y
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have ht : (c.fixOffsets x y).tiled = true := by
        rw [tiled, fixOffsets_tiles]
        exact hct
      have ⟨hw, hh⟩ := c.fixOffsets_geometry_size x y
      have hdim : ∀ d, dimension (c.fixOffsets x y).geometry d = dimension c.geometry d := fun d => by
        cases d <;> simp [dimension, pick, hw, hh]
      have ⟨h1, h2, h3⟩ := fixChildren_fits d0 cs
        (x + pick d0 (c.geometry.w + 1) 0) (y + pick d0 0 (c.geometry.h + 1))
      refine ⟨fun d => ?_, fun d cross => ?_, by simp [ht, hct]⟩
      · simp only [List.filter_cons, ht, hct, ite_true, foldl_treeSpan_cons, hdim d, h1 d]
      · simp only [childrenGeometryFits, ht, hct, hdim d.flip, fixOffsets_geometryFits, h2 d cross]
end

mutual
theorem Tree.mapIds_leaves (t : Tree) (f : Nat → Nat) :
    (t.mapIds f).leaves = t.leaves.map fun (id, r, fl) => (f id, r, fl) := by
  cases t with
  | pane id r fl => rfl
  | node d r cs => exact mapChildrenIds_leaves cs f
theorem Tree.mapChildrenIds_leaves (cs : List Tree) (f : Nat → Nat) :
    leavesList (mapChildrenIds f cs) = (leavesList cs).map fun (id, r, fl) => (f id, r, fl) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [mapChildrenIds, leavesList, List.map_append, mapIds_leaves, mapChildrenIds_leaves]
end

theorem Tree.mapIds_paneClasses (t : Tree) (f : Nat → Nat) :
    (t.mapIds f).paneClasses = t.paneClasses.map fun (id, fl) => (f id, fl) := by
  simp [paneClasses, mapIds_leaves, List.map_map, Function.comp_def]

theorem Tree.mapIds_owned (t : Tree) (f : Nat → Nat) :
    (t.mapIds f).owned = t.owned.map f := by
  simp [owned, mapIds_leaves, List.map_map, Function.comp_def]

theorem Tree.mapIds_bounded (t : Tree) (f : Nat → Nat) (b : t.Bounded) :
    (t.mapIds f).Bounded := by
  intro p hp hfl
  rw [mapIds_leaves] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact b q hq hfl

theorem Tree.mapIds_tiledPos (t : Tree) (f : Nat → Nat) (pos : t.TiledPos) :
    (t.mapIds f).TiledPos := by
  intro p hp hfl
  rw [mapIds_leaves] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact pos q hq hfl

theorem Tree.mapIds_geometry (t : Tree) (f : Nat → Nat) : (t.mapIds f).geometry = t.geometry := by
  cases t <;> rfl

mutual
theorem Tree.mapIds_tiles (t : Tree) (f : Nat → Nat) :
    (t.mapIds f).tiles = t.tiles.map (Cell.mapPaneIds f) := by
  cases t with
  | pane id r fl => cases fl <;> rfl
  | node d r cs =>
    simp only [mapIds, tiles, mapChildrenIds_tiles cs f]
    cases tilesList cs with
    | nil => rfl
    | cons c1 tail =>
      cases tail with
      | nil => rfl
      | cons c2 rest =>
        simp [Cell.mapPaneIds, mapPaneIdsList_eq]
where
  mapPaneIdsList_eq (cs : List Cell) : Cell.mapPaneIdsList f cs = cs.map (Cell.mapPaneIds f) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [Cell.mapPaneIdsList, ih]
theorem Tree.mapChildrenIds_tiles (cs : List Tree) (f : Nat → Nat) :
    tilesList (mapChildrenIds f cs) = (tilesList cs).map (Cell.mapPaneIds f) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [mapChildrenIds, tilesList, mapIds_tiles, mapChildrenIds_tiles, List.map_append]
    cases c.tiles <;> rfl
end

mutual
theorem Tree.mapIds_geometryFits (t : Tree) (f : Nat → Nat) :
    (t.mapIds f).geometryFits = t.geometryFits := by
  cases t with
  | pane _ _ _ => rfl
  | node d r cs =>
    have ⟨hspan, hkids, hempty⟩ := mapChildrenIds_fits cs f
    simp only [mapIds, geometryFits, hempty, hspan d, hkids d (dimension r d.flip)]
theorem Tree.mapChildrenIds_fits (cs : List Tree) (f : Nat → Nat) :
    (∀ d, ((mapChildrenIds f cs).filter Tree.tiled).foldl
      (fun s c => s + dimension c.geometry d + 1) 0 =
      (cs.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0) ∧
    (∀ d cross, childrenGeometryFits (mapChildrenIds f cs) d cross =
      childrenGeometryFits cs d cross) ∧
    ((mapChildrenIds f cs).filter Tree.tiled).isEmpty = (cs.filter Tree.tiled).isEmpty := by
  cases cs with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl, rfl⟩
  | cons c cs =>
    have ht : (c.mapIds f).tiled = c.tiled := by simp [tiled, mapIds_tiles]
    have ⟨h1, h2, h3⟩ := mapChildrenIds_fits cs f
    refine ⟨fun d => ?_, fun d cross => ?_, ?_⟩
    · simp only [mapChildrenIds, List.filter_cons, ht]
      cases c.tiled
      · exact h1 d
      · simp only [ite_true, foldl_treeSpan_cons, mapIds_geometry, h1 d]
    · simp only [mapChildrenIds, childrenGeometryFits, ht, mapIds_geometry, mapIds_geometryFits,
        h2 d cross]
    · simp only [mapChildrenIds, List.filter_cons, ht]
      cases c.tiled
      · exact h3
      · rfl
end

theorem lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    (nd : (xs.map Prod.fst).Nodup) {k : α} {v : β} (mem : (k, v) ∈ xs) :
    xs.lookup k = some v := by
  induction xs with
  | nil => cases mem
  | cons hd tl ih =>
    obtain ⟨k0, v0⟩ := hd
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with eq | hrest
    · cases eq
      simp
    · have hne : k ≠ k0 := fun h => nd.1 (h ▸ List.mem_map_of_mem hrest)
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, ih nd.2 hrest]

mutual
theorem panes_dims_at (c : Cell) (x y : Nat) :
    ((c.panes x y).map fun (id, r) => (id, r.w, r.h)) =
      (c.panes 0 0).map fun (id, r) => (id, r.w, r.h) := by
  cases c with
  | pane id sx sy => rfl
  | node d sx sy cs => exact (panesList_dims_at d x y cs).trans (panesList_dims_at d 0 0 cs).symm
theorem panesList_dims_at (d : Dir) (x y : Nat) (cs : List Cell) :
    ((Cell.panesList d x y cs).map fun (id, r) => (id, r.w, r.h)) =
      cs.flatMap fun c => (c.panes 0 0).map fun (id, r) => (id, r.w, r.h) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [Cell.panesList, List.map_append, List.flatMap_cons,
      panes_dims_at c x y, panesList_dims_at d _ _ cs]
end

theorem lookup_panes_dims {c : Cell} (nd : c.paneIds.Nodup) {id w h : Nat}
    (mem : (id, w, h) ∈ (c.panes 0 0).map fun (k, r) => (k, r.w, r.h)) :
    ∃ r, (c.panes 0 0).lookup id = some r ∧ r.w = w ∧ r.h = h := by
  obtain ⟨⟨k, r⟩, hmem, eq⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  have nd' : ((c.panes 0 0).map Prod.fst).Nodup := by
    rwa [LayoutIds.ids_at]
  exact ⟨r, lookup_of_mem_nodup nd' hmem, rfl, rfl⟩

mutual
theorem Tree.tiles_paneIds_sublist (t : Tree) :
    ∀ c, t.tiles = some c → c.paneIds.Sublist t.owned := by
  cases t with
  | pane id r fl =>
    intro c hc
    cases fl
    · simp only [tiles, Bool.false_eq_true, ite_false, Option.some.injEq] at hc
      subst c
      exact List.Sublist.refl _
    · simp [tiles] at hc
  | node d r cs =>
    intro c hc
    simp only [tiles] at hc
    have hsub := tilesList_paneIds_sublist cs
    cases hts : tilesList cs with
    | nil => simp [hts] at hc
    | cons c1 tail =>
      cases tail with
      | nil =>
        simp only [hts, Option.some.injEq] at hc
        subst c
        simpa [owned, leaves, hts] using hsub
      | cons c2 rest =>
        simp only [hts, Option.some.injEq] at hc
        subst c
        simpa [owned, leaves, LayoutIds.ids_node, LayoutIds.idsList, hts] using hsub
theorem Tree.tilesList_paneIds_sublist (cs : List Tree) :
    ((tilesList cs).flatMap Cell.paneIds).Sublist ((leavesList cs).map Prod.fst) := by
  cases cs with
  | nil => exact .slnil
  | cons c cs =>
    simp only [tilesList, leavesList, List.flatMap_append, List.map_append]
    apply List.Sublist.append _ (tilesList_paneIds_sublist cs)
    cases hc : c.tiles with
    | none => simp
    | some cell => simpa [owned] using tiles_paneIds_sublist c cell hc
end

mutual
theorem Tree.restoreTileSizes_paneClasses (t : Tree) (gs : List (Nat × Rect)) :
    (t.restoreTileSizes gs).paneClasses = t.paneClasses := by
  cases t with
  | pane id r fl => cases fl <;> rfl
  | node d r cs =>
    simp only [restoreTileSizes]
    cases (restoreChildren cs gs).filter Tree.tiled <;> exact restoreChildren_paneClasses cs gs
theorem Tree.restoreChildren_paneClasses (cs : List Tree) (gs : List (Nat × Rect)) :
    (leavesList (restoreChildren cs gs)).map (fun (k, _, f) => (k, f)) =
      (leavesList cs).map (fun (k, _, f) => (k, f)) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [restoreChildren, leavesList, List.map_append,
      restoreChildren_paneClasses cs gs]
    exact congrArg (· ++ _) (restoreTileSizes_paneClasses c gs)
end

mutual
theorem Tree.restoreTileSizes_bounded (t : Tree) (gs : List (Nat × Rect)) (b : t.Bounded) :
    (t.restoreTileSizes gs).Bounded := by
  cases t with
  | pane id r fl =>
    cases fl
    · intro p hp hf
      simp only [restoreTileSizes, leaves, List.mem_singleton] at hp
      subst p
      contradiction
    · exact b
  | node d r cs =>
    simp only [restoreTileSizes]
    cases (restoreChildren cs gs).filter Tree.tiled <;> exact restoreChildren_bounded cs gs b
theorem Tree.restoreChildren_bounded (cs : List Tree) (gs : List (Nat × Rect))
    (b : ∀ p ∈ leavesList cs, p.2.2 = true → FloatSize p.2.1) :
    ∀ p ∈ leavesList (restoreChildren cs gs), p.2.2 = true → FloatSize p.2.1 := by
  cases cs with
  | nil => simp [restoreChildren, leavesList]
  | cons c cs =>
    intro p hp hf
    simp only [restoreChildren, leavesList, List.mem_append] at hp
    rcases hp with h | h
    · exact restoreTileSizes_bounded c gs (fun q hq => b q (List.mem_append_left _ hq)) p h hf
    · exact restoreChildren_bounded cs gs (fun q hq => b q (List.mem_append_right _ hq)) p h hf
end

mutual
theorem Tree.restoreTileSizes_tiled (t : Tree) (gs : List (Nat × Rect)) :
    (t.restoreTileSizes gs).tiled = t.tiled := by
  cases t with
  | pane id r fl => cases fl <;> rfl
  | node d r cs =>
    simp only [restoreTileSizes, tiled]
    have hlen : (tilesList (restoreChildren cs gs)).length = (tilesList cs).length := by
      rw [tilesList_length, tilesList_length, restoreChildren_tiled_len cs gs]
    cases h1 : tilesList (restoreChildren cs gs) with
    | nil =>
      cases h2 : tilesList cs with
      | nil => cases (restoreChildren cs gs).filter Tree.tiled <;> simp [tiles, h1, h2]
      | cons _ _ => simp [h1, h2] at hlen
    | cons a1 as1 =>
      cases h2 : tilesList cs with
      | nil => simp [h1, h2] at hlen
      | cons a2 as2 =>
        cases (restoreChildren cs gs).filter Tree.tiled <;>
          cases as1 <;> cases as2 <;> simp [tiles, h1, h2]
theorem Tree.restoreChildren_tiled_len (cs : List Tree) (gs : List (Nat × Rect)) :
    ((restoreChildren cs gs).filter Tree.tiled).length = (cs.filter Tree.tiled).length := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [restoreChildren, List.filter_cons, restoreTileSizes_tiled c gs]
    cases c.tiled <;> simp [restoreChildren_tiled_len cs gs]
end

theorem Tree.restoreTileSizes_none {t : Tree} {gs : List (Nat × Rect)} (hn : t.tiles = none) :
    (t.restoreTileSizes gs).tiles = none := by
  have ht : (t.restoreTileSizes gs).tiled = false := by
    rw [restoreTileSizes_tiled, tiled, hn]
    rfl
  cases h : (t.restoreTileSizes gs).tiles
  · rfl
  · simp [tiled, h] at ht

mutual
theorem Tree.restoreTileSizes_spec (t : Tree) (gs : List (Nat × Rect)) (before after : Cell)
    (ht : t.tiles = some before) (shape : after.shape = before.shape) (wf : WF after)
    (matchGs : ∀ id w h, (id, w, h) ∈ (after.panes 0 0).map (fun (k, r) => (k, r.w, r.h)) →
      ∃ r, gs.lookup id = some r ∧ r.w = w ∧ r.h = h) :
    (t.restoreTileSizes gs).tiles = some after ∧
      (t.restoreTileSizes gs).geometryFits = true ∧
      (t.restoreTileSizes gs).geometry.w = after.sx ∧
      (t.restoreTileSizes gs).geometry.h = after.sy := by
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
        obtain ⟨r', hlook, hw, hh⟩ := matchGs id aw ah (by simp [Cell.panes])
        simp [restoreTileSizes, hlook, tiles, geometryFits, geometry, hw, hh, Cell.sx, Cell.sy]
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
        have hkids := restoreChildren_spec_single cs gs t1 b1 after hfilt ht1 shape wf matchGs
        obtain ⟨hfilt', hts', hfit1, hw1, hh1⟩ := hkids
        have hdim1 : dimension (t1.restoreTileSizes gs).geometry d = after.sz d ∧
            dimension (t1.restoreTileSizes gs).geometry d.flip = after.sz d.flip := by
          cases d <;> simp [dimension, Cell.sz, pick, Dir.flip, hw1, hh1]
        have hr := withSize_dimension_eq r d
          ((0 + dimension (t1.restoreTileSizes gs).geometry d + 1) - 1)
          (dimension (t1.restoreTileSizes gs).geometry d.flip)
        have hdims : (withSize (withSize r d ((0 + dimension (t1.restoreTileSizes gs).geometry d + 1) - 1))
            d.flip (dimension (t1.restoreTileSizes gs).geometry d.flip)).w = after.sx ∧
            (withSize (withSize r d ((0 + dimension (t1.restoreTileSizes gs).geometry d + 1) - 1))
            d.flip (dimension (t1.restoreTileSizes gs).geometry d.flip)).h = after.sy := by
          apply pick_dim_eq (d := d)
          · rw [hr.1]; have := hdim1.1; cases d <;> simp [Cell.sz, pick] at this ⊢ <;> omega
          · rw [hr.2, hdim1.2]; rfl
        have hcgf : childrenGeometryFits (restoreChildren cs gs) d
            (dimension (t1.restoreTileSizes gs).geometry d.flip) = true := by
          rw [childrenGeometryFits_iff]
          intro c hc hct
          have hmem : c ∈ (restoreChildren cs gs).filter Tree.tiled :=
            List.mem_filter.mpr ⟨hc, hct⟩
          rw [hfilt', List.mem_singleton] at hmem
          subst c
          exact ⟨rfl, hfit1⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [restoreTileSizes, hfilt', tiles, hts']
        · simp only [restoreTileSizes, hfilt', geometryFits, List.isEmpty_cons, Bool.false_or,
            Bool.and_eq_true, beq_iff_eq, List.foldl_cons, List.foldl_nil, hr.1, hr.2, hcgf,
            and_true]
        · simpa [restoreTileSizes, hfilt', geometry] using hdims.1
        · simpa [restoreTileSizes, hfilt', geometry] using hdims.2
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
          have hkids := restoreChildren_spec_many cs gs (b1 :: b2 :: brest) as hts hshapes
            (fun a ha => (hawf a ha).1)
            (fun a ha id w h hmem => matchGs id w h (by
              simp only [Cell.panes, panesList_dims_at, List.mem_flatMap]
              exact ⟨a, ha, hmem⟩))
          obtain ⟨hts', hfits', hdims'⟩ := hkids
          have hnonEmpty : (restoreChildren cs gs).filter Tree.tiled ≠ [] := by
            intro hnil
            have := (tilesList_empty_iff (restoreChildren cs gs)).mpr hnil
            rw [hts'] at this
            cases as <;> simp at hlen this
          obtain ⟨first, frest, hfiltEq⟩ := List.exists_cons_of_ne_nil hnonEmpty
          have hfirstTiles : ∃ a0, first.tiles = some a0 ∧ a0 ∈ as := by
            have hmem : first ∈ (restoreChildren cs gs).filter Tree.tiled := by rw [hfiltEq]; simp
            have hft := (List.mem_filter.mp hmem).2
            obtain ⟨a0, ha0⟩ := Option.isSome_iff_exists.mp hft
            exact ⟨a0, ha0, hts' ▸ tilesList_mem_iff.mpr ⟨first, (List.mem_filter.mp hmem).1, ha0⟩⟩
          obtain ⟨a0, ha0, ha0Mem⟩ := hfirstTiles
          have hfirstCross : dimension first.geometry d.flip = pick d.flip aw ah := by
            have hmem : first ∈ restoreChildren cs gs :=
              (List.mem_filter.mp (by rw [hfiltEq]; simp)).1
            have ⟨hw0, hh0⟩ := hdims' first hmem a0 ha0
            have hc0 := (hawf a0 ha0Mem).2
            cases d <;> simp [dimension, Cell.sz, pick, Dir.flip, hw0, hh0] at hc0 ⊢ <;> exact hc0
          have hspanSum : ((restoreChildren cs gs).filter Tree.tiled).foldl
              (fun s c => s + dimension c.geometry d + 1) 0 = pick d aw ah + 1 := by
            rw [← tilesList_span_eq hdims', hts', haspan]
          have hr := withSize_dimension_eq r d
            (((first :: frest).foldl
              (fun k c => k + dimension c.geometry d + 1) 0) - 1)
            (dimension first.geometry d.flip)
          have hspanSum' : (first :: frest).foldl
              (fun k c => k + dimension c.geometry d + 1) 0 = pick d aw ah + 1 := by
            rw [← hfiltEq]
            exact hspanSum
          have hrootDims : (withSize (withSize r d
              (((first :: frest).foldl
                (fun k c => k + dimension c.geometry d + 1) 0) - 1))
              d.flip (dimension first.geometry d.flip)).w = aw ∧
              (withSize (withSize r d
              (((first :: frest).foldl
                (fun k c => k + dimension c.geometry d + 1) 0) - 1))
              d.flip (dimension first.geometry d.flip)).h = ah := by
            apply pick_dim_eq (d := d)
            · rw [hr.1, hspanSum']; omega
            · rw [hr.2, hfirstCross]
          have hcgf : childrenGeometryFits (restoreChildren cs gs) d
              (dimension first.geometry d.flip) = true := by
            rw [childrenGeometryFits_iff]
            intro c hc hct
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hct
            have haMem : a ∈ as := hts' ▸ tilesList_mem_iff.mpr ⟨c, hc, ha⟩
            have ⟨hwc, hhc⟩ := hdims' c hc a ha
            have hcc := (hawf a haMem).2
            refine ⟨?_, hfits' c hc hct⟩
            rw [hfirstCross]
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
          · simp only [restoreTileSizes, hfiltEq, tiles, hts', hrootDims.1, hrootDims.2]
            exact hcasesAs
          · simp only [restoreTileSizes, hfiltEq, geometryFits, List.isEmpty_cons, Bool.false_or,
              Bool.and_eq_true, beq_iff_eq]
            refine ⟨?_, ?_⟩
            · rw [hr.1]
            · rw [hr.2]
              exact hcgf
          · simp only [restoreTileSizes, hfiltEq, geometry, Cell.sx]
            exact hrootDims.1
          · simp only [restoreTileSizes, hfiltEq, geometry, Cell.sy]
            exact hrootDims.2
theorem Tree.restoreChildren_spec_single (cs : List Tree) (gs : List (Nat × Rect))
    (t1 : Tree) (b1 after : Cell) (hfilt : cs.filter Tree.tiled = [t1]) (ht1 : t1.tiles = some b1)
    (shape : after.shape = b1.shape) (wf : WF after)
    (matchGs : ∀ id w h, (id, w, h) ∈ (after.panes 0 0).map (fun (k, r) => (k, r.w, r.h)) →
      ∃ r, gs.lookup id = some r ∧ r.w = w ∧ r.h = h) :
    (restoreChildren cs gs).filter Tree.tiled = [t1.restoreTileSizes gs] ∧
      tilesList (restoreChildren cs gs) = [after] ∧
      (t1.restoreTileSizes gs).geometryFits = true ∧
      (t1.restoreTileSizes gs).geometry.w = after.sx ∧
      (t1.restoreTileSizes gs).geometry.h = after.sy := by
  cases cs with
  | nil => simp at hfilt
  | cons c cs =>
    simp only [List.filter_cons] at hfilt
    cases hct : c.tiled with
    | false =>
      simp only [hct, Bool.false_eq_true, ite_false] at hfilt
      have hcn : c.tiles = none := by
        cases hc : c.tiles <;> simp [tiled, hc] at hct ⊢
      have hrcn := restoreTileSizes_none (gs := gs) hcn
      have hrct : (c.restoreTileSizes gs).tiled = false := by simp [tiled, hrcn]
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        restoreChildren_spec_single cs gs t1 b1 after hfilt ht1 shape wf matchGs
      exact ⟨by simp [restoreChildren, hrct, h1],
        by simp [restoreChildren, tilesList, hrcn, h2], h3, h4, h5⟩
    | true =>
      simp only [hct, ite_true, List.cons.injEq] at hfilt
      obtain ⟨rfl, hrest⟩ := hfilt
      obtain ⟨hts1, hfit1, hw1, hh1⟩ := restoreTileSizes_spec c gs b1 after ht1 shape wf matchGs
      have hrct : (c.restoreTileSizes gs).tiled = true := by simp [tiled, hts1]
      have hrestEmpty : (restoreChildren cs gs).filter Tree.tiled = [] := by
        have hlen := restoreChildren_tiled_len cs gs
        rw [hrest, List.length_nil] at hlen
        exact List.length_eq_zero_iff.mp hlen
      have hrestTiles : tilesList (restoreChildren cs gs) = [] :=
        (tilesList_empty_iff _).mpr hrestEmpty
      exact ⟨by simp [restoreChildren, hrct, hrestEmpty],
        by simp [restoreChildren, tilesList, hts1, hrestTiles], hfit1, hw1, hh1⟩
theorem Tree.restoreChildren_spec_many (cs : List Tree) (gs : List (Nat × Rect))
    (bs as : List Cell) (hts : tilesList cs = bs) (hshapes : Cell.shapes as = Cell.shapes bs)
    (hawf : ∀ a ∈ as, WF a)
    (matchGs : ∀ a ∈ as, ∀ id w h, (id, w, h) ∈ (a.panes 0 0).map (fun (k, r) => (k, r.w, r.h)) →
      ∃ r, gs.lookup id = some r ∧ r.w = w ∧ r.h = h) :
    tilesList (restoreChildren cs gs) = as ∧
      (∀ c ∈ restoreChildren cs gs, c.tiled = true → c.geometryFits = true) ∧
      (∀ c ∈ restoreChildren cs gs, ∀ a, c.tiles = some a → c.geometry.w = a.sx ∧ c.geometry.h = a.sy) := by
  cases cs with
  | nil =>
    simp only [tilesList] at hts
    subst bs
    cases as with
    | nil => simp [restoreChildren, tilesList]
    | cons _ _ => simp [Cell.shapes] at hshapes
  | cons c cs =>
    simp only [tilesList] at hts
    cases hc : c.tiles with
    | none =>
      simp only [hc, Option.toList_none, List.nil_append] at hts
      have hrcn := restoreTileSizes_none (gs := gs) hc
      obtain ⟨h1, h2, h3⟩ := restoreChildren_spec_many cs gs bs as hts hshapes hawf matchGs
      refine ⟨by simp [restoreChildren, tilesList, hrcn, h1], ?_, ?_⟩
      · intro x hx hxt
        simp only [restoreChildren, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · simp [tiled, hrcn] at hxt
        · exact h2 x hmem hxt
      · intro x hx a hxa
        simp only [restoreChildren, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · simp [hrcn] at hxa
        · exact h3 x hmem a hxa
    | some b0 =>
      simp only [hc, Option.toList_some, List.singleton_append] at hts
      cases bs with
      | nil => simp at hts
      | cons b0' bs' =>
        simp only [List.cons.injEq] at hts
        obtain ⟨rfl, hts'⟩ := hts
        cases as with
        | nil => simp [Cell.shapes] at hshapes
        | cons a0 as' =>
          simp only [Cell.shapes, List.cons.injEq] at hshapes
          obtain ⟨hs0, hsrest⟩ := hshapes
          obtain ⟨ht0, hf0, hw0, hh0⟩ := restoreTileSizes_spec c gs b0 a0 hc hs0
            (hawf a0 (by simp)) (matchGs a0 (by simp))
          obtain ⟨h1, h2, h3⟩ := restoreChildren_spec_many cs gs bs' as' hts' hsrest
            (fun a ha => hawf a (List.mem_cons_of_mem _ ha))
            (fun a ha => matchGs a (List.mem_cons_of_mem _ ha))
          refine ⟨by simp [restoreChildren, tilesList, ht0, h1], ?_, ?_⟩
          · intro x hx hxt
            simp only [restoreChildren, List.mem_cons] at hx
            rcases hx with rfl | hmem
            · exact hf0
            · exact h2 x hmem hxt
          · intro x hx a hxa
            simp only [restoreChildren, List.mem_cons] at hx
            rcases hx with rfl | hmem
            · rw [ht0] at hxa
              cases hxa
              exact ⟨hw0, hh0⟩
            · exact h3 x hmem a hxa
end

theorem Tree.restoreTileSizes_wf_of_shape {t : Tree} {before after : Cell}
    (nd : t.owned.Nodup) (ht : t.tiles = some before)
    (shape : after.shape = before.shape) (wf : WF after) :
    (t.restoreTileSizes (after.panes 0 0)).tiles = some after ∧
      (t.restoreTileSizes (after.panes 0 0)).geometryFits = true ∧
      (t.restoreTileSizes (after.panes 0 0)).geometry.w = after.sx ∧
      (t.restoreTileSizes (after.panes 0 0)).geometry.h = after.sy := by
  have ndBefore : before.paneIds.Nodup := (t.tiles_paneIds_sublist before ht).nodup nd
  have ndAfter : after.paneIds.Nodup := by
    rw [LayoutIds.ids_of_shape shape]
    exact ndBefore
  exact t.restoreTileSizes_spec (after.panes 0 0) before after ht shape wf
    (fun _ _ _ mem => lookup_panes_dims ndAfter mem)

theorem Tree.clampFloat_spec (t : Tree) (width height : Nat) (pad : Nat → Nat)
    (hw : width < 4294967296) (hh : height < 4294967296) (b : t.Bounded) :
    (t.clampFloat width height pad).paneClasses = t.paneClasses ∧
      (t.clampFloat width height pad).tiles = t.tiles ∧
      (t.clampFloat width height pad).geometryFits = t.geometryFits ∧
      (t.clampFloat width height pad).Bounded := by
  unfold clampFloat
  generalize t.leaves.filter (fun x => x.2.2) = entries
  have step : ∀ (acc : Tree) (entries : List (Nat × Rect × Bool)),
      acc.Bounded →
      let out := entries.foldl (fun root entry =>
        let padding := pad entry.1
        let clamp := fun extent size coordinate =>
          let size := max 1 (min size (extent - 2 * padding))
          let edge := (coordinate + size + padding) % 4294967296
          let coordinate := if edge > extent then
            if size + 2 * padding >= extent then padding else extent - size - padding
          else coordinate
          (coordinate, size)
        let (x, w) := clamp width entry.2.1.w entry.2.1.x
        let (y, h) := clamp height entry.2.1.h entry.2.1.y
        root.editFloat entry.1 (fun _ => ⟨x, y, w, h⟩)) acc
      out.paneClasses = acc.paneClasses ∧ out.tiles = acc.tiles ∧
        out.geometryFits = acc.geometryFits ∧ out.Bounded := by
    intro acc entries
    induction entries generalizing acc with
    | nil => intro hb; exact ⟨rfl, rfl, rfl, hb⟩
    | cons entry rest ih =>
      intro hb
      simp only [List.foldl_cons]
      have hfs : ∀ x y, FloatSize ⟨x, y, max 1 (min entry.2.1.w (width - 2 * pad entry.1)),
          max 1 (min entry.2.1.h (height - 2 * pad entry.1))⟩ := fun x y => by
        dsimp only [FloatSize]
        omega
      let padding := pad entry.1
      let clamp := fun extent size coordinate =>
        let size := max 1 (min size (extent - 2 * padding))
        let edge := (coordinate + size + padding) % 4294967296
        let coordinate := if edge > extent then
          if size + 2 * padding >= extent then padding else extent - size - padding
        else coordinate
        (coordinate, size)
      let p1 := clamp width entry.2.1.w entry.2.1.x
      let p2 := clamp height entry.2.1.h entry.2.1.y
      have hb' : (acc.editFloat entry.1 (fun _ => ⟨p1.1, p2.1, p1.2, p2.2⟩)).Bounded :=
        acc.bounded_editFloat entry.1 _ hb (fun _ _ => hfs p1.1 p2.1)
      obtain ⟨hc, ht, hf, hbd⟩ := ih (acc.editFloat entry.1 (fun _ => ⟨p1.1, p2.1, p1.2, p2.2⟩)) hb'
      exact ⟨hc.trans (acc.classes_editFloat _ _), ht.trans (acc.tiles_editFloat _ _),
        hf.trans (acc.geometryFits_editFloat _ _), hbd⟩
  exact step t entries b

end Tmuxspec.Floating
