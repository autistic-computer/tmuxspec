import Tmuxspec.Layout.FloatingEditThm
import Tmuxspec.Layout.JsonRefitThm

namespace Tmuxspec.Floating

theorem mem_leavesList_iff {cs : List Tree} {p : Nat × Rect × Bool} :
    p ∈ Tree.leavesList cs ↔ ∃ c ∈ cs, p ∈ c.leaves := by
  induction cs with
  | nil => simp [Tree.leavesList]
  | cons c cs ih =>
    simp only [Tree.leavesList, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (hp | ⟨x, hx, hpx⟩)
      · exact ⟨c, Or.inl rfl, hp⟩
      · exact ⟨x, Or.inr hx, hpx⟩
    · rintro ⟨x, rfl | hx, hpx⟩
      · exact Or.inl hpx
      · exact Or.inr ⟨x, hx, hpx⟩

theorem mem_leavesList_of_mem {cs : List Tree} {c : Tree} {p : Nat × Rect × Bool}
    (hc : c ∈ cs) (hp : p ∈ c.leaves) : p ∈ Tree.leavesList cs :=
  mem_leavesList_iff.mpr ⟨c, hc, hp⟩

theorem foldl_treeSpan_reverse (d : Dir) (xs : List Tree) :
    xs.reverse.foldl (fun s c => s + dimension c.geometry d + 1) 0 =
      xs.foldl (fun s c => s + dimension c.geometry d + 1) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, foldl_treeSpan_append, foldl_treeSpan_cons, List.foldl_nil, ih]
    omega

theorem foldl_treeSpan_ge_len (d : Dir) (xs : List Tree) :
    xs.length ≤ xs.foldl (fun s c => s + dimension c.geometry d + 1) 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_treeSpan_cons]
    simp only [List.length_cons]
    omega

theorem childrenGeometryFits_append (xs ys : List Tree) (axis : Dir) (cross : Nat) :
    Tree.childrenGeometryFits (xs ++ ys) axis cross =
      (Tree.childrenGeometryFits xs axis cross && Tree.childrenGeometryFits ys axis cross) := by
  induction xs with
  | nil => simp [Tree.childrenGeometryFits]
  | cons x xs ih =>
    simp only [List.cons_append, Tree.childrenGeometryFits, ih, Bool.and_assoc]

theorem childrenGeometryFits_reverse (xs : List Tree) (axis : Dir) (cross : Nat) :
    Tree.childrenGeometryFits xs.reverse axis cross = Tree.childrenGeometryFits xs axis cross := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, childrenGeometryFits_append, Tree.childrenGeometryFits,
      Bool.true_and, ih, Bool.and_comm]

theorem Tree.tiled_node_iff (d : Dir) (r : Rect) (cs : List Tree) :
    (Tree.node d r cs).tiled = true ↔ cs.filter Tree.tiled ≠ [] := by
  cases htl : tilesList cs with
  | nil =>
    have hf := (tilesList_empty_iff cs).mp htl
    simp [Tree.tiled, Tree.tiles, htl, hf]
  | cons c rest =>
    have hne : cs.filter Tree.tiled ≠ [] := by
      intro hf
      have := (tilesList_empty_iff cs).mpr hf
      rw [this] at htl
      cases htl
    cases rest <;> simp [Tree.tiled, Tree.tiles, htl, hne]

theorem Tree.tiled_node_false_iff (d : Dir) (r : Rect) (cs : List Tree) :
    (Tree.node d r cs).tiled = false ↔ cs.filter Tree.tiled = [] := by
  cases ht : (Tree.node d r cs).tiled with
  | true =>
    have hne := (tiled_node_iff d r cs).mp ht
    simp [hne]
  | false =>
    simp only [true_iff]
    cases hf : cs.filter Tree.tiled with
    | nil => rfl
    | cons _ _ =>
      have hne : cs.filter Tree.tiled ≠ [] := by rw [hf]; simp
      have := (tiled_node_iff d r cs).mpr hne
      rw [ht] at this
      cases this

theorem Tree.untiled_geometryFits {t : Tree} (h : t.tiled = false) :
    t.geometryFits = true := by
  cases t with
  | pane _ _ _ => rfl
  | node d r cs =>
    have hf := (tiled_node_false_iff d r cs).mp h
    simp [geometryFits, hf]

mutual
theorem Tree.untiled_all_float (t : Tree) (h : t.tiled = false) :
    ∀ p ∈ t.leaves, p.2.2 = true := by
  cases t with
  | pane id r fl =>
    intro p hp
    simp only [leaves, List.mem_singleton] at hp
    subst p
    cases fl
    · simp [tiled, tiles] at h
    · rfl
  | node d r cs =>
    have hf := (tiled_node_false_iff d r cs).mp h
    have hall : ∀ c ∈ cs, c.tiled = false := by
      intro c hc
      cases hct : c.tiled with
      | false => rfl
      | true =>
        have hmem : c ∈ cs.filter Tree.tiled := List.mem_filter.mpr ⟨hc, hct⟩
        rw [hf] at hmem
        cases hmem
    exact untiled_all_float_list cs hall
theorem Tree.untiled_all_float_list (cs : List Tree) (h : ∀ c ∈ cs, c.tiled = false) :
    ∀ p ∈ leavesList cs, p.2.2 = true := by
  cases cs with
  | nil => intro p hp; cases hp
  | cons c cs =>
    intro p hp
    simp only [leavesList, List.mem_append] at hp
    rcases hp with hp | hp
    · exact untiled_all_float c (h c (by simp)) p hp
    · exact untiled_all_float_list cs (fun x hx => h x (List.mem_cons_of_mem _ hx)) p hp
end

theorem Tree.untiled_tiledPos {t : Tree} (h : t.tiled = false) : t.TiledPos := by
  intro p hp hfl
  have := untiled_all_float t h p hp
  rw [hfl] at this
  cases this

theorem Tree.isPane_true_iff {t : Tree} {id : Nat} :
    t.isPane id = true ↔ ∃ r f, t = .pane id r f := by
  cases t with
  | pane key r f =>
    simp only [isPane, beq_iff_eq]
    constructor
    · intro h; exact ⟨r, f, by rw [h]⟩
    · rintro ⟨r', f', h⟩; cases h; rfl
  | node d r cs =>
    simp [isPane]

theorem List.lookup_map_snd {α β γ : Type} [BEq α] (f : β → γ) (xs : List (α × β)) (k : α) :
    (xs.map (fun (a, b) => (a, f b))).lookup k = (xs.lookup k).map f := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.lookup]
    cases (k == p.1) <;> simp [ih]

theorem Tree.isFloat_eq_classes_lookup (t : Tree) (id : Nat) :
    t.isFloat id = (t.paneClasses.lookup id == some true) := by
  unfold isFloat lookup paneClasses
  have h : (t.leaves.map (fun (a, _, b) => (a, b))).lookup id = (t.leaves.lookup id).map Prod.snd :=
    List.lookup_map_snd Prod.snd t.leaves id
  rw [h]
  cases t.leaves.lookup id with
  | none => rfl
  | some p => cases p.2 <;> rfl

theorem Tree.isFloat_of_classes {t₁ t₂ : Tree} (h : t₁.paneClasses = t₂.paneClasses) (id : Nat) :
    t₁.isFloat id = t₂.isFloat id := by
  rw [isFloat_eq_classes_lookup, isFloat_eq_classes_lookup, h]

theorem Tree.mem_owned_iff_lookup_isSome (t : Tree) (id : Nat) :
    id ∈ t.owned ↔ (t.lookup id).isSome = true := by
  unfold owned lookup
  induction t.leaves with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, List.lookup]
    cases h : (id == p.1) with
    | true =>
      have heq := beq_iff_eq.mp h
      simp [heq]
    | false =>
      have hne : id ≠ p.1 := fun heq => by simp [heq] at h
      simp [hne, ih]

theorem Tree.isFloat_mem_owned {t : Tree} {id : Nat} (h : t.isFloat id = true) :
    id ∈ t.owned := by
  rw [mem_owned_iff_lookup_isSome]
  unfold isFloat at h
  cases hl : t.lookup id with
  | none => simp [hl] at h
  | some p => rfl

theorem Tree.lookup_eq_some_true_iff {t : Tree} {id : Nat} :
    t.isFloat id = true ↔ ∃ r, t.lookup id = some (r, true) := by
  unfold isFloat
  cases hl : t.lookup id with
  | none => simp
  | some p =>
    cases p with
    | mk r fl =>
      cases fl <;> simp

mutual
theorem Tree.grow_spec (t : Tree) (d : Dir) (n : Nat) (ht : t.tiled = true)
    (fits : t.geometryFits = true) (pos : t.TiledPos) (bd : t.Bounded) :
    (t.grow d n).paneClasses = t.paneClasses ∧
      (t.grow d n).tiled = true ∧
      (t.grow d n).geometryFits = true ∧
      (t.grow d n).TiledPos ∧
      (t.grow d n).Bounded ∧
      dimension (t.grow d n).geometry d = dimension t.geometry d + n ∧
      dimension (t.grow d n).geometry d.flip = dimension t.geometry d.flip := by
  cases t with
  | pane id r fl =>
    cases fl with
    | true => simp [tiled, tiles] at ht
    | false =>
      have hpos := pos (id, r, false) (by simp [leaves]) rfl
      dsimp only at hpos
      refine ⟨rfl, rfl, rfl, ?_, ?_, dimension_withSize_same r d _, dimension_withSize_flip r d _⟩
      · intro p hp _
        simp only [grow, leaves, List.mem_singleton] at hp
        subst p
        cases d <;> simp [withSize, dimension, pick] <;> omega
      · intro p hp hfl
        simp only [grow, leaves, List.mem_singleton] at hp
        subst p
        cases hfl
  | node axis r cs =>
    have hfiltNe := (tiled_node_iff axis r cs).mp ht
    have hcountPos : 0 < (cs.filter Tree.tiled).length := by
      cases h : cs.filter Tree.tiled with
      | nil => exact absurd h hfiltNe
      | cons _ _ => simp
    have hfits' : (cs.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry axis + 1) 0 - 1 =
        dimension r axis ∧ childrenGeometryFits cs axis (dimension r axis.flip) = true := by
      have hempty : (cs.filter Tree.tiled).isEmpty = false := by
        cases h : cs.filter Tree.tiled with
        | nil => exact absurd h hfiltNe
        | cons _ _ => rfl
      simpa [geometryFits, hempty] using fits
    have hkidsFits : ∀ c ∈ cs, c.tiled = true →
        dimension c.geometry axis.flip = dimension r axis.flip ∧ c.geometryFits = true :=
      (childrenGeometryFits_iff cs axis (dimension r axis.flip)).mp hfits'.2
    have hkidsPos : ∀ c ∈ cs, c.TiledPos := by
      intro c hc p hp hfl
      exact pos p (mem_leavesList_of_mem hc hp) hfl
    have hkidsBd : ∀ c ∈ cs, c.Bounded := by
      intro c hc p hp hfl
      exact bd p (mem_leavesList_of_mem hc hp) hfl
    by_cases hsame : axis = d
    · subst hsame
      have hremLe : n % (cs.filter Tree.tiled).length ≤ (cs.filter Tree.tiled).length :=
        Nat.le_of_lt (Nat.mod_lt n hcountPos)
      obtain ⟨hcls, hlen, hspan, hcross, hpos', hbd'⟩ :=
        growChildren_same cs axis (n / (cs.filter Tree.tiled).length)
          (n % (cs.filter Tree.tiled).length) (dimension r axis.flip)
          hremLe hkidsFits hkidsPos hkidsBd
      have hdiv : n / (cs.filter Tree.tiled).length * (cs.filter Tree.tiled).length +
          n % (cs.filter Tree.tiled).length = n := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod n (cs.filter Tree.tiled).length
      have hne' : (growChildren cs axis (n / (cs.filter Tree.tiled).length)
          (n % (cs.filter Tree.tiled).length)).filter Tree.tiled ≠ [] := by
        intro hemp
        rw [hemp, List.length_nil] at hlen
        omega
      have hempty' : ((growChildren cs axis (n / (cs.filter Tree.tiled).length)
          (n % (cs.filter Tree.tiled).length)).filter Tree.tiled).isEmpty = false := by
        cases h : (growChildren cs axis (n / (cs.filter Tree.tiled).length)
            (n % (cs.filter Tree.tiled).length)).filter Tree.tiled with
        | nil => exact absurd h hne'
        | cons _ _ => rfl
      have hge1 : 1 ≤ (cs.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry axis + 1) 0 :=
        Nat.le_trans hcountPos (foldl_treeSpan_ge_len axis _)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [grow, beq_self_eq_true, ite_true, paneClasses, leaves, List.map_map]
        exact hcls
      · simp only [grow, beq_self_eq_true, ite_true]
        exact (tiled_node_iff axis _ _).mpr hne'
      · simp only [grow, beq_self_eq_true, ite_true, geometryFits, hempty', Bool.false_or,
          Bool.and_eq_true, beq_iff_eq, dimension_withSize_same, dimension_withSize_flip]
        refine ⟨?_, (childrenGeometryFits_iff _ _ _).mpr hcross⟩
        rw [hspan]
        omega
      · simp only [grow, beq_self_eq_true, ite_true]
        exact hpos'
      · simp only [grow, beq_self_eq_true, ite_true]
        exact hbd'
      · simp only [grow, beq_self_eq_true, ite_true, geometry, dimension_withSize_same]
      · simp only [grow, beq_self_eq_true, ite_true, geometry, dimension_withSize_flip]
    · have hflip : d = axis.flip := by cases axis <;> cases d <;> simp_all [Dir.flip]
      have hbeq : (axis == d) = false := by cases axis <;> cases d <;> simp at hsame ⊢
      obtain ⟨hcls, hlen, hspan, hcross, hpos', hbd'⟩ :=
        growChildren_cross cs axis d n (dimension r axis.flip) hsame hkidsFits hkidsPos hkidsBd
      have hne' : (growChildren cs d n 0).filter Tree.tiled ≠ [] := by
        intro hemp
        rw [hemp, List.length_nil] at hlen
        omega
      have hempty' : ((growChildren cs d n 0).filter Tree.tiled).isEmpty = false := by
        cases h : (growChildren cs d n 0).filter Tree.tiled with
        | nil => exact absurd h hne'
        | cons _ _ => rfl
      have hdimAxis : dimension (withSize r d (dimension r d + n)) axis = dimension r axis := by
        rw [hflip]
        cases axis <;> rfl
      have hdimFlip : dimension (withSize r d (dimension r d + n)) axis.flip = dimension r axis.flip + n := by
        rw [hflip, dimension_withSize_same]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [grow, hbeq, Bool.false_eq_true, ite_false, paneClasses, leaves]
        exact hcls
      · simp only [grow, hbeq, Bool.false_eq_true, ite_false]
        exact (tiled_node_iff axis _ _).mpr hne'
      · simp only [grow, hbeq, Bool.false_eq_true, ite_false, geometryFits, hempty', Bool.false_or,
          Bool.and_eq_true, beq_iff_eq, hdimAxis, hdimFlip]
        exact ⟨by rw [hspan]; exact hfits'.1, (childrenGeometryFits_iff _ _ _).mpr hcross⟩
      · simp only [grow, hbeq, Bool.false_eq_true, ite_false]
        exact hpos'
      · simp only [grow, hbeq, Bool.false_eq_true, ite_false]
        exact hbd'
      · simp only [grow, hbeq, Bool.false_eq_true, ite_false, geometry, dimension_withSize_same]
      · simp only [grow, hbeq, Bool.false_eq_true, ite_false, geometry, dimension_withSize_flip]
theorem Tree.growChildren_same (cs : List Tree) (d : Dir) (base rem cross : Nat)
    (hrem : rem ≤ (cs.filter Tree.tiled).length)
    (hfits : ∀ c ∈ cs, c.tiled = true → dimension c.geometry d.flip = cross ∧ c.geometryFits = true)
    (hpos : ∀ c ∈ cs, c.TiledPos) (hbd : ∀ c ∈ cs, c.Bounded) :
    (leavesList (growChildren cs d base rem)).map (fun (id, _, f) => (id, f)) =
        (leavesList cs).map (fun (id, _, f) => (id, f)) ∧
      ((growChildren cs d base rem).filter Tree.tiled).length = (cs.filter Tree.tiled).length ∧
      ((growChildren cs d base rem).filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0 =
        (cs.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0 +
          base * (cs.filter Tree.tiled).length + rem ∧
      (∀ c ∈ growChildren cs d base rem, c.tiled = true →
        dimension c.geometry d.flip = cross ∧ c.geometryFits = true) ∧
      (∀ p ∈ leavesList (growChildren cs d base rem), p.2.2 = false → 1 ≤ p.2.1.w ∧ 1 ≤ p.2.1.h) ∧
      (∀ p ∈ leavesList (growChildren cs d base rem), p.2.2 = true → FloatSize p.2.1) := by
  cases cs with
  | nil =>
    simp only [List.filter_nil, List.length_nil] at hrem
    have hr0 : rem = 0 := by omega
    subst hr0
    simp [growChildren, leavesList]
  | cons c cs =>
    cases hct : c.tiled with
    | false =>
      have hrem' : rem ≤ (cs.filter Tree.tiled).length := by
        simpa [List.filter_cons, hct] using hrem
      obtain ⟨hcls, hlen, hspan, hcross, hpos', hbd'⟩ :=
        growChildren_same cs d base rem cross hrem'
          (fun x hx => hfits x (List.mem_cons_of_mem _ hx))
          (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
          (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [growChildren, hct, leavesList, hcls]
      · simp [growChildren, hct, hlen]
      · simp [growChildren, hct, hspan]
      · intro x hx hxt
        simp only [growChildren, hct, Bool.false_eq_true, ite_false, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · rw [hct] at hxt; cases hxt
        · exact hcross x hmem hxt
      · intro p hp hfl
        simp only [growChildren, hct, Bool.false_eq_true, ite_false, leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hpos c (by simp) p hp hfl
        · exact hpos' p hp hfl
      · intro p hp hfl
        simp only [growChildren, hct, Bool.false_eq_true, ite_false, leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hbd c (by simp) p hp hfl
        · exact hbd' p hp hfl
    | true =>
      have hcf := hfits c (by simp) hct
      have hrem' : rem - 1 ≤ (cs.filter Tree.tiled).length := by
        simp only [List.filter_cons, hct, ite_true, List.length_cons] at hrem
        omega
      let inc := base + if rem > 0 then 1 else 0
      obtain ⟨hcCls, hcTiled, hcFit, hcPos, hcBd, hcDim, hcFlip⟩ :=
        grow_spec c d inc hct hcf.2 (hpos c (by simp)) (hbd c (by simp))
      dsimp only [inc, paneClasses] at hcCls hcTiled hcFit hcPos hcBd hcDim hcFlip
      obtain ⟨hcls, hlen, hspan, hcross, hpos', hbd'⟩ :=
        growChildren_same cs d base (rem - 1) cross hrem'
          (fun x hx => hfits x (List.mem_cons_of_mem _ hx))
          (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
          (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [growChildren, hct, ite_true, leavesList, List.map_append]
        rw [hcCls, hcls]
      · simp only [growChildren, hct, ite_true, List.filter_cons, hcTiled, ite_true, List.length_cons, hlen]
      · simp only [growChildren, hct, ite_true, List.filter_cons, hcTiled, ite_true,
          foldl_treeSpan_cons, List.length_cons, hspan, hcDim]
        split <;> (rw [Nat.mul_succ]; omega)
      · intro x hx hxt
        simp only [growChildren, hct, ite_true, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact ⟨hcFlip.trans hcf.1, hcFit⟩
        · exact hcross x hmem hxt
      · intro p hp hfl
        simp only [growChildren, hct, ite_true, leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hcPos p hp hfl
        · exact hpos' p hp hfl
      · intro p hp hfl
        simp only [growChildren, hct, ite_true, leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hcBd p hp hfl
        · exact hbd' p hp hfl
theorem Tree.growChildren_cross (cs : List Tree) (axis d : Dir) (n cross : Nat) (hne : axis ≠ d)
    (hfits : ∀ c ∈ cs, c.tiled = true → dimension c.geometry axis.flip = cross ∧ c.geometryFits = true)
    (hpos : ∀ c ∈ cs, c.TiledPos) (hbd : ∀ c ∈ cs, c.Bounded) :
    (leavesList (growChildren cs d n 0)).map (fun (id, _, f) => (id, f)) =
        (leavesList cs).map (fun (id, _, f) => (id, f)) ∧
      ((growChildren cs d n 0).filter Tree.tiled).length = (cs.filter Tree.tiled).length ∧
      ((growChildren cs d n 0).filter Tree.tiled).foldl (fun s c => s + dimension c.geometry axis + 1) 0 =
        (cs.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry axis + 1) 0 ∧
      (∀ c ∈ growChildren cs d n 0, c.tiled = true →
        dimension c.geometry axis.flip = cross + n ∧ c.geometryFits = true) ∧
      (∀ p ∈ leavesList (growChildren cs d n 0), p.2.2 = false → 1 ≤ p.2.1.w ∧ 1 ≤ p.2.1.h) ∧
      (∀ p ∈ leavesList (growChildren cs d n 0), p.2.2 = true → FloatSize p.2.1) := by
  cases cs with
  | nil => simp [growChildren, leavesList]
  | cons c cs =>
    cases hct : c.tiled with
    | false =>
      obtain ⟨hcls, hlen, hspan, hcross, hpos', hbd'⟩ :=
        growChildren_cross cs axis d n cross hne
          (fun x hx => hfits x (List.mem_cons_of_mem _ hx))
          (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
          (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [growChildren, hct, leavesList, hcls]
      · simp [growChildren, hct, hlen]
      · simp [growChildren, hct, hspan]
      · intro x hx hxt
        simp only [growChildren, hct, Bool.false_eq_true, ite_false, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · rw [hct] at hxt; cases hxt
        · exact hcross x hmem hxt
      · intro p hp hfl
        simp only [growChildren, hct, Bool.false_eq_true, ite_false, leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hpos c (by simp) p hp hfl
        · exact hpos' p hp hfl
      · intro p hp hfl
        simp only [growChildren, hct, Bool.false_eq_true, ite_false, leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hbd c (by simp) p hp hfl
        · exact hbd' p hp hfl
    | true =>
      have hcf := hfits c (by simp) hct
      have hflip : d = axis.flip := by cases axis <;> cases d <;> simp_all [Dir.flip]
      have hflip2 : d.flip = axis := by rw [hflip]; cases axis <;> rfl
      obtain ⟨hcCls, hcTiled, hcFit, hcPos, hcBd, hcDim, hcFlip⟩ :=
        grow_spec c d n hct hcf.2 (hpos c (by simp)) (hbd c (by simp))
      obtain ⟨hcls, hlen, hspan, hcross, hpos', hbd'⟩ :=
        growChildren_cross cs axis d n cross hne
          (fun x hx => hfits x (List.mem_cons_of_mem _ hx))
          (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
          (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
      have h0 : n + (if 0 > 0 then 1 else 0) = n := Nat.add_zero n
      dsimp only [paneClasses] at hcCls
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [growChildren, hct, ite_true, leavesList, List.map_append, h0, Nat.zero_sub]
        rw [hcCls, hcls]
      · simp only [growChildren, hct, ite_true, List.filter_cons, h0, Nat.zero_sub, hcTiled,
          List.length_cons, hlen]
      · simp only [growChildren, hct, ite_true, List.filter_cons, h0, Nat.zero_sub, hcTiled,
          foldl_treeSpan_cons, hspan]
        have hax : dimension (c.grow d n).geometry axis = dimension c.geometry axis := by
          simpa [hflip2] using hcFlip
        rw [hax]
      · intro x hx hxt
        simp only [growChildren, hct, ite_true, h0, Nat.zero_sub, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · refine ⟨?_, hcFit⟩
          have hax : dimension (c.grow d n).geometry axis.flip = dimension c.geometry axis.flip + n := by
            simpa [hflip] using hcDim
          rw [hax, hcf.1]
        · exact hcross x hmem hxt
      · intro p hp hfl
        simp only [growChildren, hct, ite_true, h0, Nat.zero_sub, leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hcPos p hp hfl
        · exact hpos' p hp hfl
      · intro p hp hfl
        simp only [growChildren, hct, ite_true, h0, Nat.zero_sub, leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hcBd p hp hfl
        · exact hbd' p hp hfl
end

theorem Tree.growLeftmost_none_iff (cs : List Tree) (d : Dir) (n : Nat) :
    growLeftmost cs d n = none ↔ cs.filter Tree.tiled = [] := by
  induction cs with
  | nil => simp [growLeftmost]
  | cons c cs ih =>
    simp only [growLeftmost, List.filter_cons]
    cases hct : c.tiled <;> simp [hct, ih]

theorem Tree.growLeftmost_spec {cs out : List Tree} {d : Dir} {n cross : Nat}
    (h : growLeftmost cs d n = some out)
    (hfits : ∀ c ∈ cs, c.tiled = true → dimension c.geometry d.flip = cross ∧ c.geometryFits = true)
    (hpos : ∀ c ∈ cs, c.TiledPos) (hbd : ∀ c ∈ cs, c.Bounded) :
    (leavesList out).map (fun (id, _, f) => (id, f)) = (leavesList cs).map (fun (id, _, f) => (id, f)) ∧
      (out.filter Tree.tiled).length = (cs.filter Tree.tiled).length ∧
      1 ≤ (out.filter Tree.tiled).length ∧
      (out.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0 =
        (cs.filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0 + n ∧
      (∀ c ∈ out, c.tiled = true → dimension c.geometry d.flip = cross ∧ c.geometryFits = true) ∧
      (∀ p ∈ leavesList out, p.2.2 = false → 1 ≤ p.2.1.w ∧ 1 ≤ p.2.1.h) ∧
      (∀ p ∈ leavesList out, p.2.2 = true → FloatSize p.2.1) := by
  induction cs generalizing out with
  | nil => simp [growLeftmost] at h
  | cons c cs ih =>
    simp only [growLeftmost] at h
    cases hct : c.tiled with
    | true =>
      simp only [hct, ite_true, Option.some.injEq] at h
      subst out
      have hcf := hfits c (by simp) hct
      obtain ⟨hcCls, hcTiled, hcFit, hcPos, hcBd, hcDim, hcFlip⟩ :=
        grow_spec c d n hct hcf.2 (hpos c (by simp)) (hbd c (by simp))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [leavesList, List.map_append]
        exact congrArg (· ++ _) hcCls
      · simp [hcTiled, hct]
      · simp [hcTiled]
      · simp only [List.filter_cons, hcTiled, hct, ite_true, foldl_treeSpan_cons, hcDim]
        omega
      · intro x hx hxt
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact ⟨hcFlip.trans hcf.1, hcFit⟩
        · exact hfits x (List.mem_cons_of_mem _ hmem) hxt
      · intro p hp hfl
        simp only [leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hcPos p hp hfl
        · obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
          exact hpos x (List.mem_cons_of_mem _ hx) p hpx hfl
      · intro p hp hfl
        simp only [leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hcBd p hp hfl
        · obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
          exact hbd x (List.mem_cons_of_mem _ hx) p hpx hfl
    | false =>
      simp only [hct, Bool.false_eq_true, ite_false] at h
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hcls, hlen, hge, hspan, hcross, hpos', hbd'⟩ :=
        ih hrest
          (fun x hx => hfits x (List.mem_cons_of_mem _ hx))
          (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
          (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [leavesList, hcls]
      · simp [hct, hlen]
      · simp [hct, hge]
      · simp [hct, hspan]
      · intro x hx hxt
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · rw [hct] at hxt; cases hxt
        · exact hcross x hmem hxt
      · intro p hp hfl
        simp only [leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hpos c (by simp) p hp hfl
        · exact hpos' p hp hfl
      · intro p hp hfl
        simp only [leavesList, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hbd c (by simp) p hp hfl
        · exact hbd' p hp hfl

theorem Tree.leavesList_append (xs ys : List Tree) :
    leavesList (xs ++ ys) = leavesList xs ++ leavesList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [leavesList, ih, List.append_assoc]

theorem Tree.leavesList_reverse_classes (xs : List Tree) :
    (leavesList xs.reverse).map (fun (id, _, f) => (id, f)) =
      (xs.reverse.map (fun c => c.paneClasses)).flatten := by
  induction xs.reverse with
  | nil => rfl
  | cons x rest ih =>
    simp [leavesList, paneClasses, ih]

theorem Tree.redistribute_none_iff (past next : List Tree) (d : Dir) (n : Nat) :
    redistribute past next d n = none ↔
      past.filter Tree.tiled = [] ∧ next.filter Tree.tiled = [] := by
  unfold redistribute
  cases h1 : growLeftmost next d n with
  | some cs =>
    have hne : next.filter Tree.tiled ≠ [] := by
      intro hemp
      have := (growLeftmost_none_iff next d n).mpr hemp
      rw [this] at h1
      cases h1
    simp [hne]
  | none =>
    have hn := (growLeftmost_none_iff next d n).mp h1
    cases h2 : growLeftmost past d n with
    | some cs =>
      have hne : past.filter Tree.tiled ≠ [] := by
        intro hemp
        have := (growLeftmost_none_iff past d n).mpr hemp
        rw [this] at h2
        cases h2
      simp [hne]
    | none =>
      have hp := (growLeftmost_none_iff past d n).mp h2
      simp [hp, hn]

theorem Tree.growLeftmost_map_classes_rev {cs out : List Tree} {d : Dir} {n : Nat}
    (h : growLeftmost cs d n = some out)
    (hfits : ∀ c ∈ cs, c.tiled = true → c.geometryFits = true)
    (hpos : ∀ c ∈ cs, c.TiledPos) (hbd : ∀ c ∈ cs, c.Bounded) :
    out.map Tree.paneClasses = cs.map Tree.paneClasses := by
  induction cs generalizing out with
  | nil => simp [growLeftmost] at h
  | cons c cs ih =>
    simp only [growLeftmost] at h
    cases hct : c.tiled with
    | true =>
      simp only [hct, ite_true, Option.some.injEq] at h
      subst out
      have hspec := grow_spec c d n hct (hfits c (by simp) hct) (hpos c (by simp)) (hbd c (by simp))
      simp [hspec.1]
    | false =>
      simp only [hct, Bool.false_eq_true, ite_false] at h
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ih hrest (fun x hx => hfits x (List.mem_cons_of_mem _ hx))
        (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
        (fun x hx => hbd x (List.mem_cons_of_mem _ hx))]

theorem Tree.leavesList_classes_eq_flatten (xs : List Tree) :
    (leavesList xs).map (fun (id, _, f) => (id, f)) = (xs.map Tree.paneClasses).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [leavesList, paneClasses, ih]

theorem Tree.redistribute_spec {past next past' next' : List Tree} {d : Dir} {n cross : Nat}
    (h : redistribute past next d n = some (past', next'))
    (hfitsP : ∀ c ∈ past, c.tiled = true → dimension c.geometry d.flip = cross ∧ c.geometryFits = true)
    (hfitsN : ∀ c ∈ next, c.tiled = true → dimension c.geometry d.flip = cross ∧ c.geometryFits = true)
    (hposP : ∀ c ∈ past, c.TiledPos) (hposN : ∀ c ∈ next, c.TiledPos)
    (hbdP : ∀ c ∈ past, c.Bounded) (hbdN : ∀ c ∈ next, c.Bounded) :
    past'.map Tree.paneClasses = past.map Tree.paneClasses ∧
      next'.map Tree.paneClasses = next.map Tree.paneClasses ∧
      1 ≤ ((past'.reverse ++ next').filter Tree.tiled).length ∧
      ((past'.reverse ++ next').filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0 =
        ((past.reverse ++ next).filter Tree.tiled).foldl (fun s c => s + dimension c.geometry d + 1) 0 + n ∧
      (∀ c ∈ past'.reverse ++ next', c.tiled = true →
        dimension c.geometry d.flip = cross ∧ c.geometryFits = true) ∧
      (∀ p ∈ leavesList (past'.reverse ++ next'), p.2.2 = false → 1 ≤ p.2.1.w ∧ 1 ≤ p.2.1.h) ∧
      (∀ p ∈ leavesList (past'.reverse ++ next'), p.2.2 = true → FloatSize p.2.1) := by
  unfold redistribute at h
  cases h1 : growLeftmost next d n with
  | some cs =>
    simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, _, hge, hspan, hcross, hpos', hbd'⟩ :=
      growLeftmost_spec h1 hfitsN hposN hbdN
    have hmapN := growLeftmost_map_classes_rev h1 (fun c hc ht => (hfitsN c hc ht).2) hposN hbdN
    refine ⟨rfl, hmapN, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.filter_append, List.length_append]
      omega
    · simp only [List.filter_append, foldl_treeSpan_append, hspan]
      omega
    · intro c hc hct
      rcases List.mem_append.mp hc with hc | hc
      · exact hfitsP c (List.mem_reverse.mp hc) hct
      · exact hcross c hc hct
    · intro p hp hfl
      rw [leavesList_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
        exact hposP x (List.mem_reverse.mp hx) p hpx hfl
      · exact hpos' p hp hfl
    · intro p hp hfl
      rw [leavesList_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
        exact hbdP x (List.mem_reverse.mp hx) p hpx hfl
      · exact hbd' p hp hfl
  | none =>
    simp only [h1] at h
    obtain ⟨ps, h2, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    obtain ⟨_, _, hge, hspan, hcross, hpos', hbd'⟩ :=
      growLeftmost_spec h2 hfitsP hposP hbdP
    have hmapP := growLeftmost_map_classes_rev h2 (fun c hc ht => (hfitsP c hc ht).2) hposP hbdP
    refine ⟨hmapP, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.filter_append, List.filter_reverse, List.length_append, List.length_reverse]
      omega
    · simp only [List.filter_append, List.filter_reverse, foldl_treeSpan_append,
        foldl_treeSpan_reverse, hspan]
      omega
    · intro c hc hct
      rcases List.mem_append.mp hc with hc | hc
      · exact hcross c (List.mem_reverse.mp hc) hct
      · exact hfitsN c hc hct
    · intro p hp hfl
      rw [leavesList_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
        exact hpos' p (mem_leavesList_of_mem (List.mem_reverse.mp hx) hpx) hfl
      · obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
        exact hposN x hx p hpx hfl
    · intro p hp hfl
      rw [leavesList_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
        exact hbd' p (mem_leavesList_of_mem (List.mem_reverse.mp hx) hpx) hfl
      · obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
        exact hbdN x hx p hpx hfl

def extractClasses (id : Nat) (convert : Option Rect) (cls : List (Nat × Bool)) : List (Nat × Bool) :=
  match convert with
  | some _ => cls.map (fun p => if p.1 == id then (p.1, true) else p)
  | none => cls.filter (fun p => p.1 != id)

theorem extractClasses_append (id : Nat) (convert : Option Rect) (xs ys : List (Nat × Bool)) :
    extractClasses id convert (xs ++ ys) =
      extractClasses id convert xs ++ extractClasses id convert ys := by
  cases convert <;> simp [extractClasses]

theorem extractClasses_unchanged {id : Nat} {convert : Option Rect} {cls : List (Nat × Bool)}
    (hmiss : id ∉ cls.map Prod.fst) :
    extractClasses id convert cls = cls := by
  cases convert with
  | some _ =>
    unfold extractClasses
    induction cls with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hmiss
      have hne : (p.1 == id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hmiss.1)
      simp only [List.map_cons, hne, Bool.false_eq_true, ite_false, ih hmiss.2]
  | none =>
    unfold extractClasses
    induction cls with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hmiss
      have hne : (p.1 != id) = true := bne_iff_ne.mpr (Ne.symm hmiss.1)
      simp only [List.filter_cons, hne, ite_true, ih hmiss.2]

theorem nodup_flatten_disjoint {α : Type} {xs ys : List (List α)}
    (h : (xs ++ ys).flatten.Nodup) :
    ∀ a, a ∈ xs.flatten → a ∉ ys.flatten := by
  rw [List.flatten_append] at h
  intro a ha hy
  exact (List.nodup_append.mp h).2.2 a ha a hy rfl

theorem Tree.owned_eq_leavesList_fst (cs : List Tree) :
    (leavesList cs).map Prod.fst = (cs.map Tree.owned).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [leavesList, owned, ih]

theorem Tree.owned_append_reverse (past cs : List Tree) :
    ((past.reverse ++ cs).map Tree.owned).flatten.Nodup →
      ∀ c ∈ past, ∀ x ∈ cs, ∀ a ∈ c.owned, a ∉ x.owned := by
  intro hnd c hc x hx a ha hax
  rw [List.map_append, List.flatten_append] at hnd
  have h1 : a ∈ (past.reverse.map Tree.owned).flatten :=
    List.mem_flatten.mpr ⟨c.owned, List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩, ha⟩
  have h2 : a ∈ (cs.map Tree.owned).flatten :=
    List.mem_flatten.mpr ⟨x.owned, List.mem_map.mpr ⟨x, hx, rfl⟩, hax⟩
  exact (List.nodup_append.mp hnd).2.2 a h1 a h2 rfl

theorem Tree.geom_dims_eq_of_eq {a b : Rect} {d : Dir}
    (h1 : dimension a d = dimension b d) (h2 : dimension a d.flip = dimension b d.flip) :
    a.w = b.w ∧ a.h = b.h := by
  cases d <;> simp [dimension, pick, Dir.flip] at h1 h2 <;> exact ⟨by omega, by omega⟩

theorem flatten_reverse_perm {α : Type} (xs : List (List α)) :
    xs.reverse.flatten.Perm xs.flatten := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    exact List.perm_append_comm.trans (List.Perm.append_left _ ih)

theorem Tree.nodup_of_reverse_append {past cs : List Tree}
    (hnd : ((past.reverse ++ cs).map Tree.owned).flatten.Nodup) :
    (past.map Tree.owned).flatten.Nodup ∧ (cs.map Tree.owned).flatten.Nodup := by
  rw [List.map_append, List.flatten_append] at hnd
  have ⟨h1, h2, _⟩ := List.nodup_append.mp hnd
  refine ⟨?_, h2⟩
  have hperm : (past.reverse.map Tree.owned).flatten.Perm (past.map Tree.owned).flatten := by
    rw [List.map_reverse]
    exact flatten_reverse_perm (past.map Tree.owned)
  exact hperm.nodup_iff.mp h1

theorem Tree.not_mem_of_nodup_cons {x : Tree} {xs : List Tree} {id : Nat}
    (hnd : ((x :: xs).map Tree.owned).flatten.Nodup) (hin : id ∈ x.owned) :
    id ∉ (xs.map Tree.owned).flatten := by
  simp only [List.map_cons, List.flatten_cons] at hnd
  intro hmem
  exact (List.nodup_append.mp hnd).2.2 id hin id hmem rfl

theorem Tree.not_mem_past_of_nodup {past cs : List Tree} {c : Tree} {id : Nat}
    (hnd : ((past.reverse ++ c :: cs).map Tree.owned).flatten.Nodup) (hin : id ∈ c.owned) :
    id ∉ (past.reverse.map Tree.owned).flatten ∧ id ∉ (cs.map Tree.owned).flatten := by
  rw [List.map_append, List.flatten_append] at hnd
  have ⟨_, h2, hdisj⟩ := List.nodup_append.mp hnd
  constructor
  · intro hmem
    have h2mem : id ∈ ((c :: cs).map Tree.owned).flatten := by
      simp only [List.map_cons, List.flatten_cons]
      exact List.mem_append_left _ hin
    exact hdisj id hmem id h2mem rfl
  · exact not_mem_of_nodup_cons h2 hin

theorem Tree.extractClasses_map_flatten {xs : List Tree} {id : Nat} {convert : Option Rect}
    (hmiss : id ∉ (xs.map Tree.owned).flatten) :
    extractClasses id convert (xs.map Tree.paneClasses).flatten = (xs.map Tree.paneClasses).flatten := by
  apply extractClasses_unchanged
  intro hmem
  apply hmiss
  have eq : ∀ (ys : List Tree), ((ys.map Tree.paneClasses).flatten).map Prod.fst = (ys.map Tree.owned).flatten := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, ← owned_eq_classes, ih]
  rwa [eq xs] at hmem

theorem Tree.extract_release_spec {past rest rep : List Tree} {c : Tree} {d : Dir}
    {r : Rect} {id : Nat} {convert : Option Rect}
    (hallTiled : ((past.reverse ++ c :: rest).filter Tree.tiled).isEmpty = false →
      ((past.reverse ++ c :: rest).filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 - 1 =
        dimension r d ∧
        childrenGeometryFits (past.reverse ++ c :: rest) d (dimension r d.flip) = true)
    (hposAll : ∀ x ∈ past.reverse ++ c :: rest, x.TiledPos)
    (hbdAll : ∀ x ∈ past.reverse ++ c :: rest, x.Bounded)
    (hnd : ((past.reverse ++ c :: rest).map Tree.owned).flatten.Nodup)
    (hrepCls : (rep.map Tree.paneClasses).flatten = extractClasses id convert c.paneClasses)
    (hinC : id ∈ c.owned)
    (hrepPos : ∀ x ∈ rep, x.TiledPos)
    (hrepBd : ∀ x ∈ rep, x.Bounded)
    (hrepFits : ∀ x ∈ rep, x.geometryFits = true)
    (hrepTiledFalse : c.tiled = false → rep.any Tree.tiled = false)
    (hrepTiledTrue : c.tiled = true → rep.any Tree.tiled = true →
      ∃ e, rep = [e] ∧ e.tiled = true ∧ e.geometry.w = c.geometry.w ∧ e.geometry.h = c.geometry.h) :
    let room := c.tiled && !rep.any Tree.tiled
    let amount := dimension c.geometry d + 1
    let possible := if room then redistribute past rest d amount else none
    let (past', rest') := possible.getD (past, rest)
    let children := past'.reverse ++ rep ++ rest'
    let emptied := room && possible.isNone
    (children.map Tree.paneClasses).flatten =
        extractClasses id convert ((past.reverse ++ c :: rest).map Tree.paneClasses).flatten ∧
      (∀ x ∈ children, x.TiledPos) ∧
      (∀ x ∈ children, x.Bounded) ∧
      ((past.reverse ++ c :: rest).filter Tree.tiled = [] → children.filter Tree.tiled = [] ∧ emptied = false) ∧
      (children.filter Tree.tiled = [] → emptied = !((past.reverse ++ c :: rest).filter Tree.tiled).isEmpty) ∧
      (children.filter Tree.tiled ≠ [] →
        emptied = false ∧
        (children.filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 - 1 =
          dimension r d ∧
        childrenGeometryFits children d (dimension r d.flip) = true) := by
  have ⟨hmissP, hmissR⟩ := not_mem_past_of_nodup hnd hinC
  have hposP : ∀ x ∈ past, x.TiledPos := fun x hx =>
    hposAll x (List.mem_append_left _ (List.mem_reverse.mpr hx))
  have hposR : ∀ x ∈ rest, x.TiledPos := fun x hx =>
    hposAll x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hbdP : ∀ x ∈ past, x.Bounded := fun x hx =>
    hbdAll x (List.mem_append_left _ (List.mem_reverse.mpr hx))
  have hbdR : ∀ x ∈ rest, x.Bounded := fun x hx =>
    hbdAll x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hclsEq : ∀ (p' r' : List Tree),
      p'.map Tree.paneClasses = past.map Tree.paneClasses →
      r'.map Tree.paneClasses = rest.map Tree.paneClasses →
      ((p'.reverse ++ rep ++ r').map Tree.paneClasses).flatten =
        extractClasses id convert ((past.reverse ++ c :: rest).map Tree.paneClasses).flatten := by
    intro p' r' hp hr
    have hpRev : p'.reverse.map Tree.paneClasses = past.reverse.map Tree.paneClasses := by
      rw [List.map_reverse, List.map_reverse, hp]
    simp only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
      extractClasses_append, hpRev, hr, hrepCls,
      extractClasses_map_flatten hmissP, extractClasses_map_flatten hmissR, List.append_assoc]
  by_cases hroom : (c.tiled && !rep.any Tree.tiled) = true
  · have hct : c.tiled = true := (Bool.and_eq_true _ _).mp hroom |>.1
    have hrepNo : rep.any Tree.tiled = false := by
      have := (Bool.and_eq_true _ _).mp hroom |>.2
      simpa using this
    have hrepFilt : rep.filter Tree.tiled = [] := by
      cases h : rep.filter Tree.tiled with
      | nil => rfl
      | cons y ys =>
        have hy : y ∈ rep ∧ y.tiled = true := List.mem_filter.mp (by rw [h]; simp)
        have hany : rep.any Tree.tiled = true := List.any_eq_true.mpr ⟨y, hy.1, hy.2⟩
        rw [hrepNo] at hany; cases hany
    have horigNe : ((past.reverse ++ c :: rest).filter Tree.tiled).isEmpty = false := by
      have hmem : c ∈ (past.reverse ++ c :: rest).filter Tree.tiled :=
        List.mem_filter.mpr ⟨List.mem_append_right _ (by simp), hct⟩
      cases h : (past.reverse ++ c :: rest).filter Tree.tiled with
      | nil => rw [h] at hmem; cases hmem
      | cons _ _ => rfl
    obtain ⟨hspanOrig, hcgfOrig⟩ := hallTiled horigNe
    have hfitsAll := (childrenGeometryFits_iff _ _ _).mp hcgfOrig
    have hfitsP : ∀ x ∈ past, x.tiled = true →
        dimension x.geometry d.flip = dimension r d.flip ∧ x.geometryFits = true :=
      fun x hx hxt => hfitsAll x (List.mem_append_left _ (List.mem_reverse.mpr hx)) hxt
    have hfitsR : ∀ x ∈ rest, x.tiled = true →
        dimension x.geometry d.flip = dimension r d.flip ∧ x.geometryFits = true :=
      fun x hx hxt => hfitsAll x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hxt
    cases hposs : redistribute past rest d (dimension c.geometry d + 1) with
    | none =>
      obtain ⟨hpEmpty, hrEmpty⟩ := (redistribute_none_iff past rest d _).mp hposs
      have hchFilt : (past.reverse ++ rep ++ rest).filter Tree.tiled = [] := by
        simp [List.filter_append, List.filter_reverse, hpEmpty, hrepFilt, hrEmpty]
      dsimp only
      simp only [hroom, ite_true, hposs, Option.getD_none, Option.isNone_none, Bool.and_true]
      refine ⟨hclsEq past rest rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hposP x (List.mem_reverse.mp hx)
          · exact hrepPos x hx
        · exact hposR x hx
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hbdP x (List.mem_reverse.mp hx)
          · exact hrepBd x hx
        · exact hbdR x hx
      · intro hemp
        rw [hemp] at horigNe; cases horigNe
      · intro _; rw [horigNe]; rfl
      · intro hne; exact absurd hchFilt hne
    | some pair =>
      obtain ⟨past', rest'⟩ := pair
      obtain ⟨hmapP, hmapR, hge, hspan, hcross, hposPR, hbdPR⟩ :=
        redistribute_spec hposs hfitsP hfitsR hposP hposR hbdP hbdR
      dsimp only
      simp only [hroom, ite_true, hposs, Option.getD_some, Option.isNone_some, Bool.and_false]
      have hfiltEq : (past'.reverse ++ rep ++ rest').filter Tree.tiled =
          (past'.reverse ++ rest').filter Tree.tiled := by
        simp [List.filter_append, hrepFilt]
      have hne' : (past'.reverse ++ rep ++ rest').filter Tree.tiled ≠ [] := by
        rw [hfiltEq]
        intro hemp
        rw [hemp, List.length_nil] at hge
        omega
      refine ⟨hclsEq past' rest' hmapP hmapR, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · intro p hp hfl
            exact hposPR p (mem_leavesList_of_mem (List.mem_append_left _ hx) hp) hfl
          · exact hrepPos x hx
        · intro p hp hfl
          exact hposPR p (mem_leavesList_of_mem (List.mem_append_right _ hx) hp) hfl
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · intro p hp hfl
            exact hbdPR p (mem_leavesList_of_mem (List.mem_append_left _ hx) hp) hfl
          · exact hrepBd x hx
        · intro p hp hfl
          exact hbdPR p (mem_leavesList_of_mem (List.mem_append_right _ hx) hp) hfl
      · intro hemp
        rw [hemp] at horigNe; cases horigNe
      · intro hemp; exact absurd hemp hne'
      · intro _
        refine ⟨trivial, ?_, ?_⟩
        · rw [hfiltEq, hspan]
          have hspanSplit :
              ((past.reverse ++ c :: rest).filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 =
              ((past.reverse ++ rest).filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 +
                (dimension c.geometry d + 1) := by
            simp only [List.filter_append, List.filter_cons, hct, ite_true,
              foldl_treeSpan_append, foldl_treeSpan_cons]
            omega
          rw [← hspanSplit]
          exact hspanOrig
        · rw [childrenGeometryFits_iff]
          intro x hx hxt
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact hcross x (List.mem_append_left _ hx) hxt
            · have hany : rep.any Tree.tiled = true := List.any_eq_true.mpr ⟨x, hx, hxt⟩
              rw [hrepNo] at hany; cases hany
          · exact hcross x (List.mem_append_right _ hx) hxt
  · have hroomF : (c.tiled && !rep.any Tree.tiled) = false := Bool.eq_false_iff.mpr hroom
    dsimp only
    simp only [hroomF, Bool.false_eq_true, ite_false, Option.getD_none, Bool.false_and]
    have hposCh : ∀ x ∈ past.reverse ++ rep ++ rest, x.TiledPos := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hposP x (List.mem_reverse.mp hx)
        · exact hrepPos x hx
      · exact hposR x hx
    cases hct : c.tiled with
    | false =>
      have hrepNo := hrepTiledFalse hct
      have hrepFilt : rep.filter Tree.tiled = [] := by
        cases h : rep.filter Tree.tiled with
        | nil => rfl
        | cons y ys =>
          have hy : y ∈ rep ∧ y.tiled = true := List.mem_filter.mp (by rw [h]; simp)
          have hany : rep.any Tree.tiled = true := List.any_eq_true.mpr ⟨y, hy.1, hy.2⟩
          rw [hrepNo] at hany; cases hany
      have hfiltSame : (past.reverse ++ rep ++ rest).filter Tree.tiled =
          (past.reverse ++ c :: rest).filter Tree.tiled := by
        simp [List.filter_append, List.filter_cons, hct, hrepFilt]
      refine ⟨hclsEq past rest rfl rfl, hposCh, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hbdP x (List.mem_reverse.mp hx)
          · exact hrepBd x hx
        · exact hbdR x hx
      · intro hemp; rw [hfiltSame]; exact ⟨hemp, trivial⟩
      · intro hemp; rw [← hfiltSame, hemp]; rfl
      · intro hne
        rw [hfiltSame] at hne
        have hempty : ((past.reverse ++ c :: rest).filter Tree.tiled).isEmpty = false := by
          cases h : (past.reverse ++ c :: rest).filter Tree.tiled with
          | nil => exact absurd h hne
          | cons _ _ => rfl
        obtain ⟨hspanOrig, hcgfOrig⟩ := hallTiled hempty
        have hfitsAll := (childrenGeometryFits_iff _ _ _).mp hcgfOrig
        refine ⟨trivial, ?_, ?_⟩
        · rw [hfiltSame]; exact hspanOrig
        · rw [childrenGeometryFits_iff]
          intro x hx hxt
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact hfitsAll x (List.mem_append_left _ hx) hxt
            · have hany : rep.any Tree.tiled = true := List.any_eq_true.mpr ⟨x, hx, hxt⟩
              rw [hrepNo] at hany; cases hany
          · exact hfitsAll x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hxt
    | true =>
      have hrepYes : rep.any Tree.tiled = true := by
        simp only [hct, Bool.true_and, Bool.not_eq_false'] at hroomF
        exact hroomF
      obtain ⟨e, rfl, het, hew, heh⟩ := hrepTiledTrue hct hrepYes
      have horigNe : ((past.reverse ++ c :: rest).filter Tree.tiled).isEmpty = false := by
        have hmem : c ∈ (past.reverse ++ c :: rest).filter Tree.tiled :=
          List.mem_filter.mpr ⟨List.mem_append_right _ (by simp), hct⟩
        cases h : (past.reverse ++ c :: rest).filter Tree.tiled with
        | nil => rw [h] at hmem; cases hmem
        | cons _ _ => rfl
      obtain ⟨hspanOrig, hcgfOrig⟩ := hallTiled horigNe
      have hfitsAll := (childrenGeometryFits_iff _ _ _).mp hcgfOrig
      have hne' : (past.reverse ++ [e] ++ rest).filter Tree.tiled ≠ [] := by
        intro hemp
        have hmem : e ∈ (past.reverse ++ [e] ++ rest).filter Tree.tiled :=
          List.mem_filter.mpr ⟨by simp, het⟩
        rw [hemp] at hmem; cases hmem
      refine ⟨hclsEq past rest rfl rfl, hposCh, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hbdP x (List.mem_reverse.mp hx)
          · exact hrepBd x hx
        · exact hbdR x hx
      · intro hemp; rw [hemp] at horigNe; cases horigNe
      · intro hemp; exact absurd hemp hne'
      · intro _
        refine ⟨trivial, ?_, ?_⟩
        · have hdimE : dimension e.geometry d = dimension c.geometry d := by
            cases d <;> simp [dimension, pick, hew, heh]
          have hspanEq :
              ((past.reverse ++ [e] ++ rest).filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 =
              ((past.reverse ++ c :: rest).filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 := by
            simp only [List.filter_append, List.filter_cons, List.filter_nil, het, hct, ite_true,
              foldl_treeSpan_append, foldl_treeSpan_cons, List.foldl_nil, hdimE]
            omega
          rw [hspanEq]
          exact hspanOrig
        · rw [childrenGeometryFits_iff]
          intro x hx hxt
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact hfitsAll x (List.mem_append_left _ hx) hxt
            · simp only [List.mem_singleton] at hx
              subst x
              have hflipE : dimension e.geometry d.flip = dimension c.geometry d.flip := by
                cases d <;> simp [dimension, pick, Dir.flip, hew, heh]
              exact ⟨hflipE.trans (hfitsAll c (List.mem_append_right _ (by simp)) hct).1,
                hrepFits e (by simp)⟩
          · exact hfitsAll x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hxt

mutual
theorem Tree.extract_spec {t out : Tree} {id : Nat} {convert : Option Rect} {root : Bool}
    (taken : t.extract id convert root = some out)
    (fits : t.geometryFits = true) (pos : t.TiledPos) (bd : t.Bounded)
    (nd : t.owned.Nodup) (convSize : ∀ r, convert = some r → FloatSize r) :
    out.paneClasses = extractClasses id convert t.paneClasses ∧
      out.geometryFits = true ∧
      out.TiledPos ∧
      out.Bounded ∧
      (t.tiled = false → out.tiled = false) ∧
      (t.tiled = true → out.tiled = true → out.geometry.w = t.geometry.w ∧ out.geometry.h = t.geometry.h) := by
  cases t with
  | pane key r fl =>
    simp only [extract] at taken
    split at taken
    · rename_i hcond
      obtain ⟨hkey, hfl⟩ := Bool.and_eq_true_iff.mp hcond
      have hkid : key = id := beq_iff_eq.mp hkey
      have hflF : fl = false := by simpa using hfl
      subst hkid; subst hflF
      cases convert with
      | none => simp at taken
      | some rect =>
        simp only [Option.map_some, Option.some.injEq] at taken
        subst out
        refine ⟨by simp [paneClasses, leaves, extractClasses], rfl, ?_, ?_, ?_, ?_⟩
        · intro p hp hpf; simp [leaves] at hp; subst p; cases hpf
        · intro p hp _; simp [leaves] at hp; subst p; exact convSize rect rfl
        · intro h; simp [tiled, tiles] at h
        · intro _ h; simp [tiled, tiles] at h
    · contradiction
  | node d r cs =>
    simp only [extract] at taken
    cases hch : extractChildren cs [] d id convert with
    | none => simp [hch] at taken
    | some pair =>
      obtain ⟨children, emptied⟩ := pair
      simp only [hch, Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq] at taken
      have hallTiled : (cs.filter Tree.tiled).isEmpty = false →
          (cs.filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 - 1 =
            dimension r d ∧ childrenGeometryFits cs d (dimension r d.flip) = true := by
        intro hne
        simpa [geometryFits, hne] using fits
      have hposAll : ∀ x ∈ cs, x.TiledPos := fun x hx p hp hfl =>
        pos p (mem_leavesList_of_mem hx hp) hfl
      have hbdAll : ∀ x ∈ cs, x.Bounded := fun x hx p hp hfl =>
        bd p (mem_leavesList_of_mem hx hp) hfl
      have hndAll : (cs.map Tree.owned).flatten.Nodup := by
        simpa [owned, leaves, owned_eq_leavesList_fst] using nd
      obtain ⟨hcls, hposCh, hbdCh, hnoTiles, hzero, hsomeTiles⟩ :=
        extractChildren_spec (past := []) hch
          (by simpa using hallTiled) (by simpa using hposAll) (by simpa using hbdAll)
          (by simpa using hndAll) convSize
      have hnodeCls : (Tree.node d r cs).paneClasses = (cs.map Tree.paneClasses).flatten := by
        simp [paneClasses, leaves, leavesList_classes_eq_flatten]
      have hnodeCase : ∀ (geom : Rect),
          (children.filter Tree.tiled ≠ [] → geom = r) →
          let res := Tree.node d geom children
          res.paneClasses = extractClasses id convert (Tree.node d r cs).paneClasses ∧
          res.geometryFits = true ∧ res.TiledPos ∧ res.Bounded ∧
          ((Tree.node d r cs).tiled = false → res.tiled = false) ∧
          ((Tree.node d r cs).tiled = true → res.tiled = true →
            res.geometry.w = r.w ∧ res.geometry.h = r.h) := by
        intro geom hgeom
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [paneClasses, leaves, leavesList_classes_eq_flatten, hnodeCls]
          simpa using hcls
        · cases hf : children.filter Tree.tiled with
          | nil => simp [geometryFits, hf]
          | cons c0 rest0 =>
            have hne : children.filter Tree.tiled ≠ [] := by rw [hf]; simp
            have ⟨_, hspan, hcgf⟩ := hsomeTiles hne
            have hrEq := hgeom hne
            subst hrEq
            simp only [geometryFits, hf, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, beq_iff_eq]
            exact ⟨by rw [← hf]; exact hspan, hcgf⟩
        · intro p hp hfl
          obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
          exact hposCh x hx p hpx hfl
        · intro p hp hfl
          obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
          exact hbdCh x hx p hpx hfl
        · intro htF
          have hcEmpty := (tiled_node_false_iff d r cs).mp htF
          exact (tiled_node_false_iff d geom children).mpr (hnoTiles (by simpa using hcEmpty)).1
        · intro _ hresT
          have hne := (tiled_node_iff d geom children).mp hresT
          rw [hgeom hne]
          exact ⟨rfl, rfl⟩
      have hgeomDefault : children.filter Tree.tiled ≠ [] →
          (if emptied && !root then ⟨0, 0, 0, 0⟩ else r) = r := by
        intro hne
        have hemp := (hsomeTiles hne).1
        simp [hemp]
      cases hchildren : children with
      | nil =>
        rw [hchildren] at taken
        dsimp only at taken
        subst out
        rw [← hchildren]
        exact hnodeCase (if emptied && !root then ⟨0, 0, 0, 0⟩ else r) hgeomDefault
      | cons only rest =>
        cases rest with
        | cons second more =>
          rw [hchildren] at taken
          dsimp only at taken
          subst out
          rw [← hchildren]
          exact hnodeCase (if emptied && !root then ⟨0, 0, 0, 0⟩ else r) hgeomDefault
        | nil =>
          rw [hchildren] at taken
          dsimp only at taken
          split at taken
          · subst out
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · have hcls' : ([only].map Tree.paneClasses).flatten =
                  extractClasses id convert (Tree.node d r cs).paneClasses := by
                rw [hnodeCls]
                simpa [hchildren] using hcls
              simpa using hcls'
            · cases hot : only.tiled with
              | false => exact untiled_geometryFits hot
              | true =>
                have hne : [only].filter Tree.tiled ≠ [] := by simp [hot]
                have ⟨_, _, hcgf⟩ := hsomeTiles (by simpa [hchildren] using hne)
                exact ((childrenGeometryFits_iff _ _ _).mp hcgf only (by simp [hchildren]) hot).2
            · exact hposCh only (by simp [hchildren])
            · exact hbdCh only (by simp [hchildren])
            · intro htF
              have hcEmpty := (tiled_node_false_iff d r cs).mp htF
              have hchEmpty := (hnoTiles (by simpa using hcEmpty)).1
              rw [hchildren] at hchEmpty
              cases hot : only.tiled with
              | false => rfl
              | true => simp [hot] at hchEmpty
            · intro _ hot
              have hne : children.filter Tree.tiled ≠ [] := by
                rw [hchildren]; simp [hot]
              have ⟨_, hspan, hcgf⟩ := hsomeTiles hne
              rw [hchildren] at hspan hcgf
              simp only [List.filter_cons, hot, ite_true, List.filter_nil, foldl_treeSpan_cons,
                List.foldl_nil] at hspan
              have hdimD : dimension only.geometry d = dimension r d := by omega
              have hdimF : dimension only.geometry d.flip = dimension r d.flip :=
                ((childrenGeometryFits_iff _ _ _).mp hcgf only (by simp) hot).1
              exact geom_dims_eq_of_eq hdimD hdimF
          · subst out
            rw [← hchildren]
            exact hnodeCase (if emptied && !root then ⟨0, 0, 0, 0⟩ else r) hgeomDefault
theorem Tree.extractChildren_spec {cs past children : List Tree} {d : Dir} {r : Rect}
    {id : Nat} {convert : Option Rect} {emptied : Bool}
    (taken : extractChildren cs past d id convert = some (children, emptied))
    (hallTiled : ((past.reverse ++ cs).filter Tree.tiled).isEmpty = false →
      ((past.reverse ++ cs).filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 - 1 =
        dimension r d ∧ childrenGeometryFits (past.reverse ++ cs) d (dimension r d.flip) = true)
    (hposAll : ∀ x ∈ past.reverse ++ cs, x.TiledPos)
    (hbdAll : ∀ x ∈ past.reverse ++ cs, x.Bounded)
    (hnd : ((past.reverse ++ cs).map Tree.owned).flatten.Nodup)
    (convSize : ∀ rect, convert = some rect → FloatSize rect) :
    (children.map Tree.paneClasses).flatten =
        extractClasses id convert ((past.reverse ++ cs).map Tree.paneClasses).flatten ∧
      (∀ x ∈ children, x.TiledPos) ∧
      (∀ x ∈ children, x.Bounded) ∧
      ((past.reverse ++ cs).filter Tree.tiled = [] → children.filter Tree.tiled = [] ∧ emptied = false) ∧
      (children.filter Tree.tiled = [] → emptied = !((past.reverse ++ cs).filter Tree.tiled).isEmpty) ∧
      (children.filter Tree.tiled ≠ [] →
        emptied = false ∧
        (children.filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 - 1 =
          dimension r d ∧
        childrenGeometryFits children d (dimension r d.flip) = true) := by
  cases cs with
  | nil => simp [extractChildren] at taken
  | cons c rest =>
    simp only [extractChildren] at taken
    split at taken
    · rename_i hisPane
      obtain ⟨geom, fl, rfl⟩ := isPane_true_iff.mp hisPane
      split at taken
      · simp at taken
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at taken
        obtain ⟨rfl, rfl⟩ := taken
        apply extract_release_spec (r := r) (id := id) (convert := convert)
          hallTiled hposAll hbdAll hnd
        · cases convert with
          | none => simp [extractClasses, paneClasses, leaves]
          | some rect => simp [extractClasses, paneClasses, leaves]
        · simp [owned, leaves]
        · intro x hx
          cases convert with
          | none => cases hx
          | some rect =>
            simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
            subst x
            intro p hp hpf; simp [leaves] at hp; subst p; cases hpf
        · intro x hx
          cases convert with
          | none => cases hx
          | some rect =>
            simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
            subst x
            intro p hp _; simp [leaves] at hp; subst p; exact convSize rect rfl
        · intro x hx
          cases convert with
          | none => cases hx
          | some rect =>
            simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
            subst x; rfl
        · intro _
          cases convert <;> simp [tiled, tiles]
        · intro _ hany
          cases convert <;> simp [tiled, tiles] at hany
    · cases hrec : c.extract id convert false with
      | some edited =>
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at taken
        obtain ⟨rfl, rfl⟩ := taken
        have hcFits : c.geometryFits = true := by
          cases hct : c.tiled with
          | false => exact untiled_geometryFits hct
          | true =>
            have hne : ((past.reverse ++ c :: rest).filter Tree.tiled).isEmpty = false := by
              have hmem : c ∈ (past.reverse ++ c :: rest).filter Tree.tiled :=
                List.mem_filter.mpr ⟨List.mem_append_right _ (by simp), hct⟩
              cases h : (past.reverse ++ c :: rest).filter Tree.tiled with
              | nil => rw [h] at hmem; cases hmem
              | cons _ _ => rfl
            exact ((childrenGeometryFits_iff _ _ _).mp (hallTiled hne).2 c
              (List.mem_append_right _ (by simp)) hct).2
        have hcPos : c.TiledPos := hposAll c (List.mem_append_right _ (by simp))
        have hcBd : c.Bounded := hbdAll c (List.mem_append_right _ (by simp))
        have hcNd : c.owned.Nodup := by
          have ⟨_, h2⟩ := nodup_of_reverse_append hnd
          simp only [List.map_cons, List.flatten_cons] at h2
          exact (List.nodup_append.mp h2).1
        obtain ⟨heCls, heFit, hePos, heBd, heUntiled, heDims⟩ :=
          extract_spec hrec hcFits hcPos hcBd hcNd convSize
        apply extract_release_spec (r := r) (id := id) (convert := convert)
          hallTiled hposAll hbdAll hnd
        · simpa using heCls
        · exact extract_has_pane hrec
        · intro x hx; simp only [List.mem_singleton] at hx; subst x; exact hePos
        · intro x hx; simp only [List.mem_singleton] at hx; subst x; exact heBd
        · intro x hx; simp only [List.mem_singleton] at hx; subst x; exact heFit
        · intro hctF; simp [heUntiled hctF]
        · intro hctT hany
          have het : edited.tiled = true := by simpa using hany
          obtain ⟨hw, hh⟩ := heDims hctT het
          exact ⟨edited, rfl, het, hw, hh⟩
      | none =>
        simp only [hrec] at taken
        have hrew : (c :: past).reverse ++ rest = past.reverse ++ c :: rest := by
          simp [List.reverse_cons, List.append_assoc]
        have res := extractChildren_spec taken (r := r)
          (by simpa [hrew] using hallTiled)
          (by simpa [hrew] using hposAll)
          (by simpa [hrew] using hbdAll)
          (by simpa [hrew] using hnd)
          convSize
        simpa [hrew] using res
end

theorem Tree.floatPane_spec {t out : Tree} {id : Nat} {r : Rect}
    (floated : t.floatPane id r = some out)
    (fits : t.geometryFits = true) (pos : t.TiledPos) (bd : t.Bounded)
    (nd : t.owned.Nodup) (size : FloatSize r) :
    out.owned = t.owned ∧
      out.paneClasses = extractClasses id (some r) t.paneClasses ∧
      out.geometryFits = true ∧
      out.TiledPos ∧
      out.Bounded ∧
      (∀ c, out.tiles = some c → WF c) ∧
      (∀ k, t.isFloat k = true → out.isFloat k = true) := by
  unfold floatPane at floated
  obtain ⟨mid, hex, rfl⟩ := Option.map_eq_some_iff.mp floated
  obtain ⟨hcls, hfit, hpos, hbd, _, _⟩ := extract_spec hex fits pos bd nd (fun _ h => by cases h; exact size)
  have hclsOut : (mid.fixOffsets 0 0).paneClasses = extractClasses id (some r) t.paneClasses :=
    (mid.fixOffsets_paneClasses 0 0).trans hcls
  have hown : (mid.fixOffsets 0 0).owned = t.owned := by
    rw [owned_eq_classes, hclsOut, owned_eq_classes]
    unfold extractClasses
    have aux : ∀ (xs : List (Nat × Bool)),
        (xs.map (fun p => if p.1 == id then (p.1, true) else p)).map Prod.fst = xs.map Prod.fst := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p rest ih =>
        simp only [List.map_cons, ih]
        by_cases hp : p.1 = id <;> simp [hp]
    exact aux t.paneClasses
  have hfitOut : (mid.fixOffsets 0 0).geometryFits = true :=
    (mid.fixOffsets_geometryFits 0 0).trans hfit
  have hposOut := mid.fixOffsets_tiledPos 0 0 hpos
  have hbdOut := mid.fixOffsets_bounded 0 0 hbd
  refine ⟨hown, hclsOut, hfitOut, hposOut, hbdOut,
    fun c hc => (mid.fixOffsets 0 0).geometryFits_wf hfitOut hposOut c hc, ?_⟩
  intro k hfl
  rw [isFloat_eq_classes_lookup] at hfl ⊢
  rw [hclsOut]
  have aux : ∀ (xs : List (Nat × Bool)),
      xs.lookup k = some true →
      (xs.map (fun p => if p.1 == id then (p.1, true) else p)).lookup k = some true := by
    intro xs
    induction xs with
    | nil => simp
    | cons p rest ih =>
      intro hlook
      simp only [List.map_cons, List.lookup] at hlook ⊢
      by_cases h1 : k = p.1
      · have hb : (k == p.1) = true := beq_iff_eq.mpr h1
        simp only [hb] at hlook
        by_cases h2 : p.1 = id
        · have hb2 : (p.1 == id) = true := beq_iff_eq.mpr h2
          simp [hb2, hb]
        · have hb2 : (p.1 == id) = false := beq_eq_false_iff_ne.mpr h2
          simpa [hb2, hb] using hlook
      · have hb : (k == p.1) = false := beq_eq_false_iff_ne.mpr h1
        simp only [hb] at hlook
        by_cases h2 : p.1 = id
        · have hb2 : (p.1 == id) = true := beq_iff_eq.mpr h2
          simpa [hb2, hb] using ih hlook
        · have hb2 : (p.1 == id) = false := beq_eq_false_iff_ne.mpr h2
          simpa [hb2, hb] using ih hlook
  exact beq_iff_eq.mpr (aux t.paneClasses (beq_iff_eq.mp hfl))

theorem Tree.close_spec {t out : Tree} {id : Nat}
    (closed : t.close id = some out)
    (fits : t.geometryFits = true) (pos : t.TiledPos) (bd : t.Bounded)
    (nd : t.owned.Nodup) :
    out.owned = t.owned.filter (· != id) ∧
      out.paneClasses = t.paneClasses.filter (fun p => p.1 != id) ∧
      out.owned.Nodup ∧
      out.geometryFits = true ∧
      out.TiledPos ∧
      out.Bounded ∧
      (∀ c, out.tiles = some c → WF c) ∧
      (∀ k, k ≠ id → out.isFloat k = t.isFloat k) := by
  unfold close at closed
  obtain ⟨mid, hex, rfl⟩ := Option.map_eq_some_iff.mp closed
  obtain ⟨hcls, hfit, hpos, hbd, _, _⟩ := extract_spec hex fits pos bd nd (fun _ h => by cases h)
  have hclsOut : (mid.fixOffsets 0 0).paneClasses = t.paneClasses.filter (fun p => p.1 != id) :=
    (mid.fixOffsets_paneClasses 0 0).trans hcls
  have hown : (mid.fixOffsets 0 0).owned = t.owned.filter (· != id) := by
    rw [owned_eq_classes, hclsOut, owned_eq_classes]
    induction t.paneClasses with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.filter_cons, List.map_cons]
      cases (p.1 != id) <;> simp [ih]
  have hfitOut : (mid.fixOffsets 0 0).geometryFits = true :=
    (mid.fixOffsets_geometryFits 0 0).trans hfit
  have hposOut := mid.fixOffsets_tiledPos 0 0 hpos
  have hbdOut := mid.fixOffsets_bounded 0 0 hbd
  refine ⟨hown, hclsOut, hown ▸ nd.filter _, hfitOut, hposOut, hbdOut,
    fun c hc => (mid.fixOffsets 0 0).geometryFits_wf hfitOut hposOut c hc, ?_⟩
  intro k hne
  rw [isFloat_eq_classes_lookup, isFloat_eq_classes_lookup, hclsOut]
  congr 1
  induction t.paneClasses with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    by_cases h1 : k = p.1
    · have hne2 : (p.1 != id) = true := bne_iff_ne.mpr (h1 ▸ hne)
      have hb : (k == p.1) = true := beq_iff_eq.mpr h1
      simp [List.lookup, hne2, hb]
    · have hb : (k == p.1) = false := beq_eq_false_iff_ne.mpr h1
      cases hp : (p.1 != id) <;> simp [List.lookup, hp, hb, ih]

theorem Tree.splitLeaf_spec {t a b : Tree} {id : Nat} {axis : Dir} {before : Bool}
    {size : Option Size} (hs : t.splitLeaf id axis before size = some (a, b)) (pos : t.TiledPos) :
    ∃ old r, t = .pane old r false ∧
      a.tiled = true ∧ b.tiled = true ∧
      a.geometryFits = true ∧ b.geometryFits = true ∧
      a.TiledPos ∧ b.TiledPos ∧
      a.Bounded ∧ b.Bounded ∧
      (a.paneClasses ++ b.paneClasses).Perm [(id, false), (old, false)] ∧
      dimension a.geometry axis + dimension b.geometry axis + 1 = dimension r axis ∧
      dimension a.geometry axis.flip = dimension r axis.flip ∧
      dimension b.geometry axis.flip = dimension r axis.flip := by
  cases t with
  | node _ _ _ => simp [splitLeaf] at hs
  | pane old r fl =>
    cases fl with
    | true => simp [splitLeaf] at hs
    | false =>
      simp only [splitLeaf] at hs
      cases hcell : Tmuxspec.splitLeaf id axis before size (.pane old r.w r.h) with
      | none => simp [hcell] at hs
      | some pair =>
        obtain ⟨first, second⟩ := pair
        simp only [hcell, Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hpos := pos (old, r, false) (by simp [leaves]) rfl
        have hwf0 : WF (.pane old r.w r.h) := wf_pane_iff.mpr hpos
        obtain ⟨hwfA, hwfB, hflipA, hflipB, hsum⟩ := Tmuxspec.splitLeaf_spec hwf0 hcell
        have hclsPerm : ((fromCell r.x r.y first).paneClasses ++
            (fromCell (stepX axis r.x first) (stepY axis r.y first) second).paneClasses).Perm
            [(id, false), (old, false)] := by
          simp only [Tmuxspec.splitLeaf] at hcell
          split at hcell
          · cases hcell
          · cases hss : splitSizes (pick axis r.w r.h) (size.map (Size.resolve (pick axis r.w r.h))) before with
            | mk s1 s2 =>
              rw [hss] at hcell
              simp only [Option.some.injEq, Prod.mk.injEq] at hcell
              obtain ⟨rfl, rfl⟩ := hcell
              cases before <;> cases axis <;>
                (simp [Cell.resz, fromCell, paneClasses, leaves]; try exact List.Perm.swap _ _ _)
        have hdimFrom : ∀ (c : Cell) (x y : Nat) (u : Dir),
            dimension (fromCell x y c).geometry u = c.sz u := by
          intro c x y u
          cases c <;> cases u <;> rfl
        have hbdFrom : ∀ (c : Cell) (x y : Nat), (fromCell x y c).Bounded := by
          intro c x y p hp hfl
          rw [leaves_fromCell] at hp
          obtain ⟨q, _, hq⟩ := List.mem_map.mp hp
          rw [← hq] at hfl
          cases hfl
        have hposFrom : ∀ (c : Cell) (x y : Nat), WF c → (fromCell x y c).TiledPos := by
          intro c x y hwf
          apply wf_tiles_pos
          intro c' hc'
          rw [tiles_fromCell, LayoutV1.compat_wf hwf] at hc'
          cases hc'
          exact hwf
        refine ⟨old, r, rfl, fromCell_tiled first r.x r.y hwfA,
          fromCell_tiled second _ _ hwfB,
          geometryFits_fromCell first r.x r.y hwfA,
          geometryFits_fromCell second _ _ hwfB,
          hposFrom first r.x r.y hwfA,
          hposFrom second _ _ hwfB,
          hbdFrom first r.x r.y,
          hbdFrom second _ _ ,
          hclsPerm, ?_, ?_, ?_⟩
        · rw [hdimFrom, hdimFrom]
          simpa [dimension, Cell.sz, Cell.sx, Cell.sy] using hsum
        · rw [hdimFrom]
          simpa [dimension, Cell.sz, Cell.sx, Cell.sy] using hflipA
        · rw [hdimFrom]
          simpa [dimension, Cell.sz, Cell.sx, Cell.sy] using hflipB

mutual
theorem Tree.splitTiled_spec {t out : Tree} {target new : Nat} {axis : Dir} {before : Bool}
    {size : Option Size}
    (hs : t.splitTiled target new axis before size = some out)
    (fits : t.geometryFits = true) (pos : t.TiledPos) (bd : t.Bounded) :
    out.paneClasses.Perm ((new, false) :: t.paneClasses) ∧
      out.geometryFits = true ∧
      out.TiledPos ∧
      out.Bounded ∧
      t.tiled = true ∧
      out.tiled = true ∧
      out.geometry = t.geometry := by
  cases t with
  | pane id r fl =>
    simp only [splitTiled] at hs
    split at hs
    · cases hs
    · rename_i hne
      have hid : id = target := by simpa using hne
      cases hsl : splitLeaf (Tree.pane id r fl) new axis before size with
      | none => simp [hsl] at hs
      | some pair =>
        obtain ⟨a, b⟩ := pair
        simp only [hsl, Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq] at hs
        subst out
        obtain ⟨old, r', heq, hat, hbt, haf, hbf, hap, hbp, hab, hbb, hperm, hsum, hfa, hfb⟩ :=
          splitLeaf_spec hsl pos
        cases heq
        refine ⟨?_, ?_, ?_, ?_, rfl, ?_, rfl⟩
        · simpa [paneClasses, leaves, leavesList] using hperm
        · simp only [geometryFits, List.filter_cons, hat, hbt, ite_true, List.filter_nil,
            List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
            foldl_treeSpan_cons, List.foldl_nil, childrenGeometryFits, Bool.not_true,
            Bool.false_or, Bool.and_true, haf, hbf, hfa, hfb]
          exact ⟨by omega, trivial, trivial⟩
        · intro p hp hfl
          simp only [leaves, leavesList, List.append_nil, List.mem_append] at hp
          rcases hp with hp | hp
          · exact hap p hp hfl
          · exact hbp p hp hfl
        · intro p hp hfl
          simp only [leaves, leavesList, List.append_nil, List.mem_append] at hp
          rcases hp with hp | hp
          · exact hab p hp hfl
          · exact hbb p hp hfl
        · exact (tiled_node_iff axis r [a, b]).mpr (by simp [hat])
  | node d r cs =>
    simp only [splitTiled] at hs
    obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hposAll : ∀ x ∈ cs, x.TiledPos := fun x hx p hp hfl =>
      pos p (mem_leavesList_of_mem hx hp) hfl
    have hbdAll : ∀ x ∈ cs, x.Bounded := fun x hx p hp hfl =>
      bd p (mem_leavesList_of_mem hx hp) hfl
    have hfitsC : ∀ x ∈ cs, x.tiled = true →
        dimension x.geometry d.flip = dimension r d.flip ∧ x.geometryFits = true := by
      intro x hx hxt
      have hne : (cs.filter Tree.tiled).isEmpty = false := by
        have hmem : x ∈ cs.filter Tree.tiled := List.mem_filter.mpr ⟨hx, hxt⟩
        cases h : cs.filter Tree.tiled with
        | nil => rw [h] at hmem; cases hmem
        | cons _ _ => rfl
      have hcgf : childrenGeometryFits cs d (dimension r d.flip) = true :=
        (by simpa [geometryFits, hne] using fits : _ ∧ _).2
      exact (childrenGeometryFits_iff cs d (dimension r d.flip)).mp hcgf x hx hxt
    obtain ⟨hperm, hspan, hcross, hpos', hbd', horigNe, hnewNe⟩ :=
      splitTiledChildren_spec hcs hfitsC hposAll hbdAll
    have horigEmpty : (cs.filter Tree.tiled).isEmpty = false := by
      cases h : cs.filter Tree.tiled with
      | nil => exact absurd h horigNe
      | cons _ _ => rfl
    have hnewEmpty : (cs'.filter Tree.tiled).isEmpty = false := by
      cases h : cs'.filter Tree.tiled with
      | nil => exact absurd h hnewNe
      | cons _ _ => rfl
    have hspanOrig : (cs.filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 - 1 =
        dimension r d :=
      (by simpa [geometryFits, horigEmpty] using fits : _ ∧ _).1
    refine ⟨?_, ?_, ?_, ?_, (tiled_node_iff d r cs).mpr horigNe, (tiled_node_iff d r cs').mpr hnewNe, rfl⟩
    · simpa [paneClasses, leaves] using hperm
    · simp only [geometryFits, hnewEmpty, Bool.false_or, Bool.and_eq_true, beq_iff_eq]
      exact ⟨by rw [hspan]; exact hspanOrig, (childrenGeometryFits_iff _ _ _).mpr hcross⟩
    · intro p hp hfl
      obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
      exact hpos' x hx p hpx hfl
    · intro p hp hfl
      obtain ⟨x, hx, hpx⟩ := mem_leavesList_iff.mp hp
      exact hbd' x hx p hpx hfl
theorem Tree.splitTiledChildren_spec {cs cs' : List Tree} {d : Dir} {target new : Nat}
    {axis : Dir} {before : Bool} {size : Option Size} {cross : Nat}
    (hs : splitTiledChildren cs d target new axis before size = some cs')
    (hfits : ∀ x ∈ cs, x.tiled = true → dimension x.geometry d.flip = cross ∧ x.geometryFits = true)
    (hpos : ∀ x ∈ cs, x.TiledPos) (hbd : ∀ x ∈ cs, x.Bounded) :
    ((leavesList cs').map (fun (id, _, f) => (id, f))).Perm
        ((new, false) :: (leavesList cs).map (fun (id, _, f) => (id, f))) ∧
      (cs'.filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 =
        (cs.filter Tree.tiled).foldl (fun s x => s + dimension x.geometry d + 1) 0 ∧
      (∀ x ∈ cs', x.tiled = true → dimension x.geometry d.flip = cross ∧ x.geometryFits = true) ∧
      (∀ x ∈ cs', x.TiledPos) ∧
      (∀ x ∈ cs', x.Bounded) ∧
      cs.filter Tree.tiled ≠ [] ∧
      cs'.filter Tree.tiled ≠ [] := by
  cases cs with
  | nil => simp [splitTiledChildren] at hs
  | cons c rest =>
    simp only [splitTiledChildren] at hs
    split at hs
    · rename_i hcond
      obtain ⟨haxis, _⟩ := Bool.and_eq_true_iff.mp hcond
      have hd : d = axis := beq_iff_eq.mp haxis
      subst hd
      obtain ⟨⟨a, b⟩, hsl, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨old, r, rfl, hat, hbt, haf, hbf, hap, hbp, hab, hbb, hperm, hsum, hfa, hfb⟩ :=
        splitLeaf_spec hsl (hpos c (by simp))
      have hcf := hfits (.pane old r false) (by simp) rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [leavesList, List.map_append]
        have hperm' : ((a.leaves.map (fun p : Nat × Rect × Bool => (p.1, p.2.2))) ++
            (b.leaves.map (fun p : Nat × Rect × Bool => (p.1, p.2.2)))).Perm
            [(new, false), (old, false)] := hperm
        have h1 := List.Perm.append_right ((leavesList rest).map (fun p : Nat × Rect × Bool => (p.1, p.2.2))) hperm'
        simpa only [leaves, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
          List.map_nil] using h1
      · have hpTiled : (Tree.pane old r false).tiled = true := rfl
        have hrg : (Tree.pane old r false).geometry = r := rfl
        simp only [List.filter_cons, hat, hbt, hpTiled, ite_true]
        rw [foldl_treeSpan_cons, foldl_treeSpan_cons, foldl_treeSpan_cons, hrg]
        omega
      · intro x hx hxt
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hmem
        · exact ⟨hfa.trans hcf.1, haf⟩
        · exact ⟨hfb.trans hcf.1, hbf⟩
        · exact hfits x (List.mem_cons_of_mem _ hmem) hxt
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hmem
        · exact hap
        · exact hbp
        · exact hpos x (List.mem_cons_of_mem _ hmem)
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hmem
        · exact hab
        · exact hbb
        · exact hbd x (List.mem_cons_of_mem _ hmem)
      · simp [tiled, tiles]
      · simp [hat]
    · cases hrec : c.splitTiled target new axis before size with
      | some after =>
        simp only [hrec, Option.some.injEq] at hs
        subst cs'
        have hcFits : c.geometryFits = true := by
          cases hct : c.tiled with
          | false => exact untiled_geometryFits hct
          | true => exact (hfits c (by simp) hct).2
        obtain ⟨hperm, haFit, haPos, haBd, hct, hat, hgeom⟩ :=
          splitTiled_spec hrec hcFits (hpos c (by simp)) (hbd c (by simp))
        have hcf := hfits c (by simp) hct
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [leavesList, List.map_append]
          exact List.Perm.append_right _ hperm
        · simp [hct, hat, foldl_treeSpan_cons, hgeom]
        · intro x hx hxt
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact ⟨hgeom ▸ hcf.1, haFit⟩
          · exact hfits x (List.mem_cons_of_mem _ hmem) hxt
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact haPos
          · exact hpos x (List.mem_cons_of_mem _ hmem)
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact haBd
          · exact hbd x (List.mem_cons_of_mem _ hmem)
        · simp [hct]
        · simp [hat]
      | none =>
        simp only [hrec] at hs
        obtain ⟨rest', hrest, rfl⟩ := Option.map_eq_some_iff.mp hs
        obtain ⟨hperm, hspan, hcross, hpos', hbd', horigNe, hnewNe⟩ :=
          splitTiledChildren_spec hrest
            (fun x hx => hfits x (List.mem_cons_of_mem _ hx))
            (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
            (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [leavesList, List.map_append]
          exact (List.Perm.append_left _ hperm).trans List.perm_middle
        · simp only [List.filter_cons]
          cases c.tiled with
          | false => simpa using hspan
          | true =>
            simp only [ite_true, foldl_treeSpan_cons, hspan]
        · intro x hx hxt
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact hfits x (by simp) hxt
          · exact hcross x hmem hxt
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact hpos x (by simp)
          · exact hpos' x hmem
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact hbd x (by simp)
          · exact hbd' x hmem
        · cases hct : c.tiled <;> simp [hct, horigNe]
        · cases hct : c.tiled <;> simp [hct, hnewNe]
end

theorem Tree.splitTiled_wf {t out : Tree} {target new : Nat} {axis : Dir} {before : Bool}
    {size : Option Size}
    (hs : t.splitTiled target new axis before size = some out)
    (fits : t.geometryFits = true) (pos : t.TiledPos) (bd : t.Bounded) :
    out.owned.Perm (new :: t.owned) ∧
      out.paneClasses.Perm ((new, false) :: t.paneClasses) ∧
      out.geometryFits = true ∧
      out.TiledPos ∧
      out.Bounded ∧
      (∀ c, out.tiles = some c → WF c) := by
  obtain ⟨hperm, hfit, hpos, hbd, _, _, _⟩ := splitTiled_spec hs fits pos bd
  refine ⟨?_, hperm, hfit, hpos, hbd, fun c hc => out.geometryFits_wf hfit hpos c hc⟩
  rw [owned_eq_classes, owned_eq_classes]
  simpa using hperm.map Prod.fst

end Tmuxspec.Floating
