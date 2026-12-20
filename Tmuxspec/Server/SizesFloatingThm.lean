import Tmuxspec.Server.SizesLayoutThm

namespace Tmuxspec.Server.Sizes

open Tmuxspec (Cell Dir Layout Rect Shape WF Cmd)

theorem tree_induct {P : Floating.Tree → Prop}
    (hp : ∀ id r fl, P (.pane id r fl))
    (hn : ∀ d r cs, (∀ c ∈ cs, P c) → P (.node d r cs)) (t : Floating.Tree) : P t :=
  Floating.Tree.rec (motive_1 := P) (motive_2 := fun cs => ∀ c ∈ cs, P c) hp
    (fun d r cs ih => hn d r cs ih) (by simp)
    (fun c cs ihc ihcs => by
      intro x hx
      cases hx with
      | head => exact ihc
      | tail _ h => exact ihcs x h) t

def clampAxis (extent size coordinate padding : Nat) : Nat × Nat :=
  let size := max 1 (min size (extent - 2 * padding))
  let edge := (coordinate + size + padding) % 4294967296
  let coordinate := if edge > extent then
    if size + 2 * padding >= extent then padding else extent - size - padding
  else coordinate
  (coordinate, size)

theorem clampAxis_idempotent (extent size coordinate padding : Nat)
    (he : extent ≤ 10000) (hp : padding ≤ 1) :
    let res := clampAxis extent size coordinate padding
    clampAxis extent res.2 res.1 padding = res := by
  dsimp only [clampAxis]
  generalize hs : max 1 (min size (extent - 2 * padding)) = s₁
  have hs₁ : max 1 (min s₁ (extent - 2 * padding)) = s₁ := by omega
  have hs₁_le : s₁ ≤ 10000 := by omega
  simp only [hs₁]
  by_cases hedge : (coordinate + s₁ + padding) % 4294967296 > extent
  · simp only [hedge, ↓reduceIte]
    by_cases hfit : s₁ + 2 * padding ≥ extent
    · simp only [hfit, ↓reduceIte]
      have hmod : (padding + s₁ + padding) % 4294967296 = s₁ + 2 * padding := by omega
      rw [hmod]
      by_cases hgt : s₁ + 2 * padding > extent
      · simp [hgt]
      · simp [hgt]
    · simp only [hfit, ↓reduceIte]
      have hmod : (extent - s₁ - padding + s₁ + padding) % 4294967296 = extent := by omega
      simp [hmod]
  · simp [hedge]

theorem clampAxis_bounded (extent size coordinate padding : Nat) (he : extent ≤ 10000) :
    let res := clampAxis extent size coordinate padding
    0 < res.2 ∧ res.2 < 4294967296 := by
  dsimp only [clampAxis]
  omega

theorem editFloat_eq_self_of_lookup (t : Floating.Tree) (id : Nat) (r : Rect)
    (h : ∀ p ∈ t.leaves, p.1 = id → p.2.2 = true → p.2.1 = r) :
    t.editFloat id (fun _ => r) = t := by
  induction t using tree_induct with
  | hp key geom fl =>
    by_cases hk : fl = true ∧ key = id
    · obtain ⟨hfl, hkey⟩ := hk
      have heq := h (key, geom, fl) (by simp [Floating.Tree.leaves]) hkey hfl
      dsimp only at heq
      subst hfl; subst hkey; subst heq
      simp [Floating.Tree.editFloat]
    · have hf : (fl && key == id) = false := by cases fl <;> simp_all
      simp [Floating.Tree.editFloat, hf]
  | hn d geom cs ih =>
    simp only [Floating.Tree.editFloat, Floating.Tree.node.injEq, true_and]
    simp only [Floating.Tree.leaves] at h
    induction cs with
    | nil => rfl
    | cons c cs ihl =>
      simp only [Floating.Tree.editFloats, List.cons.injEq]
      exact ⟨ih c (by simp) (fun p hp => h p (List.mem_append_left _ hp)),
        ihl (fun x hx => ih x (by simp [hx])) (fun p hp => h p (List.mem_append_right _ hp))⟩

theorem editFloat_leaves (t : Floating.Tree) (id : Nat) (f : Rect → Rect) :
    (t.editFloat id f).leaves =
      t.leaves.map (fun (k, r, fl) => (k, if fl && k == id then f r else r, fl)) := by
  induction t using tree_induct with
  | hp key r fl => simp [Floating.Tree.editFloat, Floating.Tree.leaves]
  | hn d r cs ih =>
    simp only [Floating.Tree.editFloat, Floating.Tree.leaves]
    induction cs with
    | nil => rfl
    | cons c cs ihl =>
      simp only [Floating.Tree.editFloats, Floating.Tree.leavesList, List.map_append]
      rw [ih c (by simp), ihl (fun x hx => ih x (by simp [hx]))]

def clampRect (width height : Nat) (pad : Nat → Nat) (id : Nat) (r : Rect) : Rect :=
  let padding := pad id
  let (x, w) := clampAxis width r.w r.x padding
  let (y, h) := clampAxis height r.h r.y padding
  ⟨x, y, w, h⟩

theorem clampRect_idempotent (width height : Nat) (pad : Nat → Nat) (id : Nat) (r : Rect)
    (hw : width ≤ 10000) (hh : height ≤ 10000) (hp : pad id ≤ 1) :
    clampRect width height pad id (clampRect width height pad id r) =
      clampRect width height pad id r := by
  unfold clampRect
  have hx := clampAxis_idempotent width r.w r.x (pad id) hw hp
  have hy := clampAxis_idempotent height r.h r.y (pad id) hh hp
  simp only [hx, hy]

def clampTree (width height : Nat) (pad : Nat → Nat) : Floating.Tree → Floating.Tree
  | .pane id r true => .pane id (clampRect width height pad id r) true
  | .pane id r false => .pane id r false
  | .node d r cs => .node d r (clampTreeList width height pad cs)
where
  clampTreeList (width height : Nat) (pad : Nat → Nat) : List Floating.Tree → List Floating.Tree
    | [] => []
    | c :: cs => clampTree width height pad c :: clampTreeList width height pad cs

theorem clampFloat_foldl_eq (width height : Nat) (pad : Nat → Nat)
    (xs : List (Nat × (Rect × Bool))) (t : Floating.Tree) :
    xs.foldl (fun root (id, r, _) =>
      root.editFloat id (fun _ => clampRect width height pad id r)) t =
    xs.foldl (fun root (id, r, _) =>
      let padding := pad id
      let clamp := fun extent size coordinate =>
        let size := max 1 (min size (extent - 2 * padding))
        let edge := (coordinate + size + padding) % 4294967296
        let coordinate := if edge > extent then
          if size + 2 * padding >= extent then padding else extent - size - padding
        else coordinate
        (coordinate, size)
      let (x, w) := clamp width r.w r.x
      let (y, h) := clamp height r.h r.y
      root.editFloat id (fun _ => ⟨x, y, w, h⟩)) t := rfl

theorem editFloat_const_eq_apply (v : Floating.Tree) (id : Nat) (r : Rect) (f : Rect → Rect)
    (hv : ∀ q ∈ v.leaves, q.1 = id → q.2.2 = true → q.2.1 = r) :
    v.editFloat id (fun _ => f r) = v.editFloat id f := by
  induction v using tree_induct with
  | hp key geom b =>
    by_cases hk : b = true ∧ key = id
    · obtain ⟨hb, hkey⟩ := hk
      have heq := hv (key, geom, b) (by simp [Floating.Tree.leaves]) hkey hb
      dsimp only at heq
      subst hb; subst hkey; subst heq
      simp [Floating.Tree.editFloat]
    · have hf : (b && key == id) = false := by cases b <;> simp_all
      simp [Floating.Tree.editFloat, hf]
  | hn d geom cs ih =>
    simp only [Floating.Tree.editFloat, Floating.Tree.node.injEq, true_and]
    simp only [Floating.Tree.leaves] at hv
    induction cs with
    | nil => rfl
    | cons c cs ihl =>
      simp only [Floating.Tree.editFloats, List.cons.injEq]
      exact ⟨ih c (by simp) (fun q hq => hv q (List.mem_append_left _ hq)),
        ihl (fun x hx => ih x (by simp [hx])) (fun q hq => hv q (List.mem_append_right _ hq))⟩

theorem foldl_editFloat_node (width height : Nat) (pad : Nat → Nat)
    (d : Dir) (geom : Rect) (ys : List (Nat × (Rect × Bool))) (children : List Floating.Tree) :
    ys.foldl (fun (root : Floating.Tree) (entry : Nat × Rect × Bool) =>
      root.editFloat entry.1 (clampRect width height pad entry.1)) (Floating.Tree.node d geom children) =
    Floating.Tree.node d geom (children.map fun c =>
      ys.foldl (fun (root : Floating.Tree) (entry : Nat × Rect × Bool) =>
        root.editFloat entry.1 (clampRect width height pad entry.1)) c) := by
  induction ys generalizing children with
  | nil => simp
  | cons y ys ihy =>
    simp only [List.foldl_cons, Floating.Tree.editFloat]
    have hemap : Floating.Tree.editFloats children y.1 (clampRect width height pad y.1) =
        children.map (fun c => c.editFloat y.1 (clampRect width height pad y.1)) := by
      clear ihy
      induction children with
      | nil => rfl
      | cons c cs ihc => simp [Floating.Tree.editFloats, ihc]
    rw [hemap, ihy, List.map_map]
    rfl

theorem foldl_editFloat_clampTree (width height : Nat) (pad : Nat → Nat)
    (u : Floating.Tree) (xs : List (Nat × (Rect × Bool)))
    (hnd : (xs.map Prod.fst).Nodup)
    (hcov : ∀ p ∈ u.leaves, p.2.2 = true → p.1 ∈ xs.map Prod.fst) :
    xs.foldl (fun (root : Floating.Tree) (entry : Nat × Rect × Bool) =>
      root.editFloat entry.1 (clampRect width height pad entry.1)) u =
    clampTree width height pad u := by
  induction u using tree_induct with
  | hp key geom fl =>
    cases fl with
    | false =>
      have hfix : ∀ (ys : List (Nat × (Rect × Bool))),
          ys.foldl (fun (root : Floating.Tree) (entry : Nat × Rect × Bool) =>
            root.editFloat entry.1 (clampRect width height pad entry.1))
            (Floating.Tree.pane key geom false) = Floating.Tree.pane key geom false := by
        intro ys
        induction ys with
        | nil => rfl
        | cons y ys ihy => simpa [Floating.Tree.editFloat] using ihy
      exact hfix xs
    | true =>
      have hmem : key ∈ xs.map Prod.fst := hcov (key, geom, true) (by simp [Floating.Tree.leaves]) rfl
      clear hcov
      induction xs with
      | nil => simp at hmem
      | cons y ys ihy =>
        obtain ⟨hnot, hndRest⟩ := List.nodup_cons.mp hnd
        by_cases hy : key = y.1
        · subst hy
          simp only [List.foldl_cons, Floating.Tree.editFloat, Bool.true_and, beq_self_eq_true, ↓reduceIte]
          have hrest : ∀ (zs : List (Nat × (Rect × Bool))) (r' : Rect),
              y.1 ∉ zs.map Prod.fst →
              zs.foldl (fun (root : Floating.Tree) (entry : Nat × Rect × Bool) =>
                root.editFloat entry.1 (clampRect width height pad entry.1))
                (Floating.Tree.pane y.1 r' true) = Floating.Tree.pane y.1 r' true := by
            intro zs r' hnm
            induction zs with
            | nil => rfl
            | cons z zs ihz =>
              have hne : y.1 ≠ z.1 := fun heq => hnm (by simp [heq])
              have hbeq : (y.1 == z.1) = false := beq_eq_false_iff_ne.mpr hne
              simp only [List.foldl_cons, Floating.Tree.editFloat, hbeq, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte]
              exact ihz (fun hm => hnm (by simp [hm]))
          exact hrest ys _ hnot
        · have hbeq : (key == y.1) = false := beq_eq_false_iff_ne.mpr hy
          simp only [List.foldl_cons, Floating.Tree.editFloat, hbeq, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          have hmem' : key ∈ ys.map Prod.fst := by
            rw [List.map_cons] at hmem
            rcases List.mem_cons.mp hmem with hky | h'
            · exact absurd hky hy
            · exact h'
          exact ihy hndRest hmem'
  | hn d geom cs ih =>
    rw [foldl_editFloat_node]
    simp only [clampTree, Floating.Tree.node.injEq, true_and]
    simp only [Floating.Tree.leaves] at hcov
    induction cs with
    | nil => rfl
    | cons c cs ihc =>
      simp only [List.map_cons, clampTree.clampTreeList, List.cons.injEq]
      exact ⟨ih c (by simp) (fun p hp => hcov p (List.mem_append_left _ hp)),
        ihc (fun x hx => ih x (by simp [hx])) (fun p hp => hcov p (List.mem_append_right _ hp))⟩

theorem clampFloat_eq_clampTree_of_nodup (width height : Nat) (pad : Nat → Nat) (t : Floating.Tree)
    (nodup : (t.leaves.map Prod.fst).Nodup) :
    t.clampFloat width height pad = clampTree width height pad t := by
  have applyList : ∀ (xs : List (Nat × (Rect × Bool))) (u : Floating.Tree),
      (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, ∀ q ∈ u.leaves, q.1 = p.1 → q.2.2 = true → q.2.1 = p.2.1) →
      xs.foldl (fun (root : Floating.Tree) (entry : Nat × Rect × Bool) =>
        root.editFloat entry.1 (fun _ => clampRect width height pad entry.1 entry.2.1)) u =
      xs.foldl (fun (root : Floating.Tree) (entry : Nat × Rect × Bool) =>
        root.editFloat entry.1 (clampRect width height pad entry.1)) u := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons item rest ih =>
      obtain ⟨id, r, fl⟩ := item
      intro u hnd hmatch
      obtain ⟨hnot, hndRest⟩ := List.nodup_cons.mp hnd
      have hstep : u.editFloat id (fun _ => clampRect width height pad id r) =
          u.editFloat id (clampRect width height pad id) :=
        editFloat_const_eq_apply u id r (clampRect width height pad id) (hmatch (id, r, fl) (by simp))
      simp only [List.foldl_cons, hstep]
      apply ih _ hndRest
      intro p hp q hq hq1 hq2
      rw [editFloat_leaves] at hq
      obtain ⟨⟨oid, or, ofl⟩, horig, heq⟩ := List.mem_map.mp hq
      have hne : oid ≠ id := by
        intro hsame
        have hqorig : oid = q.1 := congrArg Prod.fst heq
        exact hnot (List.mem_map.mpr ⟨p, hp, by omega⟩)
      have hbeq : (oid == id) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at heq
      subst heq
      exact hmatch p (by simp [hp]) (oid, or, ofl) horig hq1 hq2
  have hsub : ((t.leaves.filter (fun p => p.2.2)).map Prod.fst).Sublist (t.leaves.map Prod.fst) :=
    List.filter_sublist.map Prod.fst
  have hndF : ((t.leaves.filter (fun p => p.2.2)).map Prod.fst).Nodup := hsub.nodup nodup
  have hmatch : ∀ p ∈ t.leaves.filter (fun p => p.2.2), ∀ q ∈ t.leaves,
      q.1 = p.1 → q.2.2 = true → q.2.1 = p.2.1 := by
    intro p hp q hq hq1 _
    have hpMem := (List.mem_filter.mp hp).1
    have hsame : q = p := Panes.same_of_mem_nodup_map nodup hq hpMem hq1
    rw [hsame]
  rw [Floating.Tree.clampFloat, ← clampFloat_foldl_eq, applyList _ _ hndF hmatch]
  apply foldl_editFloat_clampTree width height pad t _ hndF
  intro p hp hfl
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, hfl⟩, rfl⟩

theorem clampTree_idempotent (width height : Nat) (pad : Nat → Nat) (t : Floating.Tree)
    (hw : width ≤ 10000) (hh : height ≤ 10000) (hp : ∀ i, pad i ≤ 1) :
    clampTree width height pad (clampTree width height pad t) = clampTree width height pad t := by
  induction t using tree_induct with
  | hp id r fl =>
    cases fl with
    | false => rfl
    | true => simp [clampTree, clampRect_idempotent width height pad id r hw hh (hp id)]
  | hn d r cs ih =>
    simp only [clampTree, Floating.Tree.node.injEq, true_and]
    induction cs with
    | nil => rfl
    | cons c cs ihl =>
      simp only [clampTree.clampTreeList, List.cons.injEq]
      exact ⟨ih c (by simp), ihl (fun x hx => ih x (by simp [hx]))⟩

theorem clampTree_paneClasses (width height : Nat) (pad : Nat → Nat) (t : Floating.Tree) :
    (clampTree width height pad t).paneClasses = t.paneClasses := by
  induction t using tree_induct with
  | hp id r fl => cases fl <;> rfl
  | hn d r cs ih =>
    simp only [clampTree, Floating.Tree.paneClasses, Floating.Tree.leaves]
    induction cs with
    | nil => rfl
    | cons c cs ihl =>
      simp only [clampTree.clampTreeList, Floating.Tree.leavesList, List.map_append]
      have hc := ih c (by simp)
      simp only [Floating.Tree.paneClasses] at hc
      rw [hc, ihl (fun x hx => ih x (by simp [hx]))]

theorem clampTree_tiles (width height : Nat) (pad : Nat → Nat) (t : Floating.Tree) :
    (clampTree width height pad t).tiles = t.tiles := by
  induction t using tree_induct with
  | hp id r fl => cases fl <;> rfl
  | hn d r cs ih =>
    simp only [clampTree, Floating.Tree.tiles]
    have hlist : Floating.Tree.tilesList (clampTree.clampTreeList width height pad cs) =
        Floating.Tree.tilesList cs := by
      induction cs with
      | nil => rfl
      | cons c cs ihl =>
        simp only [clampTree.clampTreeList, Floating.Tree.tilesList]
        rw [ih c (by simp), ihl (fun x hx => ih x (by simp [hx]))]
    rw [hlist]

theorem clampTree_leaves_fixed (width height : Nat) (pad : Nat → Nat) (t : Floating.Tree)
    (hw : width ≤ 10000) (hh : height ≤ 10000) (hp : ∀ i, pad i ≤ 1) :
    ∀ q ∈ (clampTree width height pad t).leaves,
      q.2.2 = true → clampRect width height pad q.1 q.2.1 = q.2.1 := by
  induction t using tree_induct with
  | hp id r fl =>
    intro q hq hqfl
    cases fl with
    | false => simp [clampTree, Floating.Tree.leaves] at hq; subst hq; simp at hqfl
    | true =>
      simp only [clampTree, Floating.Tree.leaves, List.mem_singleton] at hq
      subst hq
      exact clampRect_idempotent width height pad id r hw hh (hp id)
  | hn d r cs ih =>
    intro q hq hqfl
    simp only [clampTree, Floating.Tree.leaves] at hq
    induction cs with
    | nil => simp [clampTree.clampTreeList, Floating.Tree.leavesList] at hq
    | cons c cs ihl =>
      simp only [clampTree.clampTreeList, Floating.Tree.leavesList, List.mem_append] at hq
      rcases hq with hq | hq
      · exact ih c (by simp) q hq hqfl
      · exact ihl (fun x hx => ih x (by simp [hx])) hq

theorem clampTree_eq_self (width height : Nat) (pad : Nat → Nat) (t : Floating.Tree)
    (h : ∀ p ∈ t.leaves, p.2.2 = true → clampRect width height pad p.1 p.2.1 = p.2.1) :
    clampTree width height pad t = t := by
  induction t using tree_induct with
  | hp id r fl =>
    cases fl with
    | false => rfl
    | true =>
      simp only [clampTree, Floating.Tree.pane.injEq, true_and, and_true]
      exact h (id, r, true) (by simp [Floating.Tree.leaves]) rfl
  | hn d r cs ih =>
    simp only [clampTree, Floating.Tree.node.injEq, true_and]
    simp only [Floating.Tree.leaves] at h
    induction cs with
    | nil => rfl
    | cons c cs ihl =>
      simp only [clampTree.clampTreeList, List.cons.injEq]
      exact ⟨ih c (by simp) (fun p hp => h p (List.mem_append_left _ hp)),
        ihl (fun x hx => ih x (by simp [hx])) (fun p hp => h p (List.mem_append_right _ hp))⟩

theorem clampFloat_paneClasses (width height : Nat) (pad : Nat → Nat) (t : Floating.Tree) :
    (t.clampFloat width height pad).paneClasses = t.paneClasses := by
  unfold Floating.Tree.clampFloat
  generalize t.leaves.filter (fun x => x.2.2) = xs
  induction xs generalizing t with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih, Floating.Tree.classes_editFloat]

theorem restoreTileSizes_paneClasses (t : Floating.Tree) (geoms : List (Nat × Rect)) :
    (t.restoreTileSizes geoms).paneClasses = t.paneClasses := by
  induction t using tree_induct with
  | hp id r fl => cases fl <;> rfl
  | hn d r cs ih =>
    simp only [Floating.Tree.restoreTileSizes, Floating.Tree.paneClasses, Floating.Tree.leaves]
    have hlist : (Floating.Tree.leavesList (Floating.Tree.restoreChildren cs geoms)).map
        (fun p => (p.1, p.2.2)) = (Floating.Tree.leavesList cs).map (fun p => (p.1, p.2.2)) := by
      induction cs with
      | nil => rfl
      | cons c cs ihl =>
        simp only [Floating.Tree.restoreChildren, Floating.Tree.leavesList, List.map_append]
        have hc := ih c (by simp)
        simp only [Floating.Tree.paneClasses] at hc
        rw [hc, ihl (fun x hx => ih x (by simp [hx]))]
    split <;> exact hlist

theorem fixOffsets_paneClasses (t : Floating.Tree) (x y : Nat) :
    (t.fixOffsets x y).paneClasses = t.paneClasses := by
  induction t using tree_induct generalizing x y with
  | hp id r fl => cases fl <;> rfl
  | hn d r cs ih =>
    simp only [Floating.Tree.fixOffsets, Floating.Tree.paneClasses, Floating.Tree.leaves]
    induction cs generalizing x y with
    | nil => rfl
    | cons c cs ihl =>
      simp only [Floating.Tree.fixChildren]
      split
      · simp only [Floating.Tree.leavesList, List.map_append]
        rw [ihl (fun u hu => ih u (by simp [hu])) x y]
      · simp only [Floating.Tree.leavesList, List.map_append]
        have hc := ih c (by simp) x y
        simp only [Floating.Tree.paneClasses] at hc
        rw [hc, ihl (fun u hu => ih u (by simp [hu]))]

theorem restoreTileSizes_floatLeaves (t : Floating.Tree) (geoms : List (Nat × Rect)) :
    (t.restoreTileSizes geoms).leaves.filter (fun p => p.2.2) =
      t.leaves.filter (fun p => p.2.2) := by
  induction t using tree_induct with
  | hp id r fl => cases fl <;> rfl
  | hn d r cs ih =>
    simp only [Floating.Tree.restoreTileSizes, Floating.Tree.leaves]
    have hlist : (Floating.Tree.leavesList (Floating.Tree.restoreChildren cs geoms)).filter (fun p => p.2.2) =
        (Floating.Tree.leavesList cs).filter (fun p => p.2.2) := by
      induction cs with
      | nil => rfl
      | cons c cs ihl =>
        simp only [Floating.Tree.restoreChildren, Floating.Tree.leavesList, List.filter_append]
        rw [ih c (by simp), ihl (fun x hx => ih x (by simp [hx]))]
    split <;> exact hlist

theorem fixOffsets_floatLeaves (t : Floating.Tree) (x y : Nat) :
    (t.fixOffsets x y).leaves.filter (fun p => p.2.2) =
      t.leaves.filter (fun p => p.2.2) := by
  induction t using tree_induct generalizing x y with
  | hp id r fl => cases fl <;> rfl
  | hn d r cs ih =>
    simp only [Floating.Tree.fixOffsets, Floating.Tree.leaves]
    induction cs generalizing x y with
    | nil => rfl
    | cons c cs ihl =>
      simp only [Floating.Tree.fixChildren]
      split
      · simp only [Floating.Tree.leavesList, List.filter_append]
        rw [ihl (fun u hu => ih u (by simp [hu])) x y]
      · simp only [Floating.Tree.leavesList, List.filter_append]
        rw [ih c (by simp) x y, ihl (fun u hu => ih u (by simp [hu]))]

theorem fixOffsets_tiles (t : Floating.Tree) (x y : Nat) :
    (t.fixOffsets x y).tiles = t.tiles := by
  induction t using tree_induct generalizing x y with
  | hp id r fl => cases fl <;> rfl
  | hn d r cs ih =>
    simp only [Floating.Tree.fixOffsets, Floating.Tree.tiles]
    have hlist : Floating.Tree.tilesList (Floating.Tree.fixChildren d cs x y) =
        Floating.Tree.tilesList cs := by
      induction cs generalizing x y with
      | nil => rfl
      | cons c cs ihl =>
        simp only [Floating.Tree.fixChildren]
        split
        · simp only [Floating.Tree.tilesList, ihl (fun u hu => ih u (by simp [hu])) x y]
        · simp only [Floating.Tree.tilesList, ih c (by simp) x y, ihl (fun u hu => ih u (by simp [hu]))]
    rw [hlist]

theorem panes_same_wh (c : Cell) (x y x' y' : Nat) :
    (c.panes x y).map (fun (id, r) => (id, r.w, r.h)) =
      (c.panes x' y').map (fun (id, r) => (id, r.w, r.h)) := by
  induction c using Cell.induct generalizing x y x' y' with
  | hp id w h => rfl
  | hn d w h cs ih =>
    simp only [Cell.panes]
    induction cs generalizing x y x' y' with
    | nil => rfl
    | cons a rest ihl =>
      simp only [Cell.panesList, List.map_append]
      rw [ih a (by simp) x y x' y', ihl (fun u hu => ih u (by simp [hu]))]

theorem lookup_panes_of_mem {c : Cell} {id : Nat} {r : Rect}
    (nodup : c.paneIds.Nodup) (x y : Nat) (h : (id, r) ∈ c.panes x y) :
    (c.panes x y).lookup id = some r := by
  have hkeys : ((c.panes x y).map Prod.fst).Nodup := by
    have hsame : (c.panes x y).map Prod.fst = c.paneIds := by
      have := congrArg (List.map Prod.fst) (panes_same_wh c x y 0 0)
      simpa [Cell.paneIds, List.map_map, Function.comp_def] using this
    rwa [hsame]
  obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem h
  refine List.lookup_eq_some_iff.mpr ⟨l₁, l₂, heq, ?_⟩
  rw [heq, List.map_append, List.map_cons, List.nodup_append] at hkeys
  intro p hp
  have hne : id ≠ p.1 := fun hsame =>
    hkeys.2.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) id (by simp) hsame.symm
  exact bne_iff_ne.mpr hne

theorem node_paneIds_eq (d : Dir) (w h : Nat) (cs : List Cell) :
    (Cell.node d w h cs).paneIds = cs.flatMap Cell.paneIds := by
  have aux : ∀ (ys : List Cell) (ax ay : Nat),
      (Cell.panesList d ax ay ys).map Prod.fst = ys.flatMap Cell.paneIds := by
    intro ys
    induction ys with
    | nil => intro _ _; rfl
    | cons y ys ihy =>
      intro ax ay
      simp only [Cell.panesList, List.map_append, List.flatMap_cons]
      have hy : (y.panes ax ay).map Prod.fst = y.paneIds := by
        have := congrArg (List.map Prod.fst) (panes_same_wh y ax ay 0 0)
        simpa [Cell.paneIds, List.map_map, Function.comp_def] using this
      rw [hy, ihy]
  exact aux cs 0 0

theorem tree_tiles_owned_sublist (t : Floating.Tree) :
    ∀ c, t.tiles = some c → c.paneIds.Sublist (t.leaves.map Prod.fst) := by
  induction t using tree_induct with
  | hp id r fl =>
    intro c hc
    cases fl with
    | true => simp [Floating.Tree.tiles] at hc
    | false =>
      simp only [Floating.Tree.tiles, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst c
      exact .refl _
  | hn d r cs ih =>
    intro c hc
    simp only [Floating.Tree.tiles] at hc
    have hlist : (Floating.Tree.tilesList cs).flatMap Cell.paneIds |>.Sublist
        ((Floating.Tree.leavesList cs).map Prod.fst) := by
      clear hc
      induction cs with
      | nil => exact .slnil
      | cons a rest ihl =>
        simp only [Floating.Tree.tilesList, Floating.Tree.leavesList, List.map_append, List.flatMap_append]
        apply List.Sublist.append _ (ihl (fun x hx => ih x (by simp [hx])))
        cases ha : a.tiles with
        | none => simp
        | some cell =>
          simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact ih a (by simp) cell ha
    cases htl : Floating.Tree.tilesList cs with
    | nil => simp [htl] at hc
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [htl, Option.some.injEq] at hc
        subst c
        simpa [Floating.Tree.leaves, htl] using hlist
      | cons b bs =>
        simp only [htl, Option.some.injEq] at hc
        subst c
        rw [node_paneIds_eq, ← htl]
        exact hlist

theorem tiled_leaf_mem_tiles (t : Floating.Tree) (q : Nat × (Rect × Bool))
    (hq : q ∈ t.leaves) (hqfl : q.2.2 = false) :
    ∃ c, t.tiles = some c ∧ q.1 ∈ c.paneIds := by
  induction t using tree_induct with
  | hp id r fl =>
    simp only [Floating.Tree.leaves, List.mem_singleton] at hq
    subst hq
    cases fl with
    | true => simp at hqfl
    | false => exact ⟨.pane id r.w r.h, rfl, by simp [Cell.paneIds, Cell.panes]⟩
  | hn d r cs ih =>
    simp only [Floating.Tree.leaves] at hq
    have hin : q.1 ∈ (Floating.Tree.tilesList cs).flatMap Cell.paneIds := by
      induction cs with
      | nil => simp [Floating.Tree.leavesList] at hq
      | cons c rest ihl =>
        simp only [Floating.Tree.leavesList, List.mem_append] at hq
        simp only [Floating.Tree.tilesList, List.flatMap_append, List.mem_append]
        rcases hq with hq | hq
        · left
          obtain ⟨cell, hct, hcm⟩ := ih c (by simp) hq
          simp [hct, hcm]
        · right
          exact ihl (fun x hx => ih x (by simp [hx])) hq
    cases htl : Floating.Tree.tilesList cs with
    | nil => simp [htl] at hin
    | cons a rest =>
      cases rest with
      | nil =>
        refine ⟨a, by simp [Floating.Tree.tiles, htl], ?_⟩
        simpa [htl] using hin
      | cons b bs =>
        refine ⟨.node d r.w r.h (a :: b :: bs), by simp [Floating.Tree.tiles, htl], ?_⟩
        rw [node_paneIds_eq, ← htl]
        exact hin

theorem foldl_extent_eq (d : Dir) (ts : List Floating.Tree) (init : Nat) :
    ts.foldl (fun k c => k + Floating.dimension c.geometry d + 1) init =
      init + ts.foldl (fun k c => k + Floating.dimension c.geometry d + 1) 0 := by
  induction ts generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init + Floating.dimension a.geometry d + 1), ih (0 + Floating.dimension a.geometry d + 1)]
    omega

theorem restoreTileSizes_none (t : Floating.Tree) (geoms : List (Nat × Rect))
    (h : t.tiles = none) : (t.restoreTileSizes geoms).tiles = none := by
  induction t using tree_induct with
  | hp id r fl =>
    cases fl with
    | true => rfl
    | false => simp [Floating.Tree.tiles] at h
  | hn d r cs ih =>
    simp only [Floating.Tree.tiles] at h
    have hnil : Floating.Tree.tilesList cs = [] := by
      cases htl : Floating.Tree.tilesList cs with
      | nil => rfl
      | cons _ rest => cases rest <;> simp [htl] at h
    have hlist : Floating.Tree.tilesList (Floating.Tree.restoreChildren cs geoms) = [] := by
      clear h
      induction cs with
      | nil => rfl
      | cons a rest ihl =>
        simp only [Floating.Tree.tilesList, List.append_eq_nil_iff] at hnil
        have han : a.tiles = none := by cases ha : a.tiles <;> simp [ha] at hnil; rfl
        simp only [Floating.Tree.restoreChildren, Floating.Tree.tilesList, List.append_eq_nil_iff]
        exact ⟨by rw [ih a (by simp) han]; rfl, ihl (fun x hx => ih x (by simp [hx])) hnil.2⟩
    simp only [Floating.Tree.restoreTileSizes]
    split <;> simp [Floating.Tree.tiles, hlist]

theorem restoreTileSizes_eq_self_of_none (t : Floating.Tree) (geoms : List (Nat × Rect))
    (h : t.tiles = none) : t.restoreTileSizes geoms = t := by
  induction t using tree_induct with
  | hp _ _ f => cases f <;> simp [Floating.Tree.tiles, Floating.Tree.restoreTileSizes] at h ⊢
  | hn d r cs ih =>
    simp only [Floating.Tree.tiles] at h
    have hnil : Floating.Tree.tilesList cs = [] := by
      cases htl : Floating.Tree.tilesList cs with
      | nil => rfl
      | cons _ tl => cases tl <;> simp [htl] at h
    have hrec : Floating.Tree.restoreChildren cs geoms = cs := by
      clear h
      induction cs with
      | nil => rfl
      | cons c rest ihl =>
        simp only [Floating.Tree.tilesList, List.append_eq_nil_iff] at hnil
        have hcn : c.tiles = none := by cases hc : c.tiles <;> simp [hc] at hnil; rfl
        simp [Floating.Tree.restoreChildren, ih c (by simp) hcn, ihl (fun x hx => ih x (by simp [hx])) hnil.2]
    have hfilt : cs.filter Floating.Tree.tiled = [] := by
      clear h ih hrec
      induction cs with
      | nil => rfl
      | cons c rest ihl =>
        simp only [Floating.Tree.tilesList, List.append_eq_nil_iff] at hnil
        have hcn : c.tiles = none := by cases hc : c.tiles <;> simp [hc] at hnil; rfl
        simp [Floating.Tree.tiled, hcn, ihl hnil.2]
    simp [Floating.Tree.restoreTileSizes, hrec, hfilt]

theorem restoreTileSizes_tiles_geom (t : Floating.Tree) (geoms : List (Nat × Rect)) :
    ∀ (c adj : Cell), t.tiles = some c → adj.shape = c.shape → WF adj →
      (∀ id w h, (id, w, h) ∈ (adj.panes 0 0).map (fun (i, r) => (i, r.w, r.h)) →
        ∃ r, geoms.lookup id = some r ∧ r.w = w ∧ r.h = h) →
      (t.restoreTileSizes geoms).tiles = some adj ∧
      (t.restoreTileSizes geoms).geometry.w = adj.sx ∧
      (t.restoreTileSizes geoms).geometry.h = adj.sy := by
  induction t using tree_induct with
  | hp id r fl =>
    intro c adj ht hsh _ hlu
    cases fl with
    | true => simp [Floating.Tree.tiles] at ht
    | false =>
      simp only [Floating.Tree.tiles, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ht
      subst c
      cases adj with
      | node _ _ _ _ => simp [Cell.shape] at hsh
      | pane id' sx' sy' =>
        simp only [Cell.shape, Shape.pane.injEq] at hsh
        subst id'
        obtain ⟨rect, hlook, hw, hh⟩ := hlu id sx' sy' (by simp [Cell.panes])
        simp [Floating.Tree.restoreTileSizes, hlook, Floating.Tree.tiles, Floating.Tree.geometry,
          Cell.sx, Cell.sy, hw, hh]
  | hn d r cs ih =>
    intro c adj ht hsh hwf hlu
    have hchild : ∀ (xs : List Floating.Tree) (adjs : List Cell),
        (∀ u ∈ xs, ∀ (c adj : Cell), u.tiles = some c → adj.shape = c.shape → WF adj →
          (∀ id w h, (id, w, h) ∈ (adj.panes 0 0).map (fun (i, r) => (i, r.w, r.h)) →
            ∃ r, geoms.lookup id = some r ∧ r.w = w ∧ r.h = h) →
          (u.restoreTileSizes geoms).tiles = some adj ∧
          (u.restoreTileSizes geoms).geometry.w = adj.sx ∧
          (u.restoreTileSizes geoms).geometry.h = adj.sy) →
        Cell.shapes adjs = Cell.shapes (Floating.Tree.tilesList xs) →
        (∀ a ∈ adjs, WF a) →
        (∀ a ∈ adjs, ∀ id w h, (id, w, h) ∈ (a.panes 0 0).map (fun (i, r) => (i, r.w, r.h)) →
          ∃ r, geoms.lookup id = some r ∧ r.w = w ∧ r.h = h) →
        Floating.Tree.tilesList (Floating.Tree.restoreChildren xs geoms) = adjs ∧
        ((Floating.Tree.restoreChildren xs geoms).filter Floating.Tree.tiled).map
          (fun u => (u.geometry.w, u.geometry.h)) = adjs.map (fun a => (a.sx, a.sy)) := by
      intro xs
      induction xs with
      | nil =>
        intro adjs _ hs _ _
        cases adjs with
        | nil => simp [Floating.Tree.restoreChildren, Floating.Tree.tilesList]
        | cons _ _ => simp [Floating.Tree.tilesList, Cell.shapes] at hs
      | cons u us ihu =>
        intro adjs ihx hs hwa hlua
        cases hu : u.tiles with
        | none =>
          have hru := restoreTileSizes_none u geoms hu
          simp only [Floating.Tree.tilesList, hu, Option.toList_none, List.nil_append] at hs
          obtain ⟨htl, hgm⟩ := ihu adjs (fun x hx => ihx x (by simp [hx])) hs hwa hlua
          simp only [Floating.Tree.restoreChildren, Floating.Tree.tilesList, hru, Option.toList_none,
            List.nil_append, List.filter_cons, Floating.Tree.tiled, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte]
          exact ⟨htl, hgm⟩
        | some cell =>
          simp only [Floating.Tree.tilesList, hu, Option.toList_some, List.cons_append,
            List.nil_append] at hs
          cases adjs with
          | nil => simp [Cell.shapes] at hs
          | cons a rest =>
            simp only [Cell.shapes, List.cons.injEq] at hs
            obtain ⟨hru, hrw, hrh⟩ := ihx u (by simp) cell a hu hs.1
              (hwa a (by simp)) (hlua a (by simp))
            obtain ⟨htl, hgm⟩ := ihu rest (fun x hx => ihx x (by simp [hx])) hs.2
              (fun x hx => hwa x (by simp [hx])) (fun x hx => hlua x (by simp [hx]))
            simp only [Floating.Tree.restoreChildren, Floating.Tree.tilesList, hru, Option.toList_some,
              List.cons_append, List.nil_append, List.filter_cons, Floating.Tree.tiled,
              Option.isSome_some, ↓reduceIte, List.map_cons]
            exact ⟨by rw [htl], by rw [hrw, hrh, hgm]⟩
    have hfoldSpan : ∀ (ts : List Floating.Tree) (adjs : List Cell),
        ts.map (fun u => (u.geometry.w, u.geometry.h)) = adjs.map (fun a => (a.sx, a.sy)) →
        ts.foldl (fun k u => k + Floating.dimension u.geometry d + 1) 0 = Tmuxspec.span d adjs := by
      intro ts
      induction ts with
      | nil =>
        intro adjs hm
        cases adjs with
        | nil => rfl
        | cons _ _ => simp at hm
      | cons u us ihu =>
        intro adjs hm
        cases adjs with
        | nil => simp at hm
        | cons a rest =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hm
          simp only [List.foldl_cons, Tmuxspec.span_cons]
          rw [foldl_extent_eq, ihu rest hm.2]
          have hdim : Floating.dimension u.geometry d = a.sz d := by
            cases d <;> simp [Floating.dimension, Tmuxspec.pick, Cell.sz, hm.1.1, hm.1.2]
          omega
    simp only [Floating.Tree.tiles] at ht
    cases htl : Floating.Tree.tilesList cs with
    | nil => simp [htl] at ht
    | cons c0 rest =>
      cases rest with
      | nil =>
        simp only [htl, Option.some.injEq] at ht
        subst c
        obtain ⟨htl', hgm⟩ := hchild cs [adj] ih (by simp [htl, Cell.shapes, hsh])
          (by simpa using hwf) (by simpa using hlu)
        simp only [Floating.Tree.restoreTileSizes]
        cases hfilt : (Floating.Tree.restoreChildren cs geoms).filter Floating.Tree.tiled with
        | nil => simp [hfilt] at hgm
        | cons first tail =>
          rw [hfilt] at hgm
          cases tail with
          | cons _ _ => simp at hgm
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hgm
            have hfold : ([first].foldl (fun k u => k + Floating.dimension u.geometry d + 1) 0) - 1 =
                Floating.dimension first.geometry d := by
              simp only [List.foldl_cons, List.foldl_nil]
              omega
            rw [hfold]
            cases d <;>
              exact ⟨by simp [Floating.Tree.tiles, htl'], hgm.1, hgm.2⟩
      | cons c1 tail =>
        simp only [htl, Option.some.injEq] at ht
        subst c
        cases adj with
        | pane _ _ _ => simp [Cell.shape] at hsh
        | node d' sx' sy' acs =>
          simp only [Cell.shape, Shape.node.injEq] at hsh
          obtain ⟨hd, hshList⟩ := hsh
          subst d'
          rw [Tmuxspec.wf_node_iff] at hwf
          obtain ⟨hlen, hfit, hspan⟩ := hwf
          have hluChild : ∀ a ∈ acs, ∀ id w h,
              (id, w, h) ∈ (a.panes 0 0).map (fun (i, r) => (i, r.w, r.h)) →
              ∃ r, geoms.lookup id = some r ∧ r.w = w ∧ r.h = h := by
            intro a ha id w h hmem
            apply hlu id w h
            have aux : ∀ (ys : List Cell) (ax ay : Nat), a ∈ ys →
                (id, w, h) ∈ (Cell.panesList d ax ay ys).map (fun (i, r) => (i, r.w, r.h)) := by
              intro ys
              induction ys with
              | nil => intro _ _ h0; cases h0
              | cons y ys ihy =>
                intro ax ay hma
                simp only [Cell.panesList, List.map_append, List.mem_append]
                rcases List.mem_cons.mp hma with rfl | hma
                · left
                  rwa [panes_same_wh a ax ay 0 0]
                · right
                  exact ihy _ _ hma
            exact aux acs 0 0 ha
          obtain ⟨htl', hgm⟩ := hchild cs acs ih (by rw [htl]; exact hshList)
            (fun a ha => (hfit a ha).1) hluChild
          simp only [Floating.Tree.restoreTileSizes]
          cases hfilt : (Floating.Tree.restoreChildren cs geoms).filter Floating.Tree.tiled with
          | nil =>
            rw [hfilt] at hgm
            cases acs with
            | nil => simp at hlen
            | cons _ _ => simp at hgm
          | cons first tail' =>
            rw [hfilt] at hgm
            have hspanEq := hfoldSpan (first :: tail') acs hgm
            cases acs with
            | nil => simp at hlen
            | cons a0 arest =>
              cases arest with
              | nil => simp at hlen
              | cons a1 atail =>
                have ha0 := (hfit a0 (by simp)).2
                have hf0 : first.geometry.w = a0.sx ∧ first.geometry.h = a0.sy := by
                  simpa using congrArg List.head? hgm
                have hcross : Floating.dimension first.geometry d.flip = Tmuxspec.pick d.flip sx' sy' := by
                  cases d <;> simpa [Floating.dimension, Dir.flip, Tmuxspec.pick, Cell.sz, hf0.1, hf0.2] using ha0
                have hext : (first :: tail').foldl (fun k u => k + Floating.dimension u.geometry d + 1) 0 - 1 =
                    Tmuxspec.pick d sx' sy' := by
                  rw [hspanEq, hspan]
                  omega
                dsimp only
                rw [hext, hcross]
                cases d <;>
                  exact ⟨by simp [Floating.Tree.tiles, htl', Floating.withSize, Tmuxspec.pick, Dir.flip], rfl, rfl⟩

theorem restoreTileSizes_tiled (t : Floating.Tree) (geoms : List (Nat × Rect)) :
    (t.restoreTileSizes geoms).tiled = t.tiled := by
  induction t using tree_induct with
  | hp id r fl => cases fl <;> rfl
  | hn d r cs ih =>
    have hne : (Floating.Tree.tilesList (Floating.Tree.restoreChildren cs geoms)).isEmpty =
        (Floating.Tree.tilesList cs).isEmpty := by
      induction cs with
      | nil => rfl
      | cons c rest ihl =>
        have hc := ih c (by simp)
        have hr := ihl (fun u hu => ih u (by simp [hu]))
        simp only [Floating.Tree.restoreChildren, Floating.Tree.tilesList]
        cases h1 : (c.restoreTileSizes geoms).tiles <;> cases h2 : c.tiles <;>
          simp [Floating.Tree.tiled, h1, h2] at hc ⊢
        exact hr
    simp only [Floating.Tree.restoreTileSizes]
    split <;>
      · simp only [Floating.Tree.tiled, Floating.Tree.tiles]
        cases h1 : Floating.Tree.tilesList (Floating.Tree.restoreChildren cs geoms) <;>
          cases h2 : Floating.Tree.tilesList cs <;>
          simp [h1, h2] at hne ⊢
        · rename_i a as b bs
          cases as <;> cases bs <;> rfl

mutual
inductive SameTiledPos : Floating.Tree → Floating.Tree → Prop where
  | untiled {t : Floating.Tree} : t.tiled = false → SameTiledPos t t
  | pane {id : Nat} {r₁ r₂ : Rect} :
    r₁.w = r₂.w → r₁.h = r₂.h →
    SameTiledPos (.pane id r₁ false) (.pane id r₂ false)
  | node {d : Dir} {r₁ r₂ : Rect} {cs₁ cs₂ : List Floating.Tree} :
    (Floating.Tree.node d r₁ cs₁).tiled = true →
    r₁.w = r₂.w → r₁.h = r₂.h →
    SameTiledPosList cs₁ cs₂ →
    SameTiledPos (.node d r₁ cs₁) (.node d r₂ cs₂)
inductive SameTiledPosList : List Floating.Tree → List Floating.Tree → Prop where
  | nil : SameTiledPosList [] []
  | cons {a b : Floating.Tree} {xs ys : List Floating.Tree} :
    SameTiledPos a b → SameTiledPosList xs ys → SameTiledPosList (a :: xs) (b :: ys)
end

mutual
theorem sameTiledPos_tiled {t₁ t₂ : Floating.Tree} (h : SameTiledPos t₁ t₂) :
    t₁.tiled = t₂.tiled := by
  cases h with
  | untiled _ => rfl
  | pane _ _ => rfl
  | @node d r₁ r₂ cs₁ cs₂ _ _ _ hcs =>
    have hl := sameTiledPosList_empty hcs
    cases h1 : Floating.Tree.tilesList cs₁ <;> cases h2 : Floating.Tree.tilesList cs₂ <;>
      simp [h1, h2] at hl
    · simp [Floating.Tree.tiled, Floating.Tree.tiles, h1, h2]
    · rename_i a as b bs
      cases as <;> cases bs <;> simp [Floating.Tree.tiled, Floating.Tree.tiles, h1, h2]
theorem sameTiledPosList_empty {xs ys : List Floating.Tree} (h : SameTiledPosList xs ys) :
    (Floating.Tree.tilesList xs).isEmpty = (Floating.Tree.tilesList ys).isEmpty := by
  cases h with
  | nil => rfl
  | @cons a b xs' ys' hab hrest =>
    have ht := sameTiledPos_tiled hab
    have hr := sameTiledPosList_empty hrest
    simp only [Floating.Tree.tilesList]
    cases h1 : a.tiles <;> cases h2 : b.tiles <;> simp [Floating.Tree.tiled, h1, h2] at ht ⊢
    exact hr
end

theorem sameTiledPos_wh {t₁ t₂ : Floating.Tree} (h : SameTiledPos t₁ t₂) :
    t₁.geometry.w = t₂.geometry.w ∧ t₁.geometry.h = t₂.geometry.h := by
  cases h with
  | untiled _ => exact ⟨rfl, rfl⟩
  | pane hw hh => exact ⟨hw, hh⟩
  | node _ hw hh _ => exact ⟨hw, hh⟩

theorem sameTiledPos_fixOffsets (t : Floating.Tree) (x y : Nat) (ht : t.tiled = true) :
    SameTiledPos t (t.fixOffsets x y) := by
  induction t using tree_induct generalizing x y with
  | hp id r fl =>
    cases fl with
    | true => simp [Floating.Tree.tiled, Floating.Tree.tiles] at ht
    | false => exact SameTiledPos.pane rfl rfl
  | hn d r cs ih =>
    refine SameTiledPos.node ht rfl rfl ?_
    clear ht
    induction cs generalizing x y with
    | nil => exact .nil
    | cons c rest ihl =>
      simp only [Floating.Tree.fixChildren]
      by_cases htc : c.tiled = true
      · simp only [htc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact .cons (ih c (by simp) x y htc) (ihl (fun u hu => ih u (by simp [hu])) _ _)
      · have htf : c.tiled = false := by cases hc : c.tiled <;> simp_all
        simp only [htf, Bool.not_false, ↓reduceIte]
        exact .cons (SameTiledPos.untiled htf) (ihl (fun u hu => ih u (by simp [hu])) x y)

mutual
theorem fixOffsets_eq_of_sameTiledPos {t₁ t₂ : Floating.Tree} (h : SameTiledPos t₁ t₂) (x y : Nat) :
    t₁.fixOffsets x y = t₂.fixOffsets x y := by
  cases h with
  | untiled _ => rfl
  | @pane id r₁ r₂ hw hh =>
    cases r₁; cases r₂
    simp only at hw hh
    subst hw; subst hh
    rfl
  | @node d r₁ r₂ cs₁ cs₂ _ hw hh hcs =>
    cases r₁; cases r₂
    simp only at hw hh
    subst hw; subst hh
    simp only [Floating.Tree.fixOffsets, Floating.Tree.node.injEq, true_and]
    exact fixChildren_eq_of_sameTiledPos d hcs x y
theorem fixChildren_eq_of_sameTiledPos (d : Dir) {xs ys : List Floating.Tree}
    (h : SameTiledPosList xs ys) (x y : Nat) :
    Floating.Tree.fixChildren d xs x y = Floating.Tree.fixChildren d ys x y := by
  cases h with
  | nil => rfl
  | @cons a b xs' ys' hab hrest =>
    have ht := sameTiledPos_tiled hab
    have hwh := sameTiledPos_wh hab
    simp only [Floating.Tree.fixChildren]
    by_cases hta : a.tiled = true
    · have htb : b.tiled = true := ht.symm.trans hta
      simp only [hta, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwh.1, hwh.2, List.cons.injEq]
      exact ⟨fixOffsets_eq_of_sameTiledPos hab x y, fixChildren_eq_of_sameTiledPos d hrest _ _⟩
    · have htaf : a.tiled = false := by cases ha : a.tiled <;> simp_all
      have htbf : b.tiled = false := ht.symm.trans htaf
      have heq : a = b := by
        cases hab with
        | untiled _ => rfl
        | pane _ _ => simp [Floating.Tree.tiled, Floating.Tree.tiles] at htaf
        | node htn _ _ _ => rw [htn] at htaf; cases htaf
      simp only [htbf, Bool.not_false, ↓reduceIte, heq, List.cons.injEq, true_and]
      exact fixChildren_eq_of_sameTiledPos d hrest x y
end

theorem sameTiledPosList_fold_extent (d : Dir) {xs ys : List Floating.Tree}
    (h : SameTiledPosList xs ys) :
    xs.foldl (fun k c => k + Floating.dimension c.geometry d + 1) 0 =
      ys.foldl (fun k c => k + Floating.dimension c.geometry d + 1) 0 := by
  cases h with
  | nil => rfl
  | cons hab hrest =>
    have hwh := sameTiledPos_wh hab
    have ih := sameTiledPosList_fold_extent d hrest
    simp only [List.foldl_cons]
    rw [foldl_extent_eq d _ (0 + _ + 1), foldl_extent_eq d _ (0 + _ + 1), ih]
    cases d <;> simp [Floating.dimension, Tmuxspec.pick, hwh.1, hwh.2]

theorem sameTiledPosList_filter_tiled {xs ys : List Floating.Tree} (h : SameTiledPosList xs ys) :
    SameTiledPosList (xs.filter Floating.Tree.tiled) (ys.filter Floating.Tree.tiled) := by
  cases h with
  | nil => exact .nil
  | cons hab hrest =>
    have ht := sameTiledPos_tiled hab
    have ih := sameTiledPosList_filter_tiled hrest
    simp only [List.filter_cons, ht]
    split
    · exact .cons hab ih
    · exact ih

mutual
theorem sameTiledPos_restoreTileSizes {t₁ t₂ : Floating.Tree} (geoms : List (Nat × Rect))
    (h : SameTiledPos t₁ t₂)
    (hlu : ∀ p ∈ t₁.leaves, p.2.2 = false → (geoms.lookup p.1).isSome = true) :
    SameTiledPos (t₁.restoreTileSizes geoms) (t₂.restoreTileSizes geoms) := by
  cases h with
  | untiled hf =>
    have hnone : t₁.tiles = none := by cases ht : t₁.tiles <;> simp [Floating.Tree.tiled, ht] at hf ⊢
    rw [restoreTileSizes_eq_self_of_none t₁ geoms hnone]
    exact SameTiledPos.untiled hf
  | @pane id r₁ r₂ hw hh =>
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hlu (id, r₁, false) (by simp [Floating.Tree.leaves]) rfl)
    simp only [Floating.Tree.restoreTileSizes, hr, Option.getD_some]
    exact SameTiledPos.pane rfl rfl
  | @node d r₁ r₂ cs₁ cs₂ htn hw hh hcs =>
    have hrec := sameTiledPosList_restoreChildren geoms hcs hlu
    have hfilt := sameTiledPosList_filter_tiled hrec
    have htn' : ((Floating.Tree.node d r₁ cs₁).restoreTileSizes geoms).tiled = true := by
      rw [restoreTileSizes_tiled, htn]
    simp only [Floating.Tree.restoreTileSizes] at htn' ⊢
    generalize hf1 : (Floating.Tree.restoreChildren cs₁ geoms).filter Floating.Tree.tiled = f₁ at hfilt htn' ⊢
    generalize hf2 : (Floating.Tree.restoreChildren cs₂ geoms).filter Floating.Tree.tiled = f₂ at hfilt ⊢
    cases hfilt with
    | nil =>
      exact SameTiledPos.node htn' hw hh hrec
    | cons hfirst htail =>
      have hwhF := sameTiledPos_wh hfirst
      have hfEq := sameTiledPosList_fold_extent d (SameTiledPosList.cons hfirst htail)
      refine SameTiledPos.node htn' ?_ ?_ hrec
      · rw [hfEq]
        cases d <;> simp [Floating.withSize, Floating.dimension, Dir.flip, Tmuxspec.pick, hwhF.1, hwhF.2]
      · rw [hfEq]
        cases d <;> simp [Floating.withSize, Floating.dimension, Dir.flip, Tmuxspec.pick, hwhF.1, hwhF.2]
theorem sameTiledPosList_restoreChildren {xs ys : List Floating.Tree} (geoms : List (Nat × Rect))
    (h : SameTiledPosList xs ys)
    (hlu : ∀ p ∈ Floating.Tree.leavesList xs, p.2.2 = false → (geoms.lookup p.1).isSome = true) :
    SameTiledPosList (Floating.Tree.restoreChildren xs geoms) (Floating.Tree.restoreChildren ys geoms) := by
  cases h with
  | nil => exact .nil
  | cons hab hrest =>
    exact .cons
      (sameTiledPos_restoreTileSizes geoms hab (fun p hp => hlu p (List.mem_append_left _ hp)))
      (sameTiledPosList_restoreChildren geoms hrest (fun p hp => hlu p (List.mem_append_right _ hp)))
end

theorem restoreTileSizes_idempotent (t : Floating.Tree) (geoms : List (Nat × Rect))
    (hlu : ∀ p ∈ t.leaves, p.2.2 = false → (geoms.lookup p.1).isSome = true) :
    (t.restoreTileSizes geoms).restoreTileSizes geoms = t.restoreTileSizes geoms := by
  induction t using tree_induct with
  | hp id r fl =>
    cases fl with
    | true => rfl
    | false =>
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (hlu (id, r, false) (by simp [Floating.Tree.leaves]) rfl)
      simp [Floating.Tree.restoreTileSizes, hr']
  | hn d r cs ih =>
    simp only [Floating.Tree.leaves] at hlu
    have hrec : Floating.Tree.restoreChildren (Floating.Tree.restoreChildren cs geoms) geoms =
        Floating.Tree.restoreChildren cs geoms := by
      induction cs with
      | nil => rfl
      | cons c rest ihl =>
        simp only [Floating.Tree.restoreChildren, List.cons.injEq]
        exact ⟨ih c (by simp) (fun p hp => hlu p (List.mem_append_left _ hp)),
          ihl (fun x hx => ih x (by simp [hx])) (fun p hp => hlu p (List.mem_append_right _ hp))⟩
    simp only [Floating.Tree.restoreTileSizes]
    split
    · rename_i hnil
      simp only [Floating.Tree.restoreTileSizes, hrec, hnil]
    · rename_i first tail hcons
      simp only [Floating.Tree.restoreTileSizes, hrec, hcons, Floating.Tree.node.injEq, true_and, and_true]
      cases d <;> rfl

theorem restoreTileSizes_fixOffsets_idempotent (t : Floating.Tree) (geoms : List (Nat × Rect))
    (x y : Nat) (ht : t.tiled = true)
    (hlu : ∀ p ∈ t.leaves, p.2.2 = false → (geoms.lookup p.1).isSome = true) :
    (((t.restoreTileSizes geoms).fixOffsets x y).restoreTileSizes geoms).fixOffsets x y =
      (t.restoreTileSizes geoms).fixOffsets x y := by
  have hlu' : ∀ p ∈ (t.restoreTileSizes geoms).leaves, p.2.2 = false → (geoms.lookup p.1).isSome = true := by
    intro p hp hfl
    have hcls : (t.restoreTileSizes geoms).paneClasses = t.paneClasses := restoreTileSizes_paneClasses t geoms
    have hmem : (p.1, false) ∈ t.paneClasses := by
      rw [← hcls]
      exact List.mem_map.mpr ⟨p, hp, by simp [hfl]⟩
    obtain ⟨⟨qid, qr, qfl⟩, hq, hqeq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at hqeq
    obtain ⟨rfl, rfl⟩ := hqeq
    exact hlu (p.1, qr, false) hq rfl
  have ht1 : (t.restoreTileSizes geoms).tiled = true := by rw [restoreTileSizes_tiled, ht]
  have h1 : SameTiledPos (t.restoreTileSizes geoms) ((t.restoreTileSizes geoms).fixOffsets x y) :=
    sameTiledPos_fixOffsets _ x y ht1
  have h2 : SameTiledPos ((t.restoreTileSizes geoms).restoreTileSizes geoms)
      (((t.restoreTileSizes geoms).fixOffsets x y).restoreTileSizes geoms) :=
    sameTiledPos_restoreTileSizes geoms h1 hlu'
  rw [restoreTileSizes_idempotent t geoms hlu] at h2
  exact (fixOffsets_eq_of_sameTiledPos h2 x y).symm

theorem floatBorder_le_one (g : Given) (st : State) (id : Nat) :
    (Panes.floatBorder g st id).toNat ≤ 1 := by
  unfold Panes.floatBorder
  split <;> decide

theorem fitMixed_idempotent (g : Given) (st st' : State) (l : Floating.Layout)
    (width height : Nat) (border : Option Bool := none) (extra : Nat := 0)
    (hopt : st'.options = st.options)
    (hw : width ≤ 10000) (hh : height ≤ 10000)
    (nodup : (l.root.leaves.map Prod.fst).Nodup)
    (tiledWf : ∀ c, l.root.tiles = some c → WF c) :
    let l₁ := (Panes.fitMixed g st l width height border extra).fix
    (Panes.fitMixed g st' l₁ width height border extra).fix = l₁ := by
  have hpadEq : (fun id => (Panes.floatBorder g st' id).toNat) =
      (fun id => (Panes.floatBorder g st id).toNat) := by
    funext id
    simp [Panes.floatBorder, Panes.number, hopt]
  let pad := fun id => (Panes.floatBorder g st id).toNat
  have hpadLe : ∀ id, pad id ≤ 1 := floatBorder_le_one g st
  have hcl1 : l.root.clampFloat width height pad = clampTree width height pad l.root :=
    clampFloat_eq_clampTree_of_nodup width height pad l.root nodup
  have hndCl : ((clampTree width height pad l.root).leaves.map Prod.fst).Nodup := by
    have hcls := clampTree_paneClasses width height pad l.root
    have hids : (clampTree width height pad l.root).leaves.map Prod.fst = l.root.leaves.map Prod.fst := by
      have := congrArg (List.map Prod.fst) hcls
      simpa [Floating.Tree.paneClasses, List.map_map, Function.comp_def] using this
    rwa [hids]
  have htilesCl : (clampTree width height pad l.root).tiles = l.root.tiles :=
    clampTree_tiles width height pad l.root
  dsimp only
  unfold Panes.fitMixed
  simp only [hpadEq, show (fun id => (Panes.floatBorder g st id).toNat) = pad from rfl, hcl1]
  cases htl : (clampTree width height pad l.root).tiles with
  | none =>
    cases hcl : clampTree width height pad l.root with
    | pane pid r fl =>
      simp only [hcl, Floating.Layout.fix] at hndCl htl ⊢
      have hclIdem : clampTree width height pad (.pane pid r fl) = .pane pid r fl := by
        rw [← hcl]; exact clampTree_idempotent width height pad l.root hw hh hpadLe
      rw [clampFloat_eq_clampTree_of_nodup width height pad _ hndCl, hclIdem, htl]
    | node d r cs =>
      simp only [hcl, Floating.Layout.fix] at hndCl htl ⊢
      have hclIdem : clampTree width height pad (.node d r cs) = .node d r cs := by
        rw [← hcl]; exact clampTree_idempotent width height pad l.root hw hh hpadLe
      have hcsIdem : clampTree.clampTreeList width height pad cs = cs := by
        have := hclIdem
        simp only [clampTree, Floating.Tree.node.injEq] at this
        exact this.2.2
      have hclNode : clampTree width height pad (.node d ⟨0, 0, max width r.w, max height r.h⟩ cs) =
          .node d ⟨0, 0, max width r.w, max height r.h⟩ cs := by
        simp only [clampTree, hcsIdem]
      have htilesNode : (Floating.Tree.node d ⟨0, 0, max width r.w, max height r.h⟩ cs).tiles = none := by
        cases hts : Floating.Tree.tilesList cs with
        | nil => simp [Floating.Tree.tiles, hts]
        | cons x xs => cases xs <;> simp [Floating.Tree.tiles, hts] at htl
      have hndNode : (List.map Prod.fst (Floating.Tree.node d ⟨0, 0, max width r.w, max height r.h⟩ cs).leaves).Nodup := hndCl
      rw [clampFloat_eq_clampTree_of_nodup width height pad (.node d ⟨0, 0, max width r.w, max height r.h⟩ cs) hndNode,
        hclNode, htilesNode]
      simp [Nat.max_eq_right (Nat.le_max_left width r.w), Nat.max_eq_right (Nat.le_max_left height r.h)]
  | some tiled =>
    have hwfTiled : WF tiled := tiledWf tiled (htilesCl.symm.trans htl)
    let adj := Tmuxspec.resizeWindowBorder border extra width height tiled
    have hwfAdj : WF adj := Tmuxspec.wf_resizeWindowBorder border extra width height tiled hwfTiled
    have hshAdj : adj.shape = tiled.shape := Tmuxspec.shape_resizeWindowBorder border extra width height tiled
    have hndAdj : adj.paneIds.Nodup := by
      rw [Tmuxspec.LayoutIds.ids_of_shape hshAdj]
      exact (tree_tiles_owned_sublist _ tiled htl).nodup hndCl
    have hluAdj : ∀ id w h, (id, w, h) ∈ (adj.panes 0 0).map (fun (i, r) => (i, r.w, r.h)) →
        ∃ r, (adj.panes 0 0).lookup id = some r ∧ r.w = w ∧ r.h = h := by
      intro id w h hm
      obtain ⟨⟨i, rect⟩, hmem, heq⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨rect, lookup_panes_of_mem hndAdj 0 0 hmem, rfl, rfl⟩
    let cl := clampTree width height pad l.root
    let r₁ := (cl.restoreTileSizes (adj.panes 0 0)).fixOffsets 0 0
    have hcls1 : r₁.paneClasses = cl.paneClasses := by
      rw [fixOffsets_paneClasses, restoreTileSizes_paneClasses]
    have hnd1 : (r₁.leaves.map Prod.fst).Nodup := by
      have hids : r₁.leaves.map Prod.fst = cl.leaves.map Prod.fst := by
        have := congrArg (List.map Prod.fst) hcls1
        simpa [Floating.Tree.paneClasses, List.map_map, Function.comp_def] using this
      rwa [hids]
    have hcl2 : r₁.clampFloat width height pad = r₁ := by
      rw [clampFloat_eq_clampTree_of_nodup width height pad r₁ hnd1]
      apply clampTree_eq_self
      intro p hp hfl
      have hmem : p ∈ r₁.leaves.filter (fun q => q.2.2) := List.mem_filter.mpr ⟨hp, hfl⟩
      rw [fixOffsets_floatLeaves, restoreTileSizes_floatLeaves] at hmem
      exact clampTree_leaves_fixed width height pad l.root hw hh hpadLe p (List.mem_filter.mp hmem).1 hfl
    have htiles1 : r₁.tiles = some adj := by
      rw [fixOffsets_tiles]
      exact (restoreTileSizes_tiles_geom cl (adj.panes 0 0) tiled adj htl hshAdj hwfAdj hluAdj).1
    have hluCl : ∀ p ∈ cl.leaves, p.2.2 = false → ((adj.panes 0 0).lookup p.1).isSome = true := by
      intro p hp hfl
      obtain ⟨c, hct, hcm⟩ := tiled_leaf_mem_tiles cl p hp hfl
      have hceq : c = tiled := Option.some.inj (hct.symm.trans htl)
      have hmemAdj : p.1 ∈ adj.paneIds := by
        rw [Tmuxspec.LayoutIds.ids_of_shape hshAdj, ← hceq]
        exact hcm
      obtain ⟨⟨id, rect⟩, hpair, heq⟩ := List.mem_map.mp hmemAdj
      simp only at heq
      subst heq
      rw [lookup_panes_of_mem hndAdj 0 0 hpair]
      rfl
    have hcl2' : ({ l with root := r₁, width := adj.sx, height := adj.sy }.fix.root.clampFloat width height pad) = r₁ :=
      hcl2
    have hfix : (match (r₁.clampFloat width height pad).tiles with
      | none =>
        match r₁.clampFloat width height pad with
        | .node d r cs =>
          let w := max width r.w
          let h := max height r.h
          { { l with root := r₁, width := adj.sx, height := adj.sy }.fix with
            root := .node d ⟨0, 0, w, h⟩ cs, width := w, height := h }
        | .pane .. =>
          { { l with root := r₁, width := adj.sx, height := adj.sy }.fix with
            root := r₁.clampFloat width height pad, width := width, height := height }
      | some tiled =>
        let adjusted := Tmuxspec.resizeWindowBorder border extra width height tiled
        let root := ((r₁.clampFloat width height pad).restoreTileSizes (adjusted.panes 0 0)).fixOffsets 0 0
        { { l with root := r₁, width := adj.sx, height := adj.sy }.fix with
          root := root, width := adjusted.sx, height := adjusted.sy }).fix =
      { l with root := r₁, width := adj.sx, height := adj.sy }.fix := by
      rw [hcl2, htiles1]
      have hadj2 : Tmuxspec.resizeWindowBorder border extra width height adj = adj :=
        Tmuxspec.resizeWindowBorder_idempotent border extra width height tiled
      dsimp only
      have hclTiled : cl.tiled = true := by
        show (clampTree width height pad l.root).tiles.isSome = true
        rw [htl]
        rfl
      rw [hadj2, restoreTileSizes_fixOffsets_idempotent cl (adj.panes 0 0) 0 0 hclTiled hluCl]
      rfl
    exact hfix

theorem fitMixed_actual_comm (g : Given) (st : State) (l : Floating.Layout)
    (a : List (Nat × Rect)) (width height : Nat) (border : Option Bool := none) (extra : Nat := 0) :
    Panes.fitMixed g st { l with actual := a } width height border extra =
      { Panes.fitMixed g st l width height border extra with actual := a } := by
  unfold Panes.fitMixed
  dsimp only
  cases (l.root.clampFloat width height fun id => (Panes.floatBorder g st id).toNat).tiles with
  | none => cases l.root.clampFloat width height (fun id => (Panes.floatBorder g st id).toNat) <;> rfl
  | some tiled => rfl

theorem fixStatus_actual_irrel (status : Int) (l : Floating.Layout) (a : List (Nat × Rect)) :
    ({ l with actual := a } : Floating.Layout).fixStatus status = l.fixStatus status := rfl

theorem fitMixed_fixStatus_idempotent (g : Given) (st st' : State) (l : Floating.Layout)
    (status : Int) (width height : Nat) (border : Option Bool := none) (extra : Nat := 0)
    (hopt : st'.options = st.options)
    (hw : width ≤ 10000) (hh : height ≤ 10000)
    (nodup : (l.root.leaves.map Prod.fst).Nodup)
    (tiledWf : ∀ c, l.root.tiles = some c → WF c) :
    let l₁ := (Panes.fitMixed g st l width height border extra).fixStatus status
    (Panes.fitMixed g st' l₁ width height border extra).fixStatus status = l₁ := by
  have h := fitMixed_idempotent g st st' l width height border extra hopt hw hh nodup tiledWf
  have h1 : Panes.fitMixed g st' ((Panes.fitMixed g st l width height border extra).fixStatus status) width height border extra =
      { Panes.fitMixed g st' (Panes.fitMixed g st l width height border extra).fix width height border extra with
        actual := ((Panes.fitMixed g st l width height border extra).fixStatus status).actual } := by
    change Panes.fitMixed g st' { Panes.fitMixed g st l width height border extra with actual := _ } width height border extra = _
    rw [fitMixed_actual_comm g st' (Panes.fitMixed g st l width height border extra) _ width height border extra]
    have h2 : Panes.fitMixed g st' (Panes.fitMixed g st l width height border extra).fix width height border extra =
        { Panes.fitMixed g st' (Panes.fitMixed g st l width height border extra) width height border extra with
          actual := (Panes.fitMixed g st l width height border extra).fix.actual } :=
      fitMixed_actual_comm g st' (Panes.fitMixed g st l width height border extra) _ width height border extra
    rw [h2]
    rfl
  dsimp only
  rw [h1, fixStatus_actual_irrel]
  have h3 := congrArg (Floating.Layout.fixStatus status) h
  simpa only [Floating.Layout.fix, fixStatus_actual_irrel] using h3

theorem fitMixed_size (g : Given) (st : State) (l : Floating.Layout) {tile : Cell}
    (width height : Nat) (extra : Nat) (htiles : l.root.tiles = some tile)
    (nodup : (l.root.leaves.map Prod.fst).Nodup) (hwf : WF tile) :
    let out := Panes.fitMixed g st l width height none extra
    out.width = max width (floorWidth extra tile) ∧
    out.height = max height (minSize .tb tile) := by
  let pad := fun id => (Panes.floatBorder g st id).toNat
  have hcl : (l.root.clampFloat width height pad).tiles = some tile := by
    rw [clampFloat_eq_clampTree_of_nodup width height pad l.root nodup, clampTree_tiles, htiles]
  obtain ⟨hx, hy⟩ := sz_resizeWindow_floor (extra := extra) (sx := width) (sy := height) hwf
  simp only [Panes.fitMixed, show (fun id => (Panes.floatBorder g st id).toNat) = pad from rfl,
    hcl, Tmuxspec.resizeWindowBorder, hx, hy, and_self]

theorem fitMixed_size_border (g : Given) (st : State) (l : Floating.Layout) {tile : Cell}
    (top : Bool) (width height : Nat) (extra : Nat) (htiles : l.root.tiles = some tile)
    (nodup : (l.root.leaves.map Prod.fst).Nodup) (hwf : WF tile)
    (wfSub : WF (tile.mapBorderHeight top (· - 1))) (hheight : 1 ≤ height) :
    let out := Panes.fitMixed g st l width height (some top) extra
    out.width = max width (floorWidth extra tile) ∧
    out.height = max height (minSize .tb tile + 1) := by
  let pad := fun id => (Panes.floatBorder g st id).toNat
  have hcl : (l.root.clampFloat width height pad).tiles = some tile := by
    rw [clampFloat_eq_clampTree_of_nodup width height pad l.root nodup, clampTree_tiles, htiles]
  obtain ⟨hx, hy⟩ := sz_resizeWindow_floor (extra := extra) (sx := width) (sy := max 1 (height - 1)) wfSub
  have hmtb : minSize .tb (tile.mapBorderHeight top (· - 1)) = minSize .tb tile :=
    minSize_eq_of_shape .tb (mapBorderHeight_shape top (· - 1) tile)
  have hmpos : 1 ≤ minSize .tb tile := shapeMin_pos .tb tile hwf
  simp only [Panes.fitMixed, show (fun id => (Panes.floatBorder g st id).toNat) = pad from rfl,
    hcl, Tmuxspec.resizeWindowBorder, mapBorderHeight_sx, mapBorderHeight_sy, hx, hy,
    floorWidth_mapBorderHeight, hmtb]
  exact ⟨trivial, by omega⟩

end Tmuxspec.Server.Sizes
