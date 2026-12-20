import Tmuxspec.Layout.OpsWf
import Tmuxspec.Layout.Theorems
import Tmuxspec.Layout.IdsFacts

namespace Tmuxspec

open Cell

variable {extra : Nat}

theorem mapBorderHeights_tb_false_cons_cons (f : Nat → Nat) (a b : Cell) (bs : List Cell) :
    Cell.mapBorderHeights false f .tb (a :: b :: bs) =
      a :: Cell.mapBorderHeights false f .tb (b :: bs) := rfl

theorem mapBorderHeights_tb_false_ne_nil (f : Nat → Nat) (b : Cell) (bs : List Cell) :
    (Cell.mapBorderHeights false f .tb (b :: bs)).isEmpty = false := by
  cases bs <;> rfl

theorem mapBorderHeight_compose (top : Bool) (f g : Nat → Nat) (c : Cell) :
    (c.mapBorderHeight top g).mapBorderHeight top f = c.mapBorderHeight top (f ∘ g) := by
  induction c using Cell.induct with
  | hp id sx sy => rfl
  | hn d sx sy cs ih =>
    simp only [Cell.mapBorderHeight, Cell.node.injEq, true_and, Function.comp_def]
    clear sx sy
    induction cs with
    | nil => rfl
    | cons a rest ihl =>
      cases d with
      | lr =>
        simp only [Cell.mapBorderHeights, beq_self_eq_true, ↓reduceIte, List.cons.injEq]
        exact ⟨ih a (by simp), ihl (fun x hx => ih x (by simp [hx]))⟩
      | tb =>
        cases top with
        | true =>
          simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, List.cons.injEq, and_true]
          exact ih a (by simp)
        | false =>
          cases rest with
          | nil =>
            simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, List.cons.injEq, and_true]
            exact ih a (by simp)
          | cons b bs =>
            rw [mapBorderHeights_tb_false_cons_cons, mapBorderHeights_tb_false_cons_cons]
            have hne := mapBorderHeights_tb_false_ne_nil g b bs
            cases htail : Cell.mapBorderHeights false g .tb (b :: bs) with
            | nil => simp [htail] at hne
            | cons b' bs' =>
              rw [mapBorderHeights_tb_false_cons_cons, ← htail]
              exact congrArg (a :: ·) (ihl (fun x hx => ih x (by simp [hx])))

theorem mapBorderHeight_id (top : Bool) (c : Cell) :
    c.mapBorderHeight top id = c := by
  induction c using Cell.induct with
  | hp id sx sy => rfl
  | hn d sx sy cs ih =>
    simp only [Cell.mapBorderHeight, id_eq, Cell.node.injEq, true_and]
    clear sx sy
    induction cs with
    | nil => rfl
    | cons a rest ihl =>
      cases d with
      | lr =>
        simp only [Cell.mapBorderHeights, beq_self_eq_true, ↓reduceIte, List.cons.injEq]
        exact ⟨ih a (by simp), ihl (fun x hx => ih x (by simp [hx]))⟩
      | tb =>
        cases top with
        | true =>
          simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, List.cons.injEq, and_true]
          exact ih a (by simp)
        | false =>
          cases rest with
          | nil =>
            simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, List.cons.injEq, and_true]
            exact ih a (by simp)
          | cons b bs =>
            simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.cons.injEq, true_and]
            exact ihl (fun x hx => ih x (by simp [hx]))

theorem mapBorderHeight_sub_add (top : Bool) (c : Cell) :
    (c.mapBorderHeight top (· + 1)).mapBorderHeight top (· - 1) = c := by
  rw [mapBorderHeight_compose]
  have hid : ((· - 1) ∘ (· + 1) : Nat → Nat) = id := by funext n; simp
  rw [hid, mapBorderHeight_id]

theorem mapBorderHeight_shape (top : Bool) (f : Nat → Nat) (c : Cell) :
    (c.mapBorderHeight top f).shape = c.shape := by
  induction c using Cell.induct with
  | hp id sx sy => rfl
  | hn d sx sy cs ih =>
    simp only [Cell.mapBorderHeight, Cell.shape, Shape.node.injEq, true_and]
    clear sx sy
    induction cs with
    | nil => rfl
    | cons a rest ihl =>
      cases d with
      | lr =>
        simp only [Cell.mapBorderHeights, beq_self_eq_true, ↓reduceIte, Cell.shapes, List.cons.injEq]
        exact ⟨ih a (by simp), ihl (fun x hx => ih x (by simp [hx]))⟩
      | tb =>
        cases top with
        | true =>
          simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, Cell.shapes, List.cons.injEq, and_true]
          exact ih a (by simp)
        | false =>
          cases rest with
          | nil =>
            simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Cell.shapes, List.cons.injEq, and_true]
            exact ih a (by simp)
          | cons b bs =>
            simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, Cell.shapes, List.cons.injEq, true_and]
            exact ihl (fun x hx => ih x (by simp [hx]))

theorem mapBorderHeight_sx (top : Bool) (f : Nat → Nat) (c : Cell) :
    (c.mapBorderHeight top f).sx = c.sx := by
  cases c <;> rfl

theorem mapBorderHeight_sy (top : Bool) (f : Nat → Nat) (c : Cell) :
    (c.mapBorderHeight top f).sy = f c.sy := by
  cases c <;> rfl

theorem mapBorderHeight_paneIds (top : Bool) (f : Nat → Nat) (c : Cell) :
    (c.mapBorderHeight top f).paneIds = c.paneIds :=
  LayoutIds.ids_of_shape (mapBorderHeight_shape top f c)

inductive BorderWF (top : Bool) : Bool → Cell → Prop where
  | pane {edge : Bool} {id sx sy : Nat} :
    1 ≤ sx → (edge = false → 1 ≤ sy) → BorderWF top edge (.pane id sx sy)
  | node {edge : Bool} {d : Dir} {sx sy : Nat} {cs : List Cell} :
    2 ≤ cs.length →
    (∀ c ∈ cs, c.sz d.flip = pick d.flip sx sy) →
    span d cs = pick d sx sy + 1 →
    (∀ i (hi : i < cs.length),
      BorderWF top (if d = .lr then edge else if top then decide (i = 0) && edge
        else decide (i + 1 = cs.length) && edge) cs[i]) →
    BorderWF top edge (.node d sx sy cs)

theorem borderWF_false_iff (top : Bool) (c : Cell) : BorderWF top false c ↔ WF c := by
  induction c using Cell.induct with
  | hp id sx sy =>
    constructor
    · intro h; cases h with | pane h1 h2 => exact WF.pane h1 (h2 rfl)
    · intro h; rw [wf_pane_iff] at h; exact BorderWF.pane h.1 (fun _ => h.2)
  | hn d sx sy cs ih =>
    constructor
    · intro h
      cases h with
      | node hlen hcross hspan hkids =>
        rw [wf_node_iff]
        refine ⟨hlen, ?_, hspan⟩
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have hk := hkids i hi
        have hfl : (if d = .lr then false else if top then decide (i = 0) && false
            else decide (i + 1 = cs.length) && false) = false := by
          cases d <;> cases top <;> simp
        rw [hfl] at hk
        exact ⟨(ih _ hc).mp hk, hcross _ hc⟩
    · intro h
      rw [wf_node_iff] at h
      obtain ⟨hlen, hfit, hspan⟩ := h
      refine BorderWF.node hlen (fun c hc => (hfit c hc).2) hspan ?_
      intro i hi
      have hfl : (if d = .lr then false else if top then decide (i = 0) && false
          else decide (i + 1 = cs.length) && false) = false := by
        cases d <;> cases top <;> simp
      rw [hfl]
      exact (ih cs[i] (List.getElem_mem hi)).mpr (hfit _ (List.getElem_mem hi)).1

theorem borderWF_of_wf (top edge : Bool) {c : Cell} (h : WF c) : BorderWF top edge c := by
  induction c using Cell.induct generalizing edge with
  | hp id sx sy =>
    rw [wf_pane_iff] at h
    exact BorderWF.pane h.1 (fun _ => h.2)
  | hn d sx sy cs ih =>
    rw [wf_node_iff] at h
    obtain ⟨hlen, hfit, hspan⟩ := h
    exact BorderWF.node hlen (fun c hc => (hfit c hc).2) hspan (fun i hi =>
      ih _ (List.getElem_mem hi) _ (hfit _ (List.getElem_mem hi)).1)

theorem borderWF_sz_lr {top edge : Bool} {c : Cell} (h : BorderWF top edge c) : 1 ≤ c.sx := by
  induction h with
  | pane hx _ => exact hx
  | @node edge d sx sy cs hlen hcross hspan _ ih =>
    cases d with
    | lr =>
      have := span_ge_length .lr cs
      simp [pick] at hspan
      simp only [Cell.sx]
      omega
    | tb =>
      have h0 : 0 < cs.length := by omega
      have hc := hcross cs[0] (List.getElem_mem h0)
      have h1 := ih 0 h0
      simp [Cell.sz, Dir.flip, pick] at hc
      simp only [Cell.sx]
      omega

theorem borderWF_sz_tb_false {top : Bool} {c : Cell} (h : BorderWF top false c) : 1 ≤ c.sy :=
  wf_sz_pos c ((borderWF_false_iff top c).mp h) .tb

theorem borderWF_map_sub (top : Bool) (c : Cell) :
    WF c → BorderWF top true (c.mapBorderHeight top (· - 1)) := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro h
    rw [wf_pane_iff] at h
    exact BorderWF.pane h.1 (by simp)
  | hn d sx sy cs ih =>
    intro h
    have hsy : 1 ≤ sy := by
      have := wf_sz_pos _ h .tb
      simpa [Cell.sz, Cell.sy, pick] using this
    rw [wf_node_iff] at h
    obtain ⟨hlen, hfit, hspan⟩ := h
    rw [Cell.mapBorderHeight]
    cases d with
    | lr =>
      have hmap : Cell.mapBorderHeights top (· - 1) .lr cs =
          cs.map (Cell.mapBorderHeight top (· - 1)) := by
        clear ih hfit hspan hlen
        induction cs with
        | nil => rfl
        | cons a rest ihl => simp [Cell.mapBorderHeights, ihl]
      rw [hmap]
      refine BorderWF.node (by simpa using hlen) ?_ ?_ ?_
      · intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        have hcf := (hfit c hc).2
        simp only [Cell.sz, Dir.flip, pick, mapBorderHeight_sy] at hcf ⊢
        omega
      · rw [span_map (fun c _ => by simp [Cell.sz, pick, mapBorderHeight_sx])]
        exact hspan
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map, ↓reduceIte]
        exact ih cs[i] (List.getElem_mem hi) (hfit _ (List.getElem_mem hi)).1
    | tb =>
      cases top with
      | true =>
        cases cs with
        | nil => simp at hlen
        | cons a rest =>
          have ha_wf := (hfit a (by simp)).1
          have ha_sy : 1 ≤ a.sy := by
            have := wf_sz_pos a ha_wf .tb
            simpa [Cell.sz, Cell.sy, pick] using this
          simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          refine BorderWF.node (by simpa using hlen) ?_ ?_ ?_
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · have hcf := (hfit a (by simp)).2
              simpa [Cell.sz, Dir.flip, pick, mapBorderHeight_sx] using hcf
            · exact (hfit x (by simp [hx])).2
          · simp only [span_cons, Cell.sz, pick, mapBorderHeight_sy] at hspan ⊢
            omega
          · intro i hi
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, Bool.and_true]
              exact ih a (by simp) ha_wf
            | succ j =>
              simp only [List.getElem_cons_succ, reduceCtorEq, ↓reduceIte,
                Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, decide_false, Bool.false_and]
              exact (borderWF_false_iff true _).mpr (hfit _ (List.mem_cons_of_mem a (List.getElem_mem (by simpa using hi)))).1
      | false =>
        have hlast : ∀ (xs : List Cell), xs ≠ [] → (∀ c ∈ xs, WF c ∧ c.sx = sx) →
            (∀ c ∈ xs, WF c → BorderWF false true (c.mapBorderHeight false (· - 1))) →
            (Cell.mapBorderHeights false (· - 1) .tb xs).length = xs.length ∧
            (∀ x ∈ Cell.mapBorderHeights false (· - 1) .tb xs, x.sx = sx) ∧
            span .tb (Cell.mapBorderHeights false (· - 1) .tb xs) + 1 = span .tb xs ∧
            (∀ i (hi : i < (Cell.mapBorderHeights false (· - 1) .tb xs).length),
              BorderWF false (decide (i + 1 = (Cell.mapBorderHeights false (· - 1) .tb xs).length))
                (Cell.mapBorderHeights false (· - 1) .tb xs)[i]) := by
          intro xs
          induction xs with
          | nil => intro hne; exact absurd rfl hne
          | cons a rest ihl =>
            intro _ hall ihx
            cases rest with
            | nil =>
              have ha := hall a (by simp)
              have ha_sy : 1 ≤ a.sy := by
                have := wf_sz_pos a ha.1 .tb
                simpa [Cell.sz, Cell.sy, pick] using this
              simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
                Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
              refine ⟨rfl, ?_, ?_, ?_⟩
              · intro x hx
                simp only [List.mem_singleton] at hx
                subst x
                rw [mapBorderHeight_sx]
                exact ha.2
              · simp only [span_cons, span_nil, Cell.sz, pick, mapBorderHeight_sy]
                omega
              · intro i hi
                have hi0 : i = 0 := by simpa using hi
                subst hi0
                simpa using ihx a (by simp) ha.1
            | cons b bs =>
              have hr := ihl (by simp) (fun c hc => hall c (by simp [hc]))
                (fun c hc => ihx c (by simp [hc]))
              obtain ⟨rlen, rcross, rspan, rkids⟩ := hr
              rw [mapBorderHeights_tb_false_cons_cons]
              refine ⟨by simp [rlen], ?_, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with hxa | hx
                · rw [hxa]; exact (hall a (by simp)).2
                · exact rcross x hx
              · rw [span_cons, span_cons]
                omega
              · intro i hi
                cases i with
                | zero =>
                  have hne0 : (decide (0 + 1 = (a :: Cell.mapBorderHeights false (· - 1) .tb (b :: bs)).length)) = false := by
                    simp [rlen]
                  rw [hne0, List.getElem_cons_zero]
                  exact (borderWF_false_iff false _).mpr (hall a (by simp)).1
                | succ j =>
                  have hj : j < (Cell.mapBorderHeights false (· - 1) .tb (b :: bs)).length := by
                    simpa using hi
                  have hdec : decide (j + 1 + 1 = (a :: Cell.mapBorderHeights false (· - 1) .tb (b :: bs)).length) =
                      decide (j + 1 = (Cell.mapBorderHeights false (· - 1) .tb (b :: bs)).length) := by
                    simp [List.length_cons]
                  rw [hdec, List.getElem_cons_succ]
                  exact rkids j hj
        have hne : cs ≠ [] := by intro h0; simp [h0] at hlen
        obtain ⟨rlen, rcross, rspan, rkids⟩ := hlast cs hne
          (fun c hc => ⟨(hfit c hc).1, by simpa [Cell.sz, Dir.flip, pick] using (hfit c hc).2⟩) ih
        refine BorderWF.node (by omega) ?_ ?_ ?_
        · intro x hx
          simpa [Cell.sz, Dir.flip, pick] using rcross x hx
        · simp only [pick] at hspan ⊢
          omega
        · intro i hi
          simpa using rkids i hi

theorem wf_mapBorderHeight_add (top : Bool) (edge : Bool) (c : Cell) :
    BorderWF top edge c → WF (if edge then c.mapBorderHeight top (· + 1) else c) := by
  intro h
  induction h with
  | pane hx hy =>
    rename_i edge id sx sy
    cases edge with
    | false => exact WF.pane hx (hy rfl)
    | true => exact WF.pane hx (by simp)
  | node hlen hcross hspan hkids ih =>
    rename_i edge d sx sy cs
    cases edge with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [wf_node_iff]
      refine ⟨hlen, ?_, hspan⟩
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hki := ih i hi
      have hfl : (if d = .lr then false else if top then decide (i = 0) && false
          else decide (i + 1 = cs.length) && false) = false := by
        cases d <;> cases top <;> simp
      rw [hfl] at hki
      exact ⟨by simpa using hki, hcross _ hc⟩
    | true =>
      simp only [↓reduceIte, Cell.mapBorderHeight]
      cases d with
      | lr =>
        have hmap : Cell.mapBorderHeights top (· + 1) .lr cs =
            cs.map (Cell.mapBorderHeight top (· + 1)) := by
          clear ih hcross hspan hlen hkids
          induction cs with
          | nil => rfl
          | cons a rest ihl => simp [Cell.mapBorderHeights, ihl]
        rw [hmap, wf_node_iff]
        refine ⟨by simpa using hlen, ?_, ?_⟩
        · intro x hx
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have hki := ih i hi
          simp only [↓reduceIte] at hki
          refine ⟨hki, ?_⟩
          have hcf := hcross _ (List.getElem_mem hi)
          simp only [Cell.sz, Dir.flip, pick, mapBorderHeight_sy] at hcf ⊢
          omega
        · rw [span_map (fun c _ => by simp [Cell.sz, pick, mapBorderHeight_sx])]
          exact hspan
      | tb =>
        cases top with
        | true =>
          cases cs with
          | nil => simp at hlen
          | cons a rest =>
            simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, wf_node_iff]
            refine ⟨by simpa using hlen, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · have h0 := ih 0 (by simp)
                simp only [List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, Bool.and_true] at h0
                exact ⟨h0, by simpa [Cell.sz, Dir.flip, pick, mapBorderHeight_sx] using hcross a (by simp)⟩
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                have hj' := ih (j + 1) (by simpa using hj)
                simp only [List.getElem_cons_succ, reduceCtorEq, ↓reduceIte,
                  Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, decide_false, Bool.false_and] at hj'
                exact ⟨hj', hcross _ (List.mem_cons_of_mem a (List.getElem_mem hj))⟩
            · simp only [span_cons, Cell.sz, pick, mapBorderHeight_sy] at hspan ⊢
              omega
        | false =>
          have hlast : ∀ (xs : List Cell), xs ≠ [] → (∀ c ∈ xs, c.sx = sx) →
              (∀ i (hi : i < xs.length),
                WF (if decide (i + 1 = xs.length) then xs[i].mapBorderHeight false (· + 1) else xs[i])) →
              (Cell.mapBorderHeights false (· + 1) .tb xs).length = xs.length ∧
              (∀ x ∈ Cell.mapBorderHeights false (· + 1) .tb xs, WF x ∧ x.sx = sx) ∧
              span .tb (Cell.mapBorderHeights false (· + 1) .tb xs) = span .tb xs + 1 := by
            intro xs
            induction xs with
            | nil => intro hne; exact absurd rfl hne
            | cons a rest ihl =>
              intro _ hcr hwf
              cases rest with
              | nil =>
                have ha := hwf 0 (by simp)
                simp only [List.length_singleton, Nat.zero_add, decide_true, ↓reduceIte,
                  List.getElem_cons_zero] at ha
                simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
                refine ⟨rfl, ?_, ?_⟩
                · intro x hx
                  simp only [List.mem_singleton] at hx
                  subst x
                  exact ⟨ha, by rw [mapBorderHeight_sx]; exact hcr a (by simp)⟩
                · simp only [span_cons, span_nil, Cell.sz, pick, mapBorderHeight_sy]
              | cons b bs =>
                have ha := hwf 0 (by simp)
                have hne0 : decide (0 + 1 = (a :: b :: bs).length) = false := by simp
                rw [hne0] at ha
                simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero] at ha
                have hr := ihl (by simp) (fun c hc => hcr c (by simp [hc]))
                  (fun i hi => by
                    have h := hwf (i + 1) (by simpa using hi)
                    have hdec : decide (i + 1 + 1 = (a :: b :: bs).length) = decide (i + 1 = (b :: bs).length) := by
                      simp [List.length_cons]
                    rw [hdec, List.getElem_cons_succ] at h
                    exact h)
                obtain ⟨rlen, rfit, rspan⟩ := hr
                rw [mapBorderHeights_tb_false_cons_cons]
                refine ⟨by simp [rlen], ?_, ?_⟩
                · intro x hx
                  rcases List.mem_cons.mp hx with hxa | hx
                  · rw [hxa]; exact ⟨ha, hcr a (by simp)⟩
                  · exact rfit x hx
                · rw [span_cons, span_cons]
                  omega
          have hne : cs ≠ [] := by intro h0; simp [h0] at hlen
          obtain ⟨rlen, rfit, rspan⟩ := hlast cs hne
            (fun c hc => by simpa [Cell.sz, Dir.flip, pick] using hcross c hc)
            (fun i hi => by simpa using ih i hi)
          rw [wf_node_iff]
          refine ⟨by omega, ?_, ?_⟩
          · intro x hx
            exact ⟨(rfit x hx).1, by simpa [Cell.sz, Dir.flip, pick] using (rfit x hx).2⟩
          · simp only [pick] at hspan ⊢
            omega

theorem borderWF_resz_node {top edge : Bool} {d t : Dir} {sx sy : Nat} {cs : List Cell} {f : Nat → Nat}
    (hlen : 2 ≤ cs.length)
    (hcross : ∀ c ∈ cs, c.sz d.flip = if d.flip = t then f (pick d.flip sx sy) else pick d.flip sx sy)
    (hspan : span d cs = (if d = t then f (pick d sx sy) else pick d sx sy) + 1)
    (hkids : ∀ i (hi : i < cs.length),
      BorderWF top (if d = .lr then edge else if top then decide (i = 0) && edge
        else decide (i + 1 = cs.length) && edge) cs[i]) :
    BorderWF top edge ((Cell.node d sx sy cs).resz t f) := by
  rw [resz_node]
  cases d <;> cases t <;> simp [pick, Dir.flip] at hcross hspan ⊢ <;>
    exact BorderWF.node hlen hcross hspan hkids

theorem borderWF_grow1 (top : Bool) (t : Dir) (edge : Bool) (c : Cell) :
    BorderWF top edge c → BorderWF top edge (grow1 t c) := by
  intro h
  induction h with
  | pane hx hy =>
    rename_i edge id sx sy
    cases t <;> simp only [grow1, Cell.resz] <;>
      exact BorderWF.pane (by omega) (fun hf => by have := hy hf; omega)
  | node hlen hcross hspan hkids ih =>
    rename_i edge d sx sy cs
    rw [grow1]
    by_cases hdt : d = t
    · subst hdt
      simp only [↓reduceIte]
      cases cs with
      | nil => simp at hlen
      | cons a rest =>
        apply borderWF_resz_node
        · simpa [growFirst] using hlen
        · intro x hx
          simp only [growFirst, List.mem_cons] at hx
          rcases hx with rfl | hx
          · simpa using hcross a (by simp)
          · simpa using hcross x (by simp [hx])
        · simp only [growFirst, span_cons, sz_grow1, ↓reduceIte] at hspan ⊢
          omega
        · intro i hi
          cases i with
          | zero => exact ih 0 (by simp)
          | succ j => exact hkids (j + 1) (by simpa [growFirst] using hi)
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      simp only [hdt, ↓reduceIte, growAll_eq]
      apply borderWF_resz_node
      · simpa using hlen
      · intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        simpa using hcross c hc
      · rw [span_map (by intro c _; simp)]
        simpa using hspan
      · intro i hi
        simp only [List.length_map] at hi
        simpa [List.getElem_map] using ih i hi

theorem borderWF_growPass (_top : Bool) (t : Dir) (cs : List Cell) (k : Nat)
    (P : Nat → Cell → Prop) (hP : ∀ i c, P i c → P i (grow1 t c))
    (hall : ∀ i (hi : i < cs.length), P i cs[i]) :
    (growPass t k cs).1 ≤ k ∧
    (growPass t k cs).2.length = cs.length ∧
    (∀ i (hi : i < (growPass t k cs).2.length), P i (growPass t k cs).2[i]) ∧
    span t (growPass t k cs).2 + (growPass t k cs).1 = span t cs + k ∧
    (cs ≠ [] → 0 < k → (growPass t k cs).1 < k) := by
  induction cs generalizing k P with
  | nil => cases k <;> simp [growPass]
  | cons a rest ih =>
    cases k with
    | zero => simpa [growPass] using hall
    | succ k =>
      obtain ⟨h1, h2, h3, h4, _⟩ := ih k (fun i => P (i + 1)) (fun i c hc => hP (i + 1) c hc)
        (fun i hi => hall (i + 1) (by simpa using hi))
      simp only [growPass]
      refine ⟨by omega, by simp [h2], ?_, ?_, fun _ _ => by omega⟩
      · intro i hi
        cases i with
        | zero => exact hP 0 a (hall 0 (by simp))
        | succ j => exact h3 j (by simpa using hi)
      · simp only [span_cons, sz_grow1, ↓reduceIte]
        omega

theorem borderWF_growLoop (top : Bool) (t : Dir) (P : Nat → Cell → Prop)
    (hP : ∀ i c, P i c → P i (grow1 t c)) :
    ∀ (fuel k : Nat) (cs : List Cell), k ≤ fuel → cs ≠ [] →
      (∀ i (hi : i < cs.length), P i cs[i]) →
      (growLoop t fuel k cs).length = cs.length ∧
      (∀ i (hi : i < (growLoop t fuel k cs).length), P i (growLoop t fuel k cs)[i]) ∧
      span t (growLoop t fuel k cs) = span t cs + k
  | 0, k, cs, hk, _, hall => by
    have : k = 0 := by omega
    subst this
    exact ⟨rfl, hall, by simp [growLoop]⟩
  | fuel + 1, k, cs, hk, hne, hall => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := borderWF_growPass top t cs k P hP hall
    simp only [growLoop]
    by_cases hstop : (growPass t k cs).1 = k
    · simp only [hstop, ↓reduceIte]
      have hk0 : k = 0 := by
        by_cases hp : 0 < k
        · have := h5 hne hp; omega
        · omega
      exact ⟨h2, h3, by omega⟩
    · simp only [hstop, ↓reduceIte]
      have hne' : (growPass t k cs).2 ≠ [] := by
        intro h0; rw [h0] at h2; cases cs with | nil => exact hne rfl | cons _ _ => simp at h2
      obtain ⟨g1, g2, g3⟩ := borderWF_growLoop top t P hP fuel
        (growPass t k cs).1 (growPass t k cs).2 (by omega) hne' h3
      exact ⟨by omega, g2, by omega⟩

theorem borderWF_grow (top : Bool) (t : Dir) (k : Nat) (edge : Bool) (c : Cell) :
    BorderWF top edge c → BorderWF top edge (grow t k c) := by
  intro h
  induction h with
  | pane hx hy =>
    rename_i edge id sx sy
    cases t <;> simp only [grow, Cell.resz] <;>
      exact BorderWF.pane (by omega) (fun hf => by have := hy hf; omega)
  | node hlen hcross hspan hkids ih =>
    rename_i edge d sx sy cs
    rw [grow]
    by_cases hdt : d = t
    · subst hdt
      simp only [↓reduceIte]
      have hne : cs ≠ [] := by intro h0; simp [h0] at hlen
      let P : Nat → Cell → Prop := fun i x =>
        BorderWF top (if d = .lr then edge else if top then decide (i = 0) && edge
          else decide (i + 1 = cs.length) && edge) x ∧ x.sz d.flip = pick d.flip sx sy
      obtain ⟨g1, g2, g3⟩ := borderWF_growLoop top d P
        (fun i x hx => ⟨borderWF_grow1 top d _ x hx.1, by simpa using hx.2⟩)
        k k cs (Nat.le_refl k) hne (fun i hi => ⟨hkids i hi, hcross _ (List.getElem_mem hi)⟩)
      apply borderWF_resz_node
      · omega
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simpa using (g2 i hi).2
      · simp only [↓reduceIte]
        omega
      · intro i hi
        simpa [P, g1] using (g2 i hi).1
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      simp only [hdt, ↓reduceIte, growEach_eq]
      apply borderWF_resz_node
      · simpa using hlen
      · intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        simpa using hcross c hc
      · rw [span_map (by intro c _; simp)]
        simpa using hspan
      · intro i hi
        simp only [List.length_map] at hi
        simpa [List.getElem_map] using ih i hi

theorem borderWF_sz_pos_of_check {top edge : Bool} {t : Dir} {c : Cell}
    (h : BorderWF top edge c) (hc : 0 < check extra t c) : 2 ≤ c.sz t := by
  induction h with
  | pane hx _ =>
    cases t <;> simp [check, leafMin, Cell.sz, Cell.sx, Cell.sy, pick] at hc ⊢ <;> omega
  | node hlen hcross hspan hkids ih =>
    rename_i edge d sx sy cs
    by_cases hdt : d = t
    · subst hdt
      simp only [check, ↓reduceIte] at hc
      have hge : ∀ (xs : List Cell), 0 < checkSum extra d xs →
          (∀ x ∈ xs, 0 < check extra d x → 2 ≤ x.sz d) → xs.length + 1 ≤ span d xs := by
        intro xs
        induction xs with
        | nil => intro h0; simp [checkSum] at h0
        | cons a rest ihl =>
          intro hpos h2
          by_cases ha : 0 < check extra d a
          · have ha2 := h2 a (by simp) ha
            have hrl := span_ge_length d rest
            simp only [span_cons, List.length_cons]
            omega
          · have h0 : check extra d a = 0 := by omega
            have hr := ihl (by simpa [checkSum, h0] using hpos) (fun x hx => h2 x (by simp [hx]))
            simp only [span_cons, List.length_cons]
            omega
      have hsp := hge cs hc (fun x hx hcx => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ih i hi hcx)
      simp only [Cell.sz, Cell.sx, Cell.sy]
      omega
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      simp only [check, hdt, ↓reduceIte] at hc
      have h0 : 0 < cs.length := by omega
      have hle := checkMin_le (extra := extra) (t := d.flip) (List.getElem_mem h0)
      have h2 := ih 0 h0 (by omega)
      have hcr := hcross cs[0] (List.getElem_mem h0)
      simp only [Cell.sz, Cell.sx, Cell.sy] at hcr h2 ⊢
      omega

theorem borderWF_check_le_sz {top edge : Bool} {t : Dir} {c : Cell}
    (h : BorderWF top edge c) : check extra t c ≤ c.sz t := by
  induction h with
  | pane _ _ =>
    cases t <;> simp [check, leafMin, Cell.sz, Cell.sx, Cell.sy, pick] <;> omega
  | node hlen hcross hspan hkids ih =>
    rename_i edge d sx sy cs
    by_cases hdt : d = t
    · subst hdt
      simp only [check, ↓reduceIte]
      have hsum : ∀ (xs : List Cell), (∀ x ∈ xs, check extra d x ≤ x.sz d) →
          checkSum extra d xs + xs.length ≤ span d xs := by
        intro xs
        induction xs with
        | nil => intro _; simp [checkSum]
        | cons a rest ihl =>
          intro hle
          have ha := hle a (by simp)
          have hr := ihl (fun x hx => hle x (by simp [hx]))
          simp only [checkSum, span_cons, List.length_cons]
          omega
      have hsp := hsum cs (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ih i hi)
      simp only [Cell.sz, Cell.sx, Cell.sy]
      omega
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      simp only [check, hdt, ↓reduceIte]
      have h0 : 0 < cs.length := by omega
      have hle := checkMin_le (extra := extra) (t := d.flip) (List.getElem_mem h0)
      have hih := ih 0 h0
      have hcr := hcross cs[0] (List.getElem_mem h0)
      simp only [Cell.sz, Cell.sx, Cell.sy] at hcr hih ⊢
      omega

theorem borderWF_shrinkFirst (t : Dir) (cs : List Cell)
    (P : Nat → Cell → Prop)
    (hP : ∀ i (hi : i < cs.length), 0 < check extra t cs[i] → P i (shrink1 extra t cs[i]) ∧ 2 ≤ cs[i].sz t)
    (hall : ∀ i (hi : i < cs.length), P i cs[i])
    (hpos : 0 < checkSum extra t cs) :
    (shrinkFirst extra t cs).length = cs.length ∧
    (∀ i (hi : i < (shrinkFirst extra t cs).length), P i (shrinkFirst extra t cs)[i]) ∧
    span t (shrinkFirst extra t cs) + 1 = span t cs := by
  induction cs generalizing P with
  | nil => simp [checkSum] at hpos
  | cons a rest ih =>
    by_cases ha : 0 < check extra t a
    · obtain ⟨hpa, ha2⟩ := hP 0 (by simp) ha
      simp only [shrinkFirst, ha, ↓reduceIte]
      refine ⟨rfl, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hpa
        | succ j => exact hall (j + 1) (by simpa using hi)
      · simp only [List.getElem_cons_zero] at ha2
        simp only [span_cons, sz_shrink1, ↓reduceIte]
        omega
    · have h0 : check extra t a = 0 := by omega
      have hrest : 0 < checkSum extra t rest := by simpa [checkSum, h0] using hpos
      obtain ⟨h1, h2, h3⟩ := ih (fun i => P (i + 1))
        (fun i hi hcx => hP (i + 1) (by simpa using hi) hcx)
        (fun i hi => hall (i + 1) (by simpa using hi)) hrest
      simp only [shrinkFirst, ha, ↓reduceIte]
      refine ⟨by simp [h1], ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hall 0 (by simp)
        | succ j => exact h2 j (by simpa using hi)
      · simp only [span_cons]
        omega

theorem borderWF_shrink1 (top : Bool) (t : Dir) (edge : Bool) (c : Cell) :
    BorderWF top edge c → 0 < check extra t c → BorderWF top edge (shrink1 extra t c) := by
  intro h
  induction h with
  | pane hx hy =>
    intro hc
    rename_i edge id sx sy
    cases t with
    | lr =>
      simp [check, leafMin, pick] at hc
      simp only [shrink1, Cell.resz]
      exact BorderWF.pane (by omega) hy
    | tb =>
      simp [check, leafMin, pick] at hc
      simp only [shrink1, Cell.resz]
      exact BorderWF.pane hx (fun _ => by omega)
  | node hlen hcross hspan hkids ih =>
    intro hc
    rename_i edge d sx sy cs
    have hge2 := borderWF_sz_pos_of_check (BorderWF.node hlen hcross hspan hkids) hc
    rw [shrink1]
    by_cases hdt : d = t
    · subst hdt
      simp only [check, ↓reduceIte] at hc
      simp only [↓reduceIte]
      let P : Nat → Cell → Prop := fun i x =>
        BorderWF top (if d = .lr then edge else if top then decide (i = 0) && edge
          else decide (i + 1 = cs.length) && edge) x ∧ x.sz d.flip = pick d.flip sx sy
      have hsf := borderWF_shrinkFirst d cs P
        (fun i hi hcx => ⟨⟨ih i hi hcx, by simpa using hcross cs[i] (List.getElem_mem hi)⟩,
          borderWF_sz_pos_of_check (hkids i hi) hcx⟩)
        (fun i hi => ⟨hkids i hi, hcross _ (List.getElem_mem hi)⟩) hc
      apply borderWF_resz_node
      · omega
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simpa using (hsf.2.1 i hi).2
      · simp only [↓reduceIte, Cell.sz, Cell.sx, Cell.sy] at hge2 ⊢
        omega
      · intro i hi
        simpa [P, hsf.1] using (hsf.2.1 i hi).1
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      simp only [check, hdt, ↓reduceIte] at hc
      simp only [hdt, ↓reduceIte, shrinkAll_eq]
      apply borderWF_resz_node
      · simpa using hlen
      · intro x hx
        obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hx
        simp [hcross c hm]
      · rw [span_map (by intro c _; simp)]
        simpa using hspan
      · intro i hi
        simp only [List.length_map] at hi
        have hle := checkMin_le (extra := extra) (t := d.flip) (List.getElem_mem hi)
        simpa [List.getElem_map] using ih i hi (by omega)

theorem borderWF_shrinkPass (_top : Bool) (t : Dir) (cs : List Cell) (k : Nat)
    (P : Nat → Cell → Prop)
    (hP : ∀ i c, P i c → 0 < check extra t c → P i (shrink1 extra t c) ∧ 2 ≤ c.sz t)
    (hall : ∀ i (hi : i < cs.length), P i cs[i]) :
    (shrinkPass extra t k cs).1 ≤ k ∧
    (shrinkPass extra t k cs).2.length = cs.length ∧
    (∀ i (hi : i < (shrinkPass extra t k cs).2.length), P i (shrinkPass extra t k cs).2[i]) ∧
    span t (shrinkPass extra t k cs).2 + k = span t cs + (shrinkPass extra t k cs).1 ∧
    checkSum extra t (shrinkPass extra t k cs).2 + k = checkSum extra t cs + (shrinkPass extra t k cs).1 ∧
    (0 < checkSum extra t cs → 0 < k → (shrinkPass extra t k cs).1 < k) := by
  induction cs generalizing k P with
  | nil => cases k <;> simp [shrinkPass, checkSum]
  | cons a rest ih =>
    cases k with
    | zero => simpa [shrinkPass] using hall
    | succ k =>
      by_cases ha : 0 < check extra t a
      · obtain ⟨h1, h2, h3, h4, h5, _⟩ := ih k (fun i => P (i + 1)) (fun i c hc hcx => hP (i + 1) c hc hcx)
          (fun i hi => hall (i + 1) (by simpa using hi))
        obtain ⟨hpa, ha2⟩ := hP 0 a (hall 0 (by simp)) ha
        have hchk := check_shrink1 t a ha
        simp only [shrinkPass, ha, ↓reduceIte]
        refine ⟨by omega, by simp [h2], ?_, ?_, ?_, fun _ _ => by omega⟩
        · intro i hi
          cases i with
          | zero => exact hpa
          | succ j => exact h3 j (by simpa using hi)
        · simp only [span_cons, sz_shrink1, ↓reduceIte]
          omega
        · simp only [checkSum]
          omega
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (k + 1) (fun i => P (i + 1))
          (fun i c hc hcx => hP (i + 1) c hc hcx) (fun i hi => hall (i + 1) (by simpa using hi))
        have h0 : check extra t a = 0 := by omega
        simp only [shrinkPass, ha, ↓reduceIte]
        refine ⟨h1, by simp [h2], ?_, ?_, ?_, fun hsum hk => h6 (by simpa [checkSum, h0] using hsum) hk⟩
        · intro i hi
          cases i with
          | zero => exact hall 0 (by simp)
          | succ j => exact h3 j (by simpa using hi)
        · simp only [span_cons]
          omega
        · simp only [checkSum]
          omega

theorem borderWF_shrinkLoop (top : Bool) (t : Dir) (P : Nat → Cell → Prop)
    (hP : ∀ i c, P i c → 0 < check extra t c → P i (shrink1 extra t c) ∧ 2 ≤ c.sz t) :
    ∀ (fuel k : Nat) (cs : List Cell), k ≤ fuel → k ≤ checkSum extra t cs →
      (∀ i (hi : i < cs.length), P i cs[i]) →
      (shrinkLoop extra t fuel k cs).length = cs.length ∧
      (∀ i (hi : i < (shrinkLoop extra t fuel k cs).length), P i (shrinkLoop extra t fuel k cs)[i]) ∧
      span t (shrinkLoop extra t fuel k cs) + k = span t cs
  | 0, k, cs, hk, _, hall => by
    have : k = 0 := by omega
    subst this
    exact ⟨rfl, hall, by simp [shrinkLoop]⟩
  | fuel + 1, k, cs, hk, hsum, hall => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := borderWF_shrinkPass top t cs k P hP hall
    simp only [shrinkLoop]
    by_cases hstop : (shrinkPass extra t k cs).1 = k
    · simp only [hstop, ↓reduceIte]
      have hk0 : k = 0 := by
        by_cases hp : 0 < k
        · have := h6 (by omega) hp; omega
        · omega
      exact ⟨h2, h3, by omega⟩
    · simp only [hstop, ↓reduceIte]
      obtain ⟨g1, g2, g3⟩ := borderWF_shrinkLoop top t P hP fuel
        (shrinkPass extra t k cs).1 (shrinkPass extra t k cs).2 (by omega) (by omega) h3
      exact ⟨by omega, g2, by omega⟩

theorem borderWF_shrink (top : Bool) (t : Dir) (k : Nat) (edge : Bool) (c : Cell) :
    BorderWF top edge c → k ≤ check extra t c → BorderWF top edge (shrink extra t k c) := by
  intro h
  induction h with
  | pane hx hy =>
    intro hk
    rename_i edge id sx sy
    cases t with
    | lr =>
      simp [check, leafMin, pick] at hk
      simp only [shrink, Cell.resz]
      exact BorderWF.pane (by omega) hy
    | tb =>
      simp [check, leafMin, pick] at hk
      simp only [shrink, Cell.resz]
      exact BorderWF.pane hx (fun hf => by have := hy hf; omega)
  | node hlen hcross hspan hkids ih =>
    intro hk
    rename_i edge d sx sy cs
    rw [shrink]
    by_cases hdt : d = t
    · subst hdt
      simp only [check, ↓reduceIte] at hk
      simp only [↓reduceIte]
      let P : Nat → Cell → Prop := fun i x =>
        BorderWF top (if d = .lr then edge else if top then decide (i = 0) && edge
          else decide (i + 1 = cs.length) && edge) x ∧ x.sz d.flip = pick d.flip sx sy
      obtain ⟨g1, g2, g3⟩ := borderWF_shrinkLoop top d P
        (fun i x hx hcx => ⟨⟨borderWF_shrink1 top d _ x hx.1 hcx, by simpa using hx.2⟩,
          borderWF_sz_pos_of_check hx.1 hcx⟩)
        k k cs (Nat.le_refl k) hk (fun i hi => ⟨hkids i hi, hcross _ (List.getElem_mem hi)⟩)
      have hlen' := span_ge_length d (shrinkLoop extra d k k cs)
      apply borderWF_resz_node
      · omega
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simpa using (g2 i hi).2
      · simp only [↓reduceIte]
        omega
      · intro i hi
        simpa [P, g1] using (g2 i hi).1
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      simp only [check, hdt, ↓reduceIte] at hk
      simp only [hdt, ↓reduceIte, shrinkEach_eq]
      apply borderWF_resz_node
      · simpa using hlen
      · intro x hx
        obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hx
        simp [hcross c hm]
      · rw [span_map (by intro c _; simp)]
        simpa using hspan
      · intro i hi
        simp only [List.length_map] at hi
        have hle := checkMin_le (extra := extra) (t := d.flip) (List.getElem_mem hi)
        simpa [List.getElem_map] using ih i hi (by omega)

theorem borderWF_fitAxis (top : Bool) (t : Dir) (size : Nat) (edge : Bool) (c : Cell) :
    BorderWF top edge c → BorderWF top edge (fitAxis extra t size c) := by
  intro h
  unfold fitAxis
  split
  · exact borderWF_grow top t _ edge c h
  · exact borderWF_shrink top t _ edge c h (Nat.min_le_right _ _)

theorem borderWF_resizeWindow (top : Bool) (sx sy : Nat) (edge : Bool) (c : Cell) :
    BorderWF top edge c → BorderWF top edge (resizeWindow extra sx sy c) :=
  fun h => borderWF_fitAxis top .tb sy edge _ (borderWF_fitAxis top .lr sx edge c h)

def childEdge (top edge : Bool) (d : Dir) (len i : Nat) : Bool :=
  if d = .lr then edge
  else if top then decide (i = 0) && edge
  else decide (i + 1 = len) && edge

theorem indexed_modAt (f : Cell → Cell) {P : Nat → Cell → Prop} {k : Nat} {xs : List Cell}
    (hall : ∀ i (hi : i < xs.length), P i xs[i])
    (hf : ∀ x, xs[k]? = some x → P k (f x)) :
    ∀ i (hi : i < (modAt f k xs).length), P i (modAt f k xs)[i] := by
  induction xs generalizing k P with
  | nil => intro i hi; simp [modAt] at hi
  | cons a rest ih =>
    intro i hi
    cases k with
    | zero =>
      cases i with
      | zero => exact hf a rfl
      | succ j => exact hall (j + 1) (by simpa [modAt] using hi)
    | succ k =>
      cases i with
      | zero => exact hall 0 (by simp)
      | succ j =>
        exact ih (P := fun n => P (n + 1)) (k := k)
          (fun n hn => hall (n + 1) (by simpa using hn))
          (fun x hx => hf x (by simpa using hx))
          j (by simpa [modAt] using hi)

theorem borderWF_transfer {top edge : Bool} {t : Dir} {X s i j : Nat} {cs : List Cell} {a b : Cell}
    (hall : ∀ k (hk : k < cs.length), BorderWF top (childEdge top edge t cs.length k) cs[k] ∧ cs[k].sz t.flip = X)
    (hij : i ≠ j) (hi : cs[i]? = some a) (hj : cs[j]? = some b) (hs : s ≤ check extra t b) :
    (transfer extra t s i j cs).length = cs.length ∧
      (∀ k (hk : k < (transfer extra t s i j cs).length),
        BorderWF top (childEdge top edge t cs.length k) (transfer extra t s i j cs)[k] ∧
          (transfer extra t s i j cs)[k].sz t.flip = X) ∧
      span t (transfer extra t s i j cs) = span t cs := by
  unfold transfer
  have hiLt : i < cs.length := by
    cases h : decide (i < cs.length) with
    | true => exact of_decide_eq_true h
    | false =>
      have hge : cs.length ≤ i := Nat.le_of_not_lt (of_decide_eq_false h)
      rw [List.getElem?_eq_none hge] at hi
      cases hi
  have hjLt : j < cs.length := by
    cases h : decide (j < cs.length) with
    | true => exact of_decide_eq_true h
    | false =>
      have hge : cs.length ≤ j := Nat.le_of_not_lt (of_decide_eq_false h)
      rw [List.getElem?_eq_none hge] at hj
      cases hj
  have haEq : cs[i] = a := Option.some.inj ((List.getElem?_eq_getElem hiLt).symm.trans hi)
  have hbEq : cs[j] = b := Option.some.inj ((List.getElem?_eq_getElem hjLt).symm.trans hj)
  have ha := haEq ▸ hall i hiLt
  have hb := hbEq ▸ hall j hjLt
  let P : Nat → Cell → Prop := fun k c =>
    BorderWF top (childEdge top edge t cs.length k) c ∧ c.sz t.flip = X
  have h1 : ∀ k (hk : k < (modAt (grow t s) i cs).length), P k (modAt (grow t s) i cs)[k] :=
    indexed_modAt (grow t s) hall fun c hc => by
      obtain rfl := Option.some.inj (hi.symm.trans hc)
      exact ⟨borderWF_grow top t s _ a ha.1, by simpa using ha.2⟩
  have hj' : (modAt (grow t s) i cs)[j]? = some b := by
    rw [getElem?_modAt_ne _ hij]
    exact hj
  have h2 : ∀ k (hk : k < (modAt (shrink extra t s) j (modAt (grow t s) i cs)).length),
      P k (modAt (shrink extra t s) j (modAt (grow t s) i cs))[k] :=
    indexed_modAt (shrink extra t s) h1 fun c hc => by
      obtain rfl := Option.some.inj (hj'.symm.trans hc)
      exact ⟨borderWF_shrink top t s _ b hb.1 hs, by simpa using hb.2⟩
  have s1 := span_modAt t (grow t s) hi
  have s2 := span_modAt t (shrink extra t s) hj'
  have hle : s ≤ b.sz t := Nat.le_trans hs (borderWF_check_le_sz hb.1)
  simp at s1 s2
  exact ⟨by simp, h2, by omega⟩

theorem borderWF_growStep {top edge : Bool} {t : Dir} {X i needed : Nat} {cs : List Cell}
    (hall : ∀ k (hk : k < cs.length), BorderWF top (childEdge top edge t cs.length k) cs[k] ∧ cs[k].sz t.flip = X)
    (hi : i < cs.length) :
    (growStep extra t i needed cs).2.length = cs.length ∧
      (∀ k (hk : k < (growStep extra t i needed cs).2.length),
        BorderWF top (childEdge top edge t cs.length k) (growStep extra t i needed cs).2[k] ∧
          (growStep extra t i needed cs).2[k].sz t.flip = X) ∧
      span t (growStep extra t i needed cs).2 = span t cs := by
  unfold growStep
  cases hf : findRemove extra t i cs with
  | none => exact ⟨rfl, hall, rfl⟩
  | some j =>
    obtain ⟨hne, hroom⟩ := findRemove_spec hf
    obtain ⟨b, hb, hrb⟩ := roomAt_pos hroom
    exact borderWF_transfer hall (Ne.symm hne) (List.getElem?_eq_getElem hi) hb
      (by rw [hrb]; exact Nat.min_le_left _ _)

theorem borderWF_shrinkStep {top edge : Bool} {t : Dir} {X i needed : Nat} {cs : List Cell}
    (hall : ∀ k (hk : k < cs.length), BorderWF top (childEdge top edge t cs.length k) cs[k] ∧ cs[k].sz t.flip = X) :
    (shrinkStep extra t i needed cs).2.length = cs.length ∧
      (∀ k (hk : k < (shrinkStep extra t i needed cs).2.length),
        BorderWF top (childEdge top edge t cs.length k) (shrinkStep extra t i needed cs).2[k] ∧
          (shrinkStep extra t i needed cs).2[k].sz t.flip = X) ∧
      span t (shrinkStep extra t i needed cs).2 = span t cs := by
  unfold shrinkStep
  cases hf : findDown extra t cs i with
  | none => exact ⟨rfl, hall, rfl⟩
  | some j =>
    obtain ⟨hle, hroom⟩ := findDown_spec _ _ hf
    obtain ⟨b, hb, hrb⟩ := roomAt_pos hroom
    dsimp only
    split
    · rename_i hlt
      exact borderWF_transfer hall (by omega) (List.getElem?_eq_getElem hlt) hb
        (by rw [hrb]; exact Nat.min_le_left _ _)
    · exact ⟨rfl, hall, rfl⟩

theorem borderWF_resizeStep {top edge : Bool} {t : Dir} {X i needed : Nat} {cs : List Cell} (up : Bool)
    (hall : ∀ k (hk : k < cs.length), BorderWF top (childEdge top edge t cs.length k) cs[k] ∧ cs[k].sz t.flip = X)
    (hi : i < cs.length) :
    (resizeStep extra t up i needed cs).2.length = cs.length ∧
      (∀ k (hk : k < (resizeStep extra t up i needed cs).2.length),
        BorderWF top (childEdge top edge t cs.length k) (resizeStep extra t up i needed cs).2[k] ∧
          (resizeStep extra t up i needed cs).2[k].sz t.flip = X) ∧
      span t (resizeStep extra t up i needed cs).2 = span t cs := by
  unfold resizeStep
  cases up
  · exact borderWF_shrinkStep hall
  · exact borderWF_growStep hall hi

theorem borderWF_resizeLoop {top edge : Bool} {t : Dir} {X : Nat} (up : Bool) (i : Nat) :
    ∀ (fuel needed : Nat) (cs : List Cell),
      (∀ k (hk : k < cs.length), BorderWF top (childEdge top edge t cs.length k) cs[k] ∧ cs[k].sz t.flip = X) →
      i < cs.length →
      (resizeLoop extra t up i fuel needed cs).length = cs.length ∧
        (∀ k (hk : k < (resizeLoop extra t up i fuel needed cs).length),
          BorderWF top (childEdge top edge t cs.length k) (resizeLoop extra t up i fuel needed cs)[k] ∧
            (resizeLoop extra t up i fuel needed cs)[k].sz t.flip = X) ∧
        span t (resizeLoop extra t up i fuel needed cs) = span t cs
  | 0, _, cs, hall, _ => ⟨rfl, hall, rfl⟩
  | fuel + 1, needed, cs, hall, hi => by
    obtain ⟨h1, h2, h3⟩ := borderWF_resizeStep (needed := needed) up hall hi
    simp only [resizeLoop]
    split
    · exact ⟨rfl, hall, rfl⟩
    · split
      · exact ⟨h1, h2, h3⟩
      · obtain ⟨g1, g2, g3⟩ :=
          borderWF_resizeLoop up i fuel (needed - (resizeStep extra t up i needed cs).1)
            (resizeStep extra t up i needed cs).2 (by simpa [h1] using h2) (by omega)
        exact ⟨by omega, by simpa [h1] using g2, by omega⟩

theorem borderWF_resizeAt {top edge : Bool} {t : Dir} {X i : Nat} {cs : List Cell} (amount : Amount)
    (hall : ∀ k (hk : k < cs.length), BorderWF top (childEdge top edge t cs.length k) cs[k] ∧ cs[k].sz t.flip = X)
    (hi : i < cs.length) :
    (resizeAt extra t amount i cs).length = cs.length ∧
      (∀ k (hk : k < (resizeAt extra t amount i cs).length),
        BorderWF top (childEdge top edge t cs.length k) (resizeAt extra t amount i cs)[k] ∧
          (resizeAt extra t amount i cs)[k].sz t.flip = X) ∧
      span t (resizeAt extra t amount i cs) = span t cs := by
  unfold resizeAt
  dsimp only
  split
  · exact ⟨rfl, hall, rfl⟩
  · have hi' : (if i + 1 = cs.length then i - 1 else i) < cs.length := by
      split <;> omega
    split
    · exact borderWF_resizeLoop true _ _ _ cs hall hi'
    · exact borderWF_resizeLoop false _ _ _ cs hall hi'

theorem borderWF_resizeList {top : Bool} {target : Nat} {t : Dir} {amount : Amount} (d : Dir) (X : Nat)
    (cs : List Cell) (E : Nat → Bool)
    (ih : ∀ c ∈ cs, ∀ e, BorderWF top e c → ∀ c', resize extra target t amount c = .done c' →
      BorderWF top e c' ∧ ∀ u, c'.sz u = c.sz u)
    (hall : ∀ k (hk : k < cs.length), BorderWF top (E k) cs[k] ∧ cs[k].sz d.flip = X) :
    (∀ cs', resizeList extra target t amount cs = .done cs' →
      cs'.length = cs.length ∧
        (∀ k (hk : k < cs'.length), BorderWF top (E k) cs'[k] ∧ cs'[k].sz d.flip = X) ∧
        span d cs' = span d cs) ∧
      (∀ i, resizeList extra target t amount cs = .pending i → i < cs.length) := by
  induction cs generalizing E with
  | nil => simp [resizeList]
  | cons c cs ihl =>
    have hc := hall 0 (by simp)
    obtain ⟨l1, l2⟩ :=
      ihl (fun k => E (k + 1)) (fun x hx => ih x (by simp [hx]))
        (fun k hk => hall (k + 1) (by simpa using hk))
    rw [resizeList]
    cases hr : resize extra target t amount c with
    | done c' =>
      obtain ⟨wc, hsz⟩ := ih c (by simp) (E 0) hc.1 c' hr
      refine ⟨?_, by simp⟩
      intro cs' h
      simp only [FoundList.done.injEq] at h
      subst h
      refine ⟨by simp, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => exact ⟨wc, by simp only [List.getElem_cons_zero, hsz]; exact hc.2⟩
        | succ j => exact hall (j + 1) (by simpa using hk)
      · simp [hsz]
    | pending =>
      refine ⟨by simp, ?_⟩
      intro i h
      simp only [FoundList.pending.injEq] at h
      subst h
      simp
    | missing =>
      cases hl : resizeList extra target t amount cs with
      | missing => simp
      | pending j =>
        refine ⟨by simp, ?_⟩
        intro i h
        simp only [FoundList.pending.injEq] at h
        subst h
        have := l2 j hl
        simp
        omega
      | done rest =>
        refine ⟨?_, by simp⟩
        intro cs' h
        simp only [FoundList.done.injEq] at h
        subst h
        obtain ⟨g1, g2, g3⟩ := l1 rest hl
        refine ⟨by simp [g1], ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => exact hc
          | succ j => exact g2 j (by simpa using hk)
        · simp [g3]

theorem borderWF_resize {top : Bool} {target : Nat} {t : Dir} {amount : Amount} (c : Cell) :
    ∀ edge, BorderWF top edge c → ∀ c', resize extra target t amount c = .done c' →
      BorderWF top edge c' ∧ ∀ u, c'.sz u = c.sz u := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro _ _ c' h
    rw [resize] at h
    split at h <;> simp at h
  | hn d sx sy cs ih =>
    intro edge hc c' h
    cases hc with
    | node hlen hcross hspan hkids =>
      have hall : ∀ k (hk : k < cs.length),
          BorderWF top (childEdge top edge d cs.length k) cs[k] ∧ cs[k].sz d.flip = pick d.flip sx sy :=
        fun k hk => ⟨hkids k hk, hcross cs[k] (List.getElem_mem hk)⟩
      obtain ⟨l1, l2⟩ := borderWF_resizeList (target := target) (t := t) (amount := amount) d
        (pick d.flip sx sy) cs (childEdge top edge d cs.length) ih hall
      rw [resize] at h
      cases hl : resizeList extra target t amount cs with
      | missing => simp [hl] at h
      | done cs' =>
        simp only [hl, Found.done.injEq] at h
        subst h
        obtain ⟨g1, g2, g3⟩ := l1 cs' hl
        refine ⟨BorderWF.node (by omega) ?_ (by omega) ?_, fun u => rfl⟩
        · intro x hx
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          exact (g2 k hk).2
        · intro k hk
          simpa [childEdge, g1] using (g2 k hk).1
      | pending i =>
        simp only [hl] at h
        split at h
        · rename_i hdt
          subst hdt
          simp only [Found.done.injEq] at h
          subst h
          obtain ⟨g1, g2, g3⟩ := borderWF_resizeAt (extra := extra) amount hall (l2 i hl)
          refine ⟨BorderWF.node (by omega) ?_ (by omega) ?_, fun u => rfl⟩
          · intro x hx
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
            exact (g2 k hk).2
          · intro k hk
            simpa [childEdge, g1] using (g2 k hk).1
        · simp at h

theorem borderWF_refit (top edge : Bool) (l : Layout) (h : BorderWF top edge l.root) :
    BorderWF top edge (l.refit extra).root := by
  unfold Layout.refit
  cases l.manual with
  | none => exact h
  | some pair => exact borderWF_resizeWindow top pair.1 pair.2 edge l.root h

theorem spread_changed_child {target : Nat} {cs cs' : List Cell}
    (h : spreadOutList target cs extra = .changed cs') :
    ∃ i, ∃ (_ : i < cs.length), ∃ c',
      spreadOut target cs[i] extra = .changed c' ∧ cs' = modAt (fun _ => c') i cs := by
  induction cs generalizing cs' with
  | nil => simp [spreadOutList] at h
  | cons c cs ih =>
    simp only [spreadOutList] at h
    split at h
    · contradiction
    · contradiction
    · rename_i c' hc
      cases h
      exact ⟨0, by simp, c', hc, rfl⟩
    · split at h
      · rename_i tail ht
        obtain ⟨i, hi, c', hc, rfl⟩ := ih ht
        cases h
        exact ⟨i + 1, by simp; omega, c', hc, rfl⟩
      · contradiction
      · contradiction
      · contradiction

theorem borderWF_hasPane {top edge : Bool} {c : Cell} (h : BorderWF top edge c) :
    c.hasPane = true := by
  induction h with
  | pane => simp
  | node hlen hcross hspan hkids ih =>
    rename_i edge d sx sy cs
    cases cs with
    | nil => simp at hlen
    | cons a rest =>
      have first := ih 0 (by simp)
      simp only [List.getElem_cons_zero] at first
      simp [hasPane, anyPane, first]

theorem borderWF_spreadTo (top edge : Bool) (d : Dir) (size : Nat) (c : Cell)
    (wf : BorderWF top edge c) (positive : 1 ≤ size) (room : c.spreadRoom extra d size) :
    BorderWF top edge (c.spreadTo d size extra) := by
  cases c with
  | pane id sx sy =>
    rw [spreadTo_pane]
    cases wf with
    | pane hx hy =>
      cases d
      · exact BorderWF.pane positive hy
      · exact BorderWF.pane hx (fun _ => positive)
  | node t sx sy cs =>
    unfold spreadTo
    split
    · exact borderWF_grow top d _ edge _ wf
    · exact borderWF_shrink top d _ edge _ wf room

theorem spreadSizes_indexed (d : Dir) (each rest : Nat) (cs : List Cell)
    (live : ∀ c ∈ cs, c.hasPane = true) (P : Nat → Cell → Prop)
    (step : ∀ i (hi : i < cs.length) size, each ≤ size → P i (cs[i].spreadTo d size extra)) :
    ∀ i (hi : i < (spreadSizes d each rest cs extra).length),
      P i (spreadSizes d each rest cs extra)[i] := by
  induction cs generalizing rest P with
  | nil =>
    intro i hi
    simp [spreadSizes] at hi
  | cons c cs ih =>
    have unfolded : spreadSizes d each rest (c :: cs) extra =
        c.spreadTo d (each + min rest 1) extra :: spreadSizes d each (rest - 1) cs extra := by
      simp only [spreadSizes]
      rw [if_pos (live c (by simp))]
    intro i
    rw [unfolded]
    intro hi
    cases i with
    | zero => exact step 0 (by simp) _ (by omega)
    | succ j =>
      exact ih (rest - 1) (fun x hx => live x (by simp [hx])) (fun j c => P (j + 1) c)
        (fun j hj size fits => step (j + 1) (by simp; omega) size fits) j (by simpa using hi)

theorem borderWF_spreadNode {top edge : Bool} {d : Dir} {sx sy : Nat} {cs cs' : List Cell}
    (wf : BorderWF top edge (node d sx sy cs)) (bound : pick d sx sy < 4294967296)
    (room : ∀ c ∈ cs, c.spreadRoom extra d ((pick d sx sy - (cs.length - 1)) / cs.length))
    (changed : spreadCell d (pick d sx sy) cs extra = .changed cs') :
    BorderWF top edge (node d sx sy cs') := by
  cases wf with
  | node len cross spanEq kids =>
    have live : ∀ c ∈ cs, c.hasPane = true := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      exact borderWF_hasPane (kids j hj)
    let size := pick d sx sy
    let count := cs.length
    let available := size - (count - 1)
    have sizeBound : size < 4294967296 := bound
    have enough : count - 1 ≤ size := by
      have := span_ge_length d cs
      dsimp [size, count]
      omega
    have spanWithPane : ∀ xs : List Cell, (∃ c ∈ xs, 1 ≤ c.sz d) →
        xs.length + 1 ≤ span d xs := by
      intro xs present
      induction xs with
      | nil => simp at present
      | cons c xs ih =>
        obtain ⟨pane, mem, pos⟩ := present
        rcases List.mem_cons.mp mem with rfl | mem
        · have := span_ge_length d xs
          simp only [List.length_cons, span_cons]
          omega
        · have := ih ⟨pane, mem, pos⟩
          simp only [List.length_cons, span_cons]
          omega
    have enoughChildren : 0 < cs.length := by omega
    have positiveChild : ∃ c ∈ cs, 1 ≤ c.sz d := by
      cases d with
      | lr => exact ⟨cs[0], List.getElem_mem enoughChildren, borderWF_sz_lr (kids 0 enoughChildren)⟩
      | tb =>
        cases top with
        | true =>
          have next : 1 < cs.length := by omega
          have child := kids 1 next
          simp at child
          exact ⟨cs[1], List.getElem_mem next, borderWF_sz_tb_false child⟩
        | false =>
          have notLast : 1 ≠ cs.length := by omega
          have child := kids 0 enoughChildren
          simp [notLast] at child
          exact ⟨cs[0], List.getElem_mem enoughChildren, borderWF_sz_tb_false child⟩
    have countBound : cs.length < 4294967296 := by
      have := spanWithPane cs positiveChild
      dsimp [size, count] at *
      omega
    have countPos : 0 < count := by dsimp [count]; omega
    change spreadCell d size cs extra = .changed cs' at changed
    simp only [spreadCell, spreadPlan, liveCount_live live, wrap32, Nat.mod_eq_of_lt countBound,
      Nat.mod_eq_of_lt sizeBound] at changed
    change (match (if count ≤ 1 ∨ available / count = 0 then some cs
      else if spreadOverflow d (available / count) (available % count) cs then none
      else some (spreadSizes d (available / count) (available % count) cs extra)) with
      | none => SpreadResult.undefined
      | some balanced => if balanced.map (sz d) = cs.map (sz d) then .unchanged
        else .changed balanced) = .changed cs' at changed
    by_cases skip : count ≤ 1 ∨ available / count = 0
    · rw [ite_eq_left skip] at changed
      simp at changed
    by_cases overflow : spreadOverflow d (available / count) (available % count) cs = true
    · rw [ite_eq_right skip, ite_eq_left overflow] at changed
      contradiction
    simp only [ite_eq_right skip, ite_eq_right overflow] at changed
    split at changed
    · contradiction
    · cases changed
      have quotient : 1 ≤ available / count := Nat.zero_lt_of_ne_zero (fun h => skip (.inr h))
      have hh : 0 < cs.length := countPos
      have valid := spreadSizes_indexed d (available / count) (available % count) cs live
        (fun j child => BorderWF top (childEdge top edge d cs.length j) child ∧
          child.sz d.flip = pick d.flip sx sy)
        (fun j hj target fits =>
          ⟨borderWF_spreadTo top _ d target cs[j] (kids j hj) (by omega)
            (Cell.spreadRoom_mono (room _ (List.getElem_mem hj)) fits),
            by rw [sz_spreadTo_cross]; exact cross _ (List.getElem_mem hj)⟩)
      refine BorderWF.node (by simpa using len) ?_ ?_ ?_
      · intro child hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        exact (valid j hj).2
      · rw [spreadSizes_span _ _ _ _ live, Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ countPos)),
          Nat.mul_add, Nat.mul_one]
        have div := Nat.mod_add_div available count
        dsimp only [available, count, size] at enough div ⊢
        omega
      · intro j hj
        simpa only [spreadSizes_length, childEdge] using (valid j hj).1

theorem borderWF_spreadOut (top edge : Bool) (target : Nat) (c : Cell)
    (safe : SpreadSafe target c extra) (wf : BorderWF top edge c)
    {result : Cell} (changed : spreadOut target c extra = .changed result) :
    BorderWF top edge result ∧ ∀ d, result.sz d = c.sz d := by
  induction c using Cell.induct generalizing result edge with
  | hp id sx sy => by_cases h : target = id <;> simp [spreadOut, h] at changed
  | hn d sx sy cs ih =>
    obtain ⟨below, here⟩ := safe
    have childSafe : ∀ c ∈ cs, SpreadSafe target c extra := by
      clear ih here wf changed
      induction cs with
      | nil => simp
      | cons c cs ih =>
        intro child hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact below.1
        · exact ih below.2 child hm
    simp only [spreadOut] at changed
    split at changed
    · contradiction
    · rename_i cs' hc
      cases changed
      obtain ⟨i, hi, c', hc', rfl⟩ := spread_changed_child hc
      cases wf with
      | node len cross spanEq kids =>
        obtain ⟨newChild, sizes⟩ := ih cs[i] (List.getElem_mem hi) _
          (childSafe _ (List.getElem_mem hi)) (kids i hi) hc'
        have valid := indexed_modAt (fun _ => c') (k := i)
          (P := fun j child => BorderWF top (childEdge top edge d cs.length j) child ∧
            child.sz d.flip = pick d.flip sx sy)
          (fun j hj => ⟨kids j hj, cross _ (List.getElem_mem hj)⟩)
          (fun _ _ => ⟨newChild, (sizes d.flip).trans (cross _ (List.getElem_mem hi))⟩)
        refine ⟨BorderWF.node (by simpa using len) ?_ ?_ ?_, fun _ => rfl⟩
        · intro child hm
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
          exact (valid j hj).2
        · have span' := span_modAt d (fun _ => c') (List.getElem?_eq_getElem hi)
          have size' := sizes d
          omega
        · intro j hj
          simpa only [length_modAt, childEdge] using (valid j hj).1
    · contradiction
    · rename_i unchanged
      split at changed
      · rename_i cs' hc
        cases changed
        obtain ⟨bound, room⟩ := here unchanged ⟨cs', hc⟩
        exact ⟨borderWF_spreadNode wf bound room hc, fun _ => rfl⟩
      · contradiction
      · contradiction

theorem borderWF_step_resize (top : Bool) (l : Layout) (cmd : Cmd)
    (h : BorderWF top true l.root) (kind : cmd.isResize = true) :
    BorderWF top true (l.step cmd extra).root := by
  cases cmd <;> simp [Cmd.isResize] at kind
  case resize target dir change =>
    simp only [Layout.step, Layout.exec]
    cases hr : resize extra target dir (.rel change) l.root with
    | done r =>
      exact borderWF_refit top true { l with root := r } (borderWF_resize l.root true h r hr).1
    | pending | missing =>
      exact borderWF_refit top true l h
  case resizeTo target dir size =>
    simp only [Layout.step, Layout.exec]
    cases hr : resize extra target dir (.abs (size.resolve (l.root.sz dir))) l.root with
    | done r =>
      exact borderWF_refit top true { l with root := r } (borderWF_resize l.root true h r hr).1
    | pending | missing =>
      exact borderWF_refit top true l h
  case window sx sy =>
    by_cases bounds : Layout.WindowSizeInBounds sx sy
    · simp only [Layout.step, Layout.exec, ite_eq_left bounds]
      exact borderWF_refit top true { l with manual := some (sx, sy) } h
    · simp only [Layout.step, Layout.exec, ite_eq_right bounds]
      exact h

end Tmuxspec
