import Tmuxspec.Layout.Wf

namespace Tmuxspec

open Cell

variable {extra : Nat}

theorem sz_node (u d : Dir) (sx sy : Nat) (cs : List Cell) :
    (node d sx sy cs).sz u = pick u sx sy := rfl

theorem sz_pane (u : Dir) (id sx sy : Nat) : (pane id sx sy).sz u = pick u sx sy := rfl

theorem resz_node (t d : Dir) (sx sy : Nat) (cs : List Cell) (f : Nat → Nat) :
    (node d sx sy cs).resz t f =
      node d (pick t (f sx) sx) (pick t sy (f sy)) cs := by
  cases t <;> rfl

theorem wf_resz_node {d t : Dir} {sx sy : Nat} {cs : List Cell} {f : Nat → Nat}
    (hlen : 2 ≤ cs.length)
    (hfit : ∀ c ∈ cs, WF c ∧
      c.sz d.flip = if d.flip = t then f (pick d.flip sx sy) else pick d.flip sx sy)
    (hspan : span d cs = (if d = t then f (pick d sx sy) else pick d sx sy) + 1) :
    WF ((node d sx sy cs).resz t f) := by
  rw [resz_node, wf_node_iff]
  cases d <;> cases t <;> simp [pick, Dir.flip] at hfit hspan ⊢ <;> exact ⟨hlen, hfit, hspan⟩

@[simp] theorem sz_grow1 (t u : Dir) (c : Cell) :
    (grow1 t c).sz u = if u = t then c.sz u + 1 else c.sz u := by
  cases c <;> simp [grow1, sz_node, sz_pane]

@[simp] theorem sz_shrink1 (t u : Dir) (c : Cell) :
    (shrink1 extra t c).sz u = if u = t then c.sz u - 1 else c.sz u := by
  cases c <;> simp [shrink1, sz_node, sz_pane]

@[simp] theorem sz_grow (t u : Dir) (k : Nat) (c : Cell) :
    (grow t k c).sz u = if u = t then c.sz u + k else c.sz u := by
  cases c <;> simp [grow, sz_node, sz_pane]

@[simp] theorem sz_shrink (t u : Dir) (k : Nat) (c : Cell) :
    (shrink extra t k c).sz u = if u = t then c.sz u - k else c.sz u := by
  cases c <;> simp [shrink, sz_node, sz_pane]

theorem growAll_eq (t : Dir) (cs : List Cell) : growAll t cs = cs.map (grow1 t) := by
  induction cs with
  | nil => simp [growAll]
  | cons c cs ih => simp [growAll, ih]

theorem shrinkAll_eq (t : Dir) (cs : List Cell) : shrinkAll extra t cs = cs.map (shrink1 extra t) := by
  induction cs with
  | nil => simp [shrinkAll]
  | cons c cs ih => simp [shrinkAll, ih]

theorem growEach_eq (t : Dir) (k : Nat) (cs : List Cell) :
    growEach t k cs = cs.map (grow t k) := by
  induction cs with
  | nil => simp [growEach]
  | cons c cs ih => simp [growEach, ih]

theorem shrinkEach_eq (t : Dir) (k : Nat) (cs : List Cell) :
    shrinkEach extra t k cs = cs.map (shrink extra t k) := by
  induction cs with
  | nil => simp [shrinkEach]
  | cons c cs ih => simp [shrinkEach, ih]

theorem span_map {d : Dir} {f : Cell → Cell} {cs : List Cell}
    (h : ∀ c ∈ cs, (f c).sz d = c.sz d) : span d (cs.map f) = span d cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [h c (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem span_ge_length (d : Dir) (cs : List Cell) : cs.length ≤ span d cs := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp; omega

theorem wf_sz_pos (c : Cell) : WF c → ∀ u, 1 ≤ c.sz u := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro h u
    rw [wf_pane_iff] at h
    cases u <;> simp [sz_pane, pick] <;> omega
  | hn d sx sy cs ih =>
    intro h u
    rw [wf_node_iff] at h
    obtain ⟨hlen, hfit, hspan⟩ := h
    rw [sz_node]
    by_cases hu : u = d
    · subst hu
      have := span_ge_length u cs
      omega
    · have hu' : u = d.flip := by cases u <;> cases d <;> simp_all [Dir.flip]
      subst hu'
      cases cs with
      | nil => simp at hlen
      | cons c cs =>
        have hc := hfit c (by simp)
        have := ih c (by simp) hc.1 d.flip
        omega

theorem wf_grow1 (t : Dir) (c : Cell) : WF c → WF (grow1 t c) := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro h
    rw [wf_pane_iff] at h
    cases t <;> simp [grow1, resz, wf_pane_iff] <;> omega
  | hn d sx sy cs ih =>
    intro h
    rw [wf_node_iff] at h
    obtain ⟨hlen, hfit, hspan⟩ := h
    rw [grow1]
    by_cases hdt : d = t
    · subst hdt
      simp only [↓reduceIte]
      cases cs with
      | nil => simp at hlen
      | cons c cs =>
        apply wf_resz_node
        · simpa [growFirst] using hlen
        · intro x hx
          simp [growFirst] at hx
          rcases hx with rfl | hx
          · have hc := hfit c (by simp)
            exact ⟨ih c (by simp) hc.1, by simpa using hc.2⟩
          · simpa using hfit x (by simp [hx])
        · simp [growFirst] at hspan ⊢
          omega
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      simp only [hdt, ↓reduceIte, growAll_eq]
      apply wf_resz_node
      · simpa using hlen
      · intro x hx
        simp at hx
        obtain ⟨c, hc, rfl⟩ := hx
        have := hfit c hc
        exact ⟨ih c hc this.1, by simp [this.2]⟩
      · rw [span_map (by intro c _; simp)]
        simpa using hspan

theorem checkSum_shrinkFirst {t : Dir} {cs : List Cell}
    (ih : ∀ c ∈ cs, 0 < check extra t c → check extra t (shrink1 extra t c) + 1 = check extra t c)
    (h : 0 < checkSum extra t cs) : checkSum extra t (shrinkFirst extra t cs) + 1 = checkSum extra t cs := by
  induction cs with
  | nil => simp [checkSum] at h
  | cons c cs ihl =>
    by_cases hc : 0 < check extra t c
    · have := ih c (by simp) hc
      simp [shrinkFirst, hc, checkSum]
      omega
    · have h0 : check extra t c = 0 := by omega
      have hrest : 0 < checkSum extra t cs := by simpa [checkSum, h0] using h
      have := ihl (fun x hx => ih x (by simp [hx])) hrest
      simp [shrinkFirst, hc, checkSum]
      omega

theorem checkMin_single (t : Dir) (c : Cell) : checkMin extra t [c] = check extra t c := by
  rw [checkMin]

theorem checkMin_cons (t : Dir) (a b : Cell) (cs : List Cell) :
    checkMin extra t (a :: b :: cs) = min (check extra t a) (checkMin extra t (b :: cs)) := by
  rw [checkMin]

theorem checkMin_le {t : Dir} {cs : List Cell} {c : Cell} (h : c ∈ cs) :
    checkMin extra t cs ≤ check extra t c := by
  induction cs with
  | nil => simp at h
  | cons a cs ih =>
    cases cs with
    | nil =>
      simp at h
      subst h
      rw [checkMin_single]
      exact Nat.le_refl _
    | cons b cs =>
      rw [checkMin_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := ih h'
        omega

theorem checkMin_shrinkAll {t : Dir} {cs : List Cell}
    (ih : ∀ c ∈ cs, 0 < check extra t c → check extra t (shrink1 extra t c) + 1 = check extra t c)
    (h : 0 < checkMin extra t cs) : checkMin extra t (shrinkAll extra t cs) + 1 = checkMin extra t cs := by
  induction cs with
  | nil => simp [checkMin] at h
  | cons a cs ihl =>
    cases cs with
    | nil =>
      rw [checkMin_single] at h
      simpa [shrinkAll, checkMin_single] using ih a (by simp) h
    | cons b cs =>
      rw [checkMin_cons] at h
      have ha := ih a (by simp) (by omega)
      have hl := ihl (fun x hx => ih x (by simp [hx])) (by omega)
      rw [checkMin_cons]
      have hsh : shrinkAll extra t (a :: b :: cs) = shrink1 extra t a :: shrinkAll extra t (b :: cs) := by
        rw [shrinkAll]
      rw [hsh]
      have hsh' : shrinkAll extra t (b :: cs) = shrink1 extra t b :: shrinkAll extra t cs := by
        rw [shrinkAll]
      rw [hsh'] at hl ⊢
      rw [checkMin_cons]
      omega

theorem check_resz_node (t u d : Dir) (sx sy : Nat) (cs : List Cell) (f : Nat → Nat) :
    check extra t ((node d sx sy cs).resz u f) = check extra t (node d sx sy cs) := by
  rw [resz_node]
  simp [check]

theorem check_shrink1 (t : Dir) (c : Cell) :
    0 < check extra t c → check extra t (shrink1 extra t c) + 1 = check extra t c := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro h
    cases t <;> simp [shrink1, resz, check, leafMin, pick] at h ⊢ <;> omega
  | hn d sx sy cs ih =>
    intro h
    rw [shrink1, check_resz_node]
    by_cases hdt : d = t
    · subst hdt
      simp only [check, ↓reduceIte] at h ⊢
      exact checkSum_shrinkFirst ih h
    · simp only [check, hdt, ↓reduceIte] at h ⊢
      exact checkMin_shrinkAll ih h

theorem shrinkFirst_spec {t : Dir} {P : Cell → Prop} {cs : List Cell}
    (hP : ∀ c ∈ cs, P c → 0 < check extra t c → P (shrink1 extra t c) ∧ 1 ≤ c.sz t)
    (hall : ∀ c ∈ cs, P c) (h : 0 < checkSum extra t cs) :
    (shrinkFirst extra t cs).length = cs.length ∧ (∀ c ∈ shrinkFirst extra t cs, P c) ∧
      span t (shrinkFirst extra t cs) + 1 = span t cs := by
  induction cs with
  | nil => simp [checkSum] at h
  | cons c cs ih =>
    by_cases hc : 0 < check extra t c
    · have := hP c (by simp) (hall c (by simp)) hc
      simp only [shrinkFirst, hc, ↓reduceIte]
      refine ⟨by simp, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact this.1
        · exact hall x (by simp [hx])
      · simp
        omega
    · have h0 : check extra t c = 0 := by omega
      have hrest : 0 < checkSum extra t cs := by simpa [checkSum, h0] using h
      have := ih (fun x hx => hP x (by simp [hx])) (fun x hx => hall x (by simp [hx])) hrest
      simp only [shrinkFirst, hc, ↓reduceIte]
      refine ⟨by simp [this.1], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hall x (by simp)
        · exact this.2.1 x hx
      · simp
        omega

theorem wf_shrink1 (t : Dir) (c : Cell) : WF c → 0 < check extra t c → WF (shrink1 extra t c) := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro h hc
    rw [wf_pane_iff] at h
    cases t <;> simp [shrink1, resz, wf_pane_iff, check, leafMin, pick] at hc ⊢ <;> omega
  | hn d sx sy cs ih =>
    intro h hc
    have hpos := wf_sz_pos _ h
    rw [wf_node_iff] at h
    obtain ⟨hlen, hfit, hspan⟩ := h
    rw [shrink1]
    by_cases hdt : d = t
    · subst hdt
      simp only [check, ↓reduceIte] at hc
      simp only [↓reduceIte]
      have := shrinkFirst_spec (t := d)
        (P := fun c => WF c ∧ c.sz d.flip = pick d.flip sx sy) (cs := cs)
        (fun c hmem hp hpc =>
          ⟨⟨ih c hmem hp.1 hpc, by simpa using hp.2⟩, wf_sz_pos c hp.1 d⟩)
        hfit hc
      apply wf_resz_node
      · omega
      · intro x hx
        simpa using this.2.1 x hx
      · have h1 := hpos d
        rw [sz_node] at h1
        simp
        omega
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      simp only [check, hdt, ↓reduceIte] at hc
      simp only [hdt, ↓reduceIte, shrinkAll_eq]
      apply wf_resz_node
      · simpa using hlen
      · intro x hx
        simp at hx
        obtain ⟨c, hmem, rfl⟩ := hx
        have hcfit := hfit c hmem
        have hle := checkMin_le (extra := extra) (t := d.flip) hmem
        exact ⟨ih c hmem hcfit.1 (by omega), by simp [hcfit.2]⟩
      · rw [span_map (by intro c _; simp)]
        simpa using hspan

theorem growPass_spec (t : Dir) {P : Cell → Prop} (hP : ∀ c, P c → P (grow1 t c)) :
    ∀ (cs : List Cell) (k : Nat), (∀ c ∈ cs, P c) →
      (growPass t k cs).1 ≤ k ∧ (growPass t k cs).2.length = cs.length ∧
        (∀ c ∈ (growPass t k cs).2, P c) ∧
        span t (growPass t k cs).2 + (growPass t k cs).1 = span t cs + k ∧
        (cs ≠ [] → 0 < k → (growPass t k cs).1 < k) := by
  intro cs
  induction cs with
  | nil =>
    intro k _
    cases k <;> simp [growPass]
  | cons c cs ih =>
    intro k hall
    cases k with
    | zero => simpa [growPass] using hall
    | succ k =>
      have := ih k (fun x hx => hall x (by simp [hx]))
      obtain ⟨h1, h2, h3, h4, _⟩ := this
      simp only [growPass]
      refine ⟨by omega, by simp [h2], ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hP c (hall c (by simp))
        · exact h3 x hx
      · simp
        omega
      · intro _ _
        omega

theorem growLoop_spec (t : Dir) {P : Cell → Prop} (hP : ∀ c, P c → P (grow1 t c)) :
    ∀ (fuel k : Nat) (cs : List Cell), k ≤ fuel → cs ≠ [] → (∀ c ∈ cs, P c) →
      (growLoop t fuel k cs).length = cs.length ∧ (∀ c ∈ growLoop t fuel k cs, P c) ∧
        span t (growLoop t fuel k cs) = span t cs + k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k cs hk _ hall
    have : k = 0 := by omega
    subst this
    simp [growLoop]
    exact hall
  | succ fuel ih =>
    intro k cs hk hne hall
    obtain ⟨h1, h2, h3, h4, h5⟩ := growPass_spec t hP cs k hall
    simp only [growLoop]
    by_cases hstop : (growPass t k cs).1 = k
    · simp only [hstop, ↓reduceIte]
      have hk0 : k = 0 := by
        by_cases hk0 : 0 < k
        · have := h5 hne hk0
          omega
        · omega
      refine ⟨h2, h3, ?_⟩
      omega
    · simp only [hstop, ↓reduceIte]
      have hne' : (growPass t k cs).2 ≠ [] := by
        intro hnil
        rw [hnil] at h2
        cases cs with
        | nil => exact hne rfl
        | cons _ _ => simp at h2
      obtain ⟨g1, g2, g3⟩ := ih (growPass t k cs).1 (growPass t k cs).2 (by omega) hne' h3
      refine ⟨by omega, g2, ?_⟩
      omega

theorem wf_grow (t : Dir) (k : Nat) (c : Cell) : WF c → WF (grow t k c) := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro h
    rw [wf_pane_iff] at h
    cases t <;> simp [grow, resz, wf_pane_iff] <;> omega
  | hn d sx sy cs ih =>
    intro h
    rw [wf_node_iff] at h
    obtain ⟨hlen, hfit, hspan⟩ := h
    rw [grow]
    by_cases hdt : d = t
    · subst hdt
      simp only [↓reduceIte]
      have hne : cs ≠ [] := by
        intro hnil
        simp [hnil] at hlen
      obtain ⟨g1, g2, g3⟩ := growLoop_spec d
        (P := fun c => WF c ∧ c.sz d.flip = pick d.flip sx sy)
        (fun c hc => ⟨wf_grow1 d c hc.1, by simpa using hc.2⟩) k k cs (Nat.le_refl k) hne hfit
      apply wf_resz_node
      · omega
      · intro x hx
        simpa using g2 x hx
      · simp
        omega
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      simp only [hdt, ↓reduceIte, growEach_eq]
      apply wf_resz_node
      · simpa using hlen
      · intro x hx
        simp at hx
        obtain ⟨c, hmem, rfl⟩ := hx
        have := hfit c hmem
        exact ⟨ih c hmem this.1, by simp [this.2]⟩
      · rw [span_map (by intro c _; simp)]
        simpa using hspan

theorem shrinkPass_spec (t : Dir) {P : Cell → Prop}
    (hP : ∀ c, P c → 0 < check extra t c → P (shrink1 extra t c) ∧ 1 ≤ c.sz t) :
    ∀ (cs : List Cell) (k : Nat), (∀ c ∈ cs, P c) →
      (shrinkPass extra t k cs).1 ≤ k ∧ (shrinkPass extra t k cs).2.length = cs.length ∧
        (∀ c ∈ (shrinkPass extra t k cs).2, P c) ∧
        span t (shrinkPass extra t k cs).2 + k = span t cs + (shrinkPass extra t k cs).1 ∧
        checkSum extra t (shrinkPass extra t k cs).2 + k = checkSum extra t cs + (shrinkPass extra t k cs).1 ∧
        (0 < checkSum extra t cs → 0 < k → (shrinkPass extra t k cs).1 < k) := by
  intro cs
  induction cs with
  | nil =>
    intro k _
    cases k <;> simp [shrinkPass, checkSum]
  | cons c cs ih =>
    intro k hall
    cases k with
    | zero => simpa [shrinkPass] using hall
    | succ k =>
      by_cases hc : 0 < check extra t c
      · obtain ⟨h1, h2, h3, h4, h5, _⟩ := ih k (fun x hx => hall x (by simp [hx]))
        have hpc := hP c (hall c (by simp)) hc
        have hchk := check_shrink1 t c hc
        simp only [shrinkPass, hc, ↓reduceIte]
        refine ⟨by omega, by simp [h2], ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hpc.1
          · exact h3 x hx
        · simp
          omega
        · simp only [checkSum]
          omega
        · intro _ _
          omega
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (k + 1) (fun x hx => hall x (by simp [hx]))
        have h0 : check extra t c = 0 := by omega
        simp only [shrinkPass, hc, ↓reduceIte]
        refine ⟨h1, by simp [h2], ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hall x (by simp)
          · exact h3 x hx
        · simp
          omega
        · simp only [checkSum]
          omega
        · intro hsum hk
          exact h6 (by simpa [checkSum, h0] using hsum) hk

theorem shrinkLoop_spec (t : Dir) {P : Cell → Prop}
    (hP : ∀ c, P c → 0 < check extra t c → P (shrink1 extra t c) ∧ 1 ≤ c.sz t) :
    ∀ (fuel k : Nat) (cs : List Cell), k ≤ fuel → k ≤ checkSum extra t cs → (∀ c ∈ cs, P c) →
      (shrinkLoop extra t fuel k cs).length = cs.length ∧ (∀ c ∈ shrinkLoop extra t fuel k cs, P c) ∧
        span t (shrinkLoop extra t fuel k cs) + k = span t cs := by
  intro fuel
  induction fuel with
  | zero =>
    intro k cs hk _ hall
    have : k = 0 := by omega
    subst this
    simp [shrinkLoop]
    exact hall
  | succ fuel ih =>
    intro k cs hk hsum hall
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := shrinkPass_spec t hP cs k hall
    simp only [shrinkLoop]
    by_cases hstop : (shrinkPass extra t k cs).1 = k
    · simp only [hstop, ↓reduceIte]
      have hk0 : k = 0 := by
        by_cases hk0 : 0 < k
        · have := h6 (by omega) hk0
          omega
        · omega
      refine ⟨h2, h3, ?_⟩
      omega
    · simp only [hstop, ↓reduceIte]
      obtain ⟨g1, g2, g3⟩ :=
        ih (shrinkPass extra t k cs).1 (shrinkPass extra t k cs).2 (by omega) (by omega) h3
      refine ⟨by omega, g2, ?_⟩
      omega

theorem wf_shrink (t : Dir) (k : Nat) (c : Cell) : WF c → k ≤ check extra t c → WF (shrink extra t k c) := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro h hk
    rw [wf_pane_iff] at h
    cases t <;> simp [shrink, resz, wf_pane_iff, check, leafMin, pick] at hk ⊢ <;> omega
  | hn d sx sy cs ih =>
    intro h hk
    rw [wf_node_iff] at h
    obtain ⟨hlen, hfit, hspan⟩ := h
    rw [shrink]
    by_cases hdt : d = t
    · subst hdt
      simp only [check, ↓reduceIte] at hk
      simp only [↓reduceIte]
      obtain ⟨g1, g2, g3⟩ := shrinkLoop_spec d
        (P := fun c => WF c ∧ c.sz d.flip = pick d.flip sx sy)
        (fun c hc hpc =>
          ⟨⟨wf_shrink1 d c hc.1 hpc, by simpa using hc.2⟩, wf_sz_pos c hc.1 d⟩)
        k k cs (Nat.le_refl k) hk hfit
      have hlen' := span_ge_length d (shrinkLoop extra d k k cs)
      apply wf_resz_node
      · omega
      · intro x hx
        simpa using g2 x hx
      · simp
        omega
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      simp only [check, hdt, ↓reduceIte] at hk
      simp only [hdt, ↓reduceIte, shrinkEach_eq]
      apply wf_resz_node
      · simpa using hlen
      · intro x hx
        simp at hx
        obtain ⟨c, hmem, rfl⟩ := hx
        have hcfit := hfit c hmem
        have hle := checkMin_le (extra := extra) (t := d.flip) hmem
        exact ⟨ih c hmem hcfit.1 (by omega), by simp [hcfit.2]⟩
      · rw [span_map (by intro c _; simp)]
        simpa using hspan

end Tmuxspec
