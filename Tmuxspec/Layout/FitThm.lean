import Tmuxspec.Layout.OpsWf

namespace Tmuxspec

open Cell

mutual
theorem check_tb (extra : Nat) (c : Cell) : check extra .tb c = check 0 .tb c := by
  cases c with
  | pane _ sx sy => rfl
  | node d _ _ cs =>
    simp only [check]
    split
    · exact checkSum_tb extra cs
    · exact checkMin_tb extra cs
theorem checkSum_tb (extra : Nat) (cs : List Cell) : checkSum extra .tb cs = checkSum 0 .tb cs := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [checkSum, check_tb extra c, checkSum_tb extra cs]
theorem checkMin_tb (extra : Nat) (cs : List Cell) : checkMin extra .tb cs = checkMin 0 .tb cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | nil => simp [checkMin_single, check_tb extra c]
    | cons b bs => simp [checkMin_cons, check_tb extra c, checkMin_tb extra (b :: bs)]
end

mutual
theorem check_le_check (extra : Nat) (t : Dir) (c : Cell) : check extra t c ≤ check 0 t c := by
  cases c with
  | pane _ sx sy =>
    cases t <;> simp [check, leafMin, pick] <;> omega
  | node d _ _ cs =>
    simp only [check]
    split
    · exact checkSum_le_checkSum extra t cs
    · exact checkMin_le_checkMin extra t cs
theorem checkSum_le_checkSum (extra : Nat) (t : Dir) (cs : List Cell) :
    checkSum extra t cs ≤ checkSum 0 t cs := by
  cases cs with
  | nil => exact Nat.le_refl 0
  | cons c cs =>
    simp only [checkSum]
    exact Nat.add_le_add (check_le_check extra t c) (checkSum_le_checkSum extra t cs)
theorem checkMin_le_checkMin (extra : Nat) (t : Dir) (cs : List Cell) :
    checkMin extra t cs ≤ checkMin 0 t cs := by
  cases cs with
  | nil => exact Nat.le_refl 0
  | cons c cs =>
    cases cs with
    | nil =>
      rw [checkMin_single, checkMin_single]
      exact check_le_check extra t c
    | cons b bs =>
      rw [checkMin_cons, checkMin_cons]
      have h1 := check_le_check extra t c
      have h2 := checkMin_le_checkMin extra t (b :: bs)
      omega
end

theorem grow_zero (t : Dir) (c : Cell) : grow t 0 c = c := by
  induction c using Cell.induct with
  | hp => cases t <;> rfl
  | hn d w h cs ih =>
    have children : growEach t 0 cs = cs := by
      induction cs with
      | nil => rfl
      | cons c cs tail =>
        simp [growEach, ih c (by simp), tail (fun child hm => ih child (List.mem_cons_of_mem _ hm))]
    simp only [grow, growLoop, children, ite_self]
    cases t <;> rfl

theorem checkSum_shrinkPass (extra : Nat) (t : Dir) (cs : List Cell) (k : Nat) :
    (shrinkPass extra t k cs).1 ≤ k ∧
    checkSum extra t (shrinkPass extra t k cs).2 + k =
      checkSum extra t cs + (shrinkPass extra t k cs).1 ∧
    (0 < checkSum extra t cs → 0 < k → (shrinkPass extra t k cs).1 < k) := by
  induction cs generalizing k with
  | nil => cases k <;> simp [shrinkPass, checkSum]
  | cons c cs ih =>
    cases k with
    | zero => simp [shrinkPass, checkSum]
    | succ k =>
      by_cases hc : 0 < check extra t c
      · obtain ⟨h1, h2, _⟩ := ih k
        have hchk := check_shrink1 (extra := extra) t c hc
        simp only [shrinkPass, hc, ↓reduceIte, checkSum]
        refine ⟨by omega, by omega, fun _ _ => by omega⟩
      · obtain ⟨h1, h2, h3⟩ := ih (k + 1)
        have h0 : check extra t c = 0 := by omega
        simp only [shrinkPass, hc, ↓reduceIte, checkSum]
        refine ⟨h1, by omega, fun hsum hk => h3 (by omega) hk⟩

theorem checkSum_shrinkLoop (extra : Nat) (t : Dir) :
    ∀ (fuel k : Nat) (cs : List Cell), k ≤ fuel → k ≤ checkSum extra t cs →
      checkSum extra t (shrinkLoop extra t fuel k cs) + k = checkSum extra t cs
  | 0, k, cs, hk, _ => by
    have : k = 0 := by omega
    subst this
    simp [shrinkLoop]
  | fuel + 1, k, cs, hk, hsum => by
    obtain ⟨h1, h2, h3⟩ := checkSum_shrinkPass extra t cs k
    simp only [shrinkLoop]
    by_cases hstop : (shrinkPass extra t k cs).1 = k
    · simp only [hstop, ↓reduceIte]
      have hk0 : k = 0 := by
        by_cases hkpos : 0 < k
        · have := h3 (by omega) hkpos
          omega
        · omega
      omega
    · simp only [hstop, ↓reduceIte]
      have := checkSum_shrinkLoop extra t fuel (shrinkPass extra t k cs).1
        (shrinkPass extra t k cs).2 (by omega) (by omega)
      omega

theorem checkMin_map_shrink (extra : Nat) (t : Dir) (k : Nat) (cs : List Cell)
    (ih : ∀ c ∈ cs, k ≤ check extra t c → check extra t (shrink extra t k c) + k = check extra t c)
    (hk : k ≤ checkMin extra t cs) :
    checkMin extra t (cs.map (shrink extra t k)) + k = checkMin extra t cs := by
  induction cs with
  | nil =>
    simp [checkMin] at hk ⊢
    omega
  | cons a rest ihl =>
    cases rest with
    | nil =>
      rw [checkMin_single] at hk
      simpa [checkMin_single] using ih a (by simp) hk
    | cons b bs =>
      rw [checkMin_cons] at hk
      have ha := ih a (by simp) (by omega)
      have hr := ihl (fun x hx => ih x (by simp [hx])) (by omega)
      simp only [List.map_cons, checkMin_cons] at hr ⊢
      omega

theorem check_shrink (extra : Nat) (t : Dir) (k : Nat) (c : Cell) :
    k ≤ check extra t c → check extra t (shrink extra t k c) + k = check extra t c := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro hk
    cases t <;> simp [shrink, Cell.resz, check, leafMin, pick] at hk ⊢ <;> omega
  | hn d sx sy cs ih =>
    intro hk
    rw [shrink, check_resz_node]
    by_cases hdt : d = t
    · subst hdt
      simp only [check, ↓reduceIte] at hk ⊢
      exact checkSum_shrinkLoop extra d k k cs (Nat.le_refl k) hk
    · simp only [check, hdt, ↓reduceIte, shrinkEach_eq] at hk ⊢
      exact checkMin_map_shrink extra t k cs ih hk

theorem shrink_zero (extra : Nat) (t : Dir) (c : Cell) : shrink extra t 0 c = c := by
  induction c using Cell.induct with
  | hp id sx sy => cases t <;> simp [shrink, Cell.resz]
  | hn d sx sy cs ih =>
    rw [shrink]
    by_cases hdt : d = t
    · subst hdt
      simp only [↓reduceIte, shrinkLoop]
      cases d <;> simp [Cell.resz]
    · simp only [hdt, ↓reduceIte, shrinkEach_eq]
      have hmap : cs.map (shrink extra t 0) = cs := by
        clear hdt sx sy
        induction cs with
        | nil => rfl
        | cons x xs ihx => simp [ih x (by simp), ihx (fun y hy => ih y (by simp [hy]))]
      rw [hmap]
      cases t <;> simp [Cell.resz]

theorem length_shrinkFirst (extra : Nat) (t : Dir) (cs : List Cell) :
    (shrinkFirst extra t cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hc : 0 < check extra t x <;> simp [shrinkFirst, hc, ih]

theorem length_shrinkPass (extra : Nat) (t : Dir) (cs : List Cell) (k : Nat) :
    (shrinkPass extra t k cs).2.length = cs.length := by
  induction cs generalizing k with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      by_cases hc : 0 < check extra t a <;> simp [shrinkPass, hc, ih]

theorem check_grow1_flip (extra : Nat) (t : Dir) (c : Cell) :
    check extra t.flip (grow1 t c) = check extra t.flip c := by
  induction c using Cell.induct with
  | hp id sx sy =>
    cases t <;> simp [grow1, Cell.resz, check, Dir.flip, pick]
  | hn d sx sy cs ih =>
    rw [grow1, check_resz_node]
    by_cases hdt : d = t
    · subst hdt
      simp only [↓reduceIte, check, Dir.ne_flip]
      cases cs with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => simp [growFirst, checkMin_single, ih a (by simp)]
        | cons b bs => simp [growFirst, checkMin_cons, ih a (by simp)]
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      have hflip : d.flip.flip = d := by cases d <;> rfl
      simp only [hdt, ↓reduceIte, growAll_eq, check, hflip]
      clear hdt hflip
      induction cs with
      | nil => rfl
      | cons a rest ihl =>
        simp only [List.map_cons, checkSum]
        have ha := ih a (by simp)
        have hfl : d.flip.flip = d := by cases d <;> rfl
        rw [hfl] at ha
        rw [ha, ihl (fun x hx => ih x (by simp [hx]))]

theorem check_shrink1_flip (extra : Nat) (t : Dir) (c : Cell) :
    check extra t.flip (shrink1 extra t c) = check extra t.flip c := by
  induction c using Cell.induct with
  | hp id sx sy =>
    cases t <;> simp [shrink1, Cell.resz, check, Dir.flip, pick]
  | hn d sx sy cs ih =>
    rw [shrink1, check_resz_node]
    by_cases hdt : d = t
    · subst hdt
      simp only [↓reduceIte, check, Dir.ne_flip]
      clear sx sy
      induction cs with
      | nil => rfl
      | cons a rest ihl =>
        have ha := ih a (by simp)
        cases rest with
        | nil =>
          by_cases hc : 0 < check extra d a <;>
            simp [shrinkFirst, hc, checkMin_single, ha]
        | cons b bs =>
          have hr := ihl (fun x hx => ih x (by simp [hx]))
          by_cases hc : 0 < check extra d a
          · simp [shrinkFirst, hc, checkMin_cons, ha]
          · have hstep : shrinkFirst extra d (a :: b :: bs) = a :: shrinkFirst extra d (b :: bs) := by
              rw [shrinkFirst]
              simp [hc]
            rw [hstep]
            cases hsf : shrinkFirst extra d (b :: bs) with
            | nil =>
              have hlen := length_shrinkFirst extra d (b :: bs)
              simp [hsf] at hlen
            | cons b' bs' =>
              rw [hsf] at hr
              rw [checkMin_cons, checkMin_cons, hr]
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      have hflip : d.flip.flip = d := by cases d <;> rfl
      simp only [hdt, ↓reduceIte, shrinkAll_eq, check, hflip]
      clear hdt hflip
      induction cs with
      | nil => rfl
      | cons a rest ihl =>
        simp only [List.map_cons, checkSum]
        have ha := ih a (by simp)
        have hfl : d.flip.flip = d := by cases d <;> rfl
        rw [hfl] at ha
        rw [ha, ihl (fun x hx => ih x (by simp [hx]))]

theorem checkMin_growPass_flip (extra : Nat) (t : Dir) (cs : List Cell) (k : Nat) :
    checkMin extra t.flip (growPass t k cs).2 = checkMin extra t.flip cs := by
  induction cs generalizing k with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [growPass]
      cases rest with
      | nil => cases k <;> simp [growPass, checkMin_single, check_grow1_flip]
      | cons b bs =>
        have hne : (growPass t k (b :: bs)).2 ≠ [] := by
          cases k <;> simp [growPass]
        cases hp : (growPass t k (b :: bs)).2 with
        | nil => exact absurd hp hne
        | cons b' bs' =>
          have hr := ih k
          rw [hp] at hr
          simp [checkMin_cons, check_grow1_flip, hr]

theorem checkMin_growLoop_flip (extra : Nat) (t : Dir) :
    ∀ (fuel k : Nat) (cs : List Cell),
      checkMin extra t.flip (growLoop t fuel k cs) = checkMin extra t.flip cs
  | 0, _, _ => rfl
  | fuel + 1, k, cs => by
    simp only [growLoop]
    split
    · exact checkMin_growPass_flip extra t cs k
    · rw [checkMin_growLoop_flip extra t fuel _ _, checkMin_growPass_flip]

theorem check_grow_flip (extra : Nat) (t : Dir) (k : Nat) (c : Cell) :
    check extra t.flip (grow t k c) = check extra t.flip c := by
  induction c using Cell.induct with
  | hp id sx sy =>
    cases t <;> simp [grow, Cell.resz, check, Dir.flip, pick]
  | hn d sx sy cs ih =>
    rw [grow, check_resz_node]
    by_cases hdt : d = t
    · subst hdt
      simp only [↓reduceIte, check, Dir.ne_flip]
      exact checkMin_growLoop_flip extra d k k cs
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      have hflip : d.flip.flip = d := by cases d <;> rfl
      simp only [hdt, ↓reduceIte, growEach_eq, check, hflip]
      clear hdt hflip
      induction cs with
      | nil => rfl
      | cons a rest ihl =>
        simp only [List.map_cons, checkSum]
        have ha := ih a (by simp)
        have hfl : d.flip.flip = d := by cases d <;> rfl
        rw [hfl] at ha
        rw [ha, ihl (fun x hx => ih x (by simp [hx]))]

theorem checkMin_shrinkPass_flip (extra : Nat) (t : Dir) (cs : List Cell) (k : Nat) :
    checkMin extra t.flip (shrinkPass extra t k cs).2 = checkMin extra t.flip cs := by
  induction cs generalizing k with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      by_cases hc : 0 < check extra t a
      · simp only [shrinkPass, hc, ↓reduceIte]
        cases rest with
        | nil => cases k <;> simp [shrinkPass, checkMin_single, check_shrink1_flip]
        | cons b bs =>
          have hlen := length_shrinkPass extra t (b :: bs) k
          cases hp : (shrinkPass extra t k (b :: bs)).2 with
          | nil => simp [hp] at hlen
          | cons b' bs' =>
            have hr := ih k
            rw [hp] at hr
            simp [checkMin_cons, check_shrink1_flip, hr]
      · simp only [shrinkPass, hc, ↓reduceIte]
        cases rest with
        | nil => simp [shrinkPass, checkMin_single]
        | cons b bs =>
          have hlen := length_shrinkPass extra t (b :: bs) (k + 1)
          cases hp : (shrinkPass extra t (k + 1) (b :: bs)).2 with
          | nil => simp [hp] at hlen
          | cons b' bs' =>
            have hr := ih (k + 1)
            rw [hp] at hr
            simp [checkMin_cons, hr]

theorem checkMin_shrinkLoop_flip (extra : Nat) (t : Dir) :
    ∀ (fuel k : Nat) (cs : List Cell),
      checkMin extra t.flip (shrinkLoop extra t fuel k cs) = checkMin extra t.flip cs
  | 0, _, _ => rfl
  | fuel + 1, k, cs => by
    simp only [shrinkLoop]
    split
    · exact checkMin_shrinkPass_flip extra t cs k
    · rw [checkMin_shrinkLoop_flip extra t fuel _ _, checkMin_shrinkPass_flip]

theorem check_shrink_flip (extra : Nat) (t : Dir) (k : Nat) (c : Cell) :
    check extra t.flip (shrink extra t k c) = check extra t.flip c := by
  induction c using Cell.induct with
  | hp id sx sy =>
    cases t <;> simp [shrink, Cell.resz, check, Dir.flip, pick]
  | hn d sx sy cs ih =>
    rw [shrink, check_resz_node]
    by_cases hdt : d = t
    · subst hdt
      simp only [↓reduceIte, check, Dir.ne_flip]
      exact checkMin_shrinkLoop_flip extra d k k cs
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      have hflip : d.flip.flip = d := by cases d <;> rfl
      simp only [hdt, ↓reduceIte, shrinkEach_eq, check, hflip]
      clear hdt hflip
      induction cs with
      | nil => rfl
      | cons a rest ihl =>
        simp only [List.map_cons, checkSum]
        have ha := ih a (by simp)
        have hfl : d.flip.flip = d := by cases d <;> rfl
        rw [hfl] at ha
        rw [ha, ihl (fun x hx => ih x (by simp [hx]))]

theorem check_fitAxis_flip (extra : Nat) (t : Dir) (size : Nat) (c : Cell) :
    check extra t.flip (fitAxis extra t size c) = check extra t.flip c := by
  unfold fitAxis
  split
  · exact check_grow_flip extra t _ c
  · exact check_shrink_flip extra t _ c

theorem sz_fitAxis_same (extra : Nat) (t : Dir) (size : Nat) (c : Cell) :
    (fitAxis extra t size c).sz t = max size (c.sz t - check extra t c) := by
  unfold fitAxis
  split <;> simp <;> omega

theorem sz_fitAxis_flip (extra : Nat) (t : Dir) (size : Nat) (c : Cell) :
    (fitAxis extra t size c).sz t.flip = c.sz t.flip := by
  unfold fitAxis
  split <;> simp

theorem sz_resizeWindow (extra sx sy : Nat) (c : Cell) :
    (resizeWindow extra sx sy c).sx = max sx (c.sx - check extra .lr c) ∧
    (resizeWindow extra sx sy c).sy = max sy (c.sy - check 0 .tb c) := by
  unfold resizeWindow
  have hx : (fitAxis extra .tb sy (fitAxis extra .lr sx c)).sz .lr =
      max sx (c.sz .lr - check extra .lr c) := by
    have hflip := sz_fitAxis_flip extra .tb sy (fitAxis extra .lr sx c)
    simp only [Dir.flip] at hflip
    rw [hflip, sz_fitAxis_same]
  have hy : (fitAxis extra .tb sy (fitAxis extra .lr sx c)).sz .tb =
      max sy (c.sz .tb - check 0 .tb c) := by
    have hs := sz_fitAxis_flip extra .lr sx c
    have hc := check_fitAxis_flip extra .lr sx c
    simp only [Dir.flip] at hs hc
    rw [sz_fitAxis_same, hs, hc, check_tb extra]
  exact ⟨hx, hy⟩

theorem fitAxis_fixed {extra : Nat} {t : Dir} {size : Nat} {c : Cell}
    (h : c.sz t = size ∨ (size < c.sz t ∧ check extra t c = 0)) :
    fitAxis extra t size c = c := by
  unfold fitAxis
  rcases h with heq | ⟨hlt, hchk⟩
  · simp [heq, grow_zero]
  · have hnot : ¬ c.sz t ≤ size := by omega
    simp [hnot, hchk, shrink_zero]

theorem fitAxis_post (extra : Nat) (t : Dir) (size : Nat) (c : Cell) :
    let c' := fitAxis extra t size c
    c'.sz t = size ∨ (size < c'.sz t ∧ check extra t c' = 0) := by
  unfold fitAxis
  by_cases hle : c.sz t ≤ size
  · simp only [hle, ↓reduceIte]
    left
    simp
    omega
  · simp only [hle, ↓reduceIte]
    by_cases hroom : c.sz t - size ≤ check extra t c
    · left
      have hmin : min (c.sz t - size) (check extra t c) = c.sz t - size := Nat.min_eq_left hroom
      simp [hmin]
      omega
    · right
      have hmin : min (c.sz t - size) (check extra t c) = check extra t c := Nat.min_eq_right (by omega)
      have hchk := check_shrink extra t (check extra t c) c (Nat.le_refl _)
      simp only [hmin, sz_shrink, ↓reduceIte]
      omega

theorem fitAxis_idempotent (extra : Nat) (t : Dir) (size : Nat) (c : Cell) :
    fitAxis extra t size (fitAxis extra t size c) = fitAxis extra t size c :=
  fitAxis_fixed (fitAxis_post extra t size c)

theorem resizeWindow_idempotent (extra sx sy : Nat) (c : Cell) :
    resizeWindow extra sx sy (resizeWindow extra sx sy c) = resizeWindow extra sx sy c := by
  unfold resizeWindow
  let c₁ := fitAxis extra .lr sx c
  let c₂ := fitAxis extra .tb sy c₁
  have h1 : c₁.sz .lr = sx ∨ (sx < c₁.sz .lr ∧ check extra .lr c₁ = 0) := fitAxis_post extra .lr sx c
  have hsz : c₂.sz .lr = c₁.sz .lr := by
    have := sz_fitAxis_flip extra .tb sy c₁
    simpa [Dir.flip] using this
  have hchk : check extra .lr c₂ = check extra .lr c₁ := by
    have := check_fitAxis_flip extra .tb sy c₁
    simpa [Dir.flip] using this
  have hfix : fitAxis extra .lr sx c₂ = c₂ := fitAxis_fixed (by rwa [hsz, hchk])
  rw [hfix]
  exact fitAxis_idempotent extra .tb sy c₁

end Tmuxspec
