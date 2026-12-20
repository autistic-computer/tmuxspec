import Tmuxspec.Layout.AdjustWf

namespace Tmuxspec

open Cell

variable {extra : Nat}

theorem clampSplit_spec {ss : Nat} (s2 : Nat) (h : 3 ≤ ss) :
    1 ≤ clampSplit ss s2 ∧ clampSplit ss s2 + 2 ≤ ss := by
  unfold clampSplit
  split
  · omega
  · split <;> omega

theorem splitSizes_eq {ss : Nat} (size : Option Nat) (before : Bool) (h : 3 ≤ ss) :
    ∃ s2, 1 ≤ s2 ∧ s2 + 2 ≤ ss ∧ splitSizes ss size before = (ss - 1 - s2, s2) := by
  unfold splitSizes
  cases size with
  | none => exact ⟨_, (clampSplit_spec _ h).1, (clampSplit_spec _ h).2, rfl⟩
  | some n =>
    cases before with
    | false => exact ⟨_, (clampSplit_spec _ h).1, (clampSplit_spec _ h).2, rfl⟩
    | true =>
      by_cases hn : ss < n + 1
      · exact ⟨ss - 2, by omega, by omega, by simp [hn]⟩
      · exact ⟨clampSplit ss (ss - n - 1), (clampSplit_spec _ h).1, (clampSplit_spec _ h).2,
          by simp [hn]⟩

theorem splitLeaf_spec {new : Nat} {t : Dir} {before : Bool} {size : Option Size} {c a b : Cell}
    (hc : WF c) (h : splitLeaf new t before size c = some (a, b)) :
    WF a ∧ WF b ∧ a.sz t.flip = c.sz t.flip ∧ b.sz t.flip = c.sz t.flip ∧
      a.sz t + b.sz t + 1 = c.sz t := by
  cases c with
  | node d sx sy cs => simp [splitLeaf] at h
  | pane id sx sy =>
    rw [wf_pane_iff] at hc
    simp only [splitLeaf] at h
    split at h
    · simp at h
    · rename_i hss
      obtain ⟨s2, h1, h2, heq⟩ :=
        splitSizes_eq (size.map (Size.resolve (pick t sx sy))) before
          (by omega : 3 ≤ pick t sx sy)
      rw [heq] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases t <;> simp [resz, wf_pane_iff, sz, Cell.sx, Cell.sy, pick, Dir.flip] at h1 h2 ⊢ <;>
        omega

theorem splitList_spec {new target : Nat} {t : Dir} {before : Bool} {size : Option Size}
    (d : Dir) (X : Nat) (cs : List Cell)
    (ih : ∀ c ∈ cs, WF c → ∀ c', split new target t before size c = some c' →
      WF c' ∧ ∀ u, c'.sz u = c.sz u)
    (hall : ∀ c ∈ cs, WF c ∧ c.sz d.flip = X) :
    ∀ cs', splitList new target t before size d cs = some cs' →
      cs.length ≤ cs'.length ∧ (∀ c ∈ cs', WF c ∧ c.sz d.flip = X) ∧ span d cs' = span d cs := by
  induction cs with
  | nil =>
    intro cs' h
    simp [splitList] at h
  | cons c cs ihl =>
    intro cs' h
    have hc := hall c (by simp)
    rw [splitList] at h
    split at h
    · rename_i hcond
      obtain ⟨hdt, _⟩ := hcond
      subst hdt
      cases hleaf : splitLeaf new d before size c with
      | none => simp [hleaf] at h
      | some p =>
        obtain ⟨a, b⟩ := p
        simp only [hleaf, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨wa, wb, fa, fb, hsum⟩ := splitLeaf_spec hc.1 hleaf
        refine ⟨by simp, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact ⟨wa, by rw [fa]; exact hc.2⟩
          · exact ⟨wb, by rw [fb]; exact hc.2⟩
          · exact hall x (by simp [hx])
        · simp
          omega
    · cases hs : split new target t before size c with
      | some c' =>
        simp only [hs, Option.some.injEq] at h
        subst h
        obtain ⟨wc, hsz⟩ := ih c (by simp) hc.1 c' hs
        refine ⟨by simp, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨wc, by rw [hsz]; exact hc.2⟩
          · exact hall x (by simp [hx])
        · simp [hsz]
      | none =>
        simp only [hs] at h
        cases hrest : splitList new target t before size d cs with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨g1, g2, g3⟩ :=
            ihl (fun x hx => ih x (by simp [hx])) (fun x hx => hall x (by simp [hx])) rest hrest
          refine ⟨by simp; omega, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hc
            · exact g2 x hx
          · simp [g3]

theorem split_spec {new target : Nat} {t : Dir} {before : Bool} {size : Option Size} (c : Cell) :
    WF c → ∀ c', split new target t before size c = some c' →
      WF c' ∧ ∀ u, c'.sz u = c.sz u := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro hc c' h
    rw [split] at h
    split at h
    · cases hleaf : splitLeaf new t before size (pane id sx sy) with
      | none => simp [hleaf] at h
      | some p =>
        obtain ⟨a, b⟩ := p
        simp only [hleaf, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨wa, wb, fa, fb, hsum⟩ := splitLeaf_spec hc hleaf
        refine ⟨?_, fun u => rfl⟩
        rw [wf_node_iff]
        refine ⟨by simp, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨wa, fa⟩
          · exact ⟨wb, fb⟩
        · rw [sz_pane] at hsum
          simp
          omega
    · simp at h
  | hn d sx sy cs ih =>
    intro hc c' h
    rw [wf_node_iff] at hc
    obtain ⟨hlen, hfit, hspan⟩ := hc
    rw [split] at h
    cases hl : splitList new target t before size d cs with
    | none => simp [hl] at h
    | some cs' =>
      simp only [hl, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨g1, g2, g3⟩ := splitList_spec d (pick d.flip sx sy) cs ih hfit cs' hl
      refine ⟨?_, fun u => rfl⟩
      rw [wf_node_iff]
      exact ⟨by omega, g2, by omega⟩

theorem killChild_spec {target : Nat} (d : Dir) (X : Nat) :
    ∀ (cs : List Cell), (∀ c ∈ cs, WF c ∧ c.sz d.flip = X) →
      ∀ cs', killChild target d cs = some cs' →
        cs'.length + 1 = cs.length ∧ (∀ c ∈ cs', WF c ∧ c.sz d.flip = X) ∧
          span d cs' = span d cs
  | [], _, _, h => by simp [killChild] at h
  | [_], _, _, h => by simp [killChild] at h
  | a :: b :: rest, hall, cs', h => by
    have ha := hall a (by simp)
    have hb := hall b (by simp)
    rw [killChild] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨wf_grow d _ b hb.1, by simpa using hb.2⟩
        · exact hall x (by simp [hx])
      · simp
        omega
    · split at h
      · rename_i hcond
        obtain ⟨hrest, _⟩ := hcond
        subst hrest
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨by simp, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx
          exact ⟨wf_grow d _ a ha.1, by simpa using ha.2⟩
        · simp
          omega
      · cases hk : killChild target d (b :: rest) with
        | none => simp [hk] at h
        | some r =>
          simp only [hk, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨g1, g2, g3⟩ :=
            killChild_spec d X (b :: rest) (fun x hx => hall x (by simp [hx])) r hk
          refine ⟨by simp at g1 ⊢; omega, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ha
            · exact g2 x hx
          · simp at g3 ⊢
            omega

theorem collapse_spec {d : Dir} {sx sy : Nat} :
    ∀ (cs : List Cell), 1 ≤ cs.length →
      (∀ c ∈ cs, WF c ∧ c.sz d.flip = pick d.flip sx sy) → span d cs = pick d sx sy + 1 →
      WF (collapse d sx sy cs) ∧ ∀ u, (collapse d sx sy cs).sz u = pick u sx sy
  | [], h, _, _ => by simp at h
  | [c], _, hfit, hspan => by
    have hc := hfit c (by simp)
    simp at hspan
    refine ⟨by simpa [collapse] using hc.1, ?_⟩
    intro u
    simp only [collapse]
    by_cases hu : u = d
    · subst hu
      exact hspan
    · have hu' : u = d.flip := by cases u <;> cases d <;> simp_all [Dir.flip]
      subst hu'
      exact hc.2
  | a :: b :: rest, _, hfit, hspan => by
    simp only [collapse]
    exact ⟨wf_node_iff.mpr ⟨by simp, hfit, hspan⟩, fun u => rfl⟩

theorem killList_spec {target : Nat} (d : Dir) (X : Nat) (cs : List Cell)
    (ih : ∀ c ∈ cs, WF c → ∀ c', kill target c = some c' → WF c' ∧ ∀ u, c'.sz u = c.sz u)
    (hall : ∀ c ∈ cs, WF c ∧ c.sz d.flip = X) :
    ∀ cs', killList target cs = some cs' →
      cs'.length = cs.length ∧ (∀ c ∈ cs', WF c ∧ c.sz d.flip = X) ∧ span d cs' = span d cs := by
  induction cs with
  | nil =>
    intro cs' h
    simp [killList] at h
  | cons c cs ihl =>
    intro cs' h
    have hc := hall c (by simp)
    rw [killList] at h
    cases hk : kill target c with
    | some c' =>
      simp only [hk, Option.some.injEq] at h
      subst h
      obtain ⟨wc, hsz⟩ := ih c (by simp) hc.1 c' hk
      refine ⟨by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨wc, by rw [hsz]; exact hc.2⟩
        · exact hall x (by simp [hx])
      · simp [hsz]
    | none =>
      simp only [hk] at h
      cases hrest : killList target cs with
      | none => simp [hrest] at h
      | some rest =>
        simp only [hrest, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨g1, g2, g3⟩ :=
          ihl (fun x hx => ih x (by simp [hx])) (fun x hx => hall x (by simp [hx])) rest hrest
        refine ⟨by simp [g1], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hc
          · exact g2 x hx
        · simp [g3]

theorem kill_spec {target : Nat} (c : Cell) :
    WF c → ∀ c', kill target c = some c' → WF c' ∧ ∀ u, c'.sz u = c.sz u := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro _ c' h
    simp [kill] at h
  | hn d sx sy cs ih =>
    intro hc c' h
    rw [wf_node_iff] at hc
    obtain ⟨hlen, hfit, hspan⟩ := hc
    rw [kill] at h
    cases hk : killChild target d cs with
    | some cs' =>
      simp only [hk, Option.some.injEq] at h
      subst h
      obtain ⟨g1, g2, g3⟩ := killChild_spec d (pick d.flip sx sy) cs hfit cs' hk
      exact collapse_spec cs' (by omega) g2 (by omega)
    | none =>
      simp only [hk] at h
      cases hl : killList target cs with
      | none => simp [hl] at h
      | some cs' =>
        simp only [hl, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨g1, g2, g3⟩ := killList_spec d (pick d.flip sx sy) cs ih hfit cs' hl
        refine ⟨?_, fun u => rfl⟩
        rw [wf_node_iff]
        exact ⟨by omega, g2, by omega⟩

theorem roomAt_pos {t : Dir} {cs : List Cell} {j : Nat} (h : 0 < roomAt extra t cs j) :
    ∃ b, cs[j]? = some b ∧ roomAt extra t cs j = check extra t b := by
  unfold roomAt at h ⊢
  cases hj : cs[j]? with
  | none => simp [hj] at h
  | some b => exact ⟨b, rfl, rfl⟩

theorem findDown_spec {t : Dir} {cs : List Cell} :
    ∀ (hi j : Nat), findDown extra t cs hi = some j → j ≤ hi ∧ 0 < roomAt extra t cs j
  | 0, j, h => by
    rw [findDown] at h
    split at h
    · rename_i hroom
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, hroom⟩
    · simp at h
  | hi + 1, j, h => by
    rw [findDown] at h
    split at h
    · rename_i hroom
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, hroom⟩
    · have := findDown_spec hi j h
      exact ⟨by omega, this.2⟩

theorem findUp_spec {t : Dir} {cs : List Cell} :
    ∀ (n lo j : Nat), findUp extra t cs n lo = some j → lo ≤ j ∧ 0 < roomAt extra t cs j
  | 0, _, _, h => by simp [findUp] at h
  | n + 1, lo, j, h => by
    rw [findUp] at h
    split at h
    · rename_i hroom
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, hroom⟩
    · have := findUp_spec n (lo + 1) j h
      exact ⟨by omega, this.2⟩

theorem findRemove_spec {t : Dir} {cs : List Cell} {i j : Nat} (h : findRemove extra t i cs = some j) :
    j ≠ i ∧ 0 < roomAt extra t cs j := by
  unfold findRemove at h
  cases hu : findUp extra t cs (cs.length - (i + 1)) (i + 1) with
  | some j' =>
    simp only [hu, Option.some.injEq] at h
    subst h
    have := findUp_spec _ _ _ hu
    exact ⟨by omega, this.2⟩
  | none =>
    simp only [hu] at h
    cases i with
    | zero => simp at h
    | succ i' =>
      have := findDown_spec _ _ h
      exact ⟨by omega, this.2⟩

theorem transfer_spec {t : Dir} {X s i j : Nat} {cs : List Cell} {a b : Cell}
    (hall : ∀ c ∈ cs, WF c ∧ c.sz t.flip = X) (hij : i ≠ j) (hi : cs[i]? = some a)
    (hj : cs[j]? = some b) (hs : s ≤ check extra t b) :
    (transfer extra t s i j cs).length = cs.length ∧
      (∀ c ∈ transfer extra t s i j cs, WF c ∧ c.sz t.flip = X) ∧
      span t (transfer extra t s i j cs) = span t cs := by
  unfold transfer
  have ha : WF a ∧ a.sz t.flip = X := hall a (List.mem_of_getElem? hi)
  have hb : WF b ∧ b.sz t.flip = X := hall b (List.mem_of_getElem? hj)
  have h1 : ∀ c ∈ modAt (grow t s) i cs, WF c ∧ c.sz t.flip = X :=
    forall_modAt (grow t s) hall (fun c hc => by
      obtain rfl := Option.some.inj (hi.symm.trans hc)
      exact ⟨wf_grow t s a ha.1, by simpa using ha.2⟩)
  have hj' : (modAt (grow t s) i cs)[j]? = some b := by
    rw [getElem?_modAt_ne _ hij]
    exact hj
  have h2 : ∀ c ∈ modAt (shrink extra t s) j (modAt (grow t s) i cs), WF c ∧ c.sz t.flip = X :=
    forall_modAt (shrink extra t s) h1 (fun c hc => by
      obtain rfl := Option.some.inj (hj'.symm.trans hc)
      exact ⟨wf_shrink t s b hb.1 hs, by simpa using hb.2⟩)
  have s1 := span_modAt t (grow t s) hi
  have s2 := span_modAt t (shrink extra t s) hj'
  have hpos := wf_sz_pos _ (wf_shrink t s b hb.1 hs) t
  simp at s1 s2 hpos
  exact ⟨by simp, h2, by omega⟩

theorem growStep_spec {t : Dir} {X i needed : Nat} {cs : List Cell}
    (hall : ∀ c ∈ cs, WF c ∧ c.sz t.flip = X) (hi : i < cs.length) :
    (growStep extra t i needed cs).2.length = cs.length ∧
      (∀ c ∈ (growStep extra t i needed cs).2, WF c ∧ c.sz t.flip = X) ∧
      span t (growStep extra t i needed cs).2 = span t cs := by
  unfold growStep
  cases hf : findRemove extra t i cs with
  | none => exact ⟨rfl, hall, rfl⟩
  | some j =>
    obtain ⟨hne, hroom⟩ := findRemove_spec hf
    obtain ⟨b, hb, hrb⟩ := roomAt_pos hroom
    exact transfer_spec hall (Ne.symm hne) (List.getElem?_eq_getElem hi) hb
      (by rw [hrb]; exact Nat.min_le_left _ _)

theorem shrinkStep_spec {t : Dir} {X i needed : Nat} {cs : List Cell}
    (hall : ∀ c ∈ cs, WF c ∧ c.sz t.flip = X) :
    (shrinkStep extra t i needed cs).2.length = cs.length ∧
      (∀ c ∈ (shrinkStep extra t i needed cs).2, WF c ∧ c.sz t.flip = X) ∧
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
      exact transfer_spec hall (by omega) (List.getElem?_eq_getElem hlt) hb
        (by rw [hrb]; exact Nat.min_le_left _ _)
    · exact ⟨rfl, hall, rfl⟩

theorem resizeStep_spec {t : Dir} {X i needed : Nat} {cs : List Cell} (up : Bool)
    (hall : ∀ c ∈ cs, WF c ∧ c.sz t.flip = X) (hi : i < cs.length) :
    (resizeStep extra t up i needed cs).2.length = cs.length ∧
      (∀ c ∈ (resizeStep extra t up i needed cs).2, WF c ∧ c.sz t.flip = X) ∧
      span t (resizeStep extra t up i needed cs).2 = span t cs := by
  unfold resizeStep
  cases up
  · exact shrinkStep_spec hall
  · exact growStep_spec hall hi

theorem resizeLoop_spec {t : Dir} {X : Nat} (up : Bool) (i : Nat) :
    ∀ (fuel needed : Nat) (cs : List Cell), (∀ c ∈ cs, WF c ∧ c.sz t.flip = X) → i < cs.length →
      (resizeLoop extra t up i fuel needed cs).length = cs.length ∧
        (∀ c ∈ resizeLoop extra t up i fuel needed cs, WF c ∧ c.sz t.flip = X) ∧
        span t (resizeLoop extra t up i fuel needed cs) = span t cs
  | 0, _, cs, hall, _ => ⟨rfl, hall, rfl⟩
  | fuel + 1, needed, cs, hall, hi => by
    obtain ⟨h1, h2, h3⟩ := resizeStep_spec (needed := needed) up hall hi
    simp only [resizeLoop]
    split
    · exact ⟨rfl, hall, rfl⟩
    · split
      · exact ⟨h1, h2, h3⟩
      · obtain ⟨g1, g2, g3⟩ :=
          resizeLoop_spec up i fuel (needed - (resizeStep extra t up i needed cs).1)
            (resizeStep extra t up i needed cs).2 h2 (by omega)
        exact ⟨by omega, g2, by omega⟩

theorem resizeAt_spec {t : Dir} {X i : Nat} {cs : List Cell} (amount : Amount)
    (hall : ∀ c ∈ cs, WF c ∧ c.sz t.flip = X) (hi : i < cs.length) :
    (resizeAt extra t amount i cs).length = cs.length ∧
      (∀ c ∈ resizeAt extra t amount i cs, WF c ∧ c.sz t.flip = X) ∧
      span t (resizeAt extra t amount i cs) = span t cs := by
  unfold resizeAt
  dsimp only
  split
  · exact ⟨rfl, hall, rfl⟩
  · have hi' : (if i + 1 = cs.length then i - 1 else i) < cs.length := by
      split <;> omega
    split
    · exact resizeLoop_spec true _ _ _ cs hall hi'
    · exact resizeLoop_spec false _ _ _ cs hall hi'

theorem resizeList_spec {target : Nat} {t : Dir} {amount : Amount} (d : Dir) (X : Nat)
    (cs : List Cell)
    (ih : ∀ c ∈ cs, WF c → ∀ c', resize extra target t amount c = .done c' →
      WF c' ∧ ∀ u, c'.sz u = c.sz u)
    (hall : ∀ c ∈ cs, WF c ∧ c.sz d.flip = X) :
    (∀ cs', resizeList extra target t amount cs = .done cs' →
      cs'.length = cs.length ∧ (∀ c ∈ cs', WF c ∧ c.sz d.flip = X) ∧ span d cs' = span d cs) ∧
      (∀ i, resizeList extra target t amount cs = .pending i → i < cs.length) := by
  induction cs with
  | nil => simp [resizeList]
  | cons c cs ihl =>
    have hc := hall c (by simp)
    obtain ⟨l1, l2⟩ :=
      ihl (fun x hx => ih x (by simp [hx])) (fun x hx => hall x (by simp [hx]))
    rw [resizeList]
    cases hr : resize extra target t amount c with
    | done c' =>
      obtain ⟨wc, hsz⟩ := ih c (by simp) hc.1 c' hr
      refine ⟨?_, by simp⟩
      intro cs' h
      simp only [FoundList.done.injEq] at h
      subst h
      refine ⟨by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨wc, by rw [hsz]; exact hc.2⟩
        · exact hall x (by simp [hx])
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
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hc
          · exact g2 x hx
        · simp [g3]

theorem resize_spec {target : Nat} {t : Dir} {amount : Amount} (c : Cell) :
    WF c → ∀ c', resize extra target t amount c = .done c' → WF c' ∧ ∀ u, c'.sz u = c.sz u := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro _ c' h
    rw [resize] at h
    split at h <;> simp at h
  | hn d sx sy cs ih =>
    intro hc c' h
    rw [wf_node_iff] at hc
    obtain ⟨hlen, hfit, hspan⟩ := hc
    obtain ⟨l1, l2⟩ := resizeList_spec (target := target) (t := t) (amount := amount) d
      (pick d.flip sx sy) cs ih hfit
    rw [resize] at h
    cases hl : resizeList extra target t amount cs with
    | missing => simp [hl] at h
    | done cs' =>
      simp only [hl, Found.done.injEq] at h
      subst h
      obtain ⟨g1, g2, g3⟩ := l1 cs' hl
      refine ⟨?_, fun u => rfl⟩
      rw [wf_node_iff]
      exact ⟨by omega, g2, by omega⟩
    | pending i =>
      simp only [hl] at h
      split at h
      · rename_i hdt
        subst hdt
        simp only [Found.done.injEq] at h
        subst h
        obtain ⟨g1, g2, g3⟩ := resizeAt_spec amount hfit (l2 i hl)
        refine ⟨?_, fun u => rfl⟩
        rw [wf_node_iff]
        exact ⟨by omega, g2, by omega⟩
      · simp at h

theorem wf_fitAxis (t : Dir) (size : Nat) (c : Cell) : WF c → WF (fitAxis extra t size c) := by
  intro h
  unfold fitAxis
  split
  · exact wf_grow t _ c h
  · exact wf_shrink t _ c h (Nat.min_le_right _ _)

theorem wf_resizeWindow (sx sy : Nat) (c : Cell) : WF c → WF (resizeWindow extra sx sy c) :=
  fun h => wf_fitAxis _ _ _ (wf_fitAxis _ _ _ h)

end Tmuxspec
