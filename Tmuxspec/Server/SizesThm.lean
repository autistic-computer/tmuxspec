import Tmuxspec.Server.Sizes
import Tmuxspec.Server.SizesFloatingThm

namespace Tmuxspec.Server.Sizes

open Clients (Change unchanged ClientsWF)
open Tmuxspec (Cell Dir Layout Rect Shape WF Cmd)
open Tmuxspec.Cell (check)

def windowCandidates (g : Given) (st : State) (w : Window) : List Client :=
  let aggressive := Sessions.optionNumber g st (.window w.id) "aggressive-resize" != 0
  ((relevantSizeClients st w).filter fun (s, _) =>
    !aggressive || (linkAt s s.current).any (·.window == w.id)).map Prod.snd

def windowCaps (g : Given) (st : State) (w : Window) : List (Nat × Nat) :=
  (windowCandidates g st w).filterMap fun c =>
    if c.windowSizeChanged then c.windowSizes.lookup w.id else none

def applyCaps (base : Option (Nat × Nat)) (caps : List (Nat × Nat)) : Option (Nat × Nat) :=
  caps.foldl (fun size cap => some (size.elim cap (minimumSize cap))) base

def ValidWindowSizeMode (g : Given) (st : State) (id : Nat) : Prop :=
  Sessions.optionNumber g st (.window id) "window-size" ∈ ([0, 1, 2, 3] : List Int)

def ValidWindowSizeModes (g : Given) (st : State) (ids : List Nat) : Prop :=
  ∀ id ∈ ids, ∀ w, windowById st id = some w → w.panes ≠ [] → ValidWindowSizeMode g st w.id

def FunctionalPlan (plan : ResizePlan) : Prop :=
  ∀ id s₁ s₂, (id, s₁) ∈ plan → (id, s₂) ∈ plan → s₁ = s₂

def clampedSize (size : Nat × Nat) : Nat × Nat :=
  (max 1 (min 10000 size.1), max 1 (min 10000 size.2))

theorem foldl_caps_eq (cs : List Client) (wid : Nat) (base : Option (Nat × Nat)) :
    cs.foldl (fun size c =>
      if c.windowSizeChanged then
        (c.windowSizes.lookup wid).elim size (fun cap =>
          some (size.elim cap (minimumSize cap)))
      else size) base =
    applyCaps base (cs.filterMap fun c =>
      if c.windowSizeChanged then c.windowSizes.lookup wid else none) := by
  induction cs generalizing base with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    cases hch : c.windowSizeChanged with
    | false => simpa [hch] using ih base
    | true =>
      cases hlu : c.windowSizes.lookup wid with
      | none => simpa [hch, hlu] using ih base
      | some cap => simpa [hch, hlu, applyCaps] using ih (some (base.elim cap (minimumSize cap)))

theorem applyCaps_nil (base : Option (Nat × Nat)) : applyCaps base [] = base := rfl

theorem applyCaps_some (b : Nat × Nat) (caps : List (Nat × Nat)) :
    ∃ res, applyCaps (some b) caps = some res ∧
      res.1 ≤ b.1 ∧ res.2 ≤ b.2 ∧
      (∀ cap ∈ caps, res.1 ≤ cap.1 ∧ res.2 ≤ cap.2) ∧
      (res.1 = b.1 ∨ ∃ cap ∈ caps, res.1 = cap.1) ∧
      (res.2 = b.2 ∨ ∃ cap ∈ caps, res.2 = cap.2) := by
  induction caps generalizing b with
  | nil => exact ⟨b, rfl, Nat.le_refl _, Nat.le_refl _, by simp, Or.inl rfl, Or.inl rfl⟩
  | cons cap rest ih =>
    obtain ⟨res, heq, hb1, hb2, hall, h1, h2⟩ := ih (minimumSize cap b)
    refine ⟨res, by simpa [applyCaps] using heq, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.le_trans hb1 (Nat.min_le_right _ _)
    · exact Nat.le_trans hb2 (Nat.min_le_right _ _)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨Nat.le_trans hb1 (Nat.min_le_left _ _), Nat.le_trans hb2 (Nat.min_le_left _ _)⟩
      · exact hall x hx
    · rcases h1 with h1 | ⟨x, hx, hxeq⟩
      · simp only [minimumSize] at h1
        by_cases hle : cap.1 ≤ b.1
        · right; exact ⟨cap, by simp, by rw [h1, Nat.min_eq_left hle]⟩
        · left; rw [h1, Nat.min_eq_right (Nat.le_of_not_ge hle)]
      · right; exact ⟨x, by simp [hx], hxeq⟩
    · rcases h2 with h2 | ⟨x, hx, hxeq⟩
      · simp only [minimumSize] at h2
        by_cases hle : cap.2 ≤ b.2
        · right; exact ⟨cap, by simp, by rw [h2, Nat.min_eq_left hle]⟩
        · left; rw [h2, Nat.min_eq_right (Nat.le_of_not_ge hle)]
      · right; exact ⟨x, by simp [hx], hxeq⟩

theorem applyCaps_none_cons (cap : Nat × Nat) (rest : List (Nat × Nat)) :
    ∃ res, applyCaps none (cap :: rest) = some res ∧
      (∀ c ∈ cap :: rest, res.1 ≤ c.1 ∧ res.2 ≤ c.2) ∧
      (∃ c ∈ cap :: rest, res.1 = c.1) ∧
      (∃ c ∈ cap :: rest, res.2 = c.2) := by
  obtain ⟨res, heq, hb1, hb2, hall, h1, h2⟩ := applyCaps_some cap rest
  refine ⟨res, by simpa [applyCaps] using heq, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hb1, hb2⟩
    · exact hall c hc
  · rcases h1 with h1 | ⟨c, hc, hceq⟩
    · exact ⟨cap, by simp, h1⟩
    · exact ⟨c, by simp [hc], hceq⟩
  · rcases h2 with h2 | ⟨c, hc, hceq⟩
    · exact ⟨cap, by simp, h2⟩
    · exact ⟨c, by simp [hc], hceq⟩

theorem applyCaps_of_mem {base : Option (Nat × Nat)} {caps : List (Nat × Nat)} {cap : Nat × Nat}
    (hmem : cap ∈ caps) :
    ∃ res, applyCaps base caps = some res ∧ res.1 ≤ cap.1 ∧ res.2 ≤ cap.2 := by
  cases base with
  | some b =>
    obtain ⟨res, heq, _, _, hall, _, _⟩ := applyCaps_some b caps
    exact ⟨res, heq, (hall cap hmem).1, (hall cap hmem).2⟩
  | none =>
    cases caps with
    | nil => cases hmem
    | cons first rest =>
      obtain ⟨res, heq, hall, _, _⟩ := applyCaps_none_cons first rest
      exact ⟨res, heq, (hall cap hmem).1, (hall cap hmem).2⟩

theorem applyCaps_some_idempotent_of_le {b : Nat × Nat} {caps : List (Nat × Nat)}
    (hle : ∀ cap ∈ caps, b.1 ≤ cap.1 ∧ b.2 ≤ cap.2) :
    applyCaps (some b) caps = some b := by
  obtain ⟨res, heq, hb1, hb2, _, h1, h2⟩ := applyCaps_some b caps
  have hx : res.1 = b.1 := by
    rcases h1 with h1 | ⟨c, hc, hceq⟩
    · exact h1
    · have := (hle c hc).1; omega
  have hy : res.2 = b.2 := by
    rcases h2 with h2 | ⟨c, hc, hceq⟩
    · exact h2
    · have := (hle c hc).2; omega
  cases res
  simp only at hx hy
  subst hx; subst hy
  exact heq

theorem combineSizes_nil (mode : Int) : Sessions.combineSizes mode [] = none := rfl

theorem combineSizes_singleton (mode : Int) (d : Nat × Nat) :
    Sessions.combineSizes mode [d] = some d := rfl

theorem foldl_compareSize_max (init : Nat × Nat) (xs : List (Nat × Nat)) :
    let res := xs.foldl (Sessions.compareSize true) init
    init.1 ≤ res.1 ∧ init.2 ≤ res.2 ∧
    (∀ d ∈ xs, d.1 ≤ res.1 ∧ d.2 ≤ res.2) ∧
    (res.1 = init.1 ∨ ∃ d ∈ xs, res.1 = d.1) ∧
    (res.2 = init.2 ∨ ∃ d ∈ xs, res.2 = d.2) := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, by simp, Or.inl rfl, Or.inl rfl⟩
  | cons a rest ih =>
    obtain ⟨h1, h2, hall, hx, hy⟩ := ih (Sessions.compareSize true init a)
    simp only [List.foldl_cons, Sessions.compareSize, ↓reduceIte] at h1 h2 hall hx hy ⊢
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, Nat.le_trans (Nat.le_max_left _ _) h2, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨Nat.le_trans (Nat.le_max_right _ _) h1, Nat.le_trans (Nat.le_max_right _ _) h2⟩
      · exact hall d hd
    · rcases hx with hx | ⟨d, hd, hdeq⟩
      · by_cases hle : init.1 ≤ a.1
        · right; exact ⟨a, by simp, by rw [hx, Nat.max_eq_right hle]⟩
        · left; rw [hx, Nat.max_eq_left (Nat.le_of_not_ge hle)]
      · right; exact ⟨d, by simp [hd], hdeq⟩
    · rcases hy with hy | ⟨d, hd, hdeq⟩
      · by_cases hle : init.2 ≤ a.2
        · right; exact ⟨a, by simp, by rw [hy, Nat.max_eq_right hle]⟩
        · left; rw [hy, Nat.max_eq_left (Nat.le_of_not_ge hle)]
      · right; exact ⟨d, by simp [hd], hdeq⟩

theorem foldl_compareSize_min (init : Nat × Nat) (xs : List (Nat × Nat)) :
    let res := xs.foldl (Sessions.compareSize false) init
    res.1 ≤ init.1 ∧ res.2 ≤ init.2 ∧
    (∀ d ∈ xs, res.1 ≤ d.1 ∧ res.2 ≤ d.2) ∧
    (res.1 = init.1 ∨ ∃ d ∈ xs, res.1 = d.1) ∧
    (res.2 = init.2 ∨ ∃ d ∈ xs, res.2 = d.2) := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, by simp, Or.inl rfl, Or.inl rfl⟩
  | cons a rest ih =>
    obtain ⟨h1, h2, hall, hx, hy⟩ := ih (Sessions.compareSize false init a)
    simp only [List.foldl_cons, Sessions.compareSize, Bool.false_eq_true, ↓reduceIte] at h1 h2 hall hx hy ⊢
    refine ⟨Nat.le_trans h1 (Nat.min_le_left _ _), Nat.le_trans h2 (Nat.min_le_left _ _), ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨Nat.le_trans h1 (Nat.min_le_right _ _), Nat.le_trans h2 (Nat.min_le_right _ _)⟩
      · exact hall d hd
    · rcases hx with hx | ⟨d, hd, hdeq⟩
      · by_cases hle : init.1 ≤ a.1
        · left; rw [hx, Nat.min_eq_left hle]
        · right; exact ⟨a, by simp, by rw [hx, Nat.min_eq_right (Nat.le_of_not_ge hle)]⟩
      · right; exact ⟨d, by simp [hd], hdeq⟩
    · rcases hy with hy | ⟨d, hd, hdeq⟩
      · by_cases hle : init.2 ≤ a.2
        · left; rw [hy, Nat.min_eq_left hle]
        · right; exact ⟨a, by simp, by rw [hy, Nat.min_eq_right (Nat.le_of_not_ge hle)]⟩
      · right; exact ⟨d, by simp [hd], hdeq⟩

theorem combineSizes_largest {xs : List (Nat × Nat)} (hne : xs ≠ []) :
    ∃ res, Sessions.combineSizes 0 xs = some res ∧
      (∀ d ∈ xs, d.1 ≤ res.1 ∧ d.2 ≤ res.2) ∧
      (∃ d ∈ xs, res.1 = d.1) ∧
      (∃ d ∈ xs, res.2 = d.2) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    obtain ⟨h1, h2, hall, hx, hy⟩ := foldl_compareSize_max a rest
    refine ⟨rest.foldl (Sessions.compareSize true) a, rfl, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨h1, h2⟩
      · exact hall d hd
    · rcases hx with hx | ⟨d, hd, hdeq⟩
      · exact ⟨a, by simp, hx⟩
      · exact ⟨d, by simp [hd], hdeq⟩
    · rcases hy with hy | ⟨d, hd, hdeq⟩
      · exact ⟨a, by simp, hy⟩
      · exact ⟨d, by simp [hd], hdeq⟩

theorem combineSizes_smallest {mode : Int} (hmode : mode ≠ 0) {xs : List (Nat × Nat)} (hne : xs ≠ []) :
    ∃ res, Sessions.combineSizes mode xs = some res ∧
      (∀ d ∈ xs, res.1 ≤ d.1 ∧ res.2 ≤ d.2) ∧
      (∃ d ∈ xs, res.1 = d.1) ∧
      (∃ d ∈ xs, res.2 = d.2) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have hbeq : (mode == 0) = false := beq_eq_false_iff_ne.mpr hmode
    obtain ⟨h1, h2, hall, hx, hy⟩ := foldl_compareSize_min a rest
    refine ⟨rest.foldl (Sessions.compareSize false) a, by simp [Sessions.combineSizes, hbeq], ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨h1, h2⟩
      · exact hall d hd
    · rcases hx with hx | ⟨d, hd, hdeq⟩
      · exact ⟨a, by simp, hx⟩
      · exact ⟨d, by simp [hd], hdeq⟩
    · rcases hy with hy | ⟨d, hd, hdeq⟩
      · exact ⟨a, by simp, hy⟩
      · exact ⟨d, by simp [hd], hdeq⟩

theorem sizeFor_empty_panes (g : Given) (st : State) (w : Window) (hempty : w.panes = []) :
    sizeFor g st w = .ok none := by
  simp [sizeFor, sizeForMode, hempty, pure, Except.pure]

theorem sizeFor_unrecognized_mode (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ []) (hinv : ¬ ValidWindowSizeMode g st w.id) :
    sizeFor g st w = .ok (applyCaps
      (Sessions.combineSizes 1 ((windowCandidates g st w).map (fun c => clientDimensions g st c w.id)))
      (windowCaps g st w)) := by
  have hneB : w.panes.isEmpty = false := by cases h : w.panes <;> simp_all
  have h0 : (Sessions.optionNumber g st (.window w.id) "window-size" == 0) = false :=
    beq_eq_false_iff_ne.mpr (fun h => hinv (by simp [ValidWindowSizeMode, h]))
  have h2 : (Sessions.optionNumber g st (.window w.id) "window-size" == 2) = false :=
    beq_eq_false_iff_ne.mpr (fun h => hinv (by simp [ValidWindowSizeMode, h]))
  have h3 : (Sessions.optionNumber g st (.window w.id) "window-size" == 3) = false :=
    beq_eq_false_iff_ne.mpr (fun h => hinv (by simp [ValidWindowSizeMode, h]))
  unfold sizeFor sizeForMode
  simp only [hneB, h2, h3, Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure, Except.pure]
  have same : Sessions.combineSizes (Sessions.optionNumber g st (.window w.id) "window-size") =
      Sessions.combineSizes 1 := by
    funext xs
    simp [Sessions.combineSizes, h0]
  rw [same]
  exact congrArg Except.ok (foldl_caps_eq (windowCandidates g st w) w.id _)

theorem sizeFor_largest_eq (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 0) :
    sizeFor g st w = .ok (applyCaps
      (Sessions.combineSizes 0 ((windowCandidates g st w).map (fun c => clientDimensions g st c w.id)))
      (windowCaps g st w)) := by
  have hneB : w.panes.isEmpty = false := by cases h : w.panes <;> simp_all
  unfold sizeFor sizeForMode
  simp only [hmode, hneB, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or,
    show ((0 : Int) == 2) = false from rfl, show ((0 : Int) == 3) = false from rfl,
    Bool.false_and, bind, pure, Except.bind, Except.pure]
  exact congrArg Except.ok (foldl_caps_eq (windowCandidates g st w) w.id _)

theorem sizeFor_largest (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 0)
    (hcand : windowCandidates g st w ≠ []) :
    ∃ (base res : Nat × Nat),
      sizeFor g st w = .ok (some res) ∧
      (∀ c ∈ windowCandidates g st w,
        (clientDimensions g st c w.id).1 ≤ base.1 ∧ (clientDimensions g st c w.id).2 ≤ base.2) ∧
      (∃ c ∈ windowCandidates g st w, base.1 = (clientDimensions g st c w.id).1) ∧
      (∃ c ∈ windowCandidates g st w, base.2 = (clientDimensions g st c w.id).2) ∧
      res.1 ≤ base.1 ∧ res.2 ≤ base.2 ∧
      (∀ cap ∈ windowCaps g st w, res.1 ≤ cap.1 ∧ res.2 ≤ cap.2) ∧
      (res.1 = base.1 ∨ ∃ cap ∈ windowCaps g st w, res.1 = cap.1) ∧
      (res.2 = base.2 ∨ ∃ cap ∈ windowCaps g st w, res.2 = cap.2) := by
  rw [sizeFor_largest_eq g st w hne hmode]
  have hmapNe : (windowCandidates g st w).map (fun c => clientDimensions g st c w.id) ≠ [] := by
    intro h0; exact hcand (List.map_eq_nil_iff.mp h0)
  obtain ⟨base, hcomb, hmax, hax, hay⟩ := combineSizes_largest hmapNe
  obtain ⟨res, hcap, hb1, hb2, hcaps, hr1, hr2⟩ := applyCaps_some base (windowCaps g st w)
  refine ⟨base, res, by rw [hcomb, hcap], ?_, ?_, ?_, hb1, hb2, hcaps, hr1, hr2⟩
  · intro c hc
    exact hmax _ (List.mem_map_of_mem hc)
  · obtain ⟨d, hd, hdx⟩ := hax
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact ⟨c, hc, hdx⟩
  · obtain ⟨d, hd, hdy⟩ := hay
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact ⟨c, hc, hdy⟩

theorem sizeFor_largest_uncapped (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 0)
    (hcand : windowCandidates g st w ≠ [])
    (hnocap : windowCaps g st w = []) :
    ∃ res, sizeFor g st w = .ok (some res) ∧
      (∀ c ∈ windowCandidates g st w,
        (clientDimensions g st c w.id).1 ≤ res.1 ∧ (clientDimensions g st c w.id).2 ≤ res.2) ∧
      (∃ c ∈ windowCandidates g st w, res.1 = (clientDimensions g st c w.id).1) ∧
      (∃ c ∈ windowCandidates g st w, res.2 = (clientDimensions g st c w.id).2) := by
  obtain ⟨base, res, heq, hle, hx, hy, hb1, hb2, _, hr1, hr2⟩ := sizeFor_largest g st w hne hmode hcand
  rw [hnocap] at hr1 hr2
  have h1 : res.1 = base.1 := by rcases hr1 with h | ⟨_, h, _⟩; exact h; cases h
  have h2 : res.2 = base.2 := by rcases hr2 with h | ⟨_, h, _⟩; exact h; cases h
  exact ⟨res, heq, fun c hc => by rw [h1, h2]; exact hle c hc,
    by rw [h1]; exact hx, by rw [h2]; exact hy⟩

theorem sizeFor_smallest_eq (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 1) :
    sizeFor g st w = .ok (applyCaps
      (Sessions.combineSizes 1 ((windowCandidates g st w).map (fun c => clientDimensions g st c w.id)))
      (windowCaps g st w)) := by
  have hneB : w.panes.isEmpty = false := by cases h : w.panes <;> simp_all
  unfold sizeFor sizeForMode
  simp only [hmode, hneB, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or,
    Bool.or_true, show ((1 : Int) == 2) = false from rfl, show ((1 : Int) == 3) = false from rfl,
    Bool.false_and, bind, pure, Except.bind, Except.pure]
  exact congrArg Except.ok (foldl_caps_eq (windowCandidates g st w) w.id _)

theorem windowCap_mem_dimensions {g : Given} {st : State} {w : Window} {cap : Nat × Nat}
    (hcap : cap ∈ windowCaps g st w) :
    ∃ c ∈ windowCandidates g st w, clientDimensions g st c w.id = cap := by
  obtain ⟨c, hc, hfm⟩ := List.mem_filterMap.mp hcap
  by_cases hch : c.windowSizeChanged = true
  · simp only [hch, ↓reduceIte] at hfm
    exact ⟨c, hc, by simp [clientDimensions, hfm]⟩
  · simp [hch] at hfm

theorem sizeFor_smallest (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 1)
    (hcand : windowCandidates g st w ≠ []) :
    ∃ res, sizeFor g st w = .ok (some res) ∧
      (∀ c ∈ windowCandidates g st w,
        res.1 ≤ (clientDimensions g st c w.id).1 ∧ res.2 ≤ (clientDimensions g st c w.id).2) ∧
      (∃ c ∈ windowCandidates g st w, res.1 = (clientDimensions g st c w.id).1) ∧
      (∃ c ∈ windowCandidates g st w, res.2 = (clientDimensions g st c w.id).2) ∧
      (∀ cap ∈ windowCaps g st w, res.1 ≤ cap.1 ∧ res.2 ≤ cap.2) := by
  rw [sizeFor_smallest_eq g st w hne hmode]
  have hmapNe : (windowCandidates g st w).map (fun c => clientDimensions g st c w.id) ≠ [] := by
    intro h0; exact hcand (List.map_eq_nil_iff.mp h0)
  obtain ⟨res, hcomb, hmin, hax, hay⟩ := combineSizes_smallest (mode := 1) (by decide) hmapNe
  have hcapLe : ∀ cap ∈ windowCaps g st w, res.1 ≤ cap.1 ∧ res.2 ≤ cap.2 := by
    intro cap hcap
    obtain ⟨c, hc, hdim⟩ := windowCap_mem_dimensions hcap
    rw [← hdim]
    exact hmin _ (List.mem_map_of_mem hc)
  rw [hcomb, applyCaps_some_idempotent_of_le hcapLe]
  refine ⟨res, rfl, fun c hc => hmin _ (List.mem_map_of_mem hc), ?_, ?_, hcapLe⟩
  · obtain ⟨d, hd, hdx⟩ := hax
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact ⟨c, hc, hdx⟩
  · obtain ⟨d, hd, hdy⟩ := hay
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact ⟨c, hc, hdy⟩

theorem sizeFor_manual_eq (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2) :
    sizeFor g st w = .ok (applyCaps w.layout.manual (windowCaps g st w)) := by
  have hneB : w.panes.isEmpty = false := by cases h : w.panes <;> simp_all
  unfold sizeFor sizeForMode
  simp only [hmode, hneB, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    bind, pure, Except.bind, Except.pure]
  exact congrArg Except.ok (foldl_caps_eq (windowCandidates g st w) w.id w.layout.manual)

theorem sizeFor_manual (g : Given) (st : State) (w : Window) {m : Nat × Nat}
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some m) :
    ∃ res, sizeFor g st w = .ok (some res) ∧
      res.1 ≤ m.1 ∧ res.2 ≤ m.2 ∧
      (∀ cap ∈ windowCaps g st w, res.1 ≤ cap.1 ∧ res.2 ≤ cap.2) ∧
      (res.1 = m.1 ∨ ∃ cap ∈ windowCaps g st w, res.1 = cap.1) ∧
      (res.2 = m.2 ∨ ∃ cap ∈ windowCaps g st w, res.2 = cap.2) := by
  rw [sizeFor_manual_eq g st w hne hmode, hmanual]
  obtain ⟨res, heq, h1, h2, hcaps, hr1, hr2⟩ := applyCaps_some m (windowCaps g st w)
  exact ⟨res, by rw [heq], h1, h2, hcaps, hr1, hr2⟩

theorem sizeFor_manual_uncapped (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hnocap : windowCaps g st w = []) :
    sizeFor g st w = .ok w.layout.manual := by
  rw [sizeFor_manual_eq g st w hne hmode, hnocap, applyCaps_nil]

theorem sizeFor_latest_eq (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 3) :
    let sized := if (relevantSizeClients st w).length > 1 then
      (windowCandidates g st w).filter (fun c => latestClientName g st w == some c.name)
      else windowCandidates g st w
    sizeFor g st w = .ok (applyCaps
      (Sessions.combineSizes 3 (sized.map (fun c => clientDimensions g st c w.id)))
      (windowCaps g st w)) := by
  have hneB : w.panes.isEmpty = false := by cases h : w.panes <;> simp_all
  unfold sizeFor sizeForMode windowCaps windowCandidates latestClientName
  by_cases hgt : (relevantSizeClients st w).length > 1
  · simp only [hmode, hneB, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and,
      Bool.or_true, show ((3 : Int) == 2) = false from rfl, hgt, decide_true,
      bind, pure, Except.bind, Except.pure]
    exact congrArg Except.ok (foldl_caps_eq _ w.id _)
  · simp only [hmode, hneB, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and,
      Bool.or_true, show ((3 : Int) == 2) = false from rfl, hgt, decide_false,
      bind, pure, Except.bind, Except.pure]
    exact congrArg Except.ok (foldl_caps_eq _ w.id _)

theorem sizeFor_latest_single (g : Given) (st : State) (w : Window) {c : Client}
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 3)
    (hcount : (relevantSizeClients st w).length ≤ 1)
    (hcand : windowCandidates g st w = [c]) :
    sizeFor g st w = .ok (some (clientDimensions g st c w.id)) := by
  have hnotgt : ¬ (relevantSizeClients st w).length > 1 := by omega
  rw [sizeFor_latest_eq g st w hne hmode]
  simp only [hnotgt, ↓reduceIte, hcand, List.map_cons, List.map_nil, combineSizes_singleton]
  have hcapsLe : ∀ cap ∈ windowCaps g st w,
      (clientDimensions g st c w.id).1 ≤ cap.1 ∧ (clientDimensions g st c w.id).2 ≤ cap.2 := by
    intro cap hcap
    obtain ⟨c', hc', hdim⟩ := windowCap_mem_dimensions hcap
    rw [hcand] at hc'
    simp only [List.mem_singleton] at hc'
    subst c'
    rw [hdim]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  rw [applyCaps_some_idempotent_of_le hcapsLe]

theorem sizeFor_latest_multi (g : Given) (st : State) (w : Window) {c : Client}
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 3)
    (hcount : 1 < (relevantSizeClients st w).length)
    (hchosen : (windowCandidates g st w).filter (fun x => latestClientName g st w == some x.name) = [c]) :
    ∃ res, sizeFor g st w = .ok (some res) ∧
      res.1 ≤ (clientDimensions g st c w.id).1 ∧ res.2 ≤ (clientDimensions g st c w.id).2 ∧
      (∀ cap ∈ windowCaps g st w, res.1 ≤ cap.1 ∧ res.2 ≤ cap.2) ∧
      (res.1 = (clientDimensions g st c w.id).1 ∨ ∃ cap ∈ windowCaps g st w, res.1 = cap.1) ∧
      (res.2 = (clientDimensions g st c w.id).2 ∨ ∃ cap ∈ windowCaps g st w, res.2 = cap.2) := by
  rw [sizeFor_latest_eq g st w hne hmode]
  simp only [show (relevantSizeClients st w).length > 1 from hcount, ↓reduceIte, hchosen,
    List.map_cons, List.map_nil, combineSizes_singleton]
  obtain ⟨res, heq, h1, h2, hcaps, hr1, hr2⟩ :=
    applyCaps_some (clientDimensions g st c w.id) (windowCaps g st w)
  exact ⟨res, by rw [heq], h1, h2, hcaps, hr1, hr2⟩

theorem sizeFor_latest_multi_absent (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 3)
    (hcount : 1 < (relevantSizeClients st w).length)
    (hnone : (windowCandidates g st w).filter (fun x => latestClientName g st w == some x.name) = []) :
    sizeFor g st w = .ok (applyCaps none (windowCaps g st w)) := by
  rw [sizeFor_latest_eq g st w hne hmode]
  simp [show (relevantSizeClients st w).length > 1 from hcount, hnone, combineSizes_nil]

theorem windowCandidates_of_no_relevant (g : Given) (st : State) (w : Window)
    (hnone : relevantSizeClients st w = []) :
    windowCandidates g st w = [] := by
  simp [windowCandidates, hnone]

theorem windowCaps_of_no_candidates (g : Given) (st : State) (w : Window)
    (hnone : windowCandidates g st w = []) :
    windowCaps g st w = [] := by
  simp [windowCaps, hnone]

theorem sizeFor_no_clients_nonmanual (g : Given) (st : State) (w : Window)
    (hnone : windowCandidates g st w = [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" ∈ ([0, 1, 3] : List Int)) :
    sizeFor g st w = .ok none := by
  by_cases hemp : w.panes = []
  · exact sizeFor_empty_panes g st w hemp
  · have hcaps := windowCaps_of_no_candidates g st w hnone
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmode
    rcases hmode with h0 | h1 | h3
    · rw [sizeFor_largest_eq g st w hemp h0, hnone, hcaps]
      rfl
    · rw [sizeFor_smallest_eq g st w hemp h1, hnone, hcaps]
      rfl
    · rw [sizeFor_latest_eq g st w hemp h3]
      simp [hnone, hcaps, combineSizes_nil, applyCaps]

theorem sizeFor_no_clients_manual (g : Given) (st : State) (w : Window)
    (hne : w.panes ≠ [])
    (hnone : windowCandidates g st w = [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2) :
    sizeFor g st w = .ok w.layout.manual :=
  sizeFor_manual_uncapped g st w hne hmode (windowCaps_of_no_candidates g st w hnone)

theorem sizeFor_ok_of_validMode (g : Given) (st : State) (w : Window)
    (hvalid : w.panes ≠ [] → ValidWindowSizeMode g st w.id) :
    ∃ opt, sizeFor g st w = .ok opt := by
  by_cases hemp : w.panes = []
  · exact ⟨none, sizeFor_empty_panes g st w hemp⟩
  · have hm := hvalid hemp
    simp only [ValidWindowSizeMode, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · exact ⟨_, sizeFor_largest_eq g st w hemp h0⟩
    · exact ⟨_, sizeFor_smallest_eq g st w hemp h1⟩
    · exact ⟨_, sizeFor_manual_eq g st w hemp h2⟩
    · exact ⟨_, sizeFor_latest_eq g st w hemp h3⟩

theorem sizeFor_total (g : Given) (st : State) (w : Window) :
    ∃ opt, sizeFor g st w = .ok opt := by
  by_cases hemp : w.panes = []
  · exact ⟨none, sizeFor_empty_panes g st w hemp⟩
  by_cases hmode : ValidWindowSizeMode g st w.id
  · exact sizeFor_ok_of_validMode g st w (fun _ => hmode)
  · exact ⟨_, sizeFor_unrecognized_mode g st w hemp hmode⟩

theorem planResize_nil (g : Given) (st : State) : planResize g st [] = .ok [] := rfl

theorem planResize_cons (g : Given) (st : State) (id : Nat) (rest : List Nat) :
    planResize g st (id :: rest) =
      match windowById st id with
      | none => planResize g st rest
      | some w =>
        match sizeFor g st w with
        | .error e => .error e
        | .ok none => planResize g st rest
        | .ok (some s) => (planResize g st rest).map ((id, s) :: ·) := by
  unfold planResize
  rw [List.filterMapM_cons]
  cases hw : windowById st id with
  | none =>
    simp only [bind, pure, Except.bind, Except.pure]
  | some w =>
    simp only [bind, pure, Except.bind, Except.pure]
    cases hs : sizeFor g st w with
    | error e => rfl
    | ok opt =>
      cases opt with
      | none =>
        cases List.filterMapM (fun id => do
            let some w := windowById st id | return none
            return (← sizeFor g st w).map (id, ·)) rest <;> rfl
      | some s =>
        cases List.filterMapM (fun id => do
            let some w := windowById st id | return none
            return (← sizeFor g st w).map (id, ·)) rest <;> rfl

theorem planResize_total (g : Given) (st : State) (ids : List Nat) :
    ∃ plan, planResize g st ids = .ok plan := by
  induction ids with
  | nil => exact ⟨[], planResize_nil g st⟩
  | cons id rest ih =>
    obtain ⟨tail, htail⟩ := ih
    rw [planResize_cons]
    cases hw : windowById st id with
    | none => exact ⟨tail, htail⟩
    | some w =>
      dsimp only
      obtain ⟨opt, hopt⟩ := sizeFor_total g st w
      rw [hopt]
      cases opt with
      | none => exact ⟨tail, htail⟩
      | some s => exact ⟨(id, s) :: tail, by rw [htail]; rfl⟩

theorem planResize_ok_of_validModes (g : Given) (st : State) (ids : List Nat)
    (_ : ValidWindowSizeModes g st ids) : ∃ plan, planResize g st ids = .ok plan :=
  planResize_total g st ids

theorem mem_planResize_iff {g : Given} {st : State} {ids : List Nat} {plan : ResizePlan}
    (hplan : planResize g st ids = .ok plan) (id : Nat) (size : Nat × Nat) :
    (id, size) ∈ plan ↔
      id ∈ ids ∧ ∃ w, windowById st id = some w ∧ sizeFor g st w = .ok (some size) := by
  induction ids generalizing plan with
  | nil =>
    rw [planResize_nil] at hplan
    have hnil := Except.ok.inj hplan
    subst hnil
    simp
  | cons head rest ih =>
    rw [planResize_cons] at hplan
    cases hw : windowById st head with
    | none =>
      rw [hw] at hplan
      dsimp only at hplan
      rw [ih hplan]
      constructor
      · rintro ⟨hmem, w, hwid, hs⟩
        exact ⟨List.mem_cons_of_mem head hmem, w, hwid, hs⟩
      · rintro ⟨hmem, w, hwid, hs⟩
        rcases List.mem_cons.mp hmem with rfl | hmem
        · simp [hw] at hwid
        · exact ⟨hmem, w, hwid, hs⟩
    | some wHead =>
      rw [hw] at hplan
      dsimp only at hplan
      cases hsz : sizeFor g st wHead with
      | error e => rw [hsz] at hplan; cases hplan
      | ok opt =>
        rw [hsz] at hplan
        cases opt with
        | none =>
          dsimp only at hplan
          rw [ih hplan]
          constructor
          · rintro ⟨hmem, w, hwid, hs⟩
            exact ⟨List.mem_cons_of_mem head hmem, w, hwid, hs⟩
          · rintro ⟨hmem, w, hwid, hs⟩
            rcases List.mem_cons.mp hmem with rfl | hmem
            · rw [hw] at hwid
              have hweq := Option.some.inj hwid
              subst hweq
              rw [hsz] at hs
              cases hs
            · exact ⟨hmem, w, hwid, hs⟩
        | some sHead =>
          dsimp only at hplan
          cases hrest : planResize g st rest with
          | error e => rw [hrest] at hplan; cases hplan
          | ok tail =>
            rw [hrest] at hplan
            simp only [Except.map, Except.ok.injEq] at hplan
            subst plan
            rw [List.mem_cons, ih hrest]
            constructor
            · rintro (heq | ⟨hmem, w, hwid, hs⟩)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                exact ⟨by simp, wHead, hw, hsz⟩
              · exact ⟨List.mem_cons_of_mem head hmem, w, hwid, hs⟩
            · rintro ⟨hmem, w, hwid, hs⟩
              rcases List.mem_cons.mp hmem with rfl | hmem
              · left
                rw [hw] at hwid
                have hweq := Option.some.inj hwid
                subst hweq
                rw [hsz] at hs
                have hseq := Option.some.inj (Except.ok.inj hs)
                subst hseq
                rfl
              · right
                exact ⟨hmem, w, hwid, hs⟩

theorem planResize_functional {g : Given} {st : State} {ids : List Nat} {plan : ResizePlan}
    (hplan : planResize g st ids = .ok plan) : FunctionalPlan plan := by
  intro id s₁ s₂ h1 h2
  obtain ⟨_, w₁, hw₁, hs₁⟩ := (mem_planResize_iff hplan id s₁).mp h1
  obtain ⟨_, w₂, hw₂, hs₂⟩ := (mem_planResize_iff hplan id s₂).mp h2
  have hweq : w₁ = w₂ := Option.some.inj (hw₁.symm.trans hw₂)
  subst hweq
  exact Option.some.inj (Except.ok.inj (hs₁.symm.trans hs₂))

theorem functionalPlan_of_nodup {plan : ResizePlan} (hnd : (plan.map Prod.fst).Nodup) :
    FunctionalPlan plan := by
  intro id s₁ s₂ h1 h2
  have := Panes.same_of_mem_nodup_map hnd h1 h2 rfl
  exact congrArg Prod.snd this

theorem dueSizes_nodup {st : State} (wf : WellFormed st) (plan : ResizePlan) :
    ((dueSizes st plan).map Prod.fst).Nodup := by
  have hsub : ((dueSizes st plan).map Prod.fst).Sublist (st.windows.map Window.id) := by
    unfold dueSizes
    induction st.windows with
    | nil => exact .slnil
    | cons w rest ih =>
      simp only [List.filterMap_cons, List.map_cons]
      by_cases hr : readyDeferredSize st w.id = true
      · cases hlu : plan.lookup w.id with
        | none =>
          simp only [hr, ↓reduceIte, Option.map_none]
          exact .cons _ ih
        | some s =>
          simp only [hr, ↓reduceIte, Option.map_some, List.map_cons]
          exact .cons_cons _ ih
      · have hrf : readyDeferredSize st w.id = false := by cases h : readyDeferredSize st w.id <;> simp_all
        simp only [hrf, Bool.false_eq_true, ↓reduceIte]
        exact .cons _ ih
  exact hsub.nodup wf.windowIds

theorem dueSizes_functional {st : State} (wf : WellFormed st) (plan : ResizePlan) :
    FunctionalPlan (dueSizes st plan) :=
  functionalPlan_of_nodup (dueSizes_nodup wf plan)

theorem applyResizePlan_options (st : State) (plan : ResizePlan) (g : Option Given) :
    (applyResizePlan st plan g).1.state.options = st.options := by
  induction plan generalizing st with
  | nil => rfl
  | cons req rest ih =>
    obtain ⟨id, size⟩ := req
    unfold applyResizePlan
    split
    · exact ih st
    · exact ih _

theorem applyResizePlan_clients (st : State) (plan : ResizePlan) (g : Option Given) :
    (applyResizePlan st plan g).1.state.clients = st.clients := by
  induction plan generalizing st with
  | nil => rfl
  | cons req rest ih =>
    obtain ⟨id, size⟩ := req
    unfold applyResizePlan
    split
    · exact ih st
    · exact ih _

theorem applyResizePlan_wellFormed_clientsWF (st : State) (plan : ResizePlan) (g : Option Given)
    (wf : WellFormed st) (cwf : ClientsWF st) :
    let next := (applyResizePlan st plan g).1.state
    WellFormed next ∧ ClientsWF next ∧
      ((∀ w ∈ st.windows, WF w.layout.root) → ∀ w ∈ next.windows, WF w.layout.root) := by
  refine ⟨(applyResizePlan st plan g).1.wellFormed wf,
    (applyResizePlan st plan g).1.clientsWF wf cwf, ?_⟩
  intro tiling w hw
  obtain ⟨old, hold, _, _, tile, _⟩ := resizeFacts st plan g w hw
  exact tile (tiling old hold)

theorem recalculate_wellFormed_clientsWF (g : Given) (st : State) (plan : ResizePlan)
    (wf : WellFormed st) (cwf : ClientsWF st) :
    let next := (recalculate g st plan).change.state
    WellFormed next ∧ ClientsWF next ∧
      ((∀ w ∈ st.windows, WF w.layout.root) → ∀ w ∈ next.windows, WF w.layout.root) :=
  applyResizePlan_wellFormed_clientsWF st (dueSizes st plan) (some g) wf cwf

theorem resizeAll_of_planResize {g : Given} {st : State} {ids : List Nat} {plan : ResizePlan}
    (hplan : planResize g st ids = .ok plan) :
    resizeAll g st ids = .ok (applyResizePlan st plan (some g)) := by
  simp [resizeAll, hplan, Except.map]

theorem resizeAll_total_wellFormed_clientsWF (g : Given) (st : State) (ids : List Nat)
    (wf : WellFormed st) (cwf : ClientsWF st) :
    ∃ edit ev, resizeAll g st ids = .ok (edit, ev) ∧
      WellFormed edit.state ∧ ClientsWF edit.state ∧
      ((∀ w ∈ st.windows, WF w.layout.root) → ∀ w ∈ edit.state.windows, WF w.layout.root) := by
  obtain ⟨plan, hplan⟩ := planResize_total g st ids
  exact ⟨(applyResizePlan st plan (some g)).1, (applyResizePlan st plan (some g)).2,
    resizeAll_of_planResize hplan,
    applyResizePlan_wellFormed_clientsWF st plan (some g) wf cwf⟩

theorem resizeAll_wellFormed_clientsWF (g : Given) (st : State) (ids : List Nat)
    (wf : WellFormed st) (cwf : ClientsWF st) (_ : ValidWindowSizeModes g st ids) :
    ∃ edit ev, resizeAll g st ids = .ok (edit, ev) ∧
      WellFormed edit.state ∧ ClientsWF edit.state ∧
      ((∀ w ∈ st.windows, WF w.layout.root) → ∀ w ∈ edit.state.windows, WF w.layout.root) :=
  resizeAll_total_wellFormed_clientsWF g st ids wf cwf

theorem windowById_mem {st : State} {w : Window} (wf : WellFormed st) (hmem : w ∈ st.windows) :
    windowById st w.id = some w := by
  unfold windowById
  have hfound : (st.windows.find? (·.id == w.id)).isSome = true := by
    rw [List.isSome_find?, List.any_eq_true]
    exact ⟨w, hmem, beq_self_eq_true _⟩
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp hfound
  have heqId : w'.id = w.id := by simpa using List.find?_some hw'
  have hsame : w' = w := Panes.same_of_mem_nodup_map wf.windowIds (List.mem_of_find?_eq_some hw') hmem heqId
  simpa [hsame] using hw'

theorem resizeOne_windowById (st : State) (w : Window) (member : w ∈ st.windows) (size : Nat × Nat)
    (g : Option Given) (id : Nat) :
    windowById (resizeOne st w member size g).state id =
      windowById (replaceWindow st (sizedWindow w size (g.map (·, st)))) id := rfl

theorem windowById_replaceWindow_eq {st : State} {w : Window} (wf : WellFormed st)
    (hmem : w.id ∈ st.windows.map Window.id) :
    windowById (replaceWindow st w) w.id = some w := by
  unfold windowById replaceWindow
  obtain ⟨old, hold, hid⟩ := List.mem_map.mp hmem
  have hmemRep : w ∈ st.windows.map (fun x => if x.id == w.id then w else x) :=
    List.mem_map.mpr ⟨old, hold, by simp [hid]⟩
  have hnd : ((st.windows.map (fun x => if x.id == w.id then w else x)).map Window.id).Nodup := by
    have hmap : (st.windows.map (fun x => if x.id == w.id then w else x)).map Window.id =
        st.windows.map Window.id := by
      simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro x _
      by_cases h : x.id = w.id <;> simp [h]
    rw [hmap]
    exact wf.windowIds
  have hfound : ((st.windows.map (fun x => if x.id == w.id then w else x)).find? (·.id == w.id)).isSome = true := by
    rw [List.isSome_find?, List.any_eq_true]
    exact ⟨w, hmemRep, beq_self_eq_true _⟩
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp hfound
  have heqId : w'.id = w.id := by simpa using List.find?_some hw'
  have hsame : w' = w := Panes.same_of_mem_nodup_map hnd (List.mem_of_find?_eq_some hw') hmemRep heqId
  simpa [hsame] using hw'

theorem windowById_replaceWindow_ne {st : State} {w : Window} {id : Nat} (hne : id ≠ w.id) :
    windowById (replaceWindow st w) id = windowById st id := by
  unfold windowById replaceWindow
  induction st.windows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases hx : x.id = w.id
    · have h1 : (w.id == id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
      simp only [hx, beq_self_eq_true, ↓reduceIte, h1]
      exact ih
    · have hxw : (x.id == w.id) = false := beq_eq_false_iff_ne.mpr hx
      simp only [hxw, Bool.false_eq_true, ↓reduceIte]
      cases x.id == id
      · exact ih
      · rfl

theorem sizedWindow_options_congr (g : Given) {st₁ st₂ : State} (hopt : st₁.options = st₂.options)
    (hstyles : st₁.scrollbarStyles = st₂.scrollbarStyles) (w : Window) (size : Nat × Nat) :
    sizedWindow w size (some (g, st₁)) = sizedWindow w size (some (g, st₂)) := by
  have hpb : Panes.paneBorder g st₁ w = Panes.paneBorder g st₂ w := by
    simp [Panes.paneBorder, Panes.number, hopt]
  have hsb : Panes.scrollbarExtra g st₁ w = Panes.scrollbarExtra g st₂ w :=
    ScrollbarGeometry.extra_congr (Panes.zoomContext g) hopt (by rw [hstyles]) rfl rfl rfl
  have hfm : ∀ l x y b e, Panes.fitMixed g st₁ l x y b e = Panes.fitMixed g st₂ l x y b e := by
    intro l x y b e
    have hfb : (fun id => (Panes.floatBorder g st₁ id).toNat) =
        (fun id => (Panes.floatBorder g st₂ id).toNat) := by
      funext id; simp [Panes.floatBorder, Panes.number, hopt]
    simp [Panes.fitMixed, hfb]
  have hzr : ∀ u unfitted bars, Panes.zoomRects g st₁ u unfitted bars = Panes.zoomRects g st₂ u unfitted bars := by
    intro u unfitted bars
    simp [Panes.zoomRects, Formats.paneStatus, Formats.optionNumber, hopt]
  have hzb : ∀ u, Panes.zoomBars (Panes.zoomContext g) st₁ u = Panes.zoomBars (Panes.zoomContext g) st₂ u := by
    intro u
    simp [Panes.zoomBars, ScrollbarGeometry.onLeft, ScrollbarGeometry.cachedDimensions,
      ScrollbarGeometry.effectiveStyle, Formats.optionNumber, hopt, hstyles]
  have hmz : ∀ u l id, Panes.mixedZoom g st₁ u l id = Panes.mixedZoom g st₂ u l id := by
    intro u l id
    simp [Panes.mixedZoom, hzr, hzb]
  have hrf : ∀ l, resizeFloating g st₁ w l size = resizeFloating g st₂ w l size := by
    intro l
    simp [resizeFloating, hfm, hpb, hsb, hmz, Formats.paneStatus, Formats.optionNumber, hopt]
  have hbase : sizedWindowBase w size (some (g, st₁)) = sizedWindowBase w size (some (g, st₂)) := by
    simp only [sizedWindowBase, resizeLayout, Option.bind_some, hpb, hsb, Option.elim_some]
    cases w.floating with
    | none => rfl
    | some l => simp [hrf]
  simp only [sizedWindow, hbase, Option.elim_some]
  cases w.zoom.isSome with
  | false => rfl
  | true => simp [Panes.zoom, hzr, hzb]

theorem not_mem_erase_of_nodup {xs : List Nat} {id : Nat} (hnd : xs.Nodup) :
    id ∉ xs.erase id := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨hnot, hndRest⟩ := List.nodup_cons.mp hnd
    by_cases ha : a = id
    · subst ha
      simpa using hnot
    · have hbeq : (a == id) = false := beq_eq_false_iff_ne.mpr ha
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rintro (rfl | hm)
      · exact ha rfl
      · exact ih hndRest hm

theorem erase_append_self {xs : List Nat} {id : Nat} (hnd : xs.Nodup) :
    (xs.erase id ++ [id]).erase id = xs.erase id := by
  rw [List.erase_append_right _ (not_mem_erase_of_nodup hnd)]
  simp

theorem erase_moveInOrder {xs : List Nat} {id pos : Nat} (hnd : xs.Nodup) :
    (Floating.moveInOrder xs id pos).erase id = xs.erase id := by
  unfold Floating.moveInOrder
  have hnotTake : id ∉ (xs.erase id).take pos := fun hm =>
    not_mem_erase_of_nodup hnd (List.mem_of_mem_take hm)
  rw [List.erase_append_right _ hnotTake, List.erase_cons_head, List.take_append_drop]

theorem foldl_editFloat_tiles (t : Floating.Tree) (xs : List (Nat × (Rect × Bool))) :
    (xs.foldl (fun root (id, rect, floating) =>
      if floating then root.editFloat id (fun _ => rect) else root) t).tiles = t.tiles := by
  induction xs generalizing t with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨id, rect, fl⟩ := p
    simp only [List.foldl_cons]
    rw [ih]
    cases fl <;> simp [Floating.Tree.tiles_editFloat]

theorem foldl_editFloat_paneClasses (t : Floating.Tree) (xs : List (Nat × (Rect × Bool))) :
    (xs.foldl (fun root (id, rect, floating) =>
      if floating then root.editFloat id (fun _ => rect) else root) t).paneClasses = t.paneClasses := by
  induction xs generalizing t with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨id, rect, fl⟩ := p
    simp only [List.foldl_cons]
    rw [ih]
    cases fl <;> simp [Floating.Tree.classes_editFloat]

theorem foldl_editFloat_eq_self (t : Floating.Tree) (xs : List (Nat × (Rect × Bool)))
    (hnd : (t.leaves.map Prod.fst).Nodup)
    (h : ∀ p ∈ xs, p.2.2 = true → t.lookup p.1 = some (p.2.1, true)) :
    xs.foldl (fun root (id, rect, floating) =>
      if floating then root.editFloat id (fun _ => rect) else root) t = t := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨id, rect, fl⟩ := p
    simp only [List.foldl_cons]
    cases fl with
    | false => exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    | true =>
      have hlu := h (id, rect, true) (by simp) rfl
      have hmem := Floating.Tree.lookup_mem hlu
      have hfix : t.editFloat id (fun _ => rect) = t := by
        apply editFloat_eq_self_of_lookup
        intro q hq hq1 _
        have hsame := Panes.same_of_mem_nodup_map hnd hq hmem hq1
        rw [hsame]
      simpa [hfix] using ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem isFloat_eq_of_paneClasses {t₁ t₂ : Floating.Tree} (h : t₁.paneClasses = t₂.paneClasses)
    (id : Nat) : t₁.isFloat id = t₂.isFloat id := by
  have haux : ∀ (xs ys : List (Nat × (Rect × Bool))),
      xs.map (fun p => (p.1, p.2.2)) = ys.map (fun p => (p.1, p.2.2)) →
      (xs.lookup id).any Prod.snd = (ys.lookup id).any Prod.snd := by
    intro xs
    induction xs with
    | nil =>
      intro ys heq
      cases ys with
      | nil => rfl
      | cons _ _ => simp at heq
    | cons a rest ih =>
      intro ys heq
      cases ys with
      | nil => simp at heq
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨h1, h2⟩, hrest⟩ := heq
        dsimp only [List.lookup]
        rw [h1]
        by_cases hk : id == b.1
        · simp [hk, h2]
        · simp [hk, ih bs hrest]
  exact haux t₁.leaves t₂.leaves h

theorem fitMixed_zOrder_comm (g : Given) (st : State) (l : Floating.Layout)
    (width height : Nat) (z : List Nat) (border : Option Bool := none) (extra : Nat := 0) :
    (Panes.fitMixed g st { l with zOrder := z } width height border extra).fix =
      { (Panes.fitMixed g st l width height border extra).fix with zOrder := z } := by
  unfold Panes.fitMixed Floating.Layout.fix
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem fitMixed_zOrder_comm_status (g : Given) (st : State) (l : Floating.Layout)
    (status : Int) (width height : Nat) (z : List Nat) (border : Option Bool := none) (extra : Nat := 0) :
    (Panes.fitMixed g st { l with zOrder := z } width height border extra).fixStatus status =
      { (Panes.fitMixed g st l width height border extra).fixStatus status with zOrder := z } := by
  unfold Panes.fitMixed Floating.Layout.fixStatus
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem fitMixed_paneClasses (g : Given) (st : State) (l : Floating.Layout) (width height : Nat)
    (border : Option Bool := none) (extra : Nat := 0) :
    ((Panes.fitMixed g st l width height border extra).fix).root.paneClasses = l.root.paneClasses := by
  have hcl := clampFloat_paneClasses width height (fun id => (Panes.floatBorder g st id).toNat) l.root
  unfold Panes.fitMixed Floating.Layout.fix
  dsimp only
  generalize l.root.clampFloat width height (fun id => (Panes.floatBorder g st id).toNat) = cf at hcl ⊢
  cases htl : cf.tiles with
  | none =>
    cases cf with
    | pane _ _ _ => simpa [htl] using hcl
    | node _ _ _ => simpa [htl, Floating.Tree.paneClasses, Floating.Tree.leaves] using hcl
  | some tiled =>
    simpa [htl, fixOffsets_paneClasses, restoreTileSizes_paneClasses] using hcl

theorem fitMixed_zOrder (g : Given) (st : State) (l : Floating.Layout) (width height : Nat)
    (border : Option Bool := none) (extra : Nat := 0) :
    ((Panes.fitMixed g st l width height border extra).fix).zOrder = l.zOrder := by
  unfold Panes.fitMixed Floating.Layout.fix
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem fitMixed_live (g : Given) (st : State) (l : Floating.Layout) (width height : Nat)
    (border : Option Bool := none) (extra : Nat := 0) :
    ((Panes.fitMixed g st l width height border extra).fix).live = l.live := by
  unfold Panes.fitMixed Floating.Layout.fix
  dsimp only
  split
  · split <;> rfl
  · rfl

private theorem fitMixed_fixStatus_liveApplied (g : Given) (st : State) (l : Floating.Layout)
    (width height : Nat) (status : Int) (border : Option Bool := none) (extra : Nat := 0) :
    ((Panes.fitMixed g st l width height border extra).fixStatus status).liveApplied = l.liveApplied := by
  unfold Panes.fitMixed Floating.Layout.fixStatus
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem mixedUnzoom_props (w : Window) (l : Floating.Layout) (hzoom : w.zoom.isSome = true) :
    let lp := (Panes.mixedUnzoom w l).floating.getD l
    lp.root.paneClasses = l.root.paneClasses ∧
    lp.root.tiles = l.root.tiles ∧
    lp.live = none := by
  dsimp only
  simp only [Panes.mixedUnzoom, hzoom, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.getD_some, Floating.Layout.fix]
  cases l.live with
  | none => exact ⟨rfl, rfl, trivial⟩
  | some pair =>
    exact ⟨foldl_editFloat_paneClasses l.root pair.2.leaves,
      foldl_editFloat_tiles l.root pair.2.leaves, trivial⟩

theorem mixedZoom_leaves_from_root (g : Given) (st : State) (w : Window)
    (l : Floating.Layout) (id : Nat) (hgt : ¬ w.panes.length ≤ 1) :
    let z := Panes.mixedZoom g st w l id
    ∃ live, z.floating = some { l with
      live := some (id, live)
      liveApplied := []
      zOrder := if l.root.isFloat id then l.zOrder.erase id ++ [id] else l.zOrder } ∧
      ∀ p ∈ live.leaves, p.2.2 = true → l.root.lookup p.1 = some (p.2.1, true) := by
  let full := Floating.Tree.pane id ⟨0, 0, l.width, l.height⟩ false
  let overlays := (w.panes.map Pane.id).filter (fun p => p != id && l.overZoom.contains p)
  let root := overlays.foldl (fun tree p =>
    match l.root.lookup p with
    | some (r, true) => (tree.insertAfter id (.pane p r true)).getD tree
    | _ => tree) full
  refine ⟨root, ?_, ?_⟩
  · show (Panes.mixedZoom g st w l id).floating = _
    unfold Panes.mixedZoom
    simp only [hgt, ↓reduceIte]
    rfl
  · have hinv : ∀ (ps : List Nat) (acc : Floating.Tree),
        (∀ q ∈ acc.leaves, q.2.2 = true → l.root.lookup q.1 = some (q.2.1, true)) →
        ∀ q ∈ (ps.foldl (fun tree p =>
          match l.root.lookup p with
          | some (r, true) => (tree.insertAfter id (.pane p r true)).getD tree
          | _ => tree) acc).leaves,
          q.2.2 = true → l.root.lookup q.1 = some (q.2.1, true) := by
      intro ps
      induction ps with
      | nil => intro acc hacc; exact hacc
      | cons p rest ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        cases hlu : l.root.lookup p with
        | none => simpa [hlu] using hacc
        | some pair =>
          obtain ⟨r, fl⟩ := pair
          cases fl with
          | false => simpa [hlu] using hacc
          | true =>
            dsimp only
            cases hins : acc.insertAfter id (.pane p r true) with
            | none => exact hacc
            | some out =>
              intro q hq hqfl
              have hperm := Floating.Tree.insertAfter_leaves hins
              rcases List.mem_append.mp (hperm.mem_iff.mp hq) with hqAcc | hqNew
              · exact hacc q hqAcc hqfl
              · simp only [Floating.Tree.leaves, List.mem_singleton] at hqNew
                subst hqNew
                exact hlu
    exact hinv overlays full (by intro q hq hfl; simp [full, Floating.Tree.leaves] at hq; subst hq; simp at hfl)

theorem resizeFloating_idempotent (g : Given) (st st' : State) (w : Window) (l : Floating.Layout)
    (size : Nat × Nat) (hopt : st'.options = st.options)
    (hsb : Panes.scrollbarExtra g st' w = Panes.scrollbarExtra g st w)
    (hfok : Panes.FloatingOK w) (hfl : w.floating = some l) :
    let w₁ := sizedWindow w size (some (g, st))
    ∀ l₁, w₁.floating = some l₁ → resizeFloating g st' w₁ l₁ size = some l₁ := by
  let cx := max 1 (min 10000 size.1)
  let cy := max 1 (min 10000 size.2)
  let b := Panes.paneBorder g st w
  let e := Panes.scrollbarExtra g st w
  have hcx : cx ≤ 10000 := by omega
  have hcy : cy ≤ 10000 := by omega
  have hndL : (l.root.leaves.map Prod.fst).Nodup := by
    have := hfok.unique l hfl
    simpa [Floating.Tree.paneClasses, List.map_map, Function.comp_def] using this
  have hndZ : l.zOrder.Nodup := by
    have hperm := (hfok.stack l hfl).trans (hfok.members l hfl).symm
    exact hperm.symm.nodup (hfok.unique l hfl)
  have htiledL : ∀ c, l.root.tiles = some c → WF c := hfok.tiled l hfl
  dsimp only
  intro l₁ hl₁
  have hrf1 : resizeFloating g st w l size = some l₁ := by
    simpa [sizedWindow, sizedWindowBase, hfl] using hl₁
  let status := Formats.paneStatus (Panes.zoomContext g) st w
  have hstatusEq : Formats.paneStatus (Panes.zoomContext g) st' (sizedWindow w size (some (g, st))) =
      status := by
    simp [status, Formats.paneStatus, Formats.optionNumber, hopt, sizedWindow, sizedWindowBase]
  have hpbEq : Panes.paneBorder g st' (sizedWindow w size (some (g, st))) = b := by
    simp [b, Panes.paneBorder, Panes.number, hopt, sizedWindow, sizedWindowBase]
  have hsbEq : Panes.scrollbarExtra g st' (sizedWindow w size (some (g, st))) = e := hsb
  by_cases hzoom : w.zoom.isSome = true
  · obtain ⟨hlpCls, hlpTiles, hlpLive⟩ := mixedUnzoom_props w l hzoom
    let plain := Panes.mixedUnzoom w l
    let lp := plain.floating.getD l
    have hndLp : (lp.root.leaves.map Prod.fst).Nodup := by
      have hids : lp.root.leaves.map Prod.fst = l.root.leaves.map Prod.fst := by
        have := congrArg (List.map Prod.fst) hlpCls
        simpa [Floating.Tree.paneClasses, List.map_map, Function.comp_def] using this
      rwa [hids]
    have htiledLp : ∀ c, lp.root.tiles = some c → WF c := by
      intro c hc; exact htiledL c (hlpTiles.symm.trans hc)
    by_cases hlen : w.panes.length ≤ 1
    · have hw1Zoom : (sizedWindow w size (some (g, st))).zoom = none := by
        simp [sizedWindow, sizedWindowBase, hzoom, Panes.zoom, Panes.unzoom, hlen]
      let fitted := (Panes.fitMixed g st lp cx cy b e).fixStatus status
      have hrf1' : some fitted = some l₁ := by
        simpa [resizeFloating, hzoom, Panes.mixedZoom, plain, Panes.mixedUnzoom, hlen, lp, fitted, status, cx, cy, b, e] using hrf1
      have hl1Eq : l₁ = fitted := (Option.some.inj hrf1').symm
      subst hl1Eq
      simp only [resizeFloating, hw1Zoom, Panes.mixedUnzoom, Bool.not_false, ↓reduceIte,
        Option.isSome_none, Bool.false_eq_true, hl₁, Option.getD_some, hstatusEq, hpbEq, hsbEq]
      exact congrArg some (fitMixed_fixStatus_idempotent g st st' lp status cx cy b e hopt hcx hcy hndLp htiledLp)
    · have hw1Zoom : (sizedWindow w size (some (g, st))).zoom.isSome = true := by
        simp [sizedWindow, hzoom, Panes.zoom, Panes.unzoom, hlen, sizedWindowBase]
      let fitted := (Panes.fitMixed g st lp cx cy b e).fixStatus status
      let target := Panes.mixedZoomTarget w
      have hplainLen : ¬ ({ plain with floating := some fitted } : Window).panes.length ≤ 1 := by
        simpa [plain, Panes.mixedUnzoom, hzoom] using hlen
      obtain ⟨live, hmzEq, hliveFrom⟩ := mixedZoom_leaves_from_root g st
        { plain with floating := some fitted } fitted target hplainLen
      have hrf1' : (Panes.mixedZoom g st { plain with floating := some fitted } fitted target).floating = some l₁ := by
        simpa [resizeFloating, hzoom, plain, lp, fitted, status, target, cx, cy, b, e] using hrf1
      rw [hmzEq] at hrf1'
      have hl1Eq : l₁ = { fitted with
        live := some (target, live)
        liveApplied := []
        zOrder := if fitted.root.isFloat target then fitted.zOrder.erase target ++ [target] else fitted.zOrder } :=
        (Option.some.inj hrf1').symm
      have hfittedCls : fitted.root.paneClasses = lp.root.paneClasses :=
        fitMixed_paneClasses g st lp cx cy b e
      have hndFitted : (fitted.root.leaves.map Prod.fst).Nodup := by
        have hids : fitted.root.leaves.map Prod.fst = lp.root.leaves.map Prod.fst := by
          have := congrArg (List.map Prod.fst) hfittedCls
          simpa [Floating.Tree.paneClasses, List.map_map, Function.comp_def] using this
        rwa [hids]
      have hfittedIdem : (Panes.fitMixed g st' fitted cx cy b e).fixStatus status = fitted :=
        fitMixed_fixStatus_idempotent g st st' lp status cx cy b e hopt hcx hcy hndLp htiledLp
      have hlpZ : lp.zOrder.Perm l.zOrder := by
        simp only [lp, plain, Panes.mixedUnzoom, hzoom, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.getD_some, Floating.Layout.fix]
        change (if l.root.isFloat target then
            if w.focus.active == target then target :: l.zOrder.erase target
            else l.insertRank target l.zOrder.length
            else l.zOrder).Perm l.zOrder
        by_cases hflT : l.root.isFloat target = true
        · simp only [hflT, ↓reduceIte]
          have hmemT : target ∈ l.zOrder := by
            have hmemCls : target ∈ l.root.paneClasses.map Prod.fst := by
              unfold Floating.Tree.isFloat at hflT
              cases hlu : l.root.lookup target with
              | none => simp [hlu] at hflT
              | some pair =>
                have hml := Floating.Tree.lookup_mem hlu
                exact List.mem_map.mpr ⟨(target, pair.2), List.mem_map.mpr ⟨(target, pair), hml, rfl⟩, rfl⟩
            exact (hfok.stack l hfl).mem_iff.mpr ((hfok.members l hfl).mem_iff.mp hmemCls)
          by_cases hact : (w.focus.active == target) = true
          · simp only [hact, ↓reduceIte]
            exact (List.perm_cons_erase hmemT).symm
          · have hactF : (w.focus.active == target) = false := by cases h : (w.focus.active == target) <;> simp_all
            simp only [hactF, Bool.false_eq_true, ↓reduceIte]
            exact Floating.Layout.insertRank_perm l target l.zOrder.length hmemT
        · have hflF : l.root.isFloat target = false := by cases h : l.root.isFloat target <;> simp_all
          simp only [hflF, Bool.false_eq_true, ↓reduceIte]
          exact List.Perm.refl _
      have hfittedZ : fitted.zOrder = lp.zOrder := fitMixed_zOrder g st lp cx cy b e
      have hndFittedZ : fitted.zOrder.Nodup := hfittedZ ▸ hlpZ.symm.nodup hndZ
      have htarget2 : Panes.mixedZoomTarget (sizedWindow w size (some (g, st))) = target := by
        simp [Panes.mixedZoomTarget, hl₁, hl1Eq]
      have hroot2 : live.leaves.foldl (fun root (id, rect, floating) =>
          if floating then root.editFloat id (fun _ => rect) else root) fitted.root = fitted.root :=
        foldl_editFloat_eq_self fitted.root live.leaves hndFitted hliveFrom
      have hl1Root : l₁.root = fitted.root := by rw [hl1Eq]
      let z3 := if l₁.root.isFloat target then
        if w.focus.active == target then target :: l₁.zOrder.erase target
        else l₁.insertRank target l₁.zOrder.length
        else l₁.zOrder
      have hplain2 : (Panes.mixedUnzoom (sizedWindow w size (some (g, st))) l₁).floating =
          some ({ fitted with live := none, liveApplied := [], zOrder := z3 }.fix) := by
        have hfocus : (sizedWindow w size (some (g, st))).focus = w.focus := rfl
        simp only [Panes.mixedUnzoom, hw1Zoom, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          htarget2, hfocus]
        apply congrArg some
        show ({ l₁ with
          root := match l₁.live with
            | none => l₁.root
            | some (_, (lv : Floating.Tree)) => lv.leaves.foldl (fun root (id, rect, floating) =>
                if floating = true then root.editFloat id (fun _ => rect) else root) l₁.root
          live := none
          liveApplied := []
          zOrder := z3 }).fix = ({ fitted with live := none, liveApplied := [], zOrder := z3 }).fix
        rw [hl1Eq]
        dsimp only
        rw [hroot2]
      have hfit2 : (Panes.fitMixed g st' ({ fitted with live := none, liveApplied := [], zOrder := z3 }.fix) cx cy b e).fixStatus status =
          { fitted with zOrder := z3 } := by
        have hliveNone : fitted.live = none := (fitMixed_live g st lp cx cy b e).trans hlpLive
        have hnoApplied : fitted.liveApplied = [] := by
          rw [show fitted.liveApplied = lp.liveApplied from fitMixed_fixStatus_liveApplied _ _ _ _ _ _ _ _]
          simp [lp, plain, Panes.mixedUnzoom, hzoom, Floating.Layout.fix]
        have heqF : ({ fitted with live := none, liveApplied := [], zOrder := z3 } : Floating.Layout) =
            { fitted with zOrder := z3 } := by
          generalize hf : fitted = f at hliveNone hnoApplied ⊢
          cases f
          simp_all
        rw [heqF]
        have hfixEq : ({ fitted with zOrder := z3 } : Floating.Layout).fix =
            { ({ fitted with zOrder := z3 } : Floating.Layout) with
              actual := ({ fitted with zOrder := z3 } : Floating.Layout).root.leaves.map
                (fun (id, geom, _) => (id, geom)) } := rfl
        rw [hfixEq, fitMixed_actual_comm g st' _ _ cx cy b e, fixStatus_actual_irrel,
          fitMixed_zOrder_comm_status g st' _ status cx cy _ b e, hfittedIdem]
      have hz4 : (if fitted.root.isFloat target then z3.erase target ++ [target] else z3) =
          l₁.zOrder := by
        by_cases hflT : fitted.root.isFloat target
        · have hl1Z : l₁.zOrder = fitted.zOrder.erase target ++ [target] := by
            rw [hl1Eq]; simp [hflT]
          have hndL1Z : l₁.zOrder.Nodup := by
            rw [hl1Z]
            exact List.nodup_append.mpr ⟨hndFittedZ.erase target, by simp,
              fun a ha b hb => by
                simp only [List.mem_singleton] at hb
                subst hb
                intro heq; subst heq; exact not_mem_erase_of_nodup hndFittedZ ha⟩
          have hz3Erase : z3.erase target = l₁.zOrder.erase target := by
            simp only [z3, hl1Root, hflT, ↓reduceIte]
            by_cases hact : w.focus.active == target
            · simp [hact]
            · simp only [hact, Bool.false_eq_true, ↓reduceIte, Floating.Layout.insertRank]
              exact erase_moveInOrder hndL1Z
          simp only [hflT, ↓reduceIte, hz3Erase, hl1Z, erase_append_self hndFittedZ]
        · simp [hflT, z3, hl1Root]
      have hw1Panes : (sizedWindow w size (some (g, st))).panes = w.panes := rfl
      have hplain2Panes : ¬ ({ Panes.mixedUnzoom (sizedWindow w size (some (g, st))) l₁ with
          floating := some { fitted with zOrder := z3 } } : Window).panes.length ≤ 1 := by
        simpa [Panes.mixedUnzoom, hw1Zoom, hw1Panes] using hlen
      simp only [resizeFloating, hw1Zoom, ↓reduceIte, hplain2, Option.getD_some, hstatusEq, hpbEq, hsbEq,
        show max 1 (min 10000 size.1) = cx from rfl, show max 1 (min 10000 size.2) = cy from rfl,
        htarget2, hfit2]
      simp only [Panes.mixedZoom, hplain2Panes, ↓reduceIte]
      have hplain2PanesEq : (Panes.mixedUnzoom (sizedWindow w size (some (g, st))) l₁).panes = w.panes := by
        simp [Panes.mixedUnzoom, hw1Zoom, hw1Panes]
      have hplain1PanesEq : plain.panes = w.panes := by
        simp [plain, Panes.mixedUnzoom, hzoom]
      have hliveEq : live =
          ((w.panes.map Pane.id).filter
            (fun p => p != target && fitted.overZoom.contains p)).foldl (fun tree p =>
            match fitted.root.lookup p with
            | some (r, true) => (tree.insertAfter target (.pane p r true)).getD tree
            | _ => tree) (Floating.Tree.pane target ⟨0, 0, fitted.width, fitted.height⟩ false) := by
        simp only [Panes.mixedZoom, hplainLen, ↓reduceIte, Option.some.injEq] at hmzEq
        have := congrArg Floating.Layout.live hmzEq
        simp only [Option.some.injEq, Prod.mk.injEq, hplain1PanesEq] at this
        exact this.2.symm
      simp only [hplain2PanesEq, hz4, Option.some.injEq]
      rw [hl1Eq]
      exact congrArg (fun lv => { fitted with
        live := some (target, lv)
        liveApplied := []
        zOrder := if fitted.root.isFloat target then fitted.zOrder.erase target ++ [target] else fitted.zOrder })
        hliveEq.symm
  · have hzoomF : w.zoom.isSome = false := by cases h : w.zoom.isSome <;> simp_all
    have hw1Zoom : (sizedWindow w size (some (g, st))).zoom = none := by
      simp [sizedWindow, hzoomF]
    have hrf1' : some ((Panes.fitMixed g st l cx cy b e).fixStatus status) = some l₁ := by
      simpa [resizeFloating, hzoomF, Panes.mixedUnzoom, hfl, status, cx, cy, b, e] using hrf1
    have hl1Eq : l₁ = (Panes.fitMixed g st l cx cy b e).fixStatus status := (Option.some.inj hrf1').symm
    subst hl1Eq
    simp only [resizeFloating, hw1Zoom, Panes.mixedUnzoom, Option.isSome_none, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, hl₁, Option.getD_some, hstatusEq, hpbEq, hsbEq]
    exact congrArg some (fitMixed_fixStatus_idempotent g st st' l status cx cy b e hopt hcx hcy hndL htiledL)

theorem sizedWindow_idempotent (g : Given) (st st' : State) (w : Window) (size : Nat × Nat)
    (hopt : st'.options = st.options) (hstyles : st'.scrollbarStyles = st.scrollbarStyles)
    (wf : WF w.layout.root) (hfok : Panes.FloatingOK w) :
    let w₁ := sizedWindow w size (some (g, st))
    sizedWindow w₁ size (some (g, st')) = w₁ := by
  dsimp only
  let w₁ := sizedWindow w size (some (g, st))
  have hpb : Panes.paneBorder g st' w₁ = Panes.paneBorder g st w := by
    simp [Panes.paneBorder, Panes.number, hopt, w₁, sizedWindow, sizedWindowBase]
  have hsb : Panes.scrollbarExtra g st' w₁ = Panes.scrollbarExtra g st w :=
    ScrollbarGeometry.extra_congr (Panes.zoomContext g) hopt (by rw [hstyles]; rfl) rfl rfl rfl
  have hlay : { resizeLayout w₁ size (some (g, st')) with manual := w₁.layout.manual } = w₁.layout := by
    change { Panes.resizeBorderStep (Panes.paneBorder g st' w₁) w₁.layout (boundedResize size)
        (Panes.scrollbarExtra g st' w₁) with manual := w₁.layout.manual } = w₁.layout
    rw [hpb, hsb]
    exact resizeBorderStep_window_idempotent (Panes.paneBorder g st w) w.layout
      (Panes.scrollbarExtra g st w) wf (boundedResize_bounds size) w.layout.manual
  have hfl : (w₁.floating.bind fun l => resizeFloating g st' w₁ l size) = w₁.floating := by
    cases hwf : w.floating with
    | none =>
      have : w₁.floating = none := by simp [w₁, sizedWindow, sizedWindowBase, hwf]
      simp [this]
    | some l =>
      cases hl₁ : w₁.floating with
      | none => rfl
      | some l₁ =>
        simp only [Option.bind_some]
        exact resizeFloating_idempotent g st st' w l size hopt hsb hfok hwf l₁ hl₁
  have hbase : sizedWindowBase w₁ size (some (g, st')) = w₁ := by
    unfold sizedWindowBase
    simp only [Option.elim_some, hlay, hfl]
  have hzr : Panes.zoomRects g st' (Panes.unzoom w₁) none
      (Panes.zoomBars (Panes.zoomContext g) st' (Panes.unzoom w₁)) =
      Panes.zoomRects g st (Panes.unzoom w₁) none (Panes.zoomBars (Panes.zoomContext g) st (Panes.unzoom w₁)) := by
    simp [Panes.zoomRects, Panes.zoomBars, ScrollbarGeometry.onLeft, ScrollbarGeometry.cachedDimensions,
      ScrollbarGeometry.effectiveStyle, Formats.paneStatus, Formats.optionNumber, hopt, hstyles]
  have hstep : sizedWindow w₁ size (some (g, st')) =
      { w₁ with zoom := if w₁.zoom.isSome then (Panes.zoom g st' (Panes.unzoom w₁)).zoom else none } := by
    unfold sizedWindow
    rw [hbase]
    rfl
  rw [hstep]
  cases hz1 : w₁.zoom with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [← hz1]
  | some rects =>
    have hzoomW : w.zoom.isSome = true := sizedWindow_zoomed w size (some (g, st)) (by simp [w₁, hz1])
    have hlen : ¬ w.panes.length ≤ 1 := by
      intro hle
      have hnone : w₁.zoom = none := by
        simp [w₁, sizedWindow, hzoomW, Panes.zoom, Panes.unzoom, hle, sizedWindowBase]
      rw [hnone] at hz1
      cases hz1
    have hlenW1 : ¬ w₁.panes.length ≤ 1 := by
      simpa [w₁, sizedWindow, sizedWindowBase] using hlen
    have hrects : rects = Panes.zoomRects g st (Panes.unzoom w₁) none
        (Panes.zoomBars (Panes.zoomContext g) st (Panes.unzoom w₁)) := by
      have h1 : w₁.zoom = (Panes.zoom g st (Panes.unzoom (sizedWindowBase w size (some (g, st))))).zoom := by
        simp [w₁, sizedWindow, hzoomW]
      have hunz : Panes.unzoom (sizedWindowBase w size (some (g, st))) = Panes.unzoom w₁ := by
        simp [w₁, sizedWindow, Panes.unzoom]
      rw [hunz] at h1
      have h2 : (Panes.zoom g st (Panes.unzoom w₁)).zoom = some (Panes.zoomRects g st (Panes.unzoom w₁) none
          (Panes.zoomBars (Panes.zoomContext g) st (Panes.unzoom w₁))) := by
        unfold Panes.zoom
        have hzNone : (Panes.unzoom w₁).zoom = none := rfl
        have hlenU : ¬ (Panes.unzoom w₁).panes.length ≤ 1 := hlenW1
        simp [hzNone, hlenU]
      exact Option.some.inj (hz1.symm.trans (h1.trans h2))
    have hzPrime : (Panes.zoom g st' (Panes.unzoom w₁)).zoom = some rects := by
      unfold Panes.zoom
      have hzNone : (Panes.unzoom w₁).zoom = none := rfl
      have hlenU : ¬ (Panes.unzoom w₁).panes.length ≤ 1 := hlenW1
      simp [hzNone, hlenU, hzr, hrects]
    simp only [Option.isSome_some, ↓reduceIte, hzPrime]
    rw [← hz1]

def effectiveMinWidth (g : Given) (st : State) (w : Window) : Nat :=
  floorWidth (Panes.scrollbarExtra g st w) w.layout.root

theorem effectiveMinWidth_zero (g : Given) (st : State) (w : Window) (wf : WF w.layout.root)
    (hoff : Panes.scrollbarExtra g st w = 0) :
    effectiveMinWidth g st w = minSize .lr w.layout.root := by
  simp [effectiveMinWidth, hoff, floorWidth_zero wf]

theorem effectiveMinWidth_ge_minSize (g : Given) (st : State) (w : Window) (wf : WF w.layout.root) :
    minSize .lr w.layout.root ≤ effectiveMinWidth g st w :=
  floorWidth_ge_minSize (Panes.scrollbarExtra g st w) wf

theorem effectiveMinWidth_eq_minSizeAt (g : Given) (st : State) (w : Window) (wf : WF w.layout.root)
    (hleaves : Tmuxspec.LeavesAtLeast (1 + Panes.scrollbarExtra g st w) .lr w.layout.root) :
    effectiveMinWidth g st w = Tmuxspec.minSizeAt (Panes.scrollbarExtra g st w) .lr w.layout.root :=
  floorWidth_eq_minSizeAt wf hleaves

theorem scrollbar_reserve_of_minWidth (left : Bool) (extra : Nat) (r : Rect)
    (h : 1 + extra ≤ r.w) :
    (ScrollbarGeometry.reserve left extra r).w = r.w - extra ∧
    1 ≤ (ScrollbarGeometry.reserve left extra r).w := by
  unfold ScrollbarGeometry.reserve
  dsimp only
  have hmin : min extra (r.w - 1) = extra := Nat.min_eq_left (by omega)
  rw [hmin]
  exact ⟨by omega, by omega⟩

theorem sizedWindow_size (g : Given) (st : State) (w : Window) (req : Nat × Nat)
    (wf : WF w.layout.root)
    (hborder : Panes.paneBorder g st w = none)
    (hfloat : w.floating = none) :
    let w' := sizedWindow w req (some (g, st))
    w'.layout.root.sx = max (max 1 (min 10000 req.1)) (effectiveMinWidth g st w) ∧
    w'.layout.root.sy = max (max 1 (min 10000 req.2)) (minSize .tb w.layout.root) ∧
    w'.layout.manual = w.layout.manual ∧
    Formats.floatingWindowSize w' = (w'.layout.root.sx, w'.layout.root.sy) := by
  have hstep := resizeBorderStep_window_none w.layout (Panes.scrollbarExtra g st w) (boundedResize_bounds req)
  obtain ⟨hx, hy⟩ := sz_resizeWindow_floor (extra := Panes.scrollbarExtra g st w)
    (sx := max 1 (min 10000 req.1)) (sy := max 1 (min 10000 req.2)) wf
  simp [sizedWindow, sizedWindowBase, resizeLayout, hborder, hfloat, boundedResize, hstep, hx, hy,
    effectiveMinWidth, Formats.floatingWindowSize]

theorem sizedWindow_size_border (g : Given) (st : State) (w : Window) (req : Nat × Nat)
    {top : Bool} (wf : WF w.layout.root)
    (wfSub : WF (w.layout.root.mapBorderHeight top (· - 1)))
    (hborder : Panes.paneBorder g st w = some top)
    (hfloat : w.floating = none) :
    let w' := sizedWindow w req (some (g, st))
    w'.layout.root.sx = max (max 1 (min 10000 req.1)) (effectiveMinWidth g st w) ∧
    w'.layout.root.sy = max (max 1 (min 10000 req.2)) (minSize .tb w.layout.root + 1) ∧
    w'.layout.manual = w.layout.manual ∧
    Formats.floatingWindowSize w' = (w'.layout.root.sx, w'.layout.root.sy) := by
  obtain ⟨hx, hy⟩ := resizeBorderStep_window_size_border top w.layout
    (Panes.scrollbarExtra g st w) wf wfSub (boundedResize_bounds req)
  simp [sizedWindow, sizedWindowBase, resizeLayout, hborder, hfloat, boundedResize, hx, hy,
    effectiveMinWidth, Formats.floatingWindowSize]

theorem sizedWindow_mixed_size (g : Given) (st : State) (w : Window) {l : Floating.Layout} {tile : Cell}
    (req : Nat × Nat) (hfl : w.floating = some l) (hzoom : w.zoom = none)
    (hborder : Panes.paneBorder g st w = none) (htiles : l.root.tiles = some tile)
    (hfok : Panes.FloatingOK w) :
    let w' := sizedWindow w req (some (g, st))
    Formats.floatingWindowSize w' =
      (max (max 1 (min 10000 req.1)) (floorWidth (Panes.scrollbarExtra g st w) tile),
       max (max 1 (min 10000 req.2)) (minSize .tb tile)) := by
  have hnd : (l.root.leaves.map Prod.fst).Nodup := by
    have := hfok.unique l hfl
    simpa [Floating.Tree.paneClasses, List.map_map, Function.comp_def] using this
  have hwf : WF tile := hfok.tiled l hfl tile htiles
  obtain ⟨hx, hy⟩ := fitMixed_size g st l (max 1 (min 10000 req.1)) (max 1 (min 10000 req.2))
    (Panes.scrollbarExtra g st w) htiles hnd hwf
  simp only [sizedWindow, sizedWindowBase, resizeFloating, hfl, hzoom, hborder, Panes.mixedUnzoom,
    Option.isSome_none, Bool.false_eq_true, Bool.not_false, ↓reduceIte, Option.elim_some,
    Option.bind_some, Option.getD_some, Formats.floatingWindowSize, Floating.Layout.fixStatus, hx, hy]

theorem applyResizePlan_cons_state_none {st : State} {k : Nat} {size : Nat × Nat}
    {rest : ResizePlan} {g : Option Given} (h : windowById st k = none) :
    (applyResizePlan st ((k, size) :: rest) g).1.state = (applyResizePlan st rest g).1.state := by
  rw [applyResizePlan]
  split
  · rfl
  · rename_i w found
    rw [h] at found
    cases found

theorem applyResizePlan_cons_state_some {st : State} {k : Nat} {size : Nat × Nat}
    {rest : ResizePlan} {g : Option Given} {w : Window} (h : windowById st k = some w) :
    (applyResizePlan st ((k, size) :: rest) g).1.state =
      (applyResizePlan (resizeOne st w (List.mem_of_find?_eq_some h) size g).state rest g).1.state := by
  rw [applyResizePlan]
  split
  · rename_i hnone
    rw [h] at hnone
    cases hnone
  · rename_i w' found
    have hw : w' = w := Option.some.inj (found.symm.trans h)
    subst hw
    cases hrec : applyResizePlan (resizeOne st w' (List.mem_of_find?_eq_some found) size g).state rest g
    simp [Clients.Change.next, hrec]

theorem applyResizePlan_window_not_mem (g : Option Given) (st : State) (plan : ResizePlan)
    (id : Nat) (hnot : id ∉ plan.map Prod.fst) :
    windowById (applyResizePlan st plan g).1.state id = windowById st id := by
  induction plan generalizing st with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k, size⟩ := entry
    have hne : id ≠ k := fun h => hnot (by simp [h])
    have hnotRest : id ∉ rest.map Prod.fst := fun h => hnot (by simp [h])
    cases hfound : windowById st k with
    | none =>
      rw [applyResizePlan_cons_state_none hfound]
      exact ih st hnotRest
    | some w =>
      rw [applyResizePlan_cons_state_some hfound, ih _ hnotRest]
      have hwk : w.id = k := by simpa [windowById] using List.find?_some hfound
      have hneW : id ≠ (sizedWindow w size (g.map (·, st))).id := by
        simpa [sizedWindow, sizedWindowBase, hwk] using hne
      exact windowById_replaceWindow_ne hneW

theorem applyResizePlan_window_fixed (g : Given) (st : State) {w : Window} {req : Nat × Nat}
    (hwf : WF w.layout.root) (hfok : Panes.FloatingOK w) :
    ∀ (p : ResizePlan) (s : State), WellFormed s →
      s.options = st.options → s.scrollbarStyles = st.scrollbarStyles →
      windowById s w.id = some (sizedWindow w req (some (g, st))) →
      (∀ s', (w.id, s') ∈ p → s' = req) →
      windowById (applyResizePlan s p (some g)).1.state w.id =
        some (sizedWindow w req (some (g, st))) := by
  intro p
  induction p with
  | nil => intro s _ _ _ hwin _; exact hwin
  | cons item tail ih =>
    intro s hws hopt hstyles hwin hall
    obtain ⟨kid, ksz⟩ := item
    by_cases hsame : kid = w.id
    · subst hsame
      have hkeq : ksz = req := hall ksz (by simp)
      subst ksz
      rw [applyResizePlan_cons_state_some hwin]
      let ch := resizeOne s (sizedWindow w req (some (g, st)))
        (List.mem_of_find?_eq_some hwin) req (some g)
      have hidem := sizedWindow_idempotent g st s w req hopt hstyles hwf hfok
      have hwin' : windowById ch.state w.id = some (sizedWindow w req (some (g, st))) := by
        have hmemId : (sizedWindow w req (some (g, st))).id ∈ s.windows.map Window.id :=
          List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hwin, rfl⟩
        have hr := windowById_replaceWindow_eq
          (w := sizedWindow (sizedWindow w req (some (g, st))) req (some (g, s)))
          hws (by simpa [sizedWindow, sizedWindowBase] using hmemId)
        have hwid : (sizedWindow w req (some (g, st))).id = w.id := rfl
        simpa [ch, resizeOne_windowById, hidem, hwid] using hr
      exact ih ch.state (ch.wellFormed hws) hopt hstyles hwin'
        (fun s' hs' => hall s' (List.mem_cons_of_mem _ hs'))
    · cases hfoundOther : windowById s kid with
      | none =>
        rw [applyResizePlan_cons_state_none hfoundOther]
        exact ih s hws hopt hstyles hwin (fun s' hs' => hall s' (List.mem_cons_of_mem _ hs'))
      | some wOther =>
        rw [applyResizePlan_cons_state_some hfoundOther]
        let ch := resizeOne s wOther (List.mem_of_find?_eq_some hfoundOther) ksz (some g)
        have hwoId : wOther.id = kid := by simpa [windowById] using List.find?_some hfoundOther
        have hne : w.id ≠ (sizedWindow wOther ksz (some (g, s))).id := by
          simpa [sizedWindow, sizedWindowBase, hwoId] using Ne.symm hsame
        have hwin' : windowById ch.state w.id = some (sizedWindow w req (some (g, st))) := by
          simpa [ch, resizeOne_windowById, windowById_replaceWindow_ne hne] using hwin
        exact ih ch.state (ch.wellFormed hws) hopt hstyles hwin'
          (fun s' hs' => hall s' (List.mem_cons_of_mem _ hs'))

theorem applyResizePlan_window_mem (g : Given) (st : State) (plan : ResizePlan)
    (wf : WellFormed st) (hfunc : FunctionalPlan plan)
    {w : Window} (hmem : w ∈ st.windows) (hwf : WF w.layout.root) (hfok : Panes.FloatingOK w)
    {req : Nat × Nat} (hin : (w.id, req) ∈ plan) :
    windowById (applyResizePlan st plan (some g)).1.state w.id =
      some (sizedWindow w req (some (g, st))) := by
  induction plan generalizing st w with
  | nil => cases hin
  | cons entry rest ih =>
    obtain ⟨k, size⟩ := entry
    have hfuncRest : FunctionalPlan rest :=
      fun id s₁ s₂ h1 h2 => hfunc id s₁ s₂ (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
    by_cases hk : k = w.id
    · subst hk
      have hsEq : size = req := hfunc w.id size req (by simp) hin
      subst size
      have hfound : windowById st w.id = some w := windowById_mem wf hmem
      rw [applyResizePlan_cons_state_some hfound]
      let change := resizeOne st w (List.mem_of_find?_eq_some hfound) req (some g)
      have hwin1 : windowById change.state w.id = some (sizedWindow w req (some (g, st))) := by
        have hmemId : w.id ∈ st.windows.map Window.id := List.mem_map.mpr ⟨w, hmem, rfl⟩
        have hwid : (sizedWindow w req (some (g, st))).id = w.id := rfl
        simpa [change, resizeOne_windowById, hwid] using windowById_replaceWindow_eq
          (w := sizedWindow w req (some (g, st))) wf hmemId
      exact applyResizePlan_window_fixed g st hwf hfok rest change.state
        (change.wellFormed wf) rfl rfl hwin1
        (fun s' hs' => hfunc w.id s' req (List.mem_cons_of_mem _ hs') (by simp))
    · have hinRest : (w.id, req) ∈ rest := by
        rcases List.mem_cons.mp hin with heq | h
        · exact absurd (congrArg Prod.fst heq).symm hk
        · exact h
      cases hfoundOther : windowById st k with
      | none =>
        rw [applyResizePlan_cons_state_none hfoundOther]
        exact ih st wf hfuncRest hmem hwf hfok hinRest
      | some wOther =>
        rw [applyResizePlan_cons_state_some hfoundOther]
        let ch := resizeOne st wOther (List.mem_of_find?_eq_some hfoundOther) size (some g)
        have hwoId : wOther.id = k := by simpa [windowById] using List.find?_some hfoundOther
        have hne : w.id ≠ (sizedWindow wOther size (some (g, st))).id := by
          simpa [sizedWindow, sizedWindowBase, hwoId] using Ne.symm hk
        have hmem' : w ∈ ch.state.windows := by
          change w ∈ st.windows.map (fun old =>
            if old.id == (sizedWindow wOther size (some (g, st))).id
            then sizedWindow wOther size (some (g, st)) else old)
          exact List.mem_map.mpr ⟨w, hmem, by simp [beq_eq_false_iff_ne.mpr hne]⟩
        have hrec := ih ch.state (ch.wellFormed wf) hfuncRest hmem' hwf hfok hinRest
        rwa [sizedWindow_options_congr g (st₁ := ch.state) (st₂ := st) rfl rfl] at hrec

theorem floatingOK_of_none {w : Window} (h : w.floating = none) : Panes.FloatingOK w :=
  ⟨by simp [h], by simp [h], by simp [h], by simp [h], by simp [h], by simp [h], by simp [h], by simp [h]⟩

theorem resizeAll_manual_size (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my)) :
    ∃ edit ev w' req,
      resizeAll g st ids = .ok (edit, ev) ∧
      windowById edit.state w.id = some w' ∧
      applyCaps (some (mx, my)) (windowCaps g st w) = some req ∧
      w'.layout.manual = some (mx, my) ∧
      w'.layout.root.sx = max (max 1 (min 10000 req.1)) (effectiveMinWidth g st w) ∧
      w'.layout.root.sy = max (max 1 (min 10000 req.2)) (minSize .tb w.layout.root) ∧
      Formats.floatingWindowSize w' = (w'.layout.root.sx, w'.layout.root.sy) := by
  have hpanes : w.panes ≠ [] := by
    intro h0
    have hact := (wf.windowsValid w hmem).activePane
    simp [h0] at hact
  obtain ⟨plan, hplan⟩ := planResize_ok_of_validModes g st ids hvalid
  obtain ⟨req, hsz, _, _, _, _, _⟩ := sizeFor_manual g st w hpanes hmode hmanual
  have hcaps : applyCaps (some (mx, my)) (windowCaps g st w) = some req := by
    have heq := sizeFor_manual_eq g st w hpanes hmode
    rw [hmanual] at heq
    exact Except.ok.inj (heq.symm.trans hsz)
  have hin : (w.id, req) ∈ plan :=
    (mem_planResize_iff hplan w.id req).mpr ⟨hid, w, windowById_mem wf hmem, hsz⟩
  have hwin := applyResizePlan_window_mem g st plan wf (planResize_functional hplan)
    hmem hwf (floatingOK_of_none hfloat) hin
  obtain ⟨hsx, hsy, hman, hfws⟩ := sizedWindow_size g st w req hwf hborder hfloat
  exact ⟨(applyResizePlan st plan (some g)).1, (applyResizePlan st plan (some g)).2,
    sizedWindow w req (some (g, st)), req,
    resizeAll_of_planResize hplan, hwin, hcaps, hman.trans hmanual, hsx, hsy, hfws⟩

theorem resizeAll_manual_exact (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my))
    (hnocap : windowCaps g st w = [])
    (hbounds : Layout.WindowSizeInBounds mx my)
    (hreachX : effectiveMinWidth g st w ≤ mx)
    (hreachY : minSize .tb w.layout.root ≤ my) :
    ∃ edit ev w',
      resizeAll g st ids = .ok (edit, ev) ∧
      windowById edit.state w.id = some w' ∧
      w'.layout.manual = some (mx, my) ∧
      w'.layout.root.sx = mx ∧ w'.layout.root.sy = my := by
  obtain ⟨edit, ev, w', req, hres, hwin, hcaps, hman, hsx, hsy, _⟩ :=
    resizeAll_manual_size g st ids wf hvalid hmem hid hwf hfloat hborder hmode hmanual
  rw [hnocap, applyCaps_nil] at hcaps
  have hreq : req = (mx, my) := (Option.some.inj hcaps).symm
  subst hreq
  unfold Layout.WindowSizeInBounds Layout.windowMinimum Layout.windowMaximum at hbounds
  obtain ⟨h1, h2, h3, h4⟩ := hbounds
  exact ⟨edit, ev, w', hres, hwin, hman, by omega, by omega⟩

theorem resizeAll_manual_min (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my))
    (hnocap : windowCaps g st w = [])
    (hsmallX : max 1 (min 10000 mx) ≤ effectiveMinWidth g st w)
    (hsmallY : max 1 (min 10000 my) ≤ minSize .tb w.layout.root) :
    ∃ edit ev w',
      resizeAll g st ids = .ok (edit, ev) ∧
      windowById edit.state w.id = some w' ∧
      w'.layout.root.sx = effectiveMinWidth g st w ∧
      w'.layout.root.sy = minSize .tb w.layout.root ∧
      Cell.check (Panes.scrollbarExtra g st w) .lr w'.layout.root = 0 ∧
      check 0 .tb w'.layout.root = 0 := by
  have hpanes : w.panes ≠ [] := by
    intro h0; have hact := (wf.windowsValid w hmem).activePane; simp [h0] at hact
  obtain ⟨plan, hp⟩ := planResize_ok_of_validModes g st ids hvalid
  have hsz : sizeFor g st w = .ok (some (mx, my)) := by
    rw [sizeFor_manual_uncapped g st w hpanes hmode hnocap, hmanual]
  have hin : (w.id, (mx, my)) ∈ plan :=
    (mem_planResize_iff hp w.id (mx, my)).mpr ⟨hid, w, windowById_mem wf hmem, hsz⟩
  have hwin := applyResizePlan_window_mem g st plan wf (planResize_functional hp)
    hmem hwf (floatingOK_of_none hfloat) hin
  obtain ⟨hsx, hsy, _, _⟩ := sizedWindow_size g st w (mx, my) hwf hborder hfloat
  have htbEq := sz_eq_minSize_add_check .tb w.layout.root hwf
  simp only [Cell.sz, Tmuxspec.pick] at htbEq
  obtain ⟨hcx, hcy⟩ := Tmuxspec.resizeWindow_check_zero (extra := Panes.scrollbarExtra g st w)
    (sx := max 1 (min 10000 mx)) (sy := max 1 (min 10000 my)) (c := w.layout.root) hwf hsmallX (by omega)
  have hroot : (sizedWindow w (mx, my) (some (g, st))).layout.root =
      Tmuxspec.resizeWindow (Panes.scrollbarExtra g st w) (max 1 (min 10000 mx)) (max 1 (min 10000 my)) w.layout.root := by
    simp [sizedWindow, sizedWindowBase, resizeLayout, hborder, boundedResize,
      resizeBorderStep_window_none _ _ (boundedResize_bounds (mx, my))]
  exact ⟨(applyResizePlan st plan (some g)).1, (applyResizePlan st plan (some g)).2,
    sizedWindow w (mx, my) (some (g, st)), resizeAll_of_planResize hp, hwin,
    by omega, by omega, hroot.symm ▸ hcx, hroot.symm ▸ hcy⟩

theorem resizeAll_manual_cap10000 (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my))
    (hnocap : windowCaps g st w = [])
    (hbigX : 10000 ≤ mx) (hbigY : 10000 ≤ my)
    (hminX : effectiveMinWidth g st w ≤ 10000)
    (hminY : minSize .tb w.layout.root ≤ 10000) :
    ∃ edit ev w',
      resizeAll g st ids = .ok (edit, ev) ∧
      windowById edit.state w.id = some w' ∧
      w'.layout.manual = some (mx, my) ∧
      w'.layout.root.sx = 10000 ∧ w'.layout.root.sy = 10000 := by
  obtain ⟨edit, ev, w', req, hres, hwin, hcaps, hman, hsx, hsy, _⟩ :=
    resizeAll_manual_size g st ids wf hvalid hmem hid hwf hfloat hborder hmode hmanual
  rw [hnocap, applyCaps_nil] at hcaps
  have hreq : req = (mx, my) := (Option.some.inj hcaps).symm
  subst hreq
  exact ⟨edit, ev, w', hres, hwin, hman, by omega, by omega⟩

theorem resizeAll_manual_clientCap (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat} {cap : Nat × Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my))
    (hcap : cap ∈ windowCaps g st w) :
    ∃ edit ev w',
      resizeAll g st ids = .ok (edit, ev) ∧
      windowById edit.state w.id = some w' ∧
      w'.layout.manual = some (mx, my) ∧
      w'.layout.root.sx ≤ max (max 1 (min 10000 cap.1)) (effectiveMinWidth g st w) ∧
      w'.layout.root.sy ≤ max (max 1 (min 10000 cap.2)) (minSize .tb w.layout.root) := by
  obtain ⟨edit, ev, w', req, hres, hwin, hcaps, hman, hsx, hsy, _⟩ :=
    resizeAll_manual_size g st ids wf hvalid hmem hid hwf hfloat hborder hmode hmanual
  obtain ⟨res, hcapEq, hle1, hle2⟩ := applyCaps_of_mem (base := some (mx, my)) hcap
  have hreq : req = res := Option.some.inj (hcaps.symm.trans hcapEq)
  subst hreq
  exact ⟨edit, ev, w', hres, hwin, hman, by omega, by omega⟩

theorem resizeAll_manual_border (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat} {top : Bool}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (wfSub : WF (w.layout.root.mapBorderHeight top (· - 1)))
    (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = some top)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my))
    (hnocap : windowCaps g st w = []) :
    ∃ edit ev w',
      resizeAll g st ids = .ok (edit, ev) ∧
      windowById edit.state w.id = some w' ∧
      w'.layout.root.sx = max (max 1 (min 10000 mx)) (effectiveMinWidth g st w) ∧
      w'.layout.root.sy = max (max 1 (min 10000 my)) (minSize .tb w.layout.root + 1) := by
  have hpanes : w.panes ≠ [] := by
    intro h0; have hact := (wf.windowsValid w hmem).activePane; simp [h0] at hact
  obtain ⟨plan, hplan⟩ := planResize_ok_of_validModes g st ids hvalid
  have hsz : sizeFor g st w = .ok (some (mx, my)) := by
    rw [sizeFor_manual_uncapped g st w hpanes hmode hnocap, hmanual]
  have hin : (w.id, (mx, my)) ∈ plan :=
    (mem_planResize_iff hplan w.id (mx, my)).mpr ⟨hid, w, windowById_mem wf hmem, hsz⟩
  have hwin := applyResizePlan_window_mem g st plan wf (planResize_functional hplan)
    hmem hwf (floatingOK_of_none hfloat) hin
  obtain ⟨hsx, hsy, _, _⟩ := sizedWindow_size_border g st w (mx, my) hwf wfSub hborder hfloat
  exact ⟨(applyResizePlan st plan (some g)).1, (applyResizePlan st plan (some g)).2,
    sizedWindow w (mx, my) (some (g, st)),
    resizeAll_of_planResize hplan, hwin, hsx, hsy⟩

theorem mem_dueSizes_of_ready {st : State} {plan : ResizePlan} {w : Window} {req : Nat × Nat}
    (hmem : w ∈ st.windows) (hready : readyDeferredSize st w.id = true)
    (hlook : plan.lookup w.id = some req) :
    (w.id, req) ∈ dueSizes st plan := by
  unfold dueSizes
  exact List.mem_filterMap.mpr ⟨w, hmem, by simp [hready, hlook]⟩

theorem not_mem_dueSizes_of_not_ready {st : State} {plan : ResizePlan} {id : Nat}
    (hnot : readyDeferredSize st id = false) :
    id ∉ (dueSizes st plan).map Prod.fst := by
  intro hm
  obtain ⟨⟨k, s⟩, hpair, hfst⟩ := List.mem_map.mp hm
  simp only at hfst
  subst hfst
  obtain ⟨w, _, hfm⟩ := List.mem_filterMap.mp hpair
  by_cases hr : readyDeferredSize st w.id = true
  · simp only [hr, ↓reduceIte] at hfm
    cases hlu : plan.lookup w.id with
    | none => simp [hlu] at hfm
    | some v =>
      simp only [hlu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfm
      rw [hfm.1] at hr
      simp [hnot] at hr
  · simp [hr] at hfm

theorem recalculate_size (g : Given) (st : State) (plan : ResizePlan)
    {w : Window} {req : Nat × Nat}
    (wf : WellFormed st) (hmem : w ∈ st.windows)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hready : readyDeferredSize st w.id = true)
    (hlook : plan.lookup w.id = some req) :
    ∃ w', windowById (recalculate g st plan).change.state w.id = some w' ∧
      w'.layout.manual = w.layout.manual ∧
      w'.layout.root.sx = max (max 1 (min 10000 req.1)) (effectiveMinWidth g st w) ∧
      w'.layout.root.sy = max (max 1 (min 10000 req.2)) (minSize .tb w.layout.root) ∧
      Formats.floatingWindowSize w' = (w'.layout.root.sx, w'.layout.root.sy) := by
  have hin := mem_dueSizes_of_ready hmem hready hlook
  have hwin := applyResizePlan_window_mem g st (dueSizes st plan) wf
    (dueSizes_functional wf plan) hmem hwf (floatingOK_of_none hfloat) hin
  obtain ⟨hsx, hsy, hman, hfws⟩ := sizedWindow_size g st w req hwf hborder hfloat
  exact ⟨sizedWindow w req (some (g, st)), hwin, hman, hsx, hsy, hfws⟩

theorem recalculate_not_ready_unchanged (g : Given) (st : State) (plan : ResizePlan)
    {w : Window} (wf : WellFormed st) (hmem : w ∈ st.windows)
    (hnot : readyDeferredSize st w.id = false) :
    windowById (recalculate g st plan).change.state w.id = some w := by
  unfold recalculate
  rw [applyResizePlan_window_not_mem (some g) st (dueSizes st plan) w.id
    (not_mem_dueSizes_of_not_ready hnot)]
  exact windowById_mem wf hmem

theorem lookup_of_functional_mem {plan : ResizePlan} {id : Nat} {req : Nat × Nat}
    (hfunc : FunctionalPlan plan) (hin : (id, req) ∈ plan) :
    plan.lookup id = some req := by
  induction plan with
  | nil => cases hin
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    simp only [List.lookup_cons]
    by_cases hk : id = k
    · subst hk
      have hv : v = req := hfunc id v req (by simp) hin
      simp [hv]
    · have hbeq : (id == k) = false := beq_eq_false_iff_ne.mpr hk
      have hinRest : (id, req) ∈ rest := by
        rcases List.mem_cons.mp hin with heq | h
        · exact absurd (congrArg Prod.fst heq) hk
        · exact h
      simp only [hbeq]
      exact ih (fun x a b h1 h2 => hfunc x a b (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)) hinRest

theorem recalculate_manual_from_planResize (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my))
    (hready : readyDeferredSize st w.id = true) :
    ∃ plan w' req,
      planResize g st ids = .ok plan ∧
      windowById (recalculate g st plan).change.state w.id = some w' ∧
      applyCaps (some (mx, my)) (windowCaps g st w) = some req ∧
      w'.layout.manual = some (mx, my) ∧
      w'.layout.root.sx = max (max 1 (min 10000 req.1)) (effectiveMinWidth g st w) ∧
      w'.layout.root.sy = max (max 1 (min 10000 req.2)) (minSize .tb w.layout.root) := by
  have hpanes : w.panes ≠ [] := by
    intro h0; have hact := (wf.windowsValid w hmem).activePane; simp [h0] at hact
  obtain ⟨plan, hplan⟩ := planResize_ok_of_validModes g st ids hvalid
  obtain ⟨req, hsz, _, _, _, _, _⟩ := sizeFor_manual g st w hpanes hmode hmanual
  have hcaps : applyCaps (some (mx, my)) (windowCaps g st w) = some req := by
    have heq := sizeFor_manual_eq g st w hpanes hmode
    rw [hmanual] at heq
    exact Except.ok.inj (heq.symm.trans hsz)
  have hin : (w.id, req) ∈ plan :=
    (mem_planResize_iff hplan w.id req).mpr ⟨hid, w, windowById_mem wf hmem, hsz⟩
  have hlook := lookup_of_functional_mem (planResize_functional hplan) hin
  obtain ⟨w', hwin, hman, hsx, hsy, _⟩ :=
    recalculate_size g st plan wf hmem hwf hfloat hborder hready hlook
  exact ⟨plan, w', req, hplan, hwin, hcaps, hman.trans hmanual, hsx, hsy⟩

theorem recalculate_manual_exact (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my))
    (hnocap : windowCaps g st w = [])
    (hready : readyDeferredSize st w.id = true)
    (hbounds : Layout.WindowSizeInBounds mx my)
    (hreachX : effectiveMinWidth g st w ≤ mx)
    (hreachY : minSize .tb w.layout.root ≤ my) :
    ∃ plan w',
      planResize g st ids = .ok plan ∧
      windowById (recalculate g st plan).change.state w.id = some w' ∧
      w'.layout.manual = some (mx, my) ∧
      w'.layout.root.sx = mx ∧ w'.layout.root.sy = my := by
  obtain ⟨plan, w', req, hplan, hwin, hcaps, hman, hsx, hsy⟩ :=
    recalculate_manual_from_planResize g st ids wf hvalid hmem hid hwf hfloat hborder hmode hmanual hready
  rw [hnocap, applyCaps_nil] at hcaps
  have hreq : req = (mx, my) := (Option.some.inj hcaps).symm
  subst hreq
  unfold Layout.WindowSizeInBounds Layout.windowMinimum Layout.windowMaximum at hbounds
  obtain ⟨h1, h2, h3, h4⟩ := hbounds
  exact ⟨plan, w', hplan, hwin, hman, by omega, by omega⟩

theorem recalculate_manual_min (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my))
    (hnocap : windowCaps g st w = [])
    (hready : readyDeferredSize st w.id = true)
    (hsmallX : max 1 (min 10000 mx) ≤ effectiveMinWidth g st w)
    (hsmallY : max 1 (min 10000 my) ≤ minSize .tb w.layout.root) :
    ∃ plan w',
      planResize g st ids = .ok plan ∧
      windowById (recalculate g st plan).change.state w.id = some w' ∧
      w'.layout.root.sx = effectiveMinWidth g st w ∧
      w'.layout.root.sy = minSize .tb w.layout.root ∧
      Cell.check (Panes.scrollbarExtra g st w) .lr w'.layout.root = 0 ∧
      check 0 .tb w'.layout.root = 0 := by
  have hpanes : w.panes ≠ [] := by
    intro h0; have hact := (wf.windowsValid w hmem).activePane; simp [h0] at hact
  obtain ⟨plan, hplan⟩ := planResize_ok_of_validModes g st ids hvalid
  have hsz : sizeFor g st w = .ok (some (mx, my)) := by
    rw [sizeFor_manual_uncapped g st w hpanes hmode hnocap, hmanual]
  have hinPlan : (w.id, (mx, my)) ∈ plan :=
    (mem_planResize_iff hplan w.id (mx, my)).mpr ⟨hid, w, windowById_mem wf hmem, hsz⟩
  have hlook := lookup_of_functional_mem (planResize_functional hplan) hinPlan
  have hinDue := mem_dueSizes_of_ready hmem hready hlook
  have hwin := applyResizePlan_window_mem g st (dueSizes st plan) wf
    (dueSizes_functional wf plan) hmem hwf (floatingOK_of_none hfloat) hinDue
  obtain ⟨hsx, hsy, _, _⟩ := sizedWindow_size g st w (mx, my) hwf hborder hfloat
  have htbEq := sz_eq_minSize_add_check .tb w.layout.root hwf
  simp only [Cell.sz, Tmuxspec.pick] at htbEq
  obtain ⟨hcx, hcy⟩ := Tmuxspec.resizeWindow_check_zero (extra := Panes.scrollbarExtra g st w)
    (sx := max 1 (min 10000 mx)) (sy := max 1 (min 10000 my)) (c := w.layout.root) hwf hsmallX (by omega)
  have hroot : (sizedWindow w (mx, my) (some (g, st))).layout.root =
      Tmuxspec.resizeWindow (Panes.scrollbarExtra g st w) (max 1 (min 10000 mx)) (max 1 (min 10000 my)) w.layout.root := by
    simp [sizedWindow, sizedWindowBase, resizeLayout, hborder, boundedResize,
      resizeBorderStep_window_none _ _ (boundedResize_bounds (mx, my))]
  exact ⟨plan, sizedWindow w (mx, my) (some (g, st)), hplan, hwin,
    by omega, by omega, hroot.symm ▸ hcx, hroot.symm ▸ hcy⟩

theorem recalculate_manual_cap10000 (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my))
    (hnocap : windowCaps g st w = [])
    (hready : readyDeferredSize st w.id = true)
    (hbigX : 10000 ≤ mx) (hbigY : 10000 ≤ my)
    (hminX : effectiveMinWidth g st w ≤ 10000)
    (hminY : minSize .tb w.layout.root ≤ 10000) :
    ∃ plan w',
      planResize g st ids = .ok plan ∧
      windowById (recalculate g st plan).change.state w.id = some w' ∧
      w'.layout.manual = some (mx, my) ∧
      w'.layout.root.sx = 10000 ∧ w'.layout.root.sy = 10000 := by
  obtain ⟨plan, w', req, hplan, hwin, hcaps, hman, hsx, hsy⟩ :=
    recalculate_manual_from_planResize g st ids wf hvalid hmem hid hwf hfloat hborder hmode hmanual hready
  rw [hnocap, applyCaps_nil] at hcaps
  have hreq : req = (mx, my) := (Option.some.inj hcaps).symm
  subst hreq
  exact ⟨plan, w', hplan, hwin, hman, by omega, by omega⟩

theorem recalculate_manual_clientCap (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat} {cap : Nat × Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my))
    (hready : readyDeferredSize st w.id = true)
    (hcap : cap ∈ windowCaps g st w) :
    ∃ plan w',
      planResize g st ids = .ok plan ∧
      windowById (recalculate g st plan).change.state w.id = some w' ∧
      w'.layout.manual = some (mx, my) ∧
      w'.layout.root.sx ≤ max (max 1 (min 10000 cap.1)) (effectiveMinWidth g st w) ∧
      w'.layout.root.sy ≤ max (max 1 (min 10000 cap.2)) (minSize .tb w.layout.root) := by
  obtain ⟨plan, w', req, hplan, hwin, hcaps, hman, hsx, hsy⟩ :=
    recalculate_manual_from_planResize g st ids wf hvalid hmem hid hwf hfloat hborder hmode hmanual hready
  obtain ⟨res, hcapEq, hle1, hle2⟩ := applyCaps_of_mem (base := some (mx, my)) hcap
  have hreq : req = res := Option.some.inj (hcaps.symm.trans hcapEq)
  subst hreq
  exact ⟨plan, w', hplan, hwin, hman, by omega, by omega⟩

theorem resizeAll_no_clients_unchanged (g : Given) (st : State) (ids : List Nat)
    {w : Window} (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hnone : windowCandidates g st w = [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" ∈ ([0, 1, 3] : List Int)) :
    ∃ edit ev, resizeAll g st ids = .ok (edit, ev) ∧
      windowById edit.state w.id = some w := by
  obtain ⟨plan, hplan⟩ := planResize_ok_of_validModes g st ids hvalid
  have hnot : w.id ∉ plan.map Prod.fst := by
    intro hm
    obtain ⟨⟨id, s⟩, hpair, hfst⟩ := List.mem_map.mp hm
    simp only at hfst
    subst hfst
    obtain ⟨_, w', hwid, hsz⟩ := (mem_planResize_iff hplan w.id s).mp hpair
    have hweq : w' = w := Option.some.inj (hwid.symm.trans (windowById_mem wf hmem))
    subst w'
    have hno := sizeFor_no_clients_nonmanual g st w hnone hmode
    rw [hno] at hsz
    cases hsz
  refine ⟨(applyResizePlan st plan (some g)).1, (applyResizePlan st plan (some g)).2,
    resizeAll_of_planResize hplan, ?_⟩
  rw [applyResizePlan_window_not_mem (some g) st plan w.id hnot]
  exact windowById_mem wf hmem

theorem resizeAll_no_clients_manual (g : Given) (st : State) (ids : List Nat)
    {w : Window} {mx my : Nat}
    (wf : WellFormed st) (hvalid : ValidWindowSizeModes g st ids)
    (hmem : w ∈ st.windows) (hid : w.id ∈ ids)
    (hwf : WF w.layout.root) (hfloat : w.floating = none)
    (hborder : Panes.paneBorder g st w = none)
    (hnone : windowCandidates g st w = [])
    (hmode : Sessions.optionNumber g st (.window w.id) "window-size" = 2)
    (hmanual : w.layout.manual = some (mx, my)) :
    ∃ edit ev w', resizeAll g st ids = .ok (edit, ev) ∧
      windowById edit.state w.id = some w' ∧
      w'.layout.manual = some (mx, my) ∧
      w'.layout.root.sx = max (max 1 (min 10000 mx)) (effectiveMinWidth g st w) ∧
      w'.layout.root.sy = max (max 1 (min 10000 my)) (minSize .tb w.layout.root) := by
  obtain ⟨edit, ev, w', req, hres, hwin, hcaps, hman, hsx, hsy, _⟩ :=
    resizeAll_manual_size g st ids wf hvalid hmem hid hwf hfloat hborder hmode hmanual
  rw [windowCaps_of_no_candidates g st w hnone, applyCaps_nil] at hcaps
  have hreq : req = (mx, my) := (Option.some.inj hcaps).symm
  subst hreq
  exact ⟨edit, ev, w', hres, hwin, hman, hsx, hsy⟩

theorem sizeFor_eq_of_frame (g : Given) {st₁ st₂ : State} {w₁ w₂ : Window}
    (hopt : st₁.options = st₂.options)
    (hcli : st₁.clients = st₂.clients)
    (hsess : st₁.sessions = st₂.sessions)
    (hid : w₁.id = w₂.id)
    (hpanes : w₁.panes.isEmpty = w₂.panes.isEmpty)
    (hman : w₁.layout.manual = w₂.layout.manual) :
    sizeFor g st₁ w₁ = sizeFor g st₂ w₂ := by
  have hsb : sessionById st₁ = sessionById st₂ := by
    funext id
    simp [sessionById, hsess]
  have helig : sizeEligible st₁ = sizeEligible st₂ := by
    funext c
    simp [sizeEligible, hcli]
  have hrel : relevantSizeClients st₁ w₁ = relevantSizeClients st₂ w₂ := by
    unfold relevantSizeClients
    rw [hcli, helig, hsb, hid]
  have hoptNum : ∀ node name, Sessions.optionNumber g st₁ node name = Sessions.optionNumber g st₂ node name := by
    intro node name
    simp [Sessions.optionNumber, hopt]
  have hdim : (fun c => clientDimensions g st₁ c w₁.id) = (fun c => clientDimensions g st₂ c w₂.id) := by
    funext c
    unfold clientDimensions
    simp [hoptNum, hid]
  unfold sizeFor sizeForMode
  rw [hdim]
  simp only [latestClientName, hoptNum, hid, hrel, hpanes, hman]

theorem applyResizePlan_samePanes (st : State) (plan : ResizePlan) (g : Option Given) :
    ∀ w' ∈ (applyResizePlan st plan g).1.state.windows,
      ∃ w ∈ st.windows, w.id = w'.id ∧ w.panes = w'.panes ∧ w.layout.manual = w'.layout.manual := by
  induction plan generalizing st with
  | nil => exact fun w hw => ⟨w, hw, rfl, rfl, rfl⟩
  | cons entry rest ih =>
    obtain ⟨id, size⟩ := entry
    unfold applyResizePlan
    split
    · exact ih st
    · rename_i selected found
      have hlive := List.mem_of_find?_eq_some found
      intro w' hw'
      obtain ⟨mid, hmid, hkey, hpanes, hman⟩ := ih _ w' hw'
      have hmapped : mid ∈ st.windows.map (fun w =>
          if w.id == (sizedWindow selected size (g.map (·, st))).id
          then sizedWindow selected size (g.map (·, st)) else w) := hmid
      obtain ⟨old, hold, heq⟩ := List.mem_map.mp hmapped
      by_cases hit : old.id == selected.id
      · simp only [sizedWindow, sizedWindowBase, hit, ↓reduceIte] at heq
        subst mid
        exact ⟨selected, hlive, hkey, hpanes, hman⟩
      · simp only [sizedWindow, sizedWindowBase, hit, Bool.false_eq_true, ↓reduceIte] at heq
        subst mid
        exact ⟨old, hold, hkey, hpanes, hman⟩

theorem planResize_after_applyResizePlan (g : Given) (st : State) (plan : ResizePlan)
    (g' : Option Given) (ids : List Nat) (wf : WellFormed st) :
    planResize g (applyResizePlan st plan g').1.state ids = planResize g st ids := by
  let st₁ := (applyResizePlan st plan g').1.state
  have hopt : st₁.options = st.options := applyResizePlan_options st plan g'
  have hcli : st₁.clients = st.clients := applyResizePlan_clients st plan g'
  have hsess : st₁.sessions = st.sessions := (resizeFrame st plan g').1
  have hids : st₁.windows.map Window.id = st.windows.map Window.id := (resizeFrame st plan g').2
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    rw [planResize_cons, planResize_cons, ih]
    cases h1 : windowById st₁ id with
    | none =>
      have h2 : windowById st id = none := by
        cases h2 : windowById st id with
        | none => rfl
        | some w =>
          have hmem : id ∈ st₁.windows.map Window.id := by
            rw [hids]
            exact List.mem_map.mpr ⟨w, List.mem_of_find?_eq_some h2, by simpa [windowById] using List.find?_some h2⟩
          obtain ⟨w₁, hw₁, hid₁⟩ := List.mem_map.mp hmem
          have hsome : (windowById st₁ id).isSome = true := by
            unfold windowById
            rw [List.isSome_find?, List.any_eq_true]
            exact ⟨w₁, hw₁, beq_iff_eq.mpr hid₁⟩
          simp [h1] at hsome
      simp [h2]
    | some w₁ =>
      obtain ⟨w, hw, hkey, hpanes, hman⟩ := applyResizePlan_samePanes st plan g' w₁
        (List.mem_of_find?_eq_some h1)
      have hw1Id : w₁.id = id := by simpa [windowById] using List.find?_some h1
      have hwId : w.id = id := hkey.trans hw1Id
      have h2 : windowById st id = some w := hwId ▸ windowById_mem wf hw
      rw [h2]
      dsimp only
      have hsz := sizeFor_eq_of_frame g hopt hcli hsess hkey.symm (by rw [hpanes]) hman.symm
      rw [hsz]

theorem list_eq_of_map_id_and_windowById {st₁ st₂ : State}
    (wf₁ : WellFormed st₁) (wf₂ : WellFormed st₂)
    (hids : st₁.windows.map Window.id = st₂.windows.map Window.id)
    (hby : ∀ id, windowById st₁ id = windowById st₂ id) :
    st₁.windows = st₂.windows := by
  have haux : ∀ (xs ys : List Window),
      xs.map Window.id = ys.map Window.id →
      (∀ w ∈ xs, windowById st₁ w.id = some w) →
      (∀ w ∈ ys, windowById st₂ w.id = some w) →
      xs = ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys heq _ _
      cases ys with
      | nil => rfl
      | cons _ _ => simp at heq
    | cons x xs ih =>
      intro ys heq hx hy
      cases ys with
      | nil => simp at heq
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at heq
        have hx1 := hx x (by simp)
        have hy1 := hy y (by simp)
        rw [hby x.id, heq.1] at hx1
        have hxy : x = y := Option.some.inj (hx1.symm.trans hy1)
        subst hxy
        exact congrArg (List.cons x) (ih ys heq.2
          (fun w hw => hx w (List.mem_cons_of_mem _ hw))
          (fun w hw => hy w (List.mem_cons_of_mem _ hw)))
  exact haux st₁.windows st₂.windows hids
    (fun w hw => windowById_mem wf₁ hw) (fun w hw => windowById_mem wf₂ hw)

theorem applyResizePlan_same_fields (st : State) (plan : ResizePlan) (g : Option Given) :
    let st₁ := (applyResizePlan st plan g).1.state
    st₁.sessions = st.sessions ∧ st₁.clients = st.clients ∧ st₁.marked = st.marked ∧
    st₁.nextSession = st.nextSession ∧ st₁.nextWindow = st.nextWindow ∧ st₁.nextPane = st.nextPane ∧
    st₁.nextActivePoint = st.nextActivePoint ∧ st₁.clock = st.clock ∧ st₁.options = st.options ∧
    st₁.serverUid = st.serverUid ∧ st₁.accessList = st.accessList ∧
    st₁.floatOverZoom = st.floatOverZoom ∧ st₁.displacedMark = st.displacedMark ∧
    st₁.renamePending = st.renamePending ∧ st₁.renameActive = st.renameActive ∧ st₁.scrollbarStyles = st.scrollbarStyles ∧
    st₁.paneHistory = st.paneHistory ∧ st₁.promptHistory = st.promptHistory := by
  induction plan generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons entry rest ih =>
    obtain ⟨id, size⟩ := entry
    unfold applyResizePlan
    split
    · exact ih st
    · exact ih _

theorem state_eq_of_windows_and_fields {st₁ st₂ : State}
    (hw : st₁.windows = st₂.windows) (hk : st₁.keptRects = st₂.keptRects)
    (hf : st₁.sessions = st₂.sessions ∧ st₁.clients = st₂.clients ∧ st₁.marked = st₂.marked ∧
      st₁.nextSession = st₂.nextSession ∧ st₁.nextWindow = st₂.nextWindow ∧ st₁.nextPane = st₂.nextPane ∧
      st₁.nextActivePoint = st₂.nextActivePoint ∧ st₁.clock = st₂.clock ∧ st₁.options = st₂.options ∧
      st₁.serverUid = st₂.serverUid ∧ st₁.accessList = st₂.accessList ∧
      st₁.floatOverZoom = st₂.floatOverZoom ∧ st₁.displacedMark = st₂.displacedMark ∧
      st₁.renamePending = st₂.renamePending ∧ st₁.renameActive = st₂.renameActive ∧ st₁.scrollbarStyles = st₂.scrollbarStyles ∧
      st₁.paneHistory = st₂.paneHistory ∧ st₁.promptHistory = st₂.promptHistory) :
    st₁ = st₂ := by
  cases st₁; cases st₂
  simp only at hw hk hf
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
  subst hw hk
  rfl

theorem resizeOne_panes {st : State} {w : Window} (member : w ∈ st.windows) (size : Nat × Nat)
    (g : Option Given) (wf : WellFormed st) (id : Nat) :
    (windowById (resizeOne st w member size g).state id).map Window.panes =
      (windowById st id).map Window.panes := by
  rw [resizeOne_windowById]
  by_cases hid : id = w.id
  · subst hid
    have hm : (sizedWindow w size (g.map (·, st))).id ∈ st.windows.map Window.id :=
      (List.mem_map_of_mem member : w.id ∈ st.windows.map Window.id)
    have placed : windowById (replaceWindow st (sizedWindow w size (g.map (·, st)))) w.id =
        some (sizedWindow w size (g.map (·, st))) := windowById_replaceWindow_eq wf hm
    rw [placed, windowById_mem wf member]
    rfl
  · rw [windowById_replaceWindow_ne (w := sizedWindow w size (g.map (·, st))) hid]

theorem applyResizePlan_panes (st : State) (plan : ResizePlan) (g : Option Given) (wf : WellFormed st)
    (id : Nat) :
    (windowById (applyResizePlan st plan g).1.state id).map Window.panes =
      (windowById st id).map Window.panes := by
  induction plan generalizing st with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k, size⟩ := entry
    cases h : windowById st k with
    | none =>
      rw [applyResizePlan_cons_state_none h]
      exact ih st wf
    | some w =>
      rw [applyResizePlan_cons_state_some h,
        ih _ ((resizeOne st w (List.mem_of_find?_eq_some h) size g).wellFormed wf),
        resizeOne_panes _ _ _ wf]

theorem applyResizePlan_keptRects (st : State) (plan : ResizePlan) (g : Option Given) (wf : WellFormed st) :
    (applyResizePlan st plan g).1.state.keptRects = st.keptRects.filter fun e =>
      plan.all fun p => ((windowById st p.1).map Window.panes).all fun ps => !ps.any (·.id == e.1) := by
  induction plan generalizing st with
  | nil => exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | cons entry rest ih =>
    obtain ⟨k, size⟩ := entry
    cases h : windowById st k with
    | none =>
      rw [applyResizePlan_cons_state_none h, ih st wf]
      simp only [List.all_cons, h, Option.map_none, Option.all_none, Bool.true_and]
    | some w =>
      rw [applyResizePlan_cons_state_some h,
        ih _ ((resizeOne st w (List.mem_of_find?_eq_some h) size g).wellFormed wf)]
      simp only [resizeOne_panes _ _ _ wf]
      change (st.keptRects.filter fun e => !w.panes.any (·.id == e.1)).filter _ = _
      rw [List.filter_filter]
      simp only [List.all_cons, h, Option.map_some, Option.all_some, Bool.and_comm]

theorem applyResizePlan_keptRects_twice (st : State) (plan : ResizePlan) (g : Option Given)
    (wf : WellFormed st) :
    (applyResizePlan (applyResizePlan st plan g).1.state plan g).1.state.keptRects =
      (applyResizePlan st plan g).1.state.keptRects := by
  have wf₁ := (applyResizePlan st plan g).1.wellFormed wf
  rw [applyResizePlan_keptRects _ plan g wf₁]
  apply List.filter_eq_self.mpr
  intro e he
  rw [applyResizePlan_keptRects st plan g wf] at he
  have p0 := (List.mem_filter.mp he).2
  simpa only [applyResizePlan_panes st plan g wf] using p0

example :
    let st := Panes.afterMarkedSwap.state
    (applyResizePlan st [] none).1.state = st := by
  intro st
  exact state_eq_of_windows_and_fields rfl rfl (applyResizePlan_same_fields st [] none)

theorem applyResizePlan_idempotent (g : Given) (st : State) (plan : ResizePlan)
    (wf : WellFormed st) (tiling : ∀ w ∈ st.windows, WF w.layout.root)
    (hfok : Panes.FloatingOKState st) (hfunc : FunctionalPlan plan) :
    let st₁ := (applyResizePlan st plan (some g)).1.state
    (applyResizePlan st₁ plan (some g)).1.state = st₁ := by
  let st₁ := (applyResizePlan st plan (some g)).1.state
  let st₂ := (applyResizePlan st₁ plan (some g)).1.state
  have hwf₁ : WellFormed st₁ := (applyResizePlan st plan (some g)).1.wellFormed wf
  have hwf₂ : WellFormed st₂ := (applyResizePlan st₁ plan (some g)).1.wellFormed hwf₁
  have hids₂ : st₂.windows.map Window.id = st₁.windows.map Window.id :=
    (resizeFrame st₁ plan (some g)).2
  have hby : ∀ id, windowById st₂ id = windowById st₁ id := by
    intro id
    by_cases hmem : id ∈ st.windows.map Window.id
    · obtain ⟨w, hw, hid⟩ := List.mem_map.mp hmem
      subst hid
      by_cases hin : w.id ∈ plan.map Prod.fst
      · obtain ⟨⟨k, req⟩, hpair, hfst⟩ := List.mem_map.mp hin
        simp only at hfst
        subst hfst
        have hwin₁ := applyResizePlan_window_mem g st plan wf hfunc hw (tiling w hw) (hfok w hw) hpair
        have hopt₁ : st₁.options = st.options := applyResizePlan_options st plan (some g)
        have hstyles₁ : st₁.scrollbarStyles = st.scrollbarStyles :=
          (applyResizePlan_same_fields st plan (some g)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hwin₂ := applyResizePlan_window_fixed g st (tiling w hw) (hfok w hw) plan st₁
          hwf₁ hopt₁ hstyles₁ hwin₁ (fun s' hs' => hfunc w.id s' req hs' hpair)
        exact hwin₂.trans hwin₁.symm
      · exact applyResizePlan_window_not_mem (some g) st₁ plan w.id hin
    · have hnot₁ : windowById st₁ id = none := by
        cases h : windowById st₁ id with
        | none => rfl
        | some w =>
          exfalso
          apply hmem
          rw [← (resizeFrame st plan (some g)).2]
          exact List.mem_map.mpr ⟨w, List.mem_of_find?_eq_some h, by simpa [windowById] using List.find?_some h⟩
      have hnot₂ : windowById st₂ id = none := by
        cases h : windowById st₂ id with
        | none => rfl
        | some w =>
          exfalso
          apply hmem
          rw [← (resizeFrame st plan (some g)).2, ← hids₂]
          exact List.mem_map.mpr ⟨w, List.mem_of_find?_eq_some h, by simpa [windowById] using List.find?_some h⟩
      exact hnot₂.trans hnot₁.symm
  exact state_eq_of_windows_and_fields
    (list_eq_of_map_id_and_windowById hwf₂ hwf₁ hids₂ hby)
    (applyResizePlan_keptRects_twice st plan (some g) wf)
    (applyResizePlan_same_fields st₁ plan (some g))

theorem resizeAll_idempotent (g : Given) (st : State) (ids : List Nat)
    (wf : WellFormed st) (tiling : ∀ w ∈ st.windows, WF w.layout.root)
    (hfok : Panes.FloatingOKState st) :
    (resizeAll g st ids).bind (fun first =>
      (resizeAll g first.1.state ids).map (fun second => second.1.state)) =
    (resizeAll g st ids).map (fun first => first.1.state) := by
  cases hplan : planResize g st ids with
  | error e =>
    simp [resizeAll, hplan, Except.bind, Except.map]
  | ok plan =>
    have h1 := resizeAll_of_planResize hplan
    have hplan₂ := planResize_after_applyResizePlan g st plan (some g) ids wf
    have h2 := resizeAll_of_planResize (hplan₂.trans hplan)
    have hidem := applyResizePlan_idempotent g st plan wf tiling hfok (planResize_functional hplan)
    rw [h1]
    simp only [Except.bind, Except.map, h2, Except.ok.injEq]
    exact hidem

theorem resizeAll_idempotent_ok (g : Given) (st : State) (ids : List Nat)
    (wf : WellFormed st) (tiling : ∀ w ∈ st.windows, WF w.layout.root)
    (hfok : Panes.FloatingOKState st) (hvalid : ValidWindowSizeModes g st ids) :
    ∃ first ev₁ second ev₂,
      resizeAll g st ids = .ok (first, ev₁) ∧
      resizeAll g first.state ids = .ok (second, ev₂) ∧
      planResize g first.state ids = planResize g st ids ∧
      second.state = first.state := by
  obtain ⟨plan, hplan⟩ := planResize_ok_of_validModes g st ids hvalid
  have h1 : resizeAll g st ids = .ok (applyResizePlan st plan (some g)) :=
    resizeAll_of_planResize hplan
  have hplan₂ := planResize_after_applyResizePlan g st plan (some g) ids wf
  have h2 : resizeAll g (applyResizePlan st plan (some g)).1.state ids =
      .ok (applyResizePlan (applyResizePlan st plan (some g)).1.state plan (some g)) :=
    resizeAll_of_planResize (hplan₂.trans hplan)
  have hidem := applyResizePlan_idempotent g st plan wf tiling hfok (planResize_functional hplan)
  exact ⟨(applyResizePlan st plan (some g)).1, (applyResizePlan st plan (some g)).2,
    (applyResizePlan (applyResizePlan st plan (some g)).1.state plan (some g)).1,
    (applyResizePlan (applyResizePlan st plan (some g)).1.state plan (some g)).2,
    h1, h2, hplan₂, hidem⟩

theorem dueSizes_after_applyResizePlan (st : State) (plan due : ResizePlan) (g : Option Given) :
    dueSizes (applyResizePlan st due g).1.state plan = dueSizes st plan := by
  have hsess : (applyResizePlan st due g).1.state.sessions = st.sessions :=
    (resizeFrame st due g).1
  have hids : (applyResizePlan st due g).1.state.windows.map Window.id = st.windows.map Window.id :=
    (resizeFrame st due g).2
  have hready : ∀ id, readyDeferredSize (applyResizePlan st due g).1.state id =
      readyDeferredSize st id := by
    intro id
    simp [readyDeferredSize, hsess]
  have haux : ∀ (ws : List Window) (f : Nat → Option (Nat × (Nat × Nat))),
      ws.filterMap (fun w => f w.id) = (ws.map Window.id).filterMap f := by
    intro ws f
    induction ws with
    | nil => rfl
    | cons w rest ih =>
      simp only [List.filterMap_cons, List.map_cons]
      cases f w.id <;> simp [ih]
  unfold dueSizes
  simp only [hready]
  rw [haux _ (fun id => if readyDeferredSize st id then (plan.lookup id).map (id, ·) else none),
    haux _ (fun id => if readyDeferredSize st id then (plan.lookup id).map (id, ·) else none),
    hids]

theorem recalculate_reapply_idempotent (g : Given) (st : State) (plan : ResizePlan)
    (wf : WellFormed st) (tiling : ∀ w ∈ st.windows, WF w.layout.root)
    (hfok : Panes.FloatingOKState st) :
    let first := recalculate g st plan
    let second := recalculate g first.change.state plan
    dueSizes first.change.state plan = dueSizes st plan ∧
    second.change.state = first.change.state ∧
    second.pending = first.pending ∧
    second.layouts = first.layouts := by
  dsimp only [recalculate]
  have hdue := dueSizes_after_applyResizePlan st plan (dueSizes st plan) (some g)
  have hidem := applyResizePlan_idempotent g st (dueSizes st plan) wf tiling hfok
    (dueSizes_functional wf plan)
  refine ⟨hdue, ?_, ?_, ?_⟩
  · rw [hdue]; exact hidem
  · rw [hdue, hidem]
  · rw [hdue]

end Tmuxspec.Server.Sizes
