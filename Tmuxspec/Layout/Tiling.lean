import Tmuxspec.Layout.Wf
import Tmuxspec.Layout.Geometry

namespace Tmuxspec

open Cell

def hits (p : Nat × Nat) : List Rect → Nat
  | [] => 0
  | r :: rs => (if r.has p then 1 else 0) + hits p rs

@[simp] theorem hits_nil (p : Nat × Nat) : hits p [] = 0 := rfl

@[simp] theorem hits_cons (p : Nat × Nat) (r : Rect) (rs : List Rect) :
    hits p (r :: rs) = (if r.has p then 1 else 0) + hits p rs := rfl

@[simp] theorem hits_append (p : Nat × Nat) (as bs : List Rect) :
    hits p (as ++ bs) = hits p as + hits p bs := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih]; omega

theorem hits_pos_of_mem {p : Nat × Nat} {r : Rect} {rs : List Rect} (hr : r ∈ rs)
    (hp : r.has p = true) : 1 ≤ hits p rs := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · simp [hp]
    · have := ih h
      simp
      omega

theorem exists_of_hits_pos {p : Nat × Nat} {rs : List Rect} (h : 1 ≤ hits p rs) :
    ∃ r ∈ rs, r.has p = true := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
    by_cases ha : a.has p = true
    · exact ⟨a, by simp, ha⟩
    · simp [ha] at h
      obtain ⟨r, hr, hp⟩ := ih h
      exact ⟨r, by simp [hr], hp⟩

theorem pairwise_of_hits_le_one {rs : List Rect} (h : ∀ p, hits p rs ≤ 1) :
    rs.Pairwise (fun a b => ∀ p, ¬(a.has p = true ∧ b.has p = true)) := by
  induction rs with
  | nil => exact List.Pairwise.nil
  | cons a rs ih =>
    refine List.Pairwise.cons ?_ (ih ?_)
    · intro b hb p hboth
      have h1 := hits_pos_of_mem hb hboth.2
      have h2 := h p
      simp [hboth.1] at h2
      omega
    · intro p
      have := h p
      simp at this
      omega

theorem span_pos' (d : Dir) (c : Cell) (cs : List Cell) : 1 ≤ span d (c :: cs) := by
  simp
  omega

def mkRect (d : Dir) (x y ext cross : Nat) : Rect :=
  match d with
  | .lr => ⟨x, y, ext, cross⟩
  | .tb => ⟨x, y, cross, ext⟩

def ind (r : Rect) (p : Nat × Nat) : Nat := if r.has p then 1 else 0

theorem ind_split_lr (x y a e cross : Nat) (p : Nat × Nat) :
    ind ⟨x, y, a, cross⟩ p + ind ⟨x + a, y, 1, cross⟩ p + ind ⟨x + (a + 1), y, e, cross⟩ p =
      ind ⟨x, y, a + 1 + e, cross⟩ p := by
  simp only [ind, Rect.has, decide_eq_true_eq]
  split <;> split <;> split <;> split <;> omega

theorem ind_split_tb (x y a e cross : Nat) (p : Nat × Nat) :
    ind ⟨x, y, cross, a⟩ p + ind ⟨x, y + a, cross, 1⟩ p + ind ⟨x, y + (a + 1), cross, e⟩ p =
      ind ⟨x, y, cross, a + 1 + e⟩ p := by
  simp only [ind, Rect.has, decide_eq_true_eq]
  split <;> split <;> split <;> split <;> omega

theorem ind_split (d : Dir) (x y cross e : Nat) (c : Cell) (p : Nat × Nat)
    (hc : c.sz d.flip = cross) :
    ind ⟨x, y, c.sx, c.sy⟩ p + ind (sepRect d cross x y c) p +
        ind (mkRect d (stepX d x c) (stepY d y c) e cross) p =
      ind (mkRect d x y (c.sz d + 1 + e) cross) p := by
  cases d
  · simp only [sz, pick, Dir.flip] at hc
    subst hc
    simpa [sepRect, mkRect, stepX, stepY, pick, sz] using ind_split_lr x y c.sx e c.sy p
  · simp only [sz, pick, Dir.flip] at hc
    subst hc
    simpa [sepRect, mkRect, stepX, stepY, pick, sz] using ind_split_tb x y c.sy e c.sx p

theorem tiling_list (d : Dir) (cross : Nat) (p : Nat × Nat) :
    ∀ (cs : List Cell) (x y ext : Nat),
      (∀ c ∈ cs,
        (∀ x y, hits p ((c.panes x y).map (·.2)) + hits p (c.borders x y) =
          ind ⟨x, y, c.sx, c.sy⟩ p) ∧ c.sz d.flip = cross) →
      span d cs = ext + 1 →
      hits p ((panesList d x y cs).map (·.2)) + hits p (bordersList d cross x y cs) =
        ind (mkRect d x y ext cross) p
  | [], _, _, _, _, h => by simp at h
  | [c], x, y, ext, hall, h => by
    have hc := hall c (by simp)
    simp at h
    simp only [panesList, bordersList, List.append_nil]
    rw [hc.1 x y]
    congr 1
    cases d <;> simp_all [mkRect, sz, pick, Dir.flip]
  | c :: c2 :: rest, x, y, ext, hall, h => by
    have hc := hall c (by simp)
    have hcons : c.sz d + 1 + span d (c2 :: rest) = ext + 1 := h
    have hpos : 1 ≤ span d (c2 :: rest) := span_pos' d c2 rest
    have hrest : span d (c2 :: rest) = (ext - (c.sz d + 1)) + 1 := by omega
    have ih := tiling_list d cross p (c2 :: rest) (stepX d x c) (stepY d y c)
      (ext - (c.sz d + 1)) (fun z hz => hall z (by simp [hz])) hrest
    have hsplit := ind_split d x y cross (ext - (c.sz d + 1)) c p hc.2
    have hext : c.sz d + 1 + (ext - (c.sz d + 1)) = ext := by omega
    rw [hext] at hsplit
    have hcell := hc.1 x y
    rw [panesList, bordersList]
    simp only [List.map_append, hits_append, hits_cons, hits_nil, Nat.add_zero]
    simp only [ind] at hsplit hcell ih ⊢
    omega

theorem tiling_cell (p : Nat × Nat) (c : Cell) :
    WF c → ∀ x y, hits p ((c.panes x y).map (·.2)) + hits p (c.borders x y) =
      ind ⟨x, y, c.sx, c.sy⟩ p := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro _ x y
    simp only [panes, borders, List.map_cons, List.map_nil, hits_cons, hits_nil, Nat.add_zero]
    rfl
  | hn d sx sy cs ih =>
    intro h x y
    rw [wf_node_iff] at h
    obtain ⟨_, hfit, hspan⟩ := h
    rw [panes, borders]
    rw [tiling_list d (pick d.flip sx sy) p cs x y (pick d sx sy)
      (fun c hc => ⟨ih c hc (hfit c hc).1, (hfit c hc).2⟩) hspan]
    cases d <;> rfl

theorem panesList_pos (d : Dir) :
    ∀ (cs : List Cell) (x y : Nat),
      (∀ c ∈ cs, ∀ x y, ∀ q ∈ c.panes x y, 1 ≤ q.2.w ∧ 1 ≤ q.2.h) →
      ∀ q ∈ panesList d x y cs, 1 ≤ q.2.w ∧ 1 ≤ q.2.h
  | [], _, _, _, q, hq => by simp [panesList] at hq
  | c :: cs, x, y, hall, q, hq => by
    rw [panesList] at hq
    rcases List.mem_append.mp hq with h | h
    · exact hall c (by simp) x y q h
    · exact panesList_pos d cs _ _ (fun z hz => hall z (by simp [hz])) q h

theorem panes_pos (c : Cell) :
    WF c → ∀ x y, ∀ q ∈ c.panes x y, 1 ≤ q.2.w ∧ 1 ≤ q.2.h := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro h x y q hq
    rw [wf_pane_iff] at h
    simp [panes] at hq
    subst hq
    exact h
  | hn d sx sy cs ih =>
    intro h x y q hq
    rw [wf_node_iff] at h
    rw [panes] at hq
    exact panesList_pos d cs x y (fun c hc => ih c hc (h.2.1 c hc).1) q hq

end Tmuxspec
