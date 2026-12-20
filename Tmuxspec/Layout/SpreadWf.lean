import Tmuxspec.Layout.Spread
import Tmuxspec.Layout.AdjustWf

namespace Tmuxspec

open Cell

variable {extra : Nat}

@[simp] theorem axisPane_size (d : Dir) (size cross id : Nat) :
    (axisPane d size cross id).sz d = size := by
  cases d <;> rfl

@[simp] theorem axisPane_cross (d : Dir) (size cross id : Nat) :
    (axisPane d size cross id).sz d.flip = cross := by
  cases d <;> rfl

@[simp] theorem axisNode_size (d : Dir) (size cross : Nat) (cs : List Cell) :
    (axisNode d size cross cs).sz d = size := by
  cases d <;> rfl

@[simp] theorem axisNode_cross (d : Dir) (size cross : Nat) (cs : List Cell) :
    (axisNode d size cross cs).sz d.flip = cross := by
  cases d <;> rfl

theorem wf_axisPane (d : Dir) (size cross id : Nat) (hs : 1 ≤ size) (hc : 1 ≤ cross) :
    WF (axisPane d size cross id) := by
  cases d <;> exact WF.pane (by assumption) (by assumption)

theorem wf_axisNode (d : Dir) (size cross : Nat) (cs : List Cell) :
    WF (axisNode d size cross cs) ↔ 2 ≤ cs.length ∧
      (∀ c ∈ cs, WF c ∧ c.sz d.flip = cross) ∧ span d cs = size + 1 := by
  cases d <;> exact wf_node_iff

@[simp] theorem hasPane_pane (id sx sy : Nat) : (pane id sx sy).hasPane = true := by
  simp [hasPane]

theorem wf_hasPane (c : Cell) (h : WF c) : c.hasPane = true := by
  induction c using Cell.induct with
  | hp id sx sy => simp
  | hn d sx sy cs ih =>
    obtain ⟨hn, hc, _⟩ := wf_node_iff.mp h
    cases cs with
    | nil => simp at hn
    | cons c cs => simp [hasPane, anyPane, ih c (by simp) (hc c (by simp)).1]

theorem liveCount_le (cs : List Cell) : liveCount cs ≤ cs.length := by
  induction cs with
  | nil => simp [liveCount]
  | cons c cs ih =>
    simp only [liveCount, List.length_cons]
    split <;> omega

theorem liveCount_live {cs : List Cell} (live : ∀ c ∈ cs, c.hasPane = true) :
    liveCount cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [liveCount, live c (by simp), ih (fun x hx => live x (by simp [hx]))]

@[simp] theorem liveCount_pane (id sx sy : Nat) (cs : List Cell) :
    liveCount (pane id sx sy :: cs) = liveCount cs + 1 := by
  simp [liveCount]

def Flat (cs : List Cell) : Prop := ∀ c ∈ cs, ∃ id sx sy, c = pane id sx sy

theorem flat_live {cs : List Cell} (flat : Flat cs) : ∀ c ∈ cs, c.hasPane = true := by
  intro c hc
  obtain ⟨id, sx, sy, rfl⟩ := flat c hc
  simp

theorem flat_axisPanes (d : Dir) (size cross : Nat) (ids : List Nat) :
    Flat (ids.map (axisPane d size cross)) := by
  intro c hc
  obtain ⟨id, _, rfl⟩ := List.mem_map.mp hc
  exact ⟨id, _, _, rfl⟩

@[simp] theorem spreadTo_pane (d : Dir) (size id sx sy : Nat) :
    (pane id sx sy).spreadTo d size extra = (pane id sx sy).resz d (fun _ => size) := by
  unfold spreadTo
  split
  · cases d <;> simp only [grow, resz, sz, Cell.sx, Cell.sy, pick] at * <;> congr 1 <;> omega
  · cases d <;> simp only [shrink, resz, sz, Cell.sx, Cell.sy, pick] at * <;> congr 1 <;> omega

theorem sz_spreadTo_same (d : Dir) (size : Nat) (c : Cell) :
    (c.spreadTo d size extra).sz d = size := by
  unfold spreadTo
  split
  · rw [sz_grow, if_pos rfl]
    omega
  · rw [sz_shrink, if_pos rfl]
    omega

theorem sz_spreadTo_cross (d : Dir) (size : Nat) (c : Cell) :
    (c.spreadTo d size extra).sz d.flip = c.sz d.flip := by
  unfold spreadTo
  split
  · rw [sz_grow, if_neg (Dir.flip_ne d)]
  · rw [sz_shrink, if_neg (Dir.flip_ne d)]

@[simp] theorem spreadSizes_pane (d : Dir) (each rest id sx sy : Nat) (cs : List Cell) :
    spreadSizes d each rest (pane id sx sy :: cs) extra =
      (pane id sx sy).resz d (fun _ => each + min rest 1) ::
        spreadSizes d each (rest - 1) cs extra := by
  simp [spreadSizes]

@[simp] theorem spreadOverflow_pane (d : Dir) (each rest id sx sy : Nat) (cs : List Cell) :
    spreadOverflow d each rest (pane id sx sy :: cs) =
      ((d == .lr && rest > 0 && sub32 each ((pane id sx sy).sz d) == 2147483647) ||
        spreadOverflow d each (rest - 1) cs) := by
  simp [spreadOverflow]

@[simp] theorem spreadSizes_length (d : Dir) (each rest : Nat) (cs : List Cell) :
    (spreadSizes d each rest cs extra).length = cs.length := by
  induction cs generalizing rest with
  | nil => simp [spreadSizes]
  | cons c cs ih =>
    simp only [spreadSizes]
    split <;> simp [ih]

theorem spreadSizes_span (d : Dir) (each rest : Nat) (cs : List Cell)
    (live : ∀ c ∈ cs, c.hasPane = true) :
    span d (spreadSizes d each rest cs extra) =
      cs.length * (each + 1) + min rest cs.length := by
  induction cs generalizing rest with
  | nil => simp [spreadSizes]
  | cons c cs ih =>
    have tail := ih (rest - 1) (fun x hx => live x (by simp [hx]))
    simp only [spreadSizes]
    rw [if_pos (live c (by simp))]
    simp only [span_cons, sz_spreadTo_same, tail, List.length_cons, Nat.succ_mul]
    omega

theorem spreadSizes_children (d : Dir) (each rest cross : Nat) (cs : List Cell)
    (hc : ∀ c ∈ cs, c.hasPane = true ∧ c.sz d.flip = cross ∧
      ∀ size, each ≤ size → WF (c.spreadTo d size extra)) :
    ∀ c ∈ spreadSizes d each rest cs extra, WF c ∧ c.sz d.flip = cross := by
  induction cs generalizing rest with
  | nil => simp [spreadSizes]
  | cons c cs ih =>
    obtain ⟨live, same, fits⟩ := hc c (by simp)
    have tail := ih (rest - 1) (fun x hx => hc x (by simp [hx]))
    intro x hx
    simp only [spreadSizes] at hx
    rw [if_pos live] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨fits _ (by omega), by rw [sz_spreadTo_cross]; exact same⟩
    · exact tail x hx

theorem spreadPlan_wf_of (d : Dir) (size cross : Nat) (cs cs' : List Cell)
    (hcount : 2 ≤ cs.length) (hfit : 2 * cs.length - 1 ≤ size) (hsize : size < 4294967296)
    (hc : ∀ c ∈ cs, c.hasPane = true ∧ c.sz d.flip = cross ∧
      ∀ target, (size - (cs.length - 1)) / cs.length ≤ target → WF (c.spreadTo d target extra))
    (hplan : spreadPlan d size cs extra = some cs') :
    WF (axisNode d size cross cs') := by
  have live : ∀ c ∈ cs, c.hasPane = true := fun c hm => (hc c hm).1
  have hcount32 : cs.length < 4294967296 := by omega
  have hr := Nat.mod_lt (size - (cs.length - 1)) (show 0 < cs.length by omega)
  have hd := Nat.mod_add_div (size - (cs.length - 1)) cs.length
  have hq : 1 ≤ (size - (cs.length - 1)) / cs.length := by
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hguard : ¬ (cs.length ≤ 1 ∨ (size - (cs.length - 1)) / cs.length = 0) := by omega
  simp only [spreadPlan, liveCount_live live, wrap32, Nat.mod_eq_of_lt hcount32,
    Nat.mod_eq_of_lt hsize, ite_eq_right hguard] at hplan
  split at hplan
  · contradiction
  · injection hplan with h
    subst cs'
    refine (wf_axisNode _ _ _ _).2 ⟨by simpa, spreadSizes_children _ _ _ _ _ hc, ?_⟩
    rw [spreadSizes_span _ _ _ _ live, Nat.min_eq_left (Nat.le_of_lt hr), Nat.mul_add]
    simp only [Nat.mul_one]
    omega

theorem wf_resz_pane (d : Dir) (size id sx sy : Nat) (hsize : 1 ≤ size)
    (hcross : 1 ≤ (pane id sx sy).sz d.flip) :
    WF ((pane id sx sy).resz d (fun _ => size)) := by
  cases d
  · exact WF.pane hsize hcross
  · exact WF.pane hcross hsize

theorem spreadPlan_flat_wf (d : Dir) (size cross : Nat) (cs cs' : List Cell)
    (flat : Flat cs) (hcount : 2 ≤ cs.length)
    (hfit : 2 * cs.length - 1 ≤ size) (hsize : size < 4294967296) (hcross : 1 ≤ cross)
    (hc : ∀ c ∈ cs, c.sz d.flip = cross) (hplan : spreadPlan d size cs extra = some cs') :
    WF (axisNode d size cross cs') := by
  have hq : 1 ≤ (size - (cs.length - 1)) / cs.length := by
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  refine spreadPlan_wf_of d size cross cs cs' hcount hfit hsize ?_ hplan
  intro c hm
  have same := hc c hm
  obtain ⟨id, sx, sy, rfl⟩ := flat c hm
  refine ⟨by simp, same, fun target fits => ?_⟩
  rw [spreadTo_pane]
  exact wf_resz_pane d target id sx sy (by omega) (by omega)

theorem wf_span_min (d : Dir) (cs : List Cell) (h : ∀ c ∈ cs, WF c) :
    2 * cs.length ≤ span d cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hp := wf_sz_pos c (h c (by simp)) d
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp
    omega

namespace Cell

def spreadRoom (extra : Nat) (d : Dir) (size : Nat) : Cell → Prop
  | pane _ _ _ => True
  | node t sx sy cs => pick d sx sy - size ≤ check extra d (node t sx sy cs)

instance (extra : Nat) (d : Dir) (size : Nat) : DecidablePred (spreadRoom extra d size)
  | pane _ _ _ => isTrue trivial
  | node t sx sy cs =>
    inferInstanceAs (Decidable (pick d sx sy - size ≤ check extra d (node t sx sy cs)))

theorem spreadRoom_mono {d : Dir} {size larger : Nat} {c : Cell}
    (room : c.spreadRoom extra d size) (h : size ≤ larger) : c.spreadRoom extra d larger := by
  cases c with
  | pane => trivial
  | node t sx sy cs =>
    simp only [spreadRoom] at room ⊢
    omega

end Cell

theorem wf_spreadTo (d : Dir) (size : Nat) (c : Cell) (hwf : WF c) (hsize : 1 ≤ size)
    (room : c.spreadRoom extra d size) : WF (c.spreadTo d size extra) := by
  cases c with
  | pane id sx sy =>
    rw [spreadTo_pane]
    exact wf_resz_pane d size id sx sy hsize (wf_sz_pos _ hwf _)
  | node t sx sy cs =>
    unfold spreadTo
    split
    · exact wf_grow _ _ _ hwf
    · exact wf_shrink _ _ _ hwf room

mutual
def SpreadSafe (target : Nat) (c : Cell) (extra : Nat := 0) : Prop :=
  match c with
  | .pane _ _ _ => True
  | .node d sx sy cs =>
    SpreadSafeList target cs extra ∧
      (spreadOutList target cs extra = .unchanged →
        (∃ cs', spreadCell d (pick d sx sy) cs extra = .changed cs') →
        pick d sx sy < 4294967296 ∧
          ∀ c ∈ cs, c.spreadRoom extra d ((pick d sx sy - (cs.length - 1)) / cs.length))
def SpreadSafeList (target : Nat) (cs : List Cell) (extra : Nat := 0) : Prop :=
  match cs with
  | [] => True
  | c :: cs => SpreadSafe target c extra ∧ SpreadSafeList target cs extra
end

theorem spreadNode_wf {d : Dir} {sx sy : Nat} {cs cs' : List Cell}
    (h : WF (node d sx sy cs)) (hsize : pick d sx sy < 4294967296)
    (room : ∀ c ∈ cs, c.spreadRoom extra d ((pick d sx sy - (cs.length - 1)) / cs.length))
    (he : spreadCell d (pick d sx sy) cs extra = .changed cs') :
    WF (node d sx sy cs') := by
  obtain ⟨hn, hc, hspan⟩ := wf_node_iff.mp h
  have hfit := wf_span_min d cs (fun c hm => (hc c hm).1)
  have hq : 1 ≤ (pick d sx sy - (cs.length - 1)) / cs.length := by
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  unfold spreadCell at he
  split at he
  · contradiction
  · rename_i balanced hplan
    split at he
    · contradiction
    · cases he
      have hw := spreadPlan_wf_of d (pick d sx sy) (pick d.flip sx sy) cs _ hn
        (by omega) hsize
        (fun c hm => ⟨wf_hasPane c (hc c hm).1, (hc c hm).2, fun target fits =>
          wf_spreadTo d target c (hc c hm).1 (by omega) (Cell.spreadRoom_mono (room c hm) fits)⟩)
        hplan
      cases d <;> exact hw

theorem spreadList_wf {target : Nat} {d : Dir} {cross : Nat} {cs : List Cell}
    (ih : ∀ c ∈ cs, SpreadSafe target c extra → WF c →
      ∀ c', spreadOut target c extra = .changed c' → WF c' ∧ c'.sx = c.sx ∧ c'.sy = c.sy)
    (hsafe : SpreadSafeList target cs extra) (hwf : ∀ c ∈ cs, WF c ∧ c.sz d.flip = cross)
    {cs' : List Cell} (he : spreadOutList target cs extra = .changed cs') :
    cs'.length = cs.length ∧ span d cs' = span d cs ∧
      ∀ c ∈ cs', WF c ∧ c.sz d.flip = cross := by
  induction cs generalizing cs' with
  | nil => simp [spreadOutList] at he
  | cons c cs iht =>
    obtain ⟨hsc, hs⟩ := hsafe
    have hc := hwf c (by simp)
    simp only [spreadOutList] at he
    split at he
    · contradiction
    · contradiction
    · rename_i c' hchange
      cases he
      obtain ⟨hw, hx, hy⟩ := ih c (by simp) hsc hc.1 c' hchange
      have hdim (a : Dir) : c'.sz a = c.sz a := by cases a <;> assumption
      exact ⟨rfl, by simp [hdim], by simpa [hw, hdim, hc.2] using fun x hx => hwf x (by simp [hx])⟩
    · split at he
      · rename_i rest hrest
        cases he
        obtain ⟨hlen, hspan, hall⟩ := iht (fun x hx => ih x (by simp [hx])) hs
          (fun x hx => hwf x (by simp [hx])) hrest
        exact ⟨by simp [hlen], by simp [hspan], by simpa [hc] using hall⟩
      · contradiction
      · contradiction
      · contradiction

theorem spreadOut_wf {target : Nat} (c : Cell) (hsafe : SpreadSafe target c extra) (hwf : WF c)
    {c' : Cell} (he : spreadOut target c extra = .changed c') :
    WF c' ∧ c'.sx = c.sx ∧ c'.sy = c.sy := by
  induction c using Cell.induct generalizing c' with
  | hp id sx sy => by_cases h : target = id <;> simp [spreadOut, h] at he
  | hn d sx sy cs ih =>
    obtain ⟨hchildren, hhere⟩ := hsafe
    simp only [spreadOut] at he
    split at he
    · contradiction
    · rename_i rest hrest
      cases he
      obtain ⟨hn, hc, hspan⟩ := wf_node_iff.mp hwf
      obtain ⟨hlen, hs, hall⟩ := spreadList_wf (d := d) ih hchildren hc hrest
      exact ⟨wf_node_iff.mpr ⟨by omega, hall, hs.trans hspan⟩, rfl, rfl⟩
    · contradiction
    · rename_i hunchanged
      split at he
      · rename_i rest hrest
        cases he
        obtain ⟨hs, room⟩ := hhere hunchanged ⟨rest, hrest⟩
        exact ⟨spreadNode_wf hwf hs room hrest, rfl, rfl⟩
      · contradiction
      · contradiction

end Tmuxspec
