import Tmuxspec.Layout.Ops

namespace Tmuxspec

open Cell

inductive WF : Cell → Prop where
  | pane {id sx sy : Nat} : 1 ≤ sx → 1 ≤ sy → WF (pane id sx sy)
  | node {d : Dir} {sx sy : Nat} {cs : List Cell} :
    2 ≤ cs.length →
    (∀ c ∈ cs, WF c) →
    (∀ c ∈ cs, c.sz d.flip = pick d.flip sx sy) →
    span d cs = pick d sx sy + 1 →
    WF (node d sx sy cs)

namespace Cell

mutual
def wfb : Cell → Bool
  | pane _ sx sy => decide (1 ≤ sx) && decide (1 ≤ sy)
  | node d sx sy cs =>
    decide (2 ≤ cs.length) && wfbList d (pick d.flip sx sy) cs &&
      decide (span d cs = pick d sx sy + 1)
def wfbList (d : Dir) (cross : Nat) : List Cell → Bool
  | [] => true
  | c :: cs => wfb c && decide (c.sz d.flip = cross) && wfbList d cross cs
end

end Cell

theorem wf_pane_iff {id sx sy : Nat} : WF (pane id sx sy) ↔ 1 ≤ sx ∧ 1 ≤ sy := by
  constructor
  · intro h
    cases h with
    | pane h1 h2 => exact ⟨h1, h2⟩
  · intro h
    exact WF.pane h.1 h.2

theorem wf_node_iff {d : Dir} {sx sy : Nat} {cs : List Cell} :
    WF (node d sx sy cs) ↔
      2 ≤ cs.length ∧ (∀ c ∈ cs, WF c ∧ c.sz d.flip = pick d.flip sx sy) ∧
        span d cs = pick d sx sy + 1 := by
  constructor
  · intro h
    cases h with
    | node h1 h2 h3 h4 => exact ⟨h1, fun c hc => ⟨h2 c hc, h3 c hc⟩, h4⟩
  · intro h
    exact WF.node h.1 (fun c hc => (h.2.1 c hc).1) (fun c hc => (h.2.1 c hc).2) h.2.2

theorem wfbList_iff {d : Dir} {cross : Nat} {cs : List Cell}
    (ih : ∀ c ∈ cs, (c.wfb = true ↔ WF c)) :
    wfbList d cross cs = true ↔ ∀ c ∈ cs, WF c ∧ c.sz d.flip = cross := by
  induction cs with
  | nil => simp [wfbList]
  | cons c cs ihl =>
    have hc := ih c (by simp)
    have hl := ihl (fun x hx => ih x (by simp [hx]))
    simp [wfbList, hc, hl, and_assoc]

theorem wfb_iff (c : Cell) : c.wfb = true ↔ WF c := by
  induction c using Cell.induct with
  | hp id sx sy => simp [wfb, wf_pane_iff]
  | hn d sx sy cs ih => simp [wfb, wf_node_iff, wfbList_iff ih, and_assoc]

instance (c : Cell) : Decidable (WF c) := decidable_of_iff _ (wfb_iff c)

end Tmuxspec
