import Tmuxspec.Layout.PresetWf
import Tmuxspec.Layout.Shape
import Tmuxspec.Layout.FitThm

namespace Tmuxspec

open Cell

mutual
def Shape.minimumAxis (t : Dir) : Shape → Nat
  | .pane _ => 1
  | .node d children =>
    if d = t then minimumSpan t children - 1 else minimumCross t children
def Shape.minimumSpan (t : Dir) : List Shape → Nat
  | [] => 0
  | c :: cs => c.minimumAxis t + 1 + minimumSpan t cs
def Shape.minimumCross (t : Dir) : List Shape → Nat
  | [] => 0
  | c :: cs => max (c.minimumAxis t) (minimumCross t cs)
end

theorem minimumCross_add_checkMin (t : Dir) (cs : List Cell) (cross : Nat)
    (ne : cs ≠ [])
    (sizes : ∀ c ∈ cs, c.shape.minimumAxis t + c.check 0 t = cross) :
    Shape.minimumCross t (Cell.shapes cs) + checkMin 0 t cs = cross := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    have head := sizes c (by simp)
    cases cs with
    | nil => simpa [Cell.shapes, Shape.minimumCross, checkMin] using head
    | cons j rest =>
      have tail := ih (by simp) (fun child hm => sizes child (List.mem_cons_of_mem _ hm))
      simp only [Cell.shapes, Shape.minimumCross, checkMin] at tail ⊢
      omega

theorem minimumAxis_add_check {c : Cell} (wf : WF c) (t : Dir) :
    c.shape.minimumAxis t + c.check 0 t = c.sz t := by
  induction c using Cell.induct with
  | hp id w h =>
    have positive := wf_sz_pos _ wf t
    change 1 ≤ pick t w h at positive
    cases t
    · change 1 + (pick .lr w h - (1 + 0)) = pick .lr w h
      omega
    · change 1 + (pick .tb w h - 1) = pick .tb w h
      omega
  | hn d w h cs ih =>
    obtain ⟨len, children, spanEq⟩ := wf_node_iff.mp wf
    have ne : cs ≠ [] := by rintro rfl; simp at len
    by_cases same : d = t
    · subst d
      have total : Shape.minimumSpan t (Cell.shapes cs) + checkSum 0 t cs = span t cs := by
        clear wf len spanEq ne
        induction cs with
        | nil => rfl
        | cons c cs tail =>
          have head := ih c (by simp) (children c (by simp)).1
          have rest := tail (fun j hj => ih j (List.mem_cons_of_mem _ hj))
            (fun j hj => children j (List.mem_cons_of_mem _ hj))
          simp only [Cell.shapes, Shape.minimumSpan, checkSum, span_cons]
          omega
      have positive : 1 ≤ Shape.minimumSpan t (Cell.shapes cs) := by
        cases cs with
        | nil => contradiction
        | cons c rest => simp only [Cell.shapes, Shape.minimumSpan]; omega
      simp only [Cell.shape, Shape.minimumAxis, check, ite_true, sz_node]
      omega
    · have axis : t = d.flip := Dir.eq_flip_of_ne same
      subst t
      have sizes : ∀ c ∈ cs, c.shape.minimumAxis d.flip + c.check 0 d.flip = pick d.flip w h := by
        intro c hc
        rw [ih c hc (children c hc).1, (children c hc).2]
      simpa only [Cell.shape, Shape.minimumAxis, check, same, ite_false, sz_node] using
        minimumCross_add_checkMin _ _ _ ne sizes

theorem fitAxis_requested_size (t : Dir) (size : Nat) {c : Cell} (wf : WF c) :
    (fitAxis 0 t size c).sz t = max size (c.shape.minimumAxis t) := by
  have floor := minimumAxis_add_check wf t
  unfold fitAxis
  split <;> simp only [sz_grow, sz_shrink, ite_true] <;> omega

theorem fitAxis_settled (t : Dir) (size : Nat) {c : Cell} (wf : WF c)
    (settled : c.sz t = max size (c.shape.minimumAxis t)) : fitAxis 0 t size c = c := by
  have floor := minimumAxis_add_check wf t
  unfold fitAxis
  split
  · rw [show size - c.sz t = 0 by omega, grow_zero]
  · rw [show min (c.sz t - size) (c.check 0 t) = 0 by omega, shrink_zero]

theorem resizeWindow_requested_sizes (w h : Nat) {c : Cell} (wf : WF c) :
    (resizeWindow 0 w h c).sx = max w (c.shape.minimumAxis .lr) ∧
      (resizeWindow 0 w h c).sy = max h (c.shape.minimumAxis .tb) := by
  unfold resizeWindow
  constructor
  · exact (sz_fitAxis_flip 0 .tb h _).trans (fitAxis_requested_size .lr w wf)
  · have size := fitAxis_requested_size .tb h (wf_fitAxis (extra := 0) .lr w c wf)
    rwa [shape_fitAxis] at size

theorem resizeWindow_eq_iff (w h : Nat) {c : Cell} (wf : WF c) :
    resizeWindow 0 w h c = c ↔
      c.sx = max w (c.shape.minimumAxis .lr) ∧ c.sy = max h (c.shape.minimumAxis .tb) := by
  constructor
  · intro same
    simpa only [same] using resizeWindow_requested_sizes w h wf
  · rintro ⟨width, height⟩
    unfold resizeWindow
    rw [fitAxis_settled .lr w wf width, fitAxis_settled .tb h wf height]

namespace Layout

theorem refit_idempotent {l : Layout} : l.refit.refit = l.refit := by
  cases mode : l.manual with
  | none => simp [refit, mode]
  | some requested =>
    obtain ⟨w, h⟩ := requested
    simp only [refit, mode]
    rw [resizeWindow_idempotent 0 w h]

theorem exec_wf_of_safe {l after : Layout} {cmd : Cmd} (wf : WF l.root)
    (safe : l.StepSafe cmd) (done : l.exec cmd = .done after) : WF after.root := by
  cases cmd <;> try exact (l.exec_spec _ safe wf _ done).1
  case selectLayout input => exact selectLayout_exec_wf safe done
  case preset p =>
    simp only [exec] at done
    split at done
    · rename_i root selected
      cases done
      exact p.select_wf l.root l.paneIds wf l.presetOptions safe selected
    · contradiction
  case spread target =>
    simp only [exec] at done
    split at done
    · rename_i root spread
      cases done
      exact (spreadOut_wf l.root safe wf spread).1
    · contradiction
    · contradiction

theorem run_refit_fixed (l : Layout) (cmds : List Cmd) (wf : WF l.root)
    (fixed : l.refit = l) (safe : l.RunSafe cmds) : (l.run cmds).refit = l.run cmds := by
  induction cmds generalizing l with
  | nil => exact fixed
  | cons cmd cmds ih =>
    apply ih (l.step cmd) (step_wf_of_safe l cmd wf safe.1) _ safe.2
    unfold step
    cases l.exec cmd with
    | done => exact refit_idempotent
    | noop => cases cmd <;> first | exact fixed | exact refit_idempotent
    | undefined => exact refit_idempotent

end Layout

end Tmuxspec
