import Tmuxspec.Layout.Run
import Tmuxspec.Layout.OpsWf
import Tmuxspec.Layout.Tiling
import Tmuxspec.Layout.SelectThm
import Tmuxspec.Layout.Empty

namespace Tmuxspec

open Cell

namespace Cell

def rects (c : Cell) : List Rect := (c.panes 0 0).map (·.2)

def seams (c : Cell) : List Rect := c.borders 0 0

def window (c : Cell) : Rect := ⟨0, 0, c.sx, c.sy⟩

end Cell

structure Tiles (c : Cell) : Prop where
  exact : ∀ p, hits p c.rects + hits p c.seams = if c.window.has p then 1 else 0
  cover : ∀ p, c.window.has p = true →
    (∃ r ∈ c.rects, r.has p = true) ∨ (∃ r ∈ c.seams, r.has p = true)
  disjoint : c.rects.Pairwise (fun a b => ∀ p, ¬(a.has p = true ∧ b.has p = true))
  apart : ∀ a ∈ c.rects, ∀ b ∈ c.seams, ∀ p, ¬(a.has p = true ∧ b.has p = true)
  inside : ∀ r ∈ c.rects, ∀ p, r.has p = true → c.window.has p = true
  nonempty : ∀ r ∈ c.rects, 1 ≤ r.w ∧ 1 ≤ r.h

private theorem tiles_of_exact {c : Cell}
    (hexact : ∀ p, hits p c.rects + hits p c.seams = if c.window.has p then 1 else 0)
    (positive : ∀ r ∈ c.rects, 1 ≤ r.w ∧ 1 ≤ r.h) : Tiles c := by
  refine ⟨hexact, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have := hexact p
    simp only [hp, ↓reduceIte] at this
    by_cases hr : 1 ≤ hits p c.rects
    · exact Or.inl (exists_of_hits_pos hr)
    · exact Or.inr (exists_of_hits_pos (by omega))
  · apply pairwise_of_hits_le_one
    intro p
    have := hexact p
    split at this <;> omega
  · intro a ha b hb p hboth
    have h1 := hits_pos_of_mem ha hboth.1
    have h2 := hits_pos_of_mem hb hboth.2
    have := hexact p
    split at this <;> omega
  · intro r hr p hp
    have h1 := hits_pos_of_mem hr hp
    have := hexact p
    split at this
    · assumption
    · omega
  · exact positive

theorem tiles_of_wf {c : Cell} (h : WF c) : Tiles c := by
  refine tiles_of_exact (fun p => tiling_cell p c h 0 0) ?_
  intro r hr
  simp only [rects, List.mem_map] at hr
  obtain ⟨q, hq, rfl⟩ := hr
  exact panes_pos c h 0 0 q hq

namespace LayoutV1

private theorem checked_children {d : Dir} {cross : Nat} {cs : List Cell}
    (checked : layoutCheckList d cross cs = true) :
    ∀ c ∈ cs, c.sz d.flip = cross ∧ layoutCheck c = true := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [layoutCheckList, Bool.and_eq_true, beq_iff_eq] at checked
    intro child member
    rcases List.mem_cons.mp member with rfl | member
    · exact checked.1
    · exact ih checked.2 child member

private theorem emptySplitList_of_mem {cs : List Cell}
    (filled : hasEmptySplitList cs = false) : ∀ c ∈ cs, c.hasEmptySplit = false := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [hasEmptySplitList, Bool.or_eq_false_iff] at filled
    intro child member
    rcases List.mem_cons.mp member with rfl | member
    · exact filled.1
    · exact ih filled.2 child member

private theorem checked_tiling (p : Nat × Nat) (c : Cell)
    (checked : layoutCheck c = true) (filled : c.hasEmptySplit = false) :
    ∀ x y, hits p ((c.panes x y).map (·.2)) + hits p (c.borders x y) =
      ind ⟨x, y, c.sx, c.sy⟩ p := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro x y
    simp only [panes, borders, List.map_cons, List.map_nil, hits_cons, hits_nil, Nat.add_zero]
    rfl
  | hn d sx sy cs ih =>
    simp only [layoutCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at checked
    simp only [hasEmptySplit, Bool.or_eq_false_iff] at filled
    have positive : 0 < span d cs := by
      cases cs with
      | nil => simp at filled
      | cons c cs => exact span_pos' d c cs
    have spanEq : span d cs = pick d sx sy + 1 := by omega
    have children := checked_children checked.2
    intro x y
    rw [panes, borders, tiling_list d (pick d.flip sx sy) p cs x y (pick d sx sy)
      (fun c hc => ⟨ih c hc (children c hc).2 (emptySplitList_of_mem filled.2 c hc),
        (children c hc).1⟩) spanEq]
    cases d <;> rfl

mutual
private theorem removed_emptySplit {c compact : Cell} (h : removeEmpty c = some compact) :
    compact.hasEmptySplit = false := by
  cases c with
  | pane => cases h; rfl
  | node d sx sy cs =>
    have list := removed_emptySplitList cs
    cases dropped : removeEmptyList cs with
    | nil => simp [removeEmpty, dropped] at h
    | cons c cs' =>
      simp only [removeEmpty, dropped, Option.some.injEq] at h
      subst compact
      simpa [hasEmptySplit, dropped] using list
private theorem removed_emptySplitList (cs : List Cell) :
    hasEmptySplitList (removeEmptyList cs) = false := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases hc : removeEmpty c with
    | none => simpa [removeEmptyList, hc] using removed_emptySplitList cs
    | some compact =>
      simp [removeEmptyList, hc, hasEmptySplitList, removed_emptySplit hc, removed_emptySplitList cs]
end

mutual
private theorem assigned_geometry (c : Cell) (ids : List Nat) (x y : Nat) :
    let after := (c.assignIds ids).1
    (after.panes x y).map (·.2) = (c.panes x y).map (·.2) ∧
      after.borders x y = c.borders x y := by
  cases c with
  | pane => cases ids <;> exact ⟨rfl, rfl⟩
  | node d sx sy cs =>
    exact assigned_geometryList cs ids d (pick d.flip sx sy) x y
private theorem assigned_geometryList (cs : List Cell) (ids : List Nat) (d : Dir)
    (cross x y : Nat) :
    let after := (assignIdsList ids cs).1
    (panesList d x y after).map (·.2) = (panesList d x y cs).map (·.2) ∧
      bordersList d cross x y after = bordersList d cross x y cs := by
  cases cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs =>
    have head := assigned_geometry c ids x y
    have tail := assigned_geometryList cs (c.assignIds ids).2 d cross (stepX d x c) (stepY d y c)
    have width : (c.assignIds ids).1.sx = c.sx := assigned_size ids c .lr
    have height : (c.assignIds ids).1.sy = c.sy := assigned_size ids c .tb
    simp only [assignIdsList, panesList, bordersList, List.map_append, stepX, stepY, sepRect]
    cases cs <;> cases d <;>
      simp [assignIdsList, pick, width, height, stepX, stepY, head.1, head.2] at tail ⊢ <;>
      simp [tail.1, tail.2]
end

mutual
private theorem positive_panes (c : Cell) (positive : c.LeavesPositive) (x y : Nat) :
    ∀ q ∈ c.panes x y, 1 ≤ q.2.w ∧ 1 ≤ q.2.h := by
  cases c with
  | pane id sx sy =>
    intro q hq
    simp only [panes, List.mem_singleton] at hq
    subst q
    exact leavesPositive_pane_iff.mp positive
  | node d sx sy cs =>
    exact positive_panesList cs (leavesPositive_node_iff.mp positive) d x y
private theorem positive_panesList (cs : List Cell) (positive : ∀ c ∈ cs, c.LeavesPositive)
    (d : Dir) (x y : Nat) : ∀ q ∈ panesList d x y cs, 1 ≤ q.2.w ∧ 1 ≤ q.2.h := by
  cases cs with
  | nil => simp [panesList]
  | cons c cs =>
    intro q hq
    simp only [panesList, List.mem_append] at hq
    rcases hq with hq | hq
    · exact positive_panes c (positive c (by simp)) x y q hq
    · exact positive_panesList cs (fun c hc => positive c (by simp [hc])) d _ _ q hq
end

theorem accepted_repaired_positive {input : String} {count : Nat} {compact : Cell}
    (accepted : AcceptedAt input count compact) : (repairRoot compact).LeavesPositive := by
  obtain ⟨_, _, parsed, _, _, trimmed, compacted, _⟩ := accepted
  exact repairRoot_positive (removeEmpty_positive (trim_positive (construct_positive parsed) trimmed) compacted)

theorem select_done_tiles {input : String} {panes : List Nat} {root : Cell}
    (selected : select input panes = .done root) : Tiles root := by
  obtain ⟨compact, accepted, rfl⟩ := (select_done_iff input panes root).mp selected
  have positive := accepted_repaired_positive accepted
  obtain ⟨_, _, _, _, _, _, compactEq, checked⟩ := accepted
  have filled : (repairRoot compact).hasEmptySplit = false := by
    have h := removed_emptySplit compactEq
    cases compact with
    | pane => rfl
    | node => rw [repairRoot]; split <;> exact h
  have geo := assigned_geometry (repairRoot compact) panes 0 0
  have hsx : ((repairRoot compact).assignIds panes).1.sx = (repairRoot compact).sx :=
    assigned_size panes (repairRoot compact) .lr
  have hsy : ((repairRoot compact).assignIds panes).1.sy = (repairRoot compact).sy :=
    assigned_size panes (repairRoot compact) .tb
  apply tiles_of_exact
  · intro p
    rw [rects, seams, window, geo.1, geo.2, hsx, hsy]
    exact checked_tiling p (repairRoot compact) ((rootSizesFit_eq compact) ▸ checked) filled 0 0
  · intro r hr
    simp only [rects, geo.1, List.mem_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact positive_panes _ positive 0 0 q hq

end LayoutV1

theorem selectLayout_unary_tiles :
    Tiles ((Layout.init 80 24).step (.selectLayout "2a46,10x4,0,0{10x4,0,0,0}")).root := by
  let input := "2a46,10x4,0,0{10x4,0,0,0}"
  let root := node .lr 10 4 [pane 0 10 4]
  have selected : LayoutV1.select input [0] = .done root := by
    rw [LayoutV1.select, LayoutV1.construct_unary]
    rfl
  have tiled := LayoutV1.select_done_tiles selected
  change Tiles ((Layout.init 80 24).step (.selectLayout input)).root
  simpa [Layout.step, Layout.exec, Layout.init, Layout.paneIds, panes, selected, Layout.refit] using tiled

def Cmd.mayBreakTiling : Cmd → Bool
  | .splitFull _ _ _ => true
  | .preset _ => true
  | .spread _ => true
  | .selectLayout input => !LayoutV1.tilingInput input
  | _ => false

def Cmd.isWindow : Cmd → Bool
  | .window _ _ => true
  | .selectLayout _ => true
  | _ => false

namespace Layout

variable {extra : Nat}

theorem init_wf {sx sy : Nat} (hx : 1 ≤ sx) (hy : 1 ≤ sy) : WF (init sx sy).root :=
  WF.pane hx hy

theorem refit_wf (l : Layout) (h : WF l.root) : WF (l.refit extra).root := by
  unfold refit
  split
  · exact wf_resizeWindow _ _ _ h
  · exact h

theorem refit_none {l : Layout} (h : l.manual = none) : l.refit extra = l := by
  unfold refit
  simp [h]

theorem window_refused_iff (l : Layout) (sx sy : Nat) :
    l.exec (.window sx sy) extra = .noop ∧ l.step (.window sx sy) extra = l ↔
      ¬ WindowSizeInBounds sx sy := by
  by_cases h : WindowSizeInBounds sx sy <;> simp [step, exec, h]

theorem exec_spec (l : Layout) (c : Cmd) (hc : c.mayBreakTiling = false) (h : WF l.root) :
    ∀ l', l.exec c extra = .done l' →
      WF l'.root ∧
        (c.isWindow = false →
          l'.manual = l.manual ∧ l'.root.sx = l.root.sx ∧ l'.root.sy = l.root.sy) := by
  intro l' he
  cases c with
  | split target t before size =>
    simp only [exec] at he
    cases hs : split l.next target t before size l.root with
    | none => simp [hs, ofOption] at he
    | some r =>
      simp only [hs, Option.map_some, ofOption, Outcome.done.injEq] at he
      subst he
      obtain ⟨wr, hsz⟩ := split_spec l.root h r hs
      exact ⟨wr, fun _ => ⟨rfl, hsz .lr, hsz .tb⟩⟩
  | splitFull t before size => simp [Cmd.mayBreakTiling] at hc
  | resize target t change =>
    simp only [exec] at he
    cases hr : resize extra target t (.rel change) l.root with
    | missing => simp [hr] at he
    | pending => simp [hr] at he
    | done r =>
      simp only [hr, Outcome.done.injEq] at he
      subst he
      obtain ⟨wr, hsz⟩ := resize_spec l.root h r hr
      exact ⟨wr, fun _ => ⟨rfl, hsz .lr, hsz .tb⟩⟩
  | resizeTo target t size =>
    simp only [exec] at he
    cases hr : resize extra target t (.abs (size.resolve (l.root.sz t))) l.root with
    | missing => simp [hr] at he
    | pending => simp [hr] at he
    | done r =>
      simp only [hr, Outcome.done.injEq] at he
      subst he
      obtain ⟨wr, hsz⟩ := resize_spec l.root h r hr
      exact ⟨wr, fun _ => ⟨rfl, hsz .lr, hsz .tb⟩⟩
  | kill target =>
    simp only [exec] at he
    cases hk : kill target l.root with
    | none => simp [hk, ofOption] at he
    | some r =>
      simp only [hk, Option.map_some, ofOption, Outcome.done.injEq] at he
      subst he
      obtain ⟨wr, hsz⟩ := kill_spec l.root h r hk
      exact ⟨wr, fun _ => ⟨rfl, hsz .lr, hsz .tb⟩⟩
  | window sx sy =>
    simp only [exec] at he
    split at he
    · cases he
      exact ⟨h, fun hw => by simp [Cmd.isWindow] at hw⟩
    · cases he
  | swap source target =>
    simp only [exec] at he
    split at he
    · cases he
      exact ⟨mapPaneIds_wf _ _ h, fun _ => ⟨rfl, sx_mapPaneIds _ _, sy_mapPaneIds _ _⟩⟩
    · cases he
  | rotate dir =>
    cases he
    exact ⟨mapPaneIds_wf _ _ h, fun _ => ⟨rfl, sx_mapPaneIds _ _, sy_mapPaneIds _ _⟩⟩
  | preset p => simp [Cmd.mayBreakTiling] at hc
  | spread target => simp [Cmd.mayBreakTiling] at hc
  | selectLayout input =>
    simp only [exec] at he
    cases hs : LayoutV1.select input l.paneIds with
    | refused => simp [hs] at he
    | undefined => simp [hs] at he
    | done root =>
      simp only [hs, Outcome.done.injEq] at he
      subst he
      exact ⟨LayoutV1.select_wf (by
        simpa [Cmd.mayBreakTiling] using hc) hs,
        fun hw => by simp [Cmd.isWindow] at hw⟩

theorem step_wf (l : Layout) (c : Cmd) (hc : c.mayBreakTiling = false) (h : WF l.root) :
    WF (l.step c extra).root := by
  unfold step
  cases he : l.exec c extra with
  | done l' => exact refit_wf _ (exec_spec l c hc h l' he).1
  | noop => cases c <;> first | exact h | exact refit_wf _ h
  | undefined => exact refit_wf _ h

theorem step_size (l : Layout) (c : Cmd) (hc : c.mayBreakTiling = false) (hw : c.isWindow = false)
    (hm : l.manual = none) (h : WF l.root) :
    (l.step c extra).manual = none ∧ (l.step c extra).root.sx = l.root.sx ∧
      (l.step c extra).root.sy = l.root.sy := by
  unfold step
  cases he : l.exec c extra with
  | done l' =>
    obtain ⟨_, hsame⟩ := exec_spec l c hc h l' he
    obtain ⟨h1, h2, h3⟩ := hsame hw
    have hm' : l'.manual = none := by rw [h1, hm]
    dsimp only
    rw [refit_none hm']
    exact ⟨hm', h2, h3⟩
  | noop =>
    cases c <;> simp [refit_none hm, hm]
  | undefined =>
    dsimp only
    rw [refit_none hm]
    exact ⟨hm, rfl, rfl⟩

theorem run_wf (cmds : List Cmd) :
    ∀ (l : Layout), (∀ c ∈ cmds, c.mayBreakTiling = false) → WF l.root → WF (l.run cmds).root := by
  induction cmds with
  | nil =>
    intro l _ h
    exact h
  | cons c cs ih =>
    intro l hsafe h
    exact ih (l.step c) (fun x hx => hsafe x (by simp [hx])) (step_wf l c (hsafe c (by simp)) h)

theorem run_size (cmds : List Cmd) :
    ∀ (l : Layout), (∀ c ∈ cmds, c.mayBreakTiling = false ∧ c.isWindow = false) → l.manual = none →
      WF l.root → (l.run cmds).root.sx = l.root.sx ∧ (l.run cmds).root.sy = l.root.sy := by
  induction cmds with
  | nil =>
    intro l _ _ _
    exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    intro l hsafe hm h
    have hc := hsafe c (by simp)
    obtain ⟨s1, s2, s3⟩ := step_size l c hc.1 hc.2 hm h
    obtain ⟨r1, r2⟩ :=
      ih (l.step c) (fun x hx => hsafe x (by simp [hx])) s1 (step_wf l c hc.1 h)
    exact ⟨r1.trans s2, r2.trans s3⟩

end Layout

theorem panes_tile_window (sx sy : Nat) (hx : 1 ≤ sx) (hy : 1 ≤ sy) (cmds : List Cmd)
    (hsafe : ∀ c ∈ cmds, c.mayBreakTiling = false) : Tiles ((Layout.init sx sy).run cmds).root :=
  tiles_of_wf (Layout.run_wf cmds _ hsafe (Layout.init_wf hx hy))

theorem window_keeps_size (sx sy : Nat) (hx : 1 ≤ sx) (hy : 1 ≤ sy) (cmds : List Cmd)
    (hsafe : ∀ c ∈ cmds, c.mayBreakTiling = false ∧ c.isWindow = false) :
    ((Layout.init sx sy).run cmds).root.window = ⟨0, 0, sx, sy⟩ := by
  obtain ⟨h1, h2⟩ := Layout.run_size cmds (Layout.init sx sy) hsafe rfl (Layout.init_wf hx hy)
  simp only [Cell.window, h1, h2]
  rfl

def fullSplitCounterexample : List Cmd :=
  [.splitFull .tb false (some (.cells 1)), .split 0 .lr false none, .split 0 .tb false none,
    .splitFull .lr false none]

theorem splitFull_breaks_tiling :
    ¬WF ((Layout.init 20 5).run fullSplitCounterexample).root := by
  decide

theorem splitFull_zero_height :
    (3, (⟨0, 2, 5, 0⟩ : Rect)) ∈ ((Layout.init 20 5).run fullSplitCounterexample).root.panes 0 0 := by
  decide

theorem splitFull_not_tiled : ¬Tiles ((Layout.init 20 5).run fullSplitCounterexample).root := by
  intro h
  have hheight := (h.nonempty ⟨0, 2, 5, 0⟩ (List.mem_map_of_mem splitFull_zero_height)).2
  exact (by decide : ¬(1 ≤ 0)) hheight

theorem Cell.swapPanes_geometry (c : Cell) (source target : Nat) :
    (c.swapPanes source target).rects = c.rects ∧ (c.swapPanes source target).window = c.window :=
  ⟨paneRects_mapPaneIds _ _ _ _, by simp [Cell.swapPanes, Cell.window]⟩

theorem Cell.rotateWindow_geometry (c : Cell) (dir : RotateDir) :
    (c.rotateWindow dir).rects = c.rects ∧ (c.rotateWindow dir).window = c.window :=
  ⟨paneRects_mapPaneIds _ _ _ _, by simp [Cell.rotateWindow, Cell.window]⟩

end Tmuxspec
