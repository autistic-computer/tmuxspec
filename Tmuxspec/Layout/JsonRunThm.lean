import Tmuxspec.Layout.JsonThm

namespace Tmuxspec

open Cell LayoutIds

theorem ids_of_isPane {c : Cell} {id : Nat} (h : c.isPane id = true) :
    c.paneIds = [id] := by
  cases c <;> simp_all [Cell.isPane]

theorem killChild_removed {target : Nat} {d : Dir} (cs : List Cell) {rs : List Cell}
    (h : killChild target d cs = some rs) : (target :: idsList rs).Perm (idsList cs) := by
  match cs with
  | [] | [_] => simp [killChild] at h
  | a :: b :: cs =>
    simp only [killChild] at h
    split at h
    · rename_i hit
      cases h
      simp [ids_of_isPane hit]
    · split at h
      · rename_i hit
        obtain ⟨rfl, hit⟩ := hit
        cases h
        simpa [ids_of_isPane hit] using (List.perm_middle (a := target) (l₁ := a.paneIds) (l₂ := [])).symm
      · cases ht : killChild target d (b :: cs) with
        | none => simp [ht] at h
        | some rest =>
          simp only [ht, Option.map_some, Option.some.injEq] at h
          subst rs
          simpa using List.perm_middle.symm.trans ((killChild_removed (b :: cs) ht).append_left a.paneIds)

mutual
theorem kill_removed {target : Nat} (c : Cell) {r : Cell} (h : kill target c = some r) :
    (target :: r.paneIds).Perm c.paneIds := by
  cases c with
  | pane => simp [kill] at h
  | node d x y cs =>
    simp only [kill] at h
    split at h
    · rename_i rs removed
      cases h
      simpa using killChild_removed cs removed
    · cases hr : killList target cs with
      | none => simp [hr] at h
      | some rs =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst r
        simpa using killList_removed cs hr
theorem killList_removed {target : Nat} (cs : List Cell) {rs : List Cell}
    (h : killList target cs = some rs) : (target :: idsList rs).Perm (idsList cs) := by
  cases cs with
  | nil => simp [killList] at h
  | cons c cs =>
    simp only [killList] at h
    split at h
    · rename_i r hr
      cases h
      simpa using (kill_removed c hr).append_right (idsList cs)
    · cases ht : killList target cs with
      | none => simp [ht] at h
      | some rest =>
        simp only [ht, Option.map_some, Option.some.injEq] at h
        subst rs
        simpa using List.perm_middle.symm.trans ((killList_removed cs ht).append_left c.paneIds)
end

theorem kill_filtered {target : Nat} {c r : Cell} (unique : c.paneIds.Nodup)
    (h : kill target c = some r) :
    r.paneIds.Perm (c.paneIds.filter (· != target)) := by
  have removed := kill_removed c h
  have clean := List.nodup_cons.mp (removed.symm.nodup unique)
  apply (List.perm_ext_iff_of_nodup clean.2 (unique.filter _)).mpr
  intro id
  simp only [List.mem_filter, bne_iff_ne, ← removed.mem_iff (a := id), List.mem_cons]
  constructor
  · intro member
    exact ⟨Or.inr member, fun eq => clean.1 (eq ▸ member)⟩
  · rintro ⟨rfl | member, ne⟩
    · exact False.elim (ne rfl)
    · exact member

theorem gridRows_ids_of_cover (sx width height lastHeight columns rows : Nat) (ids : List Nat)
    (cover : ids.length ≤ rows * columns) :
    idsList (Preset.gridRows sx width height lastHeight columns rows ids) = ids := by
  induction rows generalizing ids with
  | zero =>
    have nil : ids = [] := List.length_eq_zero_iff.mp (by simpa using cover)
    simp [Preset.gridRows, nil]
  | succ n ih =>
    cases ids with
    | nil => simp [Preset.gridRows]
    | cons id ids =>
      have tail : ((id :: ids).drop columns).length ≤ n * columns := by
        rw [List.length_drop]
        rw [Nat.succ_mul] at cover
        omega
      simp only [Preset.gridRows, List.flatMap_cons, gridRow_ids, ih _ tail,
        List.take_append_drop]

theorem preset_perm_of_fits {p : Preset} {l : Layout} {r : Cell}
    (perm : l.root.paneIds.Perm l.paneIds)
    (safe : p.Fits l.root l.paneIds l.presetOptions)
    (h : p.select l.root l.paneIds l.presetOptions = some r) :
    r.paneIds.Perm l.paneIds := by
  revert safe h perm
  generalize l.paneIds = ids
  intro perm safe h
  cases ids with
  | nil => cases h; exact perm
  | cons a rest =>
    cases rest with
    | nil => cases h; exact perm
    | cons b rest =>
      cases p with
      | evenHorizontal | evenVertical => exact (arrangeLeaves_ids h) ▸ List.Perm.refl _
      | mainHorizontal | mainHorizontalMirrored | mainVertical | mainVerticalMirrored =>
        exact main_ids h
      | tiled =>
        simp only [Preset.select] at h
        split at h
        · cases h
          have fits := safe.2.2
          unfold Preset.GridFits at fits
          unfold Preset.tiledGrid
          generalize Preset.shape (a :: b :: rest) l.presetOptions = shape at fits ⊢
          obtain ⟨rows, columns⟩ := shape
          have cover : (a :: b :: rest).length ≤ rows * columns := fits.2.2.2.1
          simp only [ids_node]
          rw [gridRows_ids_of_cover _ _ _ _ columns rows _ cover]
        · contradiction

namespace Layout

theorem exec_panePerm {l l' : Layout} {cmd : Cmd}
    (perm : l.root.paneIds.Perm l.paneIds) (unique : l.root.paneIds.Nodup)
    (safe : l.StepSafe cmd) (h : l.exec cmd = .done l') :
    l'.root.paneIds.Perm l'.paneIds := by
  cases cmd with
  | split target t before size =>
    cases hs : split l.next target t before size l.root with
    | none => simp [exec, hs, ofOption] at h
    | some r =>
      simp only [exec, hs, Option.map_some, ofOption, Outcome.done.injEq] at h
      subst l'
      exact (split_ids l.root hs).trans ((perm.cons _).trans (insertPane_perm _ _ _ _).symm)
  | splitFull t before size =>
    simp only [exec] at h
    split at h
    · rename_i r hs
      cases h
      apply (splitFull_ids l.root hs).trans
      cases before
      · change (l.next :: l.root.paneIds).Perm (l.paneIds ++ [l.next])
        apply (perm.cons _).trans
        simpa only [List.append_nil] using
          (List.perm_middle (a := l.next) (l₁ := l.paneIds) (l₂ := [])).symm
      · exact perm.cons _
    · contradiction
    · contradiction
  | resize target t change | resizeTo target t change =>
    simp only [exec] at h
    split at h
    · rename_i r hr
      cases h
      have ids := ids_of_shape (resize_shape _ _ _ _ _ hr)
      change r.paneIds.Perm (l.paneOrder.getD r.paneIds)
      rw [ids]
      exact perm
    · contradiction
  | kill target =>
    cases hk : kill target l.root with
    | none => simp [exec, hk, ofOption] at h
    | some r =>
      simp only [exec, hk, Option.map_some, ofOption, Outcome.done.injEq] at h
      subst l'
      exact (kill_filtered unique hk).trans (perm.filter _)
  | window sx sy =>
    simp only [exec] at h
    split at h
    · cases h; exact perm
    · contradiction
  | swap source target =>
    simp only [exec] at h
    split at h
    · cases h
      cases ho : l.paneOrder <;> simp [Cell.swapPanes, ids_mapPaneIds, paneIds_eq, ho] at perm ⊢
      exact perm.map _
    · contradiction
  | rotate d =>
    cases h
    cases ho : l.paneOrder <;> simp [ids_mapPaneIds, paneIds_eq, ho] at perm ⊢
    exact perm.map _
  | preset preset =>
    simp only [exec] at h
    split at h
    · rename_i r hr
      cases h
      change r.paneIds.Perm l.paneIds
      exact preset_perm_of_fits (p := preset) (l := l) perm safe hr
    · contradiction
  | spread target =>
    simp only [exec] at h
    split at h
    · rename_i r hr
      cases h
      exact (spread_ids l.root hr) ▸ perm
    · contradiction
    · contradiction
  | selectLayout input =>
    simp only [exec] at h
    split at h
    · rename_i r hr
      cases h
      have ids := LayoutV1.select_ids hr
      cases ho : l.paneOrder <;> simp [paneIds_eq, ho, ids]
    · contradiction
    · contradiction

theorem refit_panePerm {l : Layout} (perm : l.root.paneIds.Perm l.paneIds) :
    l.refit.root.paneIds.Perm l.refit.paneIds := by
  rw [ids_refit, paneIds_eq l.refit, ids_refit]
  have order : l.refit.paneOrder = l.paneOrder := by cases h : l.manual <;> simp [refit, h]
  rwa [order, ← paneIds_eq]

theorem run_panePerm {l : Layout} {cmds : List Cmd}
    (perm : l.root.paneIds.Perm l.paneIds) (ids : IdsOk l) (safe : l.RunSafe cmds) :
    (l.run cmds).root.paneIds.Perm (l.run cmds).paneIds := by
  induction cmds generalizing l with
  | nil => exact perm
  | cons cmd cmds ih =>
    apply ih (l := l.step cmd) _ (step_idsOk l cmd ids) safe.2
    unfold step
    cases h : l.exec cmd with
    | done l' => exact refit_panePerm (exec_panePerm perm ids.1.1 safe.1 h)
    | noop => cases cmd <;> first | exact perm | exact refit_panePerm perm
    | undefined => exact refit_panePerm perm

end Layout

end Tmuxspec
