import Tmuxspec.Layout.IdsFacts

namespace Tmuxspec

open Cell

variable {extra : Nat}

theorem sz_le_span (d : Dir) {cs : List Cell} {c : Cell} (hc : c ∈ cs) :
    c.sz d + 1 ≤ span d cs := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · have := ih hc
      simp only [span_cons]
      omega

theorem child_sz_le {d : Dir} {sx sy : Nat} {cs : List Cell}
    (h : WF (node d sx sy cs)) {c : Cell} (hc : c ∈ cs) (t : Dir) :
    c.sz t ≤ pick t sx sy := by
  obtain ⟨_, hcross, hspan⟩ := wf_node_iff.mp h
  by_cases ht : t = d
  · subst t
    have := sz_le_span d hc
    omega
  · rw [Dir.eq_flip_of_ne (Ne.symm ht)]
    simp [(hcross c hc).2]

theorem spreadOverflow_bounded (d : Dir) (each rest : Nat) (cs : List Cell)
    (heach : each ≤ 10000) (hcs : ∀ c ∈ cs, c.sz d ≤ 10000) :
    spreadOverflow d each rest cs = false := by
  induction cs generalizing rest with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (by simp)
    have ht (n : Nat) := ih n (fun c hm => hcs c (by simp [hm]))
    have hsub : sub32 each (c.sz d) ≠ 2147483647 := by
      unfold sub32 wrap32
      rw [Nat.mod_eq_of_lt (by omega : c.sz d < 4294967296)]
      by_cases h : c.sz d ≤ each
      · rw [show each + 4294967296 - c.sz d = each - c.sz d + 4294967296 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : each - c.sz d < 4294967296)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : each + 4294967296 - c.sz d < 4294967296)]
        omega
    simp only [spreadOverflow]
    split <;> simp [hsub, ht]

theorem spreadCell_defined (d : Dir) (size : Nat) (cs : List Cell)
    (hs : size ≤ 10000) (hcs : ∀ c ∈ cs, c.sz d ≤ 10000) :
    spreadCell d size cs extra ≠ .undefined := by
  have hq : (wrap32 size - (wrap32 (liveCount cs) - 1)) / wrap32 (liveCount cs) ≤ 10000 :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.sub_le _ _)
      (Nat.le_trans (Nat.mod_le size 4294967296) hs))
  have hp : ∃ rs, spreadPlan d size cs extra = some rs := by
    simp only [spreadPlan, spreadOverflow_bounded d _ _ cs hq hcs]
    split <;> simp
  obtain ⟨rs, hrs⟩ := hp
  simp only [spreadCell, hrs]
  split <;> simp

theorem spreadOutList_defined (target : Nat) (cs : List Cell)
    (hc : ∀ c ∈ cs, spreadOut target c extra ≠ .undefined) :
    spreadOutList target cs extra ≠ .undefined := by
  induction cs with
  | nil => simp [spreadOutList]
  | cons c cs ih =>
    have hh := hc c (by simp)
    have ht := ih (fun c hm => hc c (by simp [hm]))
    cases he : spreadOut target c extra <;> simp_all [spreadOutList]
    cases ht' : spreadOutList target cs extra <;> simp_all

theorem spread_defined_in_window (target : Nat) (root : Cell) (hwf : WF root)
    (hx : root.sx ≤ 10000) (hy : root.sy ≤ 10000) :
    spreadOut target root extra ≠ .undefined := by
  induction root using Cell.induct with
  | hp id sx sy => by_cases h : target = id <;> simp [spreadOut, h]
  | hn d sx sy cs ih =>
    have hsize (t : Dir) : pick t sx sy ≤ 10000 := by cases t <;> assumption
    have hchild (c : Cell) (hc : c ∈ cs) (t : Dir) : c.sz t ≤ 10000 :=
      Nat.le_trans (child_sz_le hwf hc t) (hsize t)
    have hc := spreadOutList_defined (extra := extra) target cs
      (fun c hm => ih c hm ((wf_node_iff.mp hwf).2.1 c hm).1 (hchild c hm .lr) (hchild c hm .tb))
    have hhere := spreadCell_defined (extra := extra) d _ cs (hsize d) (fun c hm => hchild c hm d)
    cases he : spreadOutList target cs extra <;> simp_all [spreadOut]
    cases hr : spreadCell d (pick d sx sy) cs extra <;> simp_all

theorem spread_step_defined_tiles (l : Layout) (target : Nat) (hwf : WF l.root)
    (hx : l.root.sx ≤ 10000) (hy : l.root.sy ≤ 10000) (safe : SpreadSafe target l.root extra) :
    l.exec (.spread target) extra ≠ .undefined ∧ Tiles (l.step (.spread target) extra).root := by
  refine ⟨?_, tiles_of_wf (l.spread_step_wf target hwf safe)⟩
  have hd := spread_defined_in_window (extra := extra) target l.root hwf hx hy
  cases he : spreadOut target l.root extra <;> simp_all [Layout.exec]

open LayoutIds

namespace LayoutV1

def countResult (r : Option Cell) : Nat := (r.map paneCount).getD 0

theorem countList_append (as bs : List Cell) :
    paneCountList (as ++ bs) = paneCountList as + paneCountList bs := by
  induction as with
  | nil => simp [paneCountList]
  | cons a as ih => simp [paneCountList, ih, Nat.add_assoc]

theorem countList_reverse (cs : List Cell) :
    paneCountList cs.reverse = paneCountList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [List.reverse_cons, countList_append, paneCountList, ih, Nat.add_comm]

mutual
theorem count_removeEmpty (c : Cell) : countResult (removeEmpty c) = paneCount c := by
  cases c with
  | pane => rfl
  | node d sx sy cs =>
    have hc := countList_removeEmpty cs
    cases hs : removeEmptyList cs <;> simp_all [removeEmpty, countResult, paneCount, paneCountList]
theorem countList_removeEmpty (cs : List Cell) :
    paneCountList (removeEmptyList cs) = paneCountList cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    have hc := count_removeEmpty c
    cases h : removeEmpty c <;>
      simp_all [removeEmptyList, countResult, paneCountList, countList_removeEmpty cs]
end

theorem count_grow (d : Dir) (n : Nat) (c : Cell) :
    paneCount (c.grow d n) = paneCount c := by
  have hc (c : Cell) : c.paneIds.length = paneCount c := by
    induction c using Cell.induct with
    | hp => rfl
    | hn d sx sy cs ih =>
      simp only [ids_node, paneCount]
      induction cs with
      | nil => rfl
      | cons c cs ht =>
        simp [paneCountList, ih c (by simp), ht (fun q hq => ih q (by simp [hq]))]
  rw [← hc, ← hc, ids_grow]

theorem countList_giveSpace (d : Dir) (n : Nat) (cs : List Cell) :
    paneCountList (giveSpace d n cs) = paneCountList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := count_removeEmpty c
    cases he : removeEmpty c <;> simp_all [giveSpace, paneCountList, countResult, count_grow]

theorem count_collapse (d : Dir) (sx sy : Nat) (cs : List Cell) :
    paneCount (collapse d sx sy cs) = paneCountList cs := by
  cases cs with
  | nil => rfl
  | cons c cs => cases cs <;> simp [collapse, paneCount, paneCountList]

theorem count_trimOne (fuel : Nat) (c : Cell) {r : Option Cell}
    (h : trimOne fuel c = some r) : countResult r + 1 = paneCount c := by
  induction fuel generalizing c r with
  | zero => simp [trimOne] at h
  | succ fuel ih =>
    cases c with
    | pane => cases h; rfl
    | node d sx sy cs =>
      simp only [trimOne] at h
      cases he : cs.reverse with
      | nil => simp [he] at h
      | cons c prev =>
        have hc : paneCountList cs = paneCount c + paneCountList prev := by
          rw [← countList_reverse cs, he, paneCountList]
        cases ht : trimOne fuel c with
        | none => simp [he, ht] at h
        | some result =>
          have hi := ih c ht
          cases result with
          | none =>
            simp [he, ht] at h
            subst r
            simp [countResult, paneCount, count_collapse, countList_reverse,
              countList_giveSpace, hc] at hi ⊢
            omega
          | some child =>
            simp [he, ht] at h
            subst r
            change paneCount child + 1 = paneCount c at hi
            change paneCountList ((if paneCount child = 0 then
              giveSpace d (c.sz d + 1) prev else prev).reverse ++ [child]) + 1 = paneCountList cs
            rw [countList_append, countList_reverse, paneCountList, hc]
            split <;> (try rw [countList_giveSpace]) <;> simp only [paneCountList] <;> omega

theorem count_trim (extra : Nat) (c : Cell) {r : Cell}
    (h : trim extra c = some r) : paneCount r + extra = paneCount c := by
  induction extra generalizing c with
  | zero => cases h; simp
  | succ extra ih =>
    cases he : trimOne (maxDepth + 1) c with
    | none => simp [trim, he] at h
    | some result =>
      cases result with
      | none => simp [trim, he] at h
      | some c' =>
        have ht : trim extra c' = some r := by simpa [trim, he] using h
        have hh := ih c' ht
        have hc : paneCount c' + 1 = paneCount c := count_trimOne _ _ he
        omega

theorem count_repairRoot (c : Cell) : paneCount (repairRoot c) = paneCount c := by
  cases c with
  | pane => rfl
  | node => simp only [repairRoot]; split <;> rfl

theorem count_validate (c : Cell) {r : Cell} (h : validate c = some r) :
    paneCount r = paneCount c := by
  have hc := count_removeEmpty c
  cases he : removeEmpty c with
  | none => simp [validate, he] at h
  | some c' =>
    by_cases hcheck : layoutCheck (repairRoot c') = true
    · have hv : repairRoot c' = r := by simpa [validate, he, hcheck] using h
      subst r
      exact (count_repairRoot c').trans (by simpa [he, countResult] using hc)
    · simp [validate, he, hcheck] at h

theorem count_prepare (n : Nat) (c : Cell) {r : Cell} (h : prepare n c = .done r) :
    paneCount r = n := by
  simp only [prepare] at h
  split at h
  · contradiction
  · rename_i hn
    have hle : n ≤ paneCount c := by simp at hn; omega
    split at h
    · contradiction
    · rename_i trimmed ht
      split at h
      · contradiction
      · rename_i result hv
        cases h
        have hcount := count_trim _ _ ht
        rw [count_validate _ hv]
        omega

mutual
theorem assignIds_append (c : Cell) (ids : List Nat) (h : paneCount c ≤ ids.length) :
    let result := c.assignIds ids
    result.1.paneIds ++ result.2 = ids ∧ result.2.length + paneCount c = ids.length := by
  cases c with
  | pane id sx sy =>
    cases ids with
    | nil => simp [paneCount] at h
    | cons next rest => simp [assignIds, paneCount]
  | node d sx sy cs =>
    simpa only [assignIds, ids_node, paneCount] using assignIdsList_append cs ids h
theorem assignIdsList_append (cs : List Cell) (ids : List Nat)
    (h : paneCountList cs ≤ ids.length) :
    let result := assignIdsList ids cs
    idsList result.1 ++ result.2 = ids ∧ result.2.length + paneCountList cs = ids.length := by
  cases cs with
  | nil => simp [assignIdsList, paneCountList]
  | cons c cs =>
    simp only [paneCountList] at h
    obtain ⟨ha, hl⟩ := assignIds_append c ids (by omega)
    obtain ⟨hb, hm⟩ := assignIdsList_append cs (c.assignIds ids).2 (by omega)
    change (c.assignIds ids).1.paneIds ++ idsList (assignIdsList (c.assignIds ids).2 cs).1 ++
        (assignIdsList (c.assignIds ids).2 cs).2 = ids ∧
      (assignIdsList (c.assignIds ids).2 cs).2.length + (paneCount c + paneCountList cs) = ids.length
    exact ⟨by rw [List.append_assoc, hb, ha], by omega⟩
end

theorem select_ids {s : String} {ids : List Nat} {r : Cell}
    (h : select s ids = .done r) : r.paneIds = ids := by
  simp only [select] at h
  split at h
  · contradiction
  · rename_i c hc
    split at h
    · rename_i prepared hp
      cases h
      have hcount := count_prepare ids.length c hp
      obtain ⟨ha, hl⟩ := assignIds_append prepared ids (by omega)
      have hnil : (prepared.assignIds ids).2 = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [hnil] using ha
    · contradiction
    · contradiction

end LayoutV1

theorem ids_mapPaneIds (f : Nat → Nat) (c : Cell) :
    (c.mapPaneIds f).paneIds = c.paneIds.map f := by
  induction c using Cell.induct with
  | hp => rfl
  | hn d sx sy cs ih =>
    simp only [mapPaneIds, ids_node]
    induction cs with
    | nil => rfl
    | cons c cs ht =>
      simp [mapPaneIdsList, ih c (by simp), ht (fun q hq => ih q (by simp [hq]))]

theorem rotateOrder_perm (d : RotateDir) (ids : List Nat) :
    List.Perm (rotateOrder d ids) ids := by
  cases ids with
  | nil => cases d <;> rfl
  | cons a ids =>
    cases d with
    | up => exact List.perm_append_singleton _ _
    | down =>
      have hn : a :: ids ≠ [] := by simp
      rw [rotateOrder, List.getLast?_eq_some_getLast hn]
      simpa only [Option.toList_some, List.cons_append, List.nil_append,
        List.dropLast_concat_getLast] using
        (List.perm_append_singleton ((a :: ids).getLast hn) ((a :: ids).dropLast)).symm

def lookupId (source dest : List Nat) (id : Nat) : Nat :=
  ((source.zip dest).find? fun move => move.1 == id).map Prod.snd |>.getD id

theorem lookupId_pair {xs ys : List Nat} {a b : Nat} (hx : xs.Nodup)
    (hm : (a, b) ∈ xs.zip ys) : lookupId xs ys a = b := by
  induction xs generalizing ys with
  | nil => simp at hm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hm
    | cons y ys =>
      rcases List.mem_cons.mp hm with he | ht
      · cases he
        simp [lookupId]
      · have hne : x ≠ a := fun h => (List.nodup_cons.mp hx).1 (h ▸ (List.of_mem_zip ht).1)
        simpa [lookupId, List.find?_cons, hne] using ih (List.nodup_cons.mp hx).2 ht

theorem lookupId_outside {xs ys : List Nat} {a : Nat} (hx : a ∉ xs) :
    lookupId xs ys a = a := by
  have hnone : ((xs.zip ys).find? fun move => move.1 == a) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨x, y⟩ hm he
    have hxa : x = a := by simpa using he
    exact hx (hxa ▸ (List.of_mem_zip hm).1)
  simp [lookupId, hnone]

theorem zip_pair_exists {xs ys : List Nat} {a : Nat} (hl : xs.length = ys.length) (h : a ∈ xs) :
    ∃ b, (a, b) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rcases List.mem_cons.mp h with rfl | ht
      · exact ⟨y, by simp⟩
      · obtain ⟨b, hb⟩ := ih (by simpa using hl) ht
        exact ⟨b, by simp [hb]⟩

theorem zip_pair_flip {xs ys : List Nat} {a b : Nat} (h : (a, b) ∈ xs.zip ys) :
    (b, a) ∈ ys.zip xs := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases List.mem_cons.mp h with he | ht
      · cases he
        simp
      · simp [ih ht]

theorem rotateId_leftInverse (d : RotateDir) (ids : List Nat) (h : ids.Nodup) (a : Nat) :
    lookupId (rotateOrder d ids) ids (rotateId d ids a) = a := by
  have hp := rotateOrder_perm d ids
  change lookupId (rotateOrder d ids) ids (lookupId ids (rotateOrder d ids) a) = a
  by_cases hm : a ∈ ids
  · obtain ⟨b, hb⟩ := zip_pair_exists hp.length_eq.symm hm
    rw [lookupId_pair h hb, lookupId_pair (hp.symm.nodup h) (zip_pair_flip hb)]
  · rw [lookupId_outside hm, lookupId_outside (fun hn => hm (hp.mem_iff.mp hn))]

theorem rotateId_bounded (d : RotateDir) (ids : List Nat) {next : Nat}
    (h : ids.Nodup) (hb : ∀ a ∈ ids, a < next) (a : Nat) (ha : a < next) :
    rotateId d ids a < next := by
  have hp := rotateOrder_perm d ids
  change lookupId ids (rotateOrder d ids) a < next
  by_cases hm : a ∈ ids
  · obtain ⟨b, hb'⟩ := zip_pair_exists hp.length_eq.symm hm
    rw [lookupId_pair h hb']
    exact hb b (hp.mem_iff.mp (List.of_mem_zip hb').2)
  · rwa [lookupId_outside hm]

theorem swapId_twice' (s t i : Nat) : swapId s t (swapId s t i) = i := by
  by_cases his : i = s
  · subst i
    by_cases hts : t = s <;> simp [swapId, hts]
  · by_cases hit : i = t <;> simp [swapId, his, hit]

abbrev GoodIds (next : Nat) (ids : List Nat) : Prop :=
  ids.Nodup ∧ ∀ id ∈ ids, id < next

theorem good_sublist {next : Nat} {as bs : List Nat} (h : GoodIds next bs)
    (hs : as.Sublist bs) : GoodIds next as :=
  ⟨hs.nodup h.1, fun i hi => h.2 i (hs.subset hi)⟩

theorem good_perm {next : Nat} {as bs : List Nat} (h : GoodIds next bs)
    (hp : List.Perm as bs) : GoodIds next as :=
  ⟨hp.symm.nodup h.1, fun i hi => h.2 i (hp.mem_iff.mp hi)⟩

theorem good_cons {next : Nat} {ids : List Nat} (h : GoodIds next ids) :
    GoodIds (next + 1) (next :: ids) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hm => (Nat.lt_irrefl next) (h.2 next hm), h.1⟩, ?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · omega
  · have := h.2 i hi
    omega

theorem good_map {f : Nat → Nat} {next : Nat} {ids : List Nat} (h : GoodIds next ids)
    (hinj : ∀ a b, f a = f b → a = b) (hb : ∀ a, a < next → f a < next) :
    GoodIds next (ids.map f) := by
  refine ⟨List.pairwise_map.mpr (h.1.imp (fun hne he => hne (hinj _ _ he))), ?_⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact hb j (h.2 j hj)

theorem insertPane_perm (target new : Nat) (before : Bool) (ids : List Nat) :
    List.Perm (Layout.insertPane target new before ids) (new :: ids) := by
  induction ids with
  | nil => rfl
  | cons id ids ih =>
    by_cases he : id = target
    · cases before <;> simp [Layout.insertPane, he, List.Perm.swap]
    · simpa [Layout.insertPane, he] using (ih.cons id).trans (List.Perm.swap new id ids)

namespace Layout

abbrev IdsOk (l : Layout) : Prop :=
  GoodIds l.next l.root.paneIds ∧ GoodIds l.next l.paneIds

theorem paneIds_eq (l : Layout) : l.paneIds = l.paneOrder.getD l.root.paneIds := rfl

theorem idsOk_of_same {l l' : Layout} (h : IdsOk l)
    (hr : l'.root.paneIds = l.root.paneIds) (hn : l'.next = l.next)
    (ho : l'.paneOrder = l.paneOrder) : IdsOk l' := by
  unfold IdsOk
  have he : l'.paneIds = l.paneIds := by rw [paneIds_eq l', paneIds_eq l, ho, hr]
  exact ⟨by simpa only [hr, hn] using h.1, by simpa only [hn, he] using h.2⟩

theorem idsOk_new {l : Layout} {r : Cell} {order : List Nat} (h : IdsOk l)
    (hr : List.Perm r.paneIds (l.next :: l.root.paneIds))
    (ho : List.Perm order (l.next :: l.paneIds)) :
    IdsOk { l with root := r, next := l.next + 1, paneOrder := some order } :=
  ⟨good_perm (good_cons h.1) hr, good_perm (good_cons h.2) ho⟩

theorem idsOk_rename (l : Layout) (f : Nat → Nat) (h : IdsOk l)
    (hi : ∀ a b, f a = f b → a = b) (hb : ∀ a, a < l.next → f a < l.next) :
    IdsOk { l with root := l.root.mapPaneIds f, paneOrder := l.paneOrder.map (·.map f) } := by
  have hr := ids_mapPaneIds f l.root
  refine ⟨by simpa only [hr] using good_map h.1 hi hb, ?_⟩
  have he : (l.paneOrder.map (·.map f)).getD (l.root.mapPaneIds f).paneIds = l.paneIds.map f := by
    cases ho : l.paneOrder <;> simp [paneIds_eq, ho, hr]
  change GoodIds l.next ((l.paneOrder.map (·.map f)).getD (l.root.mapPaneIds f).paneIds)
  rw [he]
  exact good_map h.2 hi hb

theorem idsOk_refit (l : Layout) (h : IdsOk l) : IdsOk l.refit := by
  refine idsOk_of_same h (ids_refit l) ?_ ?_ <;> unfold refit <;> split <;> rfl

theorem exec_idsOk (l : Layout) (c : Cmd) (h : IdsOk l)
    (l' : Layout) (he : l.exec c = .done l') : IdsOk l' := by
  cases c with
  | split target t before size =>
    cases hs : split l.next target t before size l.root with
    | none => simp [exec, hs, ofOption] at he
    | some r =>
      simp only [exec, hs, Option.map_some, ofOption, Outcome.done.injEq] at he
      subst l'
      exact idsOk_new h (split_ids l.root hs) (insertPane_perm _ _ _ _)
  | splitFull t before size =>
    simp only [exec] at he
    split at he
    · rename_i r hs
      cases he
      apply idsOk_new h (splitFull_ids l.root hs)
      cases before <;> simp
    · contradiction
    · contradiction
  | resize target t change =>
    simp only [exec] at he
    split at he
    · rename_i r hr
      cases he
      exact idsOk_of_same h (ids_of_shape (resize_shape _ _ _ _ _ hr)) rfl rfl
    · contradiction
  | resizeTo target t size =>
    simp only [exec] at he
    split at he
    · rename_i r hr
      cases he
      exact idsOk_of_same h (ids_of_shape (resize_shape _ _ _ _ _ hr)) rfl rfl
    · contradiction
  | kill target =>
    cases hk : kill target l.root with
    | none => simp [exec, hk, ofOption] at he
    | some r =>
      simp only [exec, hk, Option.map_some, ofOption, Outcome.done.injEq] at he
      subst l'
      exact ⟨good_sublist h.1 (kill_ids l.root hk), good_sublist h.2 List.filter_sublist⟩
  | window sx sy =>
    simp only [exec] at he
    split at he
    · cases he; exact h
    · contradiction
  | swap s t =>
    simp only [exec] at he
    split at he
    · rename_i hm
      cases he
      have hst : s ∈ l.paneIds ∧ t ∈ l.paneIds := by simpa using hm
      have hs := h.2.2 s hst.1
      have ht := h.2.2 t hst.2
      apply idsOk_rename l _ h
      · intro a b hab
        simpa only [swapId_twice'] using congrArg (swapId s t) hab
      · intro a ha
        unfold swapId
        split <;> first | assumption | (split <;> assumption)
    · contradiction
  | rotate d =>
    cases he
    apply idsOk_rename l _ h
    · intro a b hab
      simpa only [rotateId_leftInverse d l.paneIds h.2.1] using
        congrArg (lookupId (rotateOrder d l.paneIds) l.paneIds) hab
    · exact fun a ha => rotateId_bounded d l.paneIds h.2.1 h.2.2 a ha
  | preset p =>
    simp only [exec] at he
    split at he
    · rename_i r hp
      cases he
      refine ⟨?_, h.2⟩
      rcases preset_ids hp with hr | ⟨kept, hk, hr⟩
      · exact hr ▸ h.1
      · exact good_perm (good_sublist h.2 hk) hr
    · contradiction
  | spread target =>
    simp only [exec] at he
    split at he
    · rename_i r hs
      cases he
      exact ⟨spread_ids l.root hs ▸ h.1, h.2⟩
    · contradiction
    · contradiction
  | selectLayout input =>
    simp only [exec] at he
    split at he
    · rename_i r hs
      cases he
      have hr := LayoutV1.select_ids hs
      refine ⟨hr ▸ h.2, ?_⟩
      change GoodIds l.next (l.paneOrder.getD r.paneIds)
      rw [hr]
      cases ho : l.paneOrder <;> simpa [paneIds_eq, ho] using h.2
    · contradiction
    · contradiction

theorem step_idsOk (l : Layout) (c : Cmd) (h : IdsOk l) : IdsOk (l.step c) := by
  unfold step
  cases he : l.exec c with
  | done l' => exact idsOk_refit l' (exec_idsOk l c h l' he)
  | noop => cases c <;> first | exact h | exact idsOk_refit l h
  | undefined => exact idsOk_refit l h

theorem run_idsOk (l : Layout) (cmds : List Cmd) (h : IdsOk l) : IdsOk (l.run cmds) := by
  induction cmds generalizing l with
  | nil => exact h
  | cons c cs ih => exact ih (l.step c) (step_idsOk l c h)

end Layout

theorem run_ids_distinct (sx sy : Nat) (cmds : List Cmd) :
    let result := (Layout.init sx sy).run cmds
    result.root.paneIds.Nodup ∧ ∀ id ∈ result.root.paneIds, id < result.next := by
  have h : Layout.IdsOk (Layout.init sx sy) := by
    change GoodIds 1 [0] ∧ GoodIds 1 [0]
    simp [GoodIds, List.nodup_cons]
  exact (Layout.run_idsOk _ cmds h).1

end Tmuxspec
