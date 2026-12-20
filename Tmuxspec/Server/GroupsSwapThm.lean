import Tmuxspec.Server.GroupsSelectionThm
import Tmuxspec.Server.SessionsWfSwap

namespace Tmuxspec.Server.Groups

open Sessions

theorem installMark_live {st : State} (before : Live st) (mark : Option TrackedMark) :
    Live (installMark st mark) := by
  refine live_nil (installMark_wf before.1.close mark) ?_
  cases mark with
  | none => exact before.2
  | some m =>
    unfold installMark rememberMark
    dsimp only
    cases found : sessionById st m.origin with
    | none =>
      simp only [sessionById] at found ⊢
      rw [found]
      exact before.2
    | some s =>
      simp only [sessionById] at found ⊢
      rw [found]
      let marked := {st with marked := visibleMark st m}
      let dormant := if (visibleMark st m).isNone then some (m.link, m.window, m.pane) else none
      let displaced := dormant.bind fun (ref, wid, pane) => saveDisplacedLink marked m.origin ref wid pane
      let base := { marked with displacedMark := displaced }
      let stored := if displaced.isSome then none else dormant
      have row := roster_replace (st := base) (new := {s with dormantMark := stored})
        (show RegistryWF base from {before.1.registry with }) (session_lookup found).1 rfl
      exact before.2.of_roster_subset (fun {_} h => by rwa [row] at h)

theorem syncFrom_live {st : State} (before : Live st) (sid : Nat) :
    Live (syncFrom st sid).1 :=
  let preserved := syncFrom_preserves before.1.close before.2 sid
  live_nil preserved.1 preserved.2

theorem swapMarkedBindings_live {st : State} {src dst : Session} {l r : Winlink}
    (before : Live st) (hs : src ∈ st.sessions) (hd : dst ∈ st.sessions)
    (hl : l ∈ src.links) (hr : r ∈ dst.links) (different : l.window ≠ r.window) :
    Live (swapMarkedBindings st src l dst r) := by
  refine live_nil (swapMarkedBindings_wf before.1.close hs hd hl hr different) ?_
  apply before.2.of_roster_subset
  have row : roster (swapMarkedBindings st src l dst r) = roster st := by
    simp [roster, swapMarkedBindings, swapBindings, List.map_map, Function.comp_def,
      membership, swapSessionLinks]
  exact fun x h => row ▸ h

theorem groupedSwapSelection_outcomes (st : State) (src dst : Session) (l r : Winlink)
    (swapped : State) (before : Live swapped) (both : Bool) :
    Outcomes (groupedSwapSelection st swapped src dst l r both)
      (fun a => Live a.1) (OrdinaryFailure st) := by
  unfold groupedSwapSelection
  cases both
  · exact before
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine (require_outcomes st (sessionById swapped dst.id)).bind fun s found => ?_
    let selected := selectSlot swapped s r.index
    have live : Live selected.1 := selectSlot_preserves_live before (session_lookup found).1 r.index
    by_cases same : (src.id == dst.id) = true
    · simp only [same, ite_true]
      exact live
    · simp only [same]
      refine (require_outcomes st (sessionById selected.1 src.id)).bind fun s found => ?_
      exact selectSlot_preserves_live live (session_lookup found).1 l.index

theorem swapGroupedWindow_preserves (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : WellFormed st) (groups : GroupsOK st) :
    WellFormed (swapGroupedWindow g st inv cmd).state ∧
      GroupsOK (swapGroupedWindow g st inv cmd).state := by
  let before := live_nil wf groups
  have result : Live (swapGroupedWindow g st inv cmd).state := by
    unfold swapGroupedWindow
    apply recalculateSizes_live
    apply finishLive before
    refine (resolve_outcomes g st inv (flag cmd 's') .window { defaultMarked := true }).bind fun source _ => ?_
    refine (resolve_outcomes g st inv (flag cmd 't') .window).bind fun target _ => ?_
    refine (resolvedSession_outcomes ..).bind fun src hs => ?_
    refine (resolvedSession_outcomes ..).bind fun dst hd => ?_
    refine (resolvedLink_outcomes ..).bind fun l hl => ?_
    refine (resolvedLink_outcomes ..).bind fun r hr => ?_
    by_cases grouped : sameGroup src dst = true
    · simp only [grouped, ite_true]
      exact Or.inl ⟨_, _, rfl⟩
    · simp only [grouped]
      by_cases equal : (l.window == r.window) = true
      · simp only [equal, ite_true]
        exact before
      · simp only [equal]
        let swapped := swapMarkedBindings st src l dst r
        have installed := swapMarkedBindings_live before hs hd hl hr (fun eq => equal (beq_iff_eq.mpr eq))
        refine (groupedSwapSelection_outcomes st src dst l r swapped installed (has cmd 'd')).bind
          fun ⟨state, _⟩ selected => ?_
        let mark := (trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩)
        let installed := installMark state mark
        have good : Live installed := installMark_live selected _
        have first := syncFrom_live good src.id
        generalize copy : syncFrom installed src.id = synced at first ⊢
        rcases synced with ⟨after, events⟩
        dsimp only
        by_cases same : (src.id == dst.id) = true
        · simp only [same, ite_true]
          exact first
        · simp only [same]
          exact syncFrom_live first dst.id
  exact ⟨result.1.close, result.2⟩

theorem installMark_groupLinks {st : State} (mark : Option TrackedMark) :
    ∀ a ∈ (installMark st mark).sessions, ∃ a0 ∈ st.sessions,
      a0.id = a.id ∧ a0.group = a.group ∧ a0.links = a.links := by
  cases mark with
  | none => exact fun a ha => ⟨a, ha, rfl, rfl, rfl⟩
  | some m =>
    unfold installMark rememberMark
    dsimp only
    cases h : sessionById { st with marked := visibleMark st m } m.origin with
    | none =>
      simp only [sessionById] at h ⊢
      rw [h]
      exact fun a ha => ⟨a, ha, rfl, rfl, rfl⟩
    | some s =>
      simp only [sessionById] at h ⊢
      rw [h]
      intro a ha
      rcases replaceSession_member_cases ha with rfl | ⟨old, _⟩
      · exact ⟨s, (session_lookup h).1, rfl, rfl, rfl⟩
      · exact ⟨a, old, rfl, rfl, rfl⟩

theorem selectSlot_groupLinks_of_mem {st : State} {s : Session} (mem : s ∈ st.sessions) (idx : Nat) :
    ∀ a ∈ (selectSlot st s idx).1.sessions, ∃ a0 ∈ st.sessions,
      a0.id = a.id ∧ a0.group = a.group ∧ a0.links = a.links := by
  unfold selectSlot
  cases linkAt s idx with
  | none => exact fun a ha => ⟨a, ha, rfl, rfl, rfl⟩
  | some l =>
    by_cases same : (idx == s.current) = true
    · simp only [same, ite_true]
      exact fun a ha => ⟨a, ha, rfl, rfl, rfl⟩
    · simp only [same, Bool.false_eq_true, ite_false]
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      unfold select at hb
      simp only [same, Bool.false_eq_true, ite_false] at hb
      rcases replaceSession_member_cases hb with rfl | ⟨old, _⟩
      · exact ⟨s, mem, by simp [selectIndex, same], by simp [selectIndex, same], by simp [selectIndex, same]⟩
      · exact ⟨b, old, rfl, rfl, rfl⟩

theorem groupedSwapSelection_preserves {st swapped : State} {src dst : Session} {l r : Winlink}
    (before : Live swapped) (both : Bool) :
    Outcomes (groupedSwapSelection st swapped src dst l r both)
      (fun a => Live a.1 ∧ roster a.1 = roster swapped ∧
        ∀ x ∈ a.1.sessions, ∃ x0 ∈ swapped.sessions,
          x0.id = x.id ∧ x0.group = x.group ∧ x0.links = x.links)
      (OrdinaryFailure st) := by
  unfold groupedSwapSelection
  cases both with
  | false => exact ⟨before, rfl, fun x hx => ⟨x, hx, rfl, rfl, rfl⟩⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine (require_outcomes st (sessionById swapped dst.id)).bind fun s1 found1 => ?_
    have mem1 := (session_lookup found1).1
    have live1 := selectSlot_preserves_live before mem1 r.index
    have ros1 := roster_selectSlot before.1.registry mem1 r.index
    have sub1 := selectSlot_groupLinks_of_mem mem1 r.index
    by_cases same : (src.id == dst.id) = true
    · simp only [same, ite_true]
      exact ⟨live1, ros1, sub1⟩
    · simp only [same, Bool.false_eq_true, ite_false]
      refine (require_outcomes st (sessionById (selectSlot swapped s1 r.index).1 src.id)).bind fun s2 found2 => ?_
      have mem2 := (session_lookup found2).1
      have live2 := selectSlot_preserves_live live1 mem2 l.index
      have ros2 := (roster_selectSlot live1.1.registry mem2 l.index).trans ros1
      have sub2 : ∀ x ∈ (selectSlot (selectSlot swapped s1 r.index).1 s2 l.index).1.sessions,
          ∃ x0 ∈ swapped.sessions, x0.id = x.id ∧ x0.group = x.group ∧ x0.links = x.links := by
        intro x hx
        obtain ⟨x1, hx1, id1, g1, l1⟩ := selectSlot_groupLinks_of_mem mem2 l.index x hx
        obtain ⟨x0, hx0, id0, g0, l0⟩ := sub1 x1 hx1
        exact ⟨x0, hx0, id0.trans id1, g0.trans g1, l0.trans l1⟩
      exact ⟨live2, ros2, sub2⟩

theorem swapGroupedWindow_synchronizes (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st) :
    Synchronized (swapGroupedWindow g st inv cmd).state := by
  let before := live_nil wf groups
  unfold swapGroupedWindow
  apply recalculateSizes_synchronized
  apply finishSync sync
  refine (resolve_outcomes g st inv (flag cmd 's') .window { defaultMarked := true }).bind fun source _ => ?_
  refine (resolve_outcomes g st inv (flag cmd 't') .window).bind fun target _ => ?_
  refine (resolvedSession_outcomes ..).bind fun src hs => ?_
  refine (resolvedSession_outcomes ..).bind fun dst hd => ?_
  refine (resolvedLink_outcomes ..).bind fun l hl => ?_
  refine (resolvedLink_outcomes ..).bind fun r hr => ?_
  by_cases grouped : sameGroup src dst = true
  · simp only [grouped, ite_true]
    exact Or.inl ⟨_, _, rfl⟩
  · simp only [grouped, Bool.false_eq_true, ite_false]
    by_cases equal : (l.window == r.window) = true
    · simp only [equal, ite_true]
      exact sync
    · simp only [equal, Bool.false_eq_true, ite_false]
      let swapped := swapMarkedBindings st src l dst r
      have installed := swapMarkedBindings_live before hs hd hl hr (fun eq => equal (beq_iff_eq.mpr eq))
      have swappedRoster : roster swapped = roster st := by
        simp [swapped, roster, swapMarkedBindings, swapBindings, List.map_map, Function.comp_def,
          membership, swapSessionLinks]
      have swappedSub : ∀ x ∈ swapped.sessions, ∃ x0 ∈ st.sessions,
          x0.id = x.id ∧ x0.group = x.group ∧
          (x0.id ≠ src.id → x0.id ≠ dst.id → x0.links = x.links) := by
        intro x hx
        obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
        refine ⟨x0, hx0, rfl, rfl, fun neSrc neDst => ?_⟩
        unfold swapSessionLinks
        have idLinks : x0.links.map (swapLink x0.id src.id l dst.id r) = x0.links := by
          conv => rhs; rw [← List.map_id x0.links]
          apply List.map_congr_left
          intro link _
          simp [swapLink, neSrc, neDst]
        exact idLinks.symm
      refine (groupedSwapSelection_preserves (st := st) (src := src) (dst := dst) (l := l) (r := r)
          installed (has cmd 'd')).bind fun ⟨state, _⟩ ⟨selLive, selRos, selSub⟩ => ?_
      let mark := (trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩)
      let ready := installMark state mark
      have readyLive : Live ready := installMark_live selLive mark
      have readyRos : roster ready = roster st := by
        have mRos : roster ready = roster state := by
          unfold ready
          cases mark with
          | none => rfl
          | some m =>
            unfold installMark rememberMark
            dsimp only
            cases h : sessionById { state with marked := visibleMark state m } m.origin with
            | none =>
              simp only [sessionById] at h ⊢
              rw [h]
              rfl
            | some s =>
              simp only [sessionById] at h ⊢
              rw [h]
              exact roster_replace (st := { state with marked := visibleMark state m })
                (show RegistryWF { state with marked := visibleMark state m } from { selLive.1.registry with })
                (session_lookup h).1 rfl
        exact mRos.trans (selRos.trans swappedRoster)
      have readyOtherSync : ∀ a ∈ ready.sessions, ∀ b ∈ ready.sessions, a.group.isSome = true →
          a.group = b.group → a.group ≠ src.group → a.group ≠ dst.group → a.links = b.links := by
        intro a ha b hb named same neSrcG neDstG
        obtain ⟨a1, ha1, idA1, gA1, lA1⟩ := installMark_groupLinks mark a ha
        obtain ⟨a2, ha2, idA2, gA2, lA2⟩ := selSub a1 ha1
        obtain ⟨a0, ha0, idA0, gA0, lA0⟩ := swappedSub a2 ha2
        obtain ⟨b1, hb1, idB1, gB1, lB1⟩ := installMark_groupLinks mark b hb
        obtain ⟨b2, hb2, idB2, gB2, lB2⟩ := selSub b1 hb1
        obtain ⟨b0, hb0, idB0, gB0, lB0⟩ := swappedSub b2 hb2
        have gA : a0.group = a.group := gA0.trans (gA2.trans gA1)
        have gB : b0.group = b.group := gB0.trans (gB2.trans gB1)
        have a0NeSrc : a0.id ≠ src.id := fun eq =>
          neSrcG (gA.symm.trans (congrArg Session.group (registryId_inj Session.id wf.sessionIds ha0 hs eq)))
        have a0NeDst : a0.id ≠ dst.id := fun eq =>
          neDstG (gA.symm.trans (congrArg Session.group (registryId_inj Session.id wf.sessionIds ha0 hd eq)))
        have b0NeSrc : b0.id ≠ src.id := fun eq =>
          neSrcG (same.trans (gB.symm.trans (congrArg Session.group (registryId_inj Session.id wf.sessionIds hb0 hs eq))))
        have b0NeDst : b0.id ≠ dst.id := fun eq =>
          neDstG (same.trans (gB.symm.trans (congrArg Session.group (registryId_inj Session.id wf.sessionIds hb0 hd eq))))
        have lA : a0.links = a.links := (lA0 a0NeSrc a0NeDst).trans (lA2.trans lA1)
        have lB : b0.links = b.links := (lB0 b0NeSrc b0NeDst).trans (lB2.trans lB1)
        exact lA.symm.trans ((sync a0 ha0 b0 hb0 (gA.symm ▸ named) (gA.trans (same.trans gB.symm))).trans lB)
      obtain ⟨src', _, hSrc', _, gSrc', _⟩ := session_of_roster readyLive.1.registry readyRos.symm hs
      have firstOpen := syncFrom_open (sid := src.id) (pin := none) readyLive.1 (by simp)
      have firstRos := roster_syncFrom (pin := none) readyLive.1 src.id (by simp)
      have firstSync := syncFrom_synchronizesExcept (pin := none) dst.group readyLive.1 hSrc' (by simp)
        (gSrc'.symm ▸ readyOtherSync)
      cases syncEq : syncFrom ready src.id with
      | mk after events =>
        rw [syncEq] at firstOpen firstRos firstSync
        dsimp only at firstOpen firstRos firstSync
        by_cases same : (src.id == dst.id) = true
        · simp only [same, ite_true]
          have eqSD : src = dst := registryId_inj Session.id wf.sessionIds hs hd (beq_iff_eq.mp same)
          have fullSync : Synchronized (syncFrom ready src.id).1 :=
            syncFrom_synchronizes (pin := none) readyLive.1 hSrc' (by simp) (fun a ha b hb named sm neS =>
              readyOtherSync a ha b hb named sm (gSrc' ▸ neS) (eqSD ▸ gSrc' ▸ neS))
          rw [syncEq] at fullSync
          exact fullSync
        · simp only [same, Bool.false_eq_true, ite_false]
          obtain ⟨dst', _, hDst', _, gDst', _⟩ :=
            session_of_roster firstOpen.registry (firstRos.trans readyRos).symm hd
          exact syncFrom_synchronizes (pin := none) firstOpen hDst' (by simp) (gDst'.symm ▸ firstSync)

end Tmuxspec.Server.Groups
