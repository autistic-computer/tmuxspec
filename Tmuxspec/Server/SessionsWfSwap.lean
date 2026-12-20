import Tmuxspec.Server.SessionsWfKill

namespace Tmuxspec.Server.Sessions

theorem swapLink_index (sid a b : Nat) (l r q : Winlink) :
    (swapLink sid a l b r q).index = q.index := by
  unfold swapLink
  split
  · rfl
  · split <;> rfl

theorem swapSession_valid {s : Session} {src dst : Nat} {l r : Winlink} (h : s.Valid) :
    (swapSessionLinks src l dst r s).Valid := by
  let f := swapLink s.id src l dst r
  have indices : ∀ i, (∃ q ∈ s.links, q.index = i) →
      ∃ q ∈ (swapSessionLinks src l dst r s).links, q.index = i := by
    rintro i ⟨q, hq, hi⟩
    exact ⟨f q, List.mem_map_of_mem hq, (swapLink_index ..).trans hi⟩
  refine ⟨?_, indices _ h.currentLink, h.lastWindows.1, fun i hi => indices i (h.lastWindows.2 i hi)⟩
  change (s.links.map f).Pairwise _
  rw [List.pairwise_map]
  exact h.linkOrder.imp (fun h => by simpa only [f, swapLink_index] using h)

def swapMarkedBindings (st : State) (src : Session) (l : Winlink) (dst : Session) (r : Winlink) : State :=
  { swapBindings st src l dst r with marked := none }

theorem swapMarkedBindings_wf {st : State} {src dst : Session} {l r : Winlink}
    (wf : WellFormed st) (hsrc : src ∈ st.sessions) (hdst : dst ∈ st.sessions)
    (hl : l ∈ src.links) (hr : r ∈ dst.links) (distinct : l.window ≠ r.window) :
    WellFormed (swapMarkedBindings st src l dst r) := by
  let f := swapSessionLinks src.id l dst.id r
  let next := swapMarkedBindings st src l dst r
  have srcWin := wf.linkWindows src hsrc l hl
  have dstWin := wf.linkWindows dst hdst r hr
  have unique {s a : Session} {x y : Winlink} (hs : s ∈ st.sessions) (ha : a ∈ st.sessions)
      (hx : x ∈ s.links) (hy : y ∈ a.links) (ids : s.id = a.id) (idx : x.index = y.index) : x = y := by
    have eq := registryId_inj Session.id wf.sessionIds hs ha ids
    subst a
    exact registryId_inj Winlink.index (pending_distinct (wf.sessionsValid s hs)) hx hy idx
  have slots : dst.id = src.id → r.index ≠ l.index :=
    fun eq ei => distinct (congrArg Winlink.window (unique hdst hsrc hr hl eq ei).symm)
  have srcLink : (swapLink src.id src.id l dst.id r l).window = r.window := by simp [swapLink]
  have dstLink : (swapLink dst.id src.id l dst.id r r).window = l.window := by
    by_cases same : dst.id = src.id
    · simp [swapLink, slots same]
    · simp [swapLink, same]
  have newMember (s : Session) (hs : s ∈ st.sessions) :
      f s ∈ next.sessions := List.mem_map_of_mem hs
  have newLink (s : Session) (q : Winlink) (hq : q ∈ s.links) :
      swapLink s.id src.id l dst.id r q ∈ (f s).links := List.mem_map_of_mem hq
  have regs : RegistryWF next := by
    refine { wf.toRegistryWF with sessionIds := ?_, sessionOrder := ?_, sessionBound := ?_, sessionsValid := ?_ }
    · change ((st.sessions.map f).map Session.id).Nodup
      simpa only [List.map_map, Function.comp_def, f, swapSessionLinks] using wf.sessionIds
    · change (st.sessions.map f).Pairwise _
      rw [List.pairwise_map]
      exact wf.sessionOrder
    · intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact wf.sessionBound s hs
    · intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact swapSession_valid (wf.sessionsValid s hs)
  refine ⟨regs, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, wf.optionsMatch.windows, wf.optionsMatch.panes⟩⟩
  · intro a ha q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp hq
    change ∃ w ∈ st.windows, w.id = (swapLink s.id src.id l dst.id r old).window
    unfold swapLink
    split
    · exact dstWin
    · split
      · exact srcWin
      · exact wf.linkWindows s hs old oldMem
  · intro w hw
    obtain ⟨s, hs, q, hq, eq⟩ := wf.windowLinks w hw
    by_cases source : (s.id == src.id && q.index == l.index) = true
    · obtain ⟨sid, idx⟩ := Bool.and_eq_true_iff.mp source
      have old : q = l := unique hs hsrc hq hl (beq_iff_eq.mp sid) (beq_iff_eq.mp idx)
      exact ⟨f dst, newMember dst hdst, _, newLink dst r hr, dstLink.trans ((congrArg Winlink.window old).symm.trans eq)⟩
    · by_cases target : (s.id == dst.id && q.index == r.index) = true
      · obtain ⟨sid, idx⟩ := Bool.and_eq_true_iff.mp target
        have old : q = r := unique hs hdst hq hr (beq_iff_eq.mp sid) (beq_iff_eq.mp idx)
        exact ⟨f src, newMember src hsrc, _, newLink src l hl, srcLink.trans ((congrArg Winlink.window old).symm.trans eq)⟩
      · exact ⟨f s, newMember s hs, _, newLink s q hq, by simpa [swapLink, source, target] using eq⟩
  · intro c hc id eq
    obtain ⟨s, hs, sid⟩ := wf.clientSessions c hc id eq
    exact ⟨f s, newMember s hs, sid⟩
  · intro m hm
    cases hm
  · change (st.options.sessions.map Prod.fst).Perm ((st.sessions.map f).map Session.id)
    simpa only [List.map_map, Function.comp_def, f, swapSessionLinks] using wf.optionsMatch.sessions

theorem swapMarkedBindings_member {st : State} {src dst s : Session} {l r : Winlink}
    (mem : s ∈ st.sessions) :
    swapSessionLinks src.id l dst.id r s ∈ (swapMarkedBindings st src l dst r).sessions :=
  List.mem_map_of_mem mem

theorem swapWindow_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (swapWindow g st inv cmd) := by
  unfold swapWindow
  apply recalculateSizes_preserved
  unfold swapWindowRaw
  apply finish_preserved wf
  refine (resolve_outcomes g st inv (flag cmd 's') .window { defaultMarked := true }).bind fun source _ => ?_
  refine (resolve_outcomes g st inv (flag cmd 't') .window).bind fun target _ => ?_
  refine (resolvedSession_outcomes ..).bind fun src hsrc => ?_
  refine (resolvedSession_outcomes ..).bind fun dst hdst => ?_
  refine (resolvedLink_outcomes ..).bind fun l hl => ?_
  refine (resolvedLink_outcomes ..).bind fun r hr => ?_
  by_cases grouped : sameGroup src dst = true
  · simp only [grouped, ite_true]
    exact Or.inl ⟨_, _, rfl⟩
  · simp only [grouped]
    by_cases equal : (l.window == r.window) = true
    · simp only [equal, ite_true]
      exact ok_preserved st cmd wf rfl
    · simp only [equal]
      by_cases groups : touchesGroup [src, dst] = true
      · simp only [groups, ite_true]
        exact Or.inr ⟨_, rfl⟩
      · simp only [groups]
        let swapped := swapMarkedBindings st src l dst r
        let mark := (trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩)
        have valid := swapMarkedBindings_wf wf hsrc hdst hl hr (fun eq => equal (beq_iff_eq.mpr eq))
        by_cases detached : (!has cmd 'd') = true
        · simp only [detached, ite_true]
          exact ok_preserved st cmd (installMark_wf valid _) rfl
        · simp only [detached]
          refine (require_outcomes st (sessionById swapped dst.id)).bind fun s eq => ?_
          obtain ⟨smem, sid⟩ := session_lookup eq
          have correct := registryId_inj Session.id valid.sessionIds smem
            (swapMarkedBindings_member (st := st) (src := src) (dst := dst) (l := l) (r := r) hdst) sid
          have found : ∃ q ∈ s.links, q.index = r.index := by
            rw [correct]
            exact ⟨_, List.mem_map_of_mem hr, swapLink_index ..⟩
          have after := select_wellFormed valid smem found
          cases plan : select swapped s r.index with
          | mk state rest =>
            rcases rest with ⟨t, events⟩
            rw [plan] at after
            change Outcomes (match select swapped s r.index with
              | (state, _, selected) => do
                if src.id == dst.id then
                  return ok (installMark state mark) (selected ++ automaticHook g st inv target "after-swap-window")
                let s ← require st (sessionById state src.id)
                let (state, _, selectedSrc) := select state s l.index
                return ok (installMark state mark) (selected ++ selectedSrc ++ automaticHook g st inv target "after-swap-window")) _ _
            rw [plan]
            by_cases different : (src.id == dst.id) = true
            · simp only [different, ite_true]
              exact ok_preserved st cmd (installMark_wf after _) rfl
            · simp only [different]
              refine (require_outcomes st (sessionById state src.id)).bind fun a got => ?_
              obtain ⟨amem, aid⟩ := session_lookup got
              let ss := swapSessionLinks src.id l dst.id r src
              have oldMember : ss ∈ swapped.sessions := swapMarkedBindings_member hsrc
              have still : ss ∈ state.sessions := by
                have diff : ss.id ≠ s.id := fun eq => different (beq_iff_eq.mpr (eq.trans sid))
                have ses := congrArg (fun k : State × Session × List String => k.1.sessions) plan
                have mem : ss ∈ (select swapped s r.index).1.sessions := by
                  unfold select
                  split
                  · exact oldMember
                  · exact replaceSession_member_other oldMember (by simpa only [(selectIndex_view s r.index (some (swapped.nextWindow, swapped.clock + 1))).1] using diff)
                rwa [ses] at mem
              have eq := registryId_inj Session.id after.sessionIds amem still aid
              have found : ∃ q ∈ a.links, q.index = l.index := by
                rw [eq]
                exact ⟨_, List.mem_map_of_mem hl, swapLink_index ..⟩
              have endWf := select_wellFormed after amem found
              cases used : select state a l.index with
              | mk result rest =>
                rcases rest with ⟨selected, emitted⟩
                rw [used] at endWf
                exact ok_preserved st cmd (installMark_wf endWf _) rfl

end Tmuxspec.Server.Sessions
