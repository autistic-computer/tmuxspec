import Tmuxspec.Server.PanesGroupsThm
import Tmuxspec.Server.PanesFloatingGroupsThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

theorem detachLink_live_of_safe {g : Given} {st : State} {s : Session} {l : Winlink}
    {pin : Option Nat} {orphans : List Nat} (wf : Groups.Live st orphans)
    (safe : Sessions.SafeAutomaticRenumber g st) (mem : s ∈ st.sessions) (hl : l ∈ s.links)
    (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Sessions.Outcomes (Groups.detachLink st s l pin dispose)
      (fun a => Groups.Live a.1 orphans ∧ Sessions.SafeAutomaticRenumber g a.1)
      Sessions.DeferredOutside := by
  have hOut := Groups.detachLink_outcomes wf mem hl pinned (dispose := dispose) (contract := contract)
  have hRet := Groups.detachLink_retains st s l pin (dispose := dispose) (contract := contract)
  have hDist : Sessions.Outcomes (Groups.detachLink st s l pin dispose)
      (fun a => Sessions.DistinctSessionWindows st → Sessions.DistinctSessionWindows a.1)
      Sessions.DeferredOutside := by
    cases eq : Groups.detachLink st s l pin dispose with
    | error e => rwa [eq] at hOut
    | ok a =>
      intro d
      have hd := Groups.detachLink_distinct wf d mem hl pinned (dispose := dispose) (contract := contract)
      rwa [eq] at hd
  refine (Groups.outcomes_and (Groups.outcomes_and hOut hRet) hDist).mono
    (fun a ⟨⟨live, ret⟩, dist⟩ => ⟨live, safe.imp (fun off => off.retained ret) dist⟩)
    (fun _ e => e)

theorem killHosted_live_of_safe (g : Given) (wid sid : Nat) (pin : Option Nat) (fuel : Nat)
    (st : State) (orphans : List Nat) (before : Groups.Live st orphans)
    (safe : Sessions.SafeAutomaticRenumber g st) (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Sessions.Outcomes (Groups.killHosted wid sid pin dispose fuel st)
      (fun a => Groups.Live a.1 orphans ∧ Sessions.SafeAutomaticRenumber g a.1)
      Sessions.DeferredOutside := by
  induction fuel generalizing st with
  | zero => exact ⟨before, safe⟩
  | succ fuel ih =>
    rw [Groups.killHosted]
    cases current : sessionById st sid with
    | none => exact ⟨before, safe⟩
    | some s =>
      dsimp only
      cases candidate : s.links.find? (·.window == wid) with
      | none => exact ⟨before, safe⟩
      | some l =>
        have mem := (Sessions.session_lookup current).1
        have link := List.mem_of_find?_eq_some candidate
        refine (detachLink_live_of_safe before safe mem link pinned (dispose := dispose) (contract := contract)).bind fun ⟨state, _⟩ h => ?_
        exact (ih state h.1 h.2).bind fun ⟨_, _⟩ h2 => h2

theorem killWindowVisit_live_of_safe (g : Given) {wid : Nat} {acc : State × List Groups.Event}
    (candidate : Session) (before : Groups.Live acc.1 [wid])
    (safe : Sessions.SafeAutomaticRenumber g acc.1)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Sessions.Outcomes (Groups.killWindowVisit wid acc candidate dispose)
      (fun stage => Groups.Live stage.1 [wid] ∧ Sessions.SafeAutomaticRenumber g stage.1)
      Sessions.DeferredOutside := by
  rcases acc with ⟨state, events⟩
  unfold Groups.killWindowVisit
  dsimp only
  cases lookup : sessionById state candidate.id with
  | none => exact ⟨before, safe⟩
  | some member =>
    dsimp only
    by_cases absent : (!(member.links.any (·.window == wid))) = true
    · simp only [absent, ite_true]
      exact ⟨before, safe⟩
    · simp only [absent, Bool.false_eq_true, ite_false]
      exact (killHosted_live_of_safe g wid member.id (some wid) member.links.length state [wid]
        before safe (by simp) (dispose := dispose) (contract := contract)).bind fun ⟨_, _⟩ proof => proof

theorem renumberGroup_live_of_safe (g : Given) {st : State} {orphans : List Nat}
    (before : Groups.Live st orphans) (safe : Sessions.SafeAutomaticRenumber g st) (sid : Nat) :
    Groups.Live (Groups.renumberGroup g st sid) orphans ∧
      Sessions.SafeAutomaticRenumber g (Groups.renumberGroup g st sid) := by
  rcases safe with off | dist
  · rw [Groups.renumberGroup_off before.1.options off sid]
    exact ⟨before, Or.inl off⟩
  · exact ⟨Groups.renumberGroup_open (g := g) before sid (Groups.distinct_renumberSafe before.1 dist),
      Or.inr (Groups.renumberGroup_distinct (g := g) before.1 dist sid)⟩

theorem killWindowId_live_of_safe (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (before : Groups.Live st) (safe : Sessions.SafeAutomaticRenumber g st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Sessions.Outcomes (Groups.killWindowId g st wid rekey dispose)
      (fun a => Groups.Live a.1 ∧ Sessions.SafeAutomaticRenumber g a.1)
      Sessions.DeferredOutside := by
  unfold Groups.killWindowId
  have loop (candidates : List Session) (acc : State × List Groups.Event)
      (ready : Groups.Live acc.1 [wid] ∧ Sessions.SafeAutomaticRenumber g acc.1) :
      Sessions.Outcomes (candidates.foldlM
        (fun acc s => (Groups.killWindowVisit wid acc s dispose).map (Groups.rekeyVisited g rekey)) acc)
        (fun a => Groups.Live a.1 [wid] ∧ Sessions.SafeAutomaticRenumber g a.1)
        Sessions.DeferredOutside := by
    induction candidates generalizing acc with
    | nil => exact ready
    | cons s rest ih =>
      rw [List.foldlM_cons]
      have visit := killWindowVisit_live_of_safe g s ready.1 ready.2 (dispose := dispose) (contract := contract)
      cases visited : Groups.killWindowVisit wid acc s dispose with
      | error e =>
        have de : Sessions.DeferredOutside e := by simpa [visited, Sessions.Outcomes] using visit
        simpa [visited, Except.map, bind, Except.bind, Sessions.Outcomes] using de
      | ok stage =>
        simp only [visited, Sessions.Outcomes] at visit
        change Sessions.Outcomes (rest.foldlM _ (Groups.rekeyVisited g rekey stage)) _ _
        apply ih
        unfold Groups.rekeyVisited
        cases rekey with
        | false => exact visit
        | true =>
          cases stage.2.2 with
          | none => exact visit
          | some sid => exact renumberGroup_live_of_safe g visit.1 visit.2 sid
  refine (loop st.sessions (st, []) ⟨⟨before.1.mono (by simp), before.2⟩, safe⟩).bind fun ⟨after, _⟩ h => ?_
  refine ⟨Groups.releasePinned_live h.1, ?_⟩
  rcases h.2 with off | dist
  · exact Or.inl (off.retained (Sessions.releaseWindow_retains after wid none))
  · exact Or.inr (fun a ha => dist a ((Sessions.releaseWindow_sessions after wid none) ▸ ha))

def SafeDispositionRenumber (g : Given) (st : State) : Prop :=
  Sessions.SafeAutomaticRenumber g st ∨ g.guardGroupRenumber = true

theorem killWindowId_live_with_guard (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (before : Groups.Live st) (safe : SafeDispositionRenumber g st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Sessions.Outcomes (Groups.killWindowId g st wid rekey dispose)
      (fun a => Groups.Live a.1 ∧ SafeDispositionRenumber g a.1)
      Sessions.DeferredOutside := by
  rcases safe with safe | guarded
  · exact (killWindowId_live_of_safe g st wid rekey before safe dispose contract).mono
      (fun _ h => ⟨h.1, Or.inl h.2⟩) (fun _ h => h)
  · have hosted (sid : Nat) (fuel : Nat) (state : State) (live : Groups.Live state [wid]) :
        Sessions.Outcomes (Groups.killHosted wid sid (some wid) dispose fuel state)
          (fun a => Groups.Live a.1 [wid]) Sessions.DeferredOutside := by
      induction fuel generalizing state with
      | zero => exact live
      | succ fuel ih =>
        rw [Groups.killHosted]
        cases found : sessionById state sid with
        | none => exact live
        | some s =>
          dsimp only
          cases hit : s.links.find? (·.window == wid) with
          | none => exact live
          | some link =>
            refine (Groups.detachLink_outcomes live (Sessions.session_lookup found).1
              (List.mem_of_find?_eq_some hit) (by simp) dispose contract).bind fun pair h => ?_
            exact (ih pair.1 h).map fun _ h => h
    have visit (acc : State × List Groups.Event) (live : Groups.Live acc.1 [wid]) (row : Session) :
        Sessions.Outcomes (Groups.killWindowVisit wid acc row dispose)
          (fun a => Groups.Live a.1 [wid]) Sessions.DeferredOutside := by
      obtain ⟨state, events⟩ := acc
      unfold Groups.killWindowVisit
      dsimp only
      cases found : sessionById state row.id with
      | none => exact live
      | some s =>
        dsimp only
        split
        · exact live
        · exact (hosted s.id s.links.length state live).map fun _ h => h
    have loop (rows : List Session) (acc : State × List Groups.Event) (live : Groups.Live acc.1 [wid]) :
        Sessions.Outcomes (rows.foldlM (fun acc s =>
          (Groups.killWindowVisit wid acc s dispose).map (Groups.rekeyVisited g rekey)) acc)
          (fun a => Groups.Live a.1 [wid]) Sessions.DeferredOutside := by
      induction rows generalizing acc with
      | nil => exact live
      | cons s rest ih =>
        rw [List.foldlM_cons]
        exact ((visit acc live s).map fun stage live => by
          unfold Groups.rekeyVisited
          cases rekey with
          | false => exact live
          | true =>
            cases stage.2.2 with
            | none => exact live
            | some sid => exact Groups.renumberGroup_open_guarded live sid (Or.inr guarded)).bind
              fun pair h => ih pair h
    unfold Groups.killWindowId
    exact (loop st.sessions (st, []) ⟨before.1.mono (by simp), before.2⟩).map
      fun _ h => ⟨Groups.releasePinned_live h, Or.inr guarded⟩

theorem atomicOutside_live {st : State} {step : Step}
    (before : Server.WellFormed st ∧ Groups.GroupsOK st)
    (deferred : Sessions.DeferredOutside step) :
    Server.WellFormed (Sessions.atomicOutside st step).state ∧
      Groups.GroupsOK (Sessions.atomicOutside st step).state := by
  obtain ⟨state, reason, rfl⟩ := deferred
  exact before

theorem killPaneGrouped_live (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (safe : SafeDispositionRenumber g st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Server.WellFormed (Panes.killPaneGrouped dispose g st inv cmd).state ∧
      Groups.GroupsOK (Panes.killPaneGrouped dispose g st inv cmd).state := by
  apply Panes.withWindow_prop (P := fun s => Server.WellFormed s ∧ Groups.GroupsOK s) ⟨wf, groups⟩
  intro t w hw
  have wm := Panes.targetWindow_mem hw
  split
  · exact ⟨wf, groups⟩
  · cases tp : t.pane with
    | none => exact ⟨wf, groups⟩
    | some id =>
      dsimp only
      split
      · exact ⟨wf, groups⟩
      · rename_i isLive
        have pin : id ∈ w.panes.map Pane.id := by
          cases hP : paneIn w id with
          | none => simp [hP] at isLive
          | some p =>
            have eq : p.id = id := by simpa [paneIn] using List.find?_some hP
            exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hP, eq⟩
        split
        · have lookup : windowById st w.id = some w := Panes.find_member_key wf.windowIds wm
          exact ⟨(Panes.killOthers_effect g inv t (Panes.flag cmd 'f') wf lookup pin).valid,
            Groups.groupsOK_of_sessions (Panes.killOthers_sessions g inv t w id (Panes.flag cmd 'f')) groups⟩
        · split
          · have killed := killWindowId_live_with_guard g st w.id true (Groups.live_nil wf groups) safe (dispose := dispose) (contract := contract)
            cases res : Groups.killWindowId g st w.id true dispose with
            | error failed =>
              rw [res] at killed
              exact atomicOutside_live ⟨wf, groups⟩ killed
            | ok pair =>
              rw [res] at killed
              exact ⟨killed.1.1.close, killed.1.2⟩
          · rename_i more
            cases hk : Panes.killFromWindow st w id with
            | none => exact ⟨wf, groups⟩
            | some res =>
              have rem : (w.panes.map Pane.id).filter (· != id) ≠ [] := by
                apply Panes.filter_retains (Panes.window_pane_ids_nodup wf wm)
                · simpa [beq_iff_eq] using more
                · intro empty
                  have live := (wf.windowsValid w wm).activePane
                  simp [empty] at live
              exact ⟨Panes.killFromWindow_wellFormed wf wm rem hk,
                Groups.groupsOK_of_sessions (Panes.killFromWindow_sessions hk) groups⟩

theorem breakExistingGrouped_property (g : Given) {original st : State} (inv : Invocation)
    (cmd : Parse.Cmd) {src dst : Session} {sourceIndex index : Nat} {w : Window} {p : Pane}
    (name : Option Bytes)
    (origOk : Server.WellFormed original ∧ Groups.GroupsOK original)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (dm : dst ∈ st.sessions) (wm : w ∈ st.windows)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (P : State → Prop) (origProp : P original)
    (sameGroupProp : Sessions.sameGroup src dst = true → P st)
    (occupiedProp : (linkAt dst index).isSome = true → P st)
    (syncedProp : ∀ (next : State) (dst' : Session), Groups.Live next →
      sessionById next dst'.id = some dst' →
      next = replaceSession st dst' → dst' = Sessions.insertLink dst ⟨index, w.id⟩ →
      P (Groups.syncFrom next dst'.id).1)
    (sessionProp : ∀ {a b : State}, b.sessions = a.sessions → P a → P b)
    (selectedProp : ∀ {a : State} {s : Session}, P a → s ∈ a.sessions →
      P (Groups.selectSlot a s index).1)
    (detachedProp : ∀ {a : State} {s : Session} {l : Winlink} {out : State × List Groups.Event},
      Groups.Live a → P a → s ∈ a.sessions → l ∈ s.links →
      Groups.detachLink a s l none dispose = .ok out → P out.1) :
    let state := (Panes.breakExistingGrouped g original st inv cmd src dst sourceIndex index w p name dispose).state
    Server.WellFormed state ∧ Groups.GroupsOK state ∧ P state := by
  dsimp only
  unfold Panes.breakExistingGrouped
  simp only [Id.run, Pure.pure]
  by_cases sg : Sessions.sameGroup src dst = true
  · simp only [sg, ite_true, Panes.message]
    exact ⟨wf, groups, sameGroupProp sg⟩
  · simp only [sg, Bool.false_eq_true, ite_false]
    cases occ : linkAt dst index with
    | some old =>
      simp only [Panes.message]
      exact ⟨wf, groups, occupiedProp (by simp [occ])⟩
    | none =>
      simp only
      cases hSrc : (sessionById st src.id).bind (fun s => linkAt s sourceIndex) with
      | none => exact ⟨origOk.1, origOk.2, origProp⟩
      | some oldLink =>
        simp only
        by_cases badWin : (oldLink.window != w.id) = true
        · simp only [badWin, ite_true]
          exact ⟨origOk.1, origOk.2, origProp⟩
        · simp only [badWin, Bool.false_eq_true, ite_false]
          have winEq : oldLink.window = w.id := by simpa using badWin
          let link : Winlink := ⟨index, w.id⟩
          let dst1 := Sessions.insertLink dst link
          let st1 := replaceSession st dst1
          have wf1 : Server.WellFormed st1 := Panes.insertLink_wellFormed wf dm wm occ
          have groups1 : Groups.GroupsOK st1 :=
            groups.of_roster_subset fun {x} hx => by
              rwa [Groups.roster_replace_ids (new := dst1) wf.sessionIds dm rfl] at hx
          have dst1Mem : dst1 ∈ st1.sessions := Panes.replaceSession_member dm rfl
          have dst1Lookup : sessionById st1 dst1.id = some dst1 :=
            Panes.find_member_key wf1.sessionIds dst1Mem
          have live1 : Groups.Live st1 := Groups.live_nil wf1 groups1
          have live2 : Groups.Live (Groups.syncFrom st1 dst1.id).1 :=
            Groups.syncFrom_live live1 dst1.id
          have winSub2 : Panes.WindowsSub st (Groups.syncFrom st1 dst1.id).1 :=
            Panes.syncFrom_windowsSub st1 dst1.id none
          have srcStay := Groups.syncFrom_source_births (pin := none) live1.1 dst1Lookup (by simp)
          have prop2 := syncedProp st1 dst1 live1 dst1Lookup rfl rfl
          cases hSync : Groups.syncFrom st1 dst1.id with
          | mk st2 synced =>
            rw [hSync] at live2 winSub2 srcStay prop2
            dsimp only at live2 winSub2 srcStay ⊢
            let marked := Panes.relinkMark st2.marked src.id dst1.id sourceIndex index
            let st3 := Panes.relinkPaneMark st2 src.id dst1.id sourceIndex index
            have wf3 : Server.WellFormed st3 := by
              apply (Panes.updateMarkFields_preserves st2 marked st3.displacedMark ?_).wf live2.1.close
              intro m hm
              unfold marked Panes.relinkMark at hm
              obtain ⟨prev, hprev, trace⟩ := Option.bind_eq_some_iff.mp hm
              by_cases hit : (prev.session == src.id && prev.index == sourceIndex) = true
              · simp only [hit, ite_true] at trace
                by_cases sameId : (src.id == dst1.id) = true
                · simp only [sameId, ite_true] at trace
                  have eqM := Option.some.inj trace
                  subst m
                  have idEq : src.id = dst.id := beq_iff_eq.mp sameId
                  obtain ⟨dst2, dst2Look, dst2Links, _, _⟩ := srcStay
                  have dst2Mem : dst2 ∈ st2.sessions := List.mem_of_find?_eq_some dst2Look
                  have dst2Id : dst2.id = dst1.id := by simpa [sessionById] using List.find?_some dst2Look
                  have hitParts : prev.session = src.id ∧ prev.index = sourceIndex := by simpa using hit
                  obtain ⟨a, ha, q, hq, owner, ho, aid, qi, qwid, hp⟩ := live2.1.close.markedPane prev hprev
                  have aEq : a = dst2 := Panes.same_of_mem_nodup_map live2.1.close.sessionIds ha dst2Mem
                    (aid.trans (hitParts.1.trans (idEq.trans dst2Id.symm)))
                  subst a
                  have srcFind : sessionById st src.id = some dst := by
                    rw [idEq]
                    exact Panes.find_member_key wf.sessionIds dm
                  have lookOld : linkAt dst sourceIndex = some oldLink := by simpa [srcFind] using hSrc
                  have oldMem := (Panes.linkAt_mem_key lookOld).1
                  have oldIdx := (Panes.linkAt_mem_key lookOld).2
                  have oldIn2 : oldLink ∈ dst2.links :=
                    dst2Links.symm ▸ (insertOrdered_perm (fun a b : Winlink => a.index < b.index) link dst.links).mem_iff.mpr
                      (List.mem_cons_of_mem _ oldMem)
                  have qEq : q = oldLink := by
                    have v := live2.1.close.sessionsValid dst2 dst2Mem
                    have h1 := Panes.linkAt_of_member v hq
                    have h2 := Panes.linkAt_of_member v oldIn2
                    rw [qi, hitParts.2, ← oldIdx] at h1
                    rw [h1] at h2
                    exact Option.some.inj h2
                  subst q
                  have linkIn2 : link ∈ dst2.links :=
                    dst2Links.symm ▸ (insertOrdered_perm (fun a b : Winlink => a.index < b.index) link dst.links).mem_iff.mpr
                      (List.mem_cons_self ..)
                  exact ⟨dst2, dst2Mem, link, linkIn2, owner, ho, dst2Id.trans (idEq.symm.trans hitParts.1.symm), rfl,
                    qwid.trans winEq, hp⟩
                · simp only [sameId, Bool.false_eq_true, ite_false] at trace
                  contradiction
              · simp only [hit, Bool.false_eq_true, ite_false] at trace
                have eqM := Option.some.inj trace
                subst m
                exact live2.1.close.markedPane prev hprev
            have live3 : Groups.Live st3 := Groups.live_nil wf3 live2.2
            have prop3 : P st3 := sessionProp (a := st2) rfl prop2
            have selStep :
                let pair := if Panes.has cmd 'd' then (st3, []) else
                  match sessionById st3 dst1.id with
                  | some live => Groups.selectSlot st3 live index
                  | none => (st3, [])
                Groups.Live pair.1 ∧ Panes.WindowsSub st pair.1 ∧ P pair.1 := by
              dsimp only
              split
              · exact ⟨live3, winSub2, prop3⟩
              · cases hLive : sessionById st3 dst1.id with
                | none => exact ⟨live3, winSub2, prop3⟩
                | some live =>
                  exact ⟨Groups.selectSlot_preserves_live live3 (List.mem_of_find?_eq_some hLive) index,
                    winSub2.trans (Panes.selectSlot_windowsSub st3 live index),
                    selectedProp prop3 (List.mem_of_find?_eq_some hLive)⟩
            cases hSel : (if Panes.has cmd 'd' then (st3, []) else
                match sessionById st3 dst1.id with
                | some live => Groups.selectSlot st3 live index
                | none => (st3, [])) with
            | mk st4 selEv =>
              rw [hSel] at selStep
              dsimp only at selStep ⊢
              let st5 := match name with
                | none => st4
                | some nm => Panes.setNumber (replaceWindow st4 { w with name := nm }) (.window w.id) "automatic-rename" 0
              have live5 : Groups.Live st5 := by
                cases name with
                | none => exact selStep.1
                | some nm =>
                  dsimp only [st5]
                  have validW : ({ w with name := nm } : Window).Valid :=
                    { wf.windowsValid w wm with }
                  have renamed : Server.WellFormed (replaceWindow st4 { w with name := nm }) :=
                    (Panes.replace_metadata selStep.1.1.close validW
                      (fun old ho hi => by
                        have eq := Panes.same_of_mem_nodup_map wf.windowIds (selStep.2.1.1 old ho) wm hi
                        subst old; rfl)
                      (fun old ho hi => by
                        have eq := Panes.same_of_mem_nodup_map wf.windowIds (selStep.2.1.1 old ho) wm hi
                        subst old; rfl)).wf selStep.1.1.close
                  have setWf : Server.WellFormed (Panes.setNumber (replaceWindow st4 { w with name := nm }) (.window w.id) "automatic-rename" 0) :=
                    (Panes.setOption_preserves _ _ _ _).wf renamed
                  exact Groups.live_nil setWf selStep.1.2
              have prop5 : P st5 := sessionProp (by
                dsimp only [st5]; split <;> rfl) selStep.2.2
              cases hSrcLive : sessionById st5 src.id with
              | none => exact ⟨origOk.1, origOk.2, origProp⟩
              | some srcLive =>
                dsimp only
                cases hSrcLink : linkAt srcLive sourceIndex with
                | none => exact ⟨origOk.1, origOk.2, origProp⟩
                | some srcLink =>
                  dsimp only
                  have det := Groups.detachLink_outcomes (pin := none) live5
                    (List.mem_of_find?_eq_some hSrcLive) (List.mem_of_find?_eq_some hSrcLink) (by simp) (dispose := dispose) (contract := contract)
                  cases hDet : Groups.detachLink st5 srcLive srcLink none dispose with
                  | error failed =>
                    rw [hDet] at det
                    obtain ⟨_, _, rfl⟩ := det
                    exact ⟨origOk.1, origOk.2, origProp⟩
                  | ok res =>
                    rw [hDet] at det
                    rcases res with ⟨st6, detached⟩
                    dsimp only
                    have ok6 : Server.WellFormed st6 ∧ Groups.GroupsOK st6 ∧ P st6 :=
                      ⟨det.1.close, det.2, detachedProp live5 prop5
                        (List.mem_of_find?_eq_some hSrcLive) (List.mem_of_find?_eq_some hSrcLink) hDet⟩
                    cases sessionById st6 dst1.id with
                    | none => exact ⟨origOk.1, origOk.2, origProp⟩
                    | some dstLive =>
                      dsimp only
                      cases dstLive.links.find? (·.window == w.id) with
                      | none => exact ⟨origOk.1, origOk.2, origProp⟩
                      | some finalLink =>
                        exact Panes.printResult_property (P := fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ P s)
                          ⟨origOk.1, origOk.2, origProp⟩ ok6

theorem breakExistingGrouped_live (g : Given) {original st : State} (inv : Invocation)
    (cmd : Parse.Cmd) {src dst : Session} {sourceIndex index : Nat} {w : Window} {p : Pane}
    (name : Option Bytes)
    (origOk : Server.WellFormed original ∧ Groups.GroupsOK original)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (dm : dst ∈ st.sessions) (wm : w ∈ st.windows)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Server.WellFormed (Panes.breakExistingGrouped g original st inv cmd src dst sourceIndex index w p name dispose).state ∧
      Groups.GroupsOK (Panes.breakExistingGrouped g original st inv cmd src dst sourceIndex index w p name dispose).state := by
  have result := breakExistingGrouped_property (src := src) (dst := dst) (sourceIndex := sourceIndex)
    (index := index) (p := p) g inv cmd name origOk wf groups dm wm dispose contract
    (fun _ => True) trivial (fun _ => trivial) (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
  exact ⟨result.1, result.2.1⟩

theorem breakNewGrouped_property (g : Given) {original st : State} (inv : Invocation)
    (cmd : Parse.Cmd) {dst : Session} {index : Nat} {w : Window} {p : Pane}
    (name : Option Bytes)
    (origOk : Server.WellFormed original ∧ Groups.GroupsOK original)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (dm : dst ∈ st.sessions) (wm : w ∈ st.windows) (pm : p ∈ w.panes)
    (more : w.panes.length ≠ 1)
    (P : State → Prop) (origProp : P original)
    (occupiedProp : (linkAt dst index).isSome = true → P st)
    (syncedProp : ∀ (next : State) (dst' : Session), Groups.Live next →
      sessionById next dst'.id = some dst' →
      next.sessions = (replaceSession st dst').sessions →
      dst' = Sessions.insertLink dst ⟨index, st.nextWindow⟩ →
      P (Groups.syncFrom next dst'.id).1)
    (selectedProp : ∀ {a : State} {s : Session}, P a → s ∈ a.sessions →
      P (Groups.selectSlot a s index).1) :
    let state := (Panes.breakNewGrouped g original st inv cmd dst index w p name).state
    Server.WellFormed state ∧ Groups.GroupsOK state ∧ P state := by
  dsimp only
  unfold Panes.breakNewGrouped
  simp only [Id.run, Pure.pure]
  cases occ : linkAt dst index with
  | some q =>
    simp only [Panes.message]
    exact ⟨wf, groups, occupiedProp (by simp [occ])⟩
  | none =>
    simp only [Option.isSome, Bool.false_eq_true, ite_false]
    cases removed : Panes.removeTiledPane w p.id with
    | none => exact ⟨origOk.1, origOk.2, origProp⟩
    | some remaining =>
      simp only
      let allocated := (freshWindow st).2
      let taken := Panes.takePane g allocated w p (some remaining)
      let id := st.nextWindow
      let root := Cell.pane p.id w.layout.root.sx w.layout.root.sy
      let layout := { Layout.init w.layout.root.sx w.layout.root.sy with root, next := st.nextPane }
      let new : Window :=
        { id, name := Panes.breakName p name, layout, panes := [p], focus := ⟨p.id, []⟩ }
      let l : Winlink := ⟨index, id⟩
      let opts := Options.reparentPane (Options.addWindow st.options id) p.id id
      let canonical := { replaceSession (insertWindow taken new) (Panes.attachLink dst l true)
        with options := opts }
      have newValid : new.Valid := by
        refine ⟨?_, ?_, ?_, by simp [new], by simp [new]⟩
        · simp [new, layout, root]
        · simp [new, layout, root, Layout.init, Layout.paneIds, Cell.panes]
        · simp [new, layout, root, Layout.init, Layout.paneIds, Cell.panes]
      have keepsOthers : (w.panes.map Pane.id).filter (· != p.id) ≠ [] := by
        intro all
        have eq := (Panes.window_pane_ids_nodup wf wm).erase_eq_filter (a := p.id)
        have perm := List.perm_cons_erase (List.mem_map_of_mem (f := Pane.id) pm)
        rw [eq, all] at perm
        have lengths := perm.length_eq
        simp at lengths
        exact more lengths
      have data : Server.WellFormed taken ∧ Panes.paneRegistry taken = (Panes.paneRegistry allocated).filter (· != p.id) ∧
          taken.nextPane = allocated.nextPane :=
        Panes.takePane_wellFormed (g := g) (freshWindow_wellFormed wf) wm pm (by simp)
          (by intro a eq; cases eq; exact ⟨removed, keepsOthers⟩)
      have noKey : id ∉ st.windows.map Window.id := by
        intro existsId
        obtain ⟨other, hm, equality⟩ := List.mem_map.mp existsId
        have below := wf.windowBound other hm
        rw [equality] at below
        exact (Nat.lt_irrefl id) below
      have otherKeys : taken.windows.map Window.id = st.windows.map Window.id :=
        map_replace_key Window.id Window.id remaining st.windows (fun _ _ h => h)
      have windowMissing : Options.nodeTree st.options (.window id) = none := by
        have h : st.options.windows.find? (fun q => q.1 == id) = none := by
          apply List.find?_eq_none.mpr
          intro q hq
          have keyMem := wf.optionsMatch.windows.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hq)
          have neq : q.1 ≠ id := fun eq => noKey (eq ▸ keyMem)
          simp [neq]
        simp [Options.nodeTree, h]
      have registryAdd := insertOrdered_perm (fun a b : Window => a.id < b.id) new taken.windows
      have linkedKeys : canonical.sessions.map Session.id = st.sessions.map Session.id :=
        map_replace_key Session.id Session.id (Panes.attachLink dst l true) st.sessions (fun _ _ e => e)
      have ownersTake : paneOwners taken.windows = (paneOwners st.windows).filter (·.1 != p.id) := by
        change paneOwners (replaceWindow st remaining).windows = _
        exact Panes.replaceWindow_filters_owners wf wm (List.mem_map_of_mem pm) (Panes.removeTiledPane_key removed)
          (Panes.removeTiledPane_ids (wf.windowsValid w wm).paneOrder.symm removed)
      have ownersAdd : (paneOwners canonical.windows).Perm
          ((p.id, id) :: (paneOwners st.windows).filter (·.1 != p.id)) := by
        change (paneOwners (insertWindow taken new).windows).Perm _
        unfold paneOwners at ownersTake ⊢
        rw [← ownersTake]
        simpa only [insertWindow, List.flatMap_cons, new, List.map_cons, List.map_nil,
          List.singleton_append] using registryAdd.flatMap_right (fun u => u.panes.map fun pane => (pane.id, u.id))
      have pKey := wf.optionsMatch.panes.mem_iff.mpr (Panes.owner_of_pane wm (List.mem_map_of_mem pm))
      have unique : (st.options.panes.map Options.PaneTree.id).Nodup := by
        simpa only [List.map_map, Function.comp_def] using
          (wf.optionsMatch.panes.map Prod.fst).symm.nodup wf.paneIds
      have trees : OptionsMatch canonical := by
        refine ⟨?_, ?_, ?_⟩
        · rw [linkedKeys]
          simpa [canonical, opts, Options.reparentPane, Options.addWindow, windowMissing] using wf.optionsMatch.sessions
        · have order := (registryAdd.map Window.id)
          simp only [List.map_cons, new, otherKeys] at order
          exact (by simpa [canonical, new, insertWindow, replaceSession, opts, Options.reparentPane,
            Options.addWindow, windowMissing] using (wf.optionsMatch.windows.cons id).trans order.symm)
        · have moved := Panes.reparent_key_perm (dst := id) unique pKey
          have panes : ((Options.reparentPane st.options p.id id).panes.map (fun r => (r.id, r.window))).Perm
              ((p.id, id) :: (paneOwners st.windows).filter (·.1 != p.id)) := by
            refine moved.trans ?_
            simpa only [Options.options_free, List.filter_map, Function.comp_def] using
              ((wf.optionsMatch.panes.filter (fun q => q.1 != p.id)).cons (p.id, id))
          exact (by simpa [canonical, opts, Options.addWindow, windowMissing, Options.reparentPane]
            using panes.trans ownersAdd.symm)
      have closed : Server.WellFormed canonical := by
        apply Panes.installLinkedWindow_wellFormed (w := new) (s := dst) (l := l) (detached := true)
          data.1 dm occ rfl ?_ (Nat.lt_succ_self _) newValid (by simp [new]) ?_ ?_ trees
        · rw [otherKeys]; exact noKey
        · intro i hi
          have isP : i = p.id := by simpa [new] using hi
          subst i
          exact wf.paneBound _ (List.mem_map_of_mem (f := Prod.fst) (Panes.owner_of_pane wm (List.mem_map_of_mem pm)))
        · intro i hi
          have isP : i = p.id := by simpa [new] using hi
          subst i
          rw [data.2.1]
          simp
      let baseWin := { insertWindow taken new with options := opts }
      let windows := if name.isSome then Panes.setNumber baseWin (.window id) "automatic-rename" 0 else baseWin
      let dst1 := Sessions.insertLink dst l
      let next0 := replaceSession windows dst1
      have wfBase : Server.WellFormed (replaceSession baseWin dst1) :=
        Panes.replace_winlinkMeta_wellFormed (s := Panes.attachLink dst l true) (t := dst1) closed rfl rfl rfl rfl rfl
      have wfNext0 : Server.WellFormed next0 := by
        dsimp only [next0, windows]
        by_cases naming : name.isSome = true
        · rw [ite_eq_left naming]
          exact (Panes.setOption_preserves (replaceSession baseWin dst1) (.window id)
            (bytes "automatic-rename") (.number 0)).wf wfBase
        · rw [ite_eq_right naming]
          exact wfBase
      have winSess : windows.sessions = st.sessions := by
        dsimp only [windows]
        split <;> rfl
      have groups0 : Groups.GroupsOK next0 := by
        have rEq : Groups.roster next0 = Groups.roster st := by
          have h := Groups.roster_replace_ids (st := windows) (old := dst) (new := dst1)
            (winSess.symm ▸ wf.sessionIds) (winSess.symm ▸ dm) rfl
          simpa only [Groups.roster, winSess] using h
        exact groups.of_roster_subset fun {x} hx => rEq ▸ hx
      have live0 : Groups.Live next0 := Groups.live_nil wfNext0 groups0
      have live1 : Groups.Live (Groups.syncFrom next0 dst1.id).1 :=
        Groups.syncFrom_live live0 dst1.id
      have dst1Member : dst1 ∈ next0.sessions :=
        Panes.replaceSession_member (st := windows) (s := dst) (winSess.symm ▸ dm) rfl
      have dst1Lookup : sessionById next0 dst1.id = some dst1 :=
        Panes.find_member_key wfNext0.sessionIds dst1Member
      have same : next0.sessions = (replaceSession st dst1).sessions := by
        simp only [next0, replaceSession, winSess]
      have prop1 := syncedProp next0 dst1 live0 dst1Lookup same rfl
      apply Panes.printResult_property (P := fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ P s)
        ⟨origOk.1, origOk.2, origProp⟩
      rw [Panes.setCurrent_state]
      let next1 := (Groups.syncFrom next0 dst1.id).1
      change (let selected := if Panes.has cmd 'd' then (next1, []) else
        match sessionById next1 dst1.id with
        | some live => Groups.selectSlot next1 live index
        | none => (next1, [])
        Server.WellFormed selected.1 ∧ Groups.GroupsOK selected.1 ∧ P selected.1)
      dsimp only
      split
      · exact ⟨live1.1.close, live1.2, prop1⟩
      · cases hLive : sessionById next1 dst1.id with
        | none => exact ⟨live1.1.close, live1.2, prop1⟩
        | some live =>
          have member := List.mem_of_find?_eq_some hLive
          have l2 := Groups.selectSlot_preserves_live live1 member index
          exact ⟨l2.1.close, l2.2, selectedProp prop1 member⟩

theorem breakNewGrouped_live (g : Given) {original st : State} (inv : Invocation)
    (cmd : Parse.Cmd) {dst : Session} {index : Nat} {w : Window} {p : Pane}
    (name : Option Bytes)
    (origOk : Server.WellFormed original ∧ Groups.GroupsOK original)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (dm : dst ∈ st.sessions) (wm : w ∈ st.windows) (pm : p ∈ w.panes)
    (more : w.panes.length ≠ 1) :
    Server.WellFormed (Panes.breakNewGrouped g original st inv cmd dst index w p name).state ∧
      Groups.GroupsOK (Panes.breakNewGrouped g original st inv cmd dst index w p name).state := by
  have result := breakNewGrouped_property (index := index) g inv cmd name origOk wf groups dm wm pm more
    (fun _ => True) trivial (fun _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial)
  exact ⟨result.1, result.2.1⟩

theorem breakPaneGrouped_live (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Server.WellFormed (Panes.breakPaneGrouped dispose g st inv cmd).state ∧
      Groups.GroupsOK (Panes.breakPaneGrouped dispose g st inv cmd).state := by
  unfold Panes.breakPaneGrouped Panes.withTarget
  split
  · rename_i source sourceFound
    split
    · rename_i target targetFound
      simp only [Id.run, Pure.pure]
      split
      · exact ⟨wf, groups⟩
      · split
        next w windowFound =>
          split
          next p paneFound =>
            split
            next src srcFound =>
              split
              next dst dstFound =>
                split
                · exact ⟨wf, groups⟩
                · split
                  next mid dst' old requested indexResult =>
                    have wm := Panes.targetWindow_mem windowFound
                    have pm := Panes.paneBound_mem paneFound
                    have dm : dst ∈ st.sessions := by
                      cases sid : target.session with
                      | none => simp [sid] at dstFound
                      | some id => exact List.mem_of_find?_eq_some (by simpa [sid, sessionById] using dstFound)
                    have indexInfo :
                        Server.WellFormed mid ∧ Groups.GroupsOK mid ∧ dst' ∈ mid.sessions ∧ mid.windows = st.windows := by
                      unfold Panes.breakIndexGrouped at indexResult
                      by_cases ab : (Panes.has cmd 'a' || Panes.has cmd 'b') = true
                      · simp only [ab, ite_true] at indexResult
                        cases hShuf : Groups.shuffleLinks st dst
                            ((target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current)
                            (Panes.has cmd 'b') with
                        | none => rw [hShuf] at indexResult; cases indexResult
                        | some pack =>
                          rw [hShuf] at indexResult
                          rcases pack with ⟨sMid, sDst, sIdx, sKey⟩
                          simp only [bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at indexResult
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := indexResult
                          have pres := Groups.shuffleLinks_preserves (Groups.live_nil wf groups) dm hShuf
                          have winEq : sMid.windows = st.windows := by
                            unfold Groups.shuffleLinks at hShuf
                            obtain ⟨⟨rSt, rS, rI, rK⟩, hRaw, hEq⟩ := Option.bind_eq_some_iff.mp hShuf
                            have eqSt : replaceSession rSt _ = sMid :=
                              congrArg Prod.fst (Option.some.inj hEq)
                            rw [← eqSt]
                            exact (Sessions.shuffle_spec wf dm hRaw).state ▸ rfl
                          exact ⟨pres.1.1.close, pres.1.2, pres.2.1, winEq⟩
                      · have abF : (Panes.has cmd 'a' || Panes.has cmd 'b') = false := Bool.eq_false_iff.mpr ab
                        simp only [abF, Bool.false_eq_true, ite_false, pure, Option.some.injEq, Prod.mk.injEq] at indexResult
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := indexResult
                        exact ⟨wf, groups, dm, rfl⟩
                    obtain ⟨wfMid, grpMid, dm', winEq⟩ := indexInfo
                    let base := Sessions.baseIndex g mid dst'
                    cases hIdx : requested.orElse (fun () => Sessions.vacancy dst' base true) with
                    | none => exact ⟨wfMid, grpMid⟩
                    | some idx =>
                      dsimp only
                      split
                      · exact breakExistingGrouped_live g inv cmd _ ⟨wf, groups⟩ wfMid grpMid dm' (winEq.symm ▸ wm) (dispose := dispose) (contract := contract)
                      · rename_i notOne
                        have lenNe : w.panes.length ≠ 1 := fun h => notOne (beq_iff_eq.mpr h)
                        exact breakNewGrouped_live g inv cmd _ ⟨wf, groups⟩ wfMid grpMid dm' (winEq.symm ▸ wm) pm lenNe
                  next => exact ⟨wf, groups⟩
              next => exact ⟨wf, groups⟩
            next => exact ⟨wf, groups⟩
          next => exact ⟨wf, groups⟩
        next => exact ⟨wf, groups⟩
    · unfold Panes.failedTarget; split <;> exact ⟨wf, groups⟩
    · exact ⟨wf, groups⟩
  · unfold Panes.failedTarget; split <;> exact ⟨wf, groups⟩
  · exact ⟨wf, groups⟩

theorem breakPaneForGroups_live (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Server.WellFormed (Panes.breakPaneForGroups dispose g st inv cmd).state ∧
      Groups.GroupsOK (Panes.breakPaneForGroups dispose g st inv cmd).state := by
  unfold Panes.breakPaneForGroups
  split
  · exact breakPaneGrouped_live g inv cmd wf groups (dispose := dispose) (contract := contract)
  · have hUng : ∀ s ∈ st.sessions, s.group = none := by
      intro s hs
      cases hg : s.group with
      | none => rfl
      | some grp =>
        exfalso
        rename_i hNo
        exact hNo (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨s, hs, by simp [hg]⟩)))
    exact ⟨Panes.breakPane_wellFormed g inv cmd wf hUng,
      Groups.allUngrouped_groupsOK (Panes.breakPane_ungrouped g inv cmd hUng)⟩

theorem moveDestination_cells_of_perm {st : State} {dst : Window} {pane : Nat} {after cut : Layout}
    (wf : Server.WellFormed st) (dm : dst ∈ st.windows)
    (afterIds : after.root.paneIds.Perm (st.nextPane :: dst.panes.map Pane.id))
    (source : if pane ∈ dst.panes.map Pane.id then Tmuxspec.kill pane after.root = some cut.root
      else cut.root = after.root) :
    (cut.root.mapPaneIds (fun i => if i == st.nextPane then pane else i)).paneIds.Perm
      (pane :: (dst.panes.map Pane.id).filter (· != pane)) := by
  have fresh : st.nextPane ∉ dst.panes.map Pane.id := by
    intro live
    have bound := wf.paneBound _ (List.mem_map_of_mem (f := Prod.fst) (Panes.owner_of_pane dm live))
    exact (Nat.lt_irrefl _) bound
  have unique : (st.nextPane :: dst.panes.map Pane.id).Nodup :=
    List.nodup_cons.mpr ⟨fresh, Panes.window_pane_ids_nodup wf dm⟩
  have cutPerm : cut.root.paneIds.Perm (st.nextPane :: (dst.panes.map Pane.id).filter (· != pane)) := by
    by_cases member : pane ∈ dst.panes.map Pane.id
    · simp only [member, ite_true] at source
      have ne : st.nextPane ≠ pane := fun eq => fresh (eq ▸ member)
      have filtered := Tmuxspec.kill_filtered (afterIds.symm.nodup unique) source
      have perm := filtered.trans (afterIds.filter (· != pane))
      have hne : (st.nextPane != pane) = true := bne_iff_ne.mpr ne
      simpa only [List.filter_cons, hne, ite_true] using perm
    · simp only [member, ite_false] at source
      rw [source, Panes.filter_keep_other member]
      exact afterIds
  rw [Tmuxspec.ids_mapPaneIds]
  have mapped := cutPerm.map (fun i => if i == st.nextPane then pane else i)
  have keep : ((dst.panes.map Pane.id).filter (· != pane)).map (fun i => if i == st.nextPane then pane else i) =
      (dst.panes.map Pane.id).filter (· != pane) := by
    refine (List.map_congr_left fun id hid => ?_).trans (List.map_id _)
    have hMem := (List.mem_filter.mp hid).1
    have ne : id ≠ st.nextPane := fun eq => fresh (eq ▸ hMem)
    simp [ne]
  rw [List.map_cons, beq_self_eq_true, if_pos rfl, keep] at mapped
  exact mapped

theorem transferWithin_wellFormed_of_perm (g : Given) {st : State} (cmd : Parse.Cmd)
    (t : Find.FindState) {dst : Window} {p : Pane} {target : Nat} {after : Layout}
    (wf : Server.WellFormed st) (dm : dst ∈ st.windows) (pm : p ∈ dst.panes)
    (afterIds : after.root.paneIds.Perm (st.nextPane :: dst.panes.map Pane.id)) :
    Server.WellFormed (Panes.transferPane g st cmd t dst dst p target after).state := by
  let order := Layout.insertPane target p.id (Panes.has cmd 'b') (dst.layout.paneIds.filter (· != p.id))
  let added : Layout := { after with paneOrder := some order }
  have live : p.id ∈ dst.panes.map Pane.id := List.mem_map_of_mem pm
  have perm : order.Perm (p.id :: (dst.panes.map Pane.id).filter (· != p.id)) := by
    rw [(wf.windowsValid dst dm).paneOrder]
    exact Panes.insertPane_ids _ _ _ _
  dsimp only [Panes.transferPane, Id.run, Pure.pure]
  simp only [beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ite_true, ite_false]
  generalize removed : added.exec (.kill p.id) = outcome
  cases outcome with
  | noop => exact wf
  | undefined => exact wf
  | done closed =>
    simp only
    have killed : Tmuxspec.kill p.id after.root = some closed.root := by
      simp only [Layout.exec, Layout.ofOption, added] at removed
      cases h : Tmuxspec.kill p.id after.root with
      | none => simp [h] at removed
      | some r =>
        simp only [h, Option.map_some, Layout.Outcome.done.injEq] at removed
        cases removed
        rfl
    let layout : Layout :=
      { closed with
        root := closed.root.mapPaneIds (fun i => if i == st.nextPane then p.id else i)
        paneOrder := some order
        next := dst.layout.next }
    let updated := Panes.transferLayoutPane dst (Panes.manualRefit g st dst layout) p target (Panes.has cmd 'b')
    have cells : order.Perm (Panes.manualRefit g st dst layout).root.paneIds := by
      rw [Panes.manualRefit_ids]
      exact perm.trans (moveDestination_cells_of_perm wf dm afterIds (by simp [live, killed])).symm
    have baseValid : updated.Valid := Panes.moveDestination_valid (wf.windowsValid dst dm)
      (by simpa [layout, Panes.manualRefit_paneOrder, Layout.paneIds] using perm)
      (by simpa [layout, Panes.manualRefit_paneOrder, Layout.paneIds] using cells)
    have listed : (updated.panes.map Pane.id).Perm (dst.panes.map Pane.id) := by
      rw [baseValid.paneOrder]
      have lo : updated.layout.paneIds = order := by
        change updated.panes.map Pane.id = order
        simp only [updated, Panes.transferLayoutPane_ids, (wf.windowsValid dst dm).paneOrder, order]
      rw [lo]
      have erase := (Panes.window_pane_ids_nodup wf dm).erase_eq_filter (a := p.id)
      exact perm.trans ((List.Perm.of_eq (congrArg (List.cons p.id) erase.symm)).trans
        (List.perm_cons_erase live).symm)
    have included := listed.mem_iff.mpr live
    generalize hPair : (if Panes.transferKeepsFocus cmd dst p.id then (st, updated) else Panes.activate st updated p.id) = pair
    rcases pair with ⟨mid, new⟩
    have validNew : new.Valid := by
      rw [← show (mid, new).2 = new from rfl, ← hPair]
      split
      · exact baseValid
      · exact Panes.activate_valid baseValid included
    have newId : new.id = dst.id := by
      rw [← show (mid, new).2 = new from rfl, ← hPair]
      split
      · rfl
      · exact Panes.activate_id _ _ _
    have newOrder : new.panes.map Pane.id = updated.panes.map Pane.id := by
      rw [← show (mid, new).2 = new from rfl, ← hPair]
      split
      · rfl
      · exact Panes.activate_ids _ _ _
    have wfMid : Server.WellFormed mid := by
      rw [← show (mid, new).1 = mid from rfl, ← hPair]
      split
      · exact wf
      · exact Panes.activate_wf _ _ wf
    have dmMid : dst ∈ mid.windows := by
      rw [← show (mid, new).1 = mid from rfl, ← hPair]
      split
      · exact dm
      · simpa only [Panes.activate_windows] using dm
    have final := Panes.replace_current_with_selection_wellFormed (cmd := cmd) (t := t)
      wfMid dmMid newId validNew live (newOrder.symm ▸ listed)
    dsimp only at final
    cases d : Panes.has cmd 'd' with
    | true => simpa only [d, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Panes.success] using final
    | false =>
      cases s : (t.session >>= sessionById { replaceWindow mid new with
            options := Options.reparentPane (replaceWindow mid new).options p.id dst.id }) with
      | none => simpa only [d, s, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Panes.success] using final
      | some s' =>
        cases l : s'.links.find? (·.window == dst.id) <;>
          simpa only [d, s, l, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Panes.success] using final

theorem transferAcross_wellFormed_of_perm (g : Given) {st : State} (cmd : Parse.Cmd)
    (t : Find.FindState) {src dst : Window} {p : Pane} {target : Nat} {after : Layout}
    (wf : Server.WellFormed st) (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (pm : p ∈ src.panes) (different : src.id ≠ dst.id)
    (afterIds : after.root.paneIds.Perm (st.nextPane :: dst.panes.map Pane.id)) :
    Server.WellFormed (Panes.transferPane g st cmd t src dst p target after).state := by
  let order := Layout.insertPane target p.id (Panes.has cmd 'b') (dst.layout.paneIds.filter (· != p.id))
  let layout := { after with
    root := after.root.mapPaneIds (fun i => if i == st.nextPane then p.id else i)
    paneOrder := some order
    next := dst.layout.next }
  let updated := Panes.transferLayoutPane dst (Panes.manualRefit g st dst layout) p target (Panes.has cmd 'b')
  have notHere : p.id ∉ dst.panes.map Pane.id := fun hit =>
    different (congrArg Window.id (Panes.paneWindow_unique wf sm dm (List.mem_map_of_mem pm) hit))
  have orderPerm : order.Perm (p.id :: (dst.panes.map Pane.id).filter (· != p.id)) := by
    rw [(wf.windowsValid dst dm).paneOrder]
    exact Panes.insertPane_ids _ _ _ _
  have cells : order.Perm (Panes.manualRefit g st dst layout).root.paneIds := by
    rw [Panes.manualRefit_ids]
    exact orderPerm.trans (moveDestination_cells_of_perm wf dm afterIds (by simp [notHere])).symm
  have baseValid : updated.Valid := Panes.moveDestination_valid (wf.windowsValid dst dm)
    (by simpa [layout, Panes.manualRefit_paneOrder, Layout.paneIds] using orderPerm)
    (by simpa [layout, Panes.manualRefit_paneOrder, Layout.paneIds] using cells)
  have listed : (updated.panes.map Pane.id).Perm (p.id :: dst.panes.map Pane.id) := by
    rw [baseValid.paneOrder]
    have lo : updated.layout.paneIds = order := by
      change updated.panes.map Pane.id = order
      simp only [updated, Panes.transferLayoutPane_ids, (wf.windowsValid dst dm).paneOrder, order]
    rw [lo]
    simpa [Panes.filter_keep_other notHere] using orderPerm
  have included := listed.mem_iff.mpr (List.mem_cons_self ..)
  have srcNonempty (h : src.panes.length ≠ 1) :
      (src.panes.map Pane.id).filter (· != p.id) ≠ [] := by
    intro empty
    have elem := List.mem_map_of_mem (f := Pane.id) pm
    have er := (Panes.window_pane_ids_nodup wf sm).erase_eq_filter (a := p.id)
    have perm := List.perm_cons_erase elem
    rw [er, empty] at perm
    have lengths := perm.length_eq
    simp at lengths
    exact h lengths
  have sameFalse : (src.id == dst.id) = false := beq_eq_false_iff_ne.mpr different
  dsimp only [Panes.transferPane, Id.run, Pure.pure]
  simp only [sameFalse, Bool.false_eq_true, ite_false, Bool.false_or, Bool.not_false, Bool.true_and]
  let rest := if src.panes.length == 1 then none else Panes.removeTiledPane src p.id
  generalize hrest : (if src.panes.length == 1 then none else Panes.removeTiledPane src p.id) = remaining
  by_cases failure : (remaining.isNone && src.panes.length != 1) = true
  · rw [ite_eq_left failure]
    exact wf
  · rw [ite_eq_right failure]
    generalize hPair : (if Panes.transferKeepsFocus cmd dst p.id then (st, updated) else Panes.activate st updated p.id) = pair
    rcases pair with ⟨mid, new⟩
    have valid : new.Valid := by
      rw [← show (mid, new).2 = new from rfl, ← hPair]
      split
      · exact baseValid
      · exact Panes.activate_valid baseValid included
    have nid : new.id = dst.id := by
      rw [← show (mid, new).2 = new from rfl, ← hPair]
      split
      · rfl
      · exact Panes.activate_id _ _ _
    have orderKept : new.panes.map Pane.id = updated.panes.map Pane.id := by
      rw [← show (mid, new).2 = new from rfl, ← hPair]
      split
      · rfl
      · exact Panes.activate_ids _ _ _
    have wfMid : Server.WellFormed mid := by
      rw [← show (mid, new).1 = mid from rfl, ← hPair]
      split
      · exact wf
      · exact Panes.activate_wf _ _ wf
    have windows : mid.windows = st.windows := by
      rw [← show (mid, new).1 = mid from rfl, ← hPair]
      split
      · rfl
      · exact Panes.activate_windows _ _ _
    have finishPair (rem : Option Window)
        (hrem : ∀ old', rem = some old' →
          ∃ old, Panes.removeTiledPane src p.id = some old ∧
            old' = { old with layout := Panes.manualRefit g st old old.layout } ∧
            src.panes.length ≠ 1)
        (hnone : rem = none → src.panes.length = 1) :
        let core := match rem with
          | none => Panes.destroyWindow g (replaceWindow (Panes.clearPaneMark mid p.id) new)
              { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
          | some old' => replaceWindow (replaceWindow (Panes.clearPaneMark mid p.id) new) old'
        Server.WellFormed { core with options := Options.reparentPane core.options p.id dst.id } := by
      cases h : rem with
      | none =>
        have one : src.panes.length = 1 := hnone h
        obtain ⟨pane, only⟩ := List.length_eq_one_iff.mp one
        have eq : p = pane := by simpa [only] using pm
        subst pane
        exact Panes.relocateLast_wellFormed (g := g) wfMid (windows.symm ▸ sm) (windows.symm ▸ dm) only
          different nid valid (orderKept.symm ▸ listed)
      | some old' =>
        obtain ⟨old, trim, rfl, notOne⟩ := hrem old' h
        let baseCore := replaceWindow (replaceWindow (Panes.clearPaneMark mid p.id) new) old
        let baseNext := { baseCore with options := Options.reparentPane baseCore.options p.id dst.id }
        have baseWf : Server.WellFormed baseNext :=
          Panes.relocateKept_wellFormed (g := g) wfMid (windows.symm ▸ sm) (windows.symm ▸ dm) pm
            different trim (srcNonempty notOne) nid valid (orderKept.symm ▸ listed)
        have oldValid : old.Valid :=
          (Panes.removeTiledPane_valid (wfMid.windowsValid src (windows.symm ▸ sm))
            (Panes.window_pane_ids_nodup wfMid (windows.symm ▸ sm)) (srcNonempty notOne) trim).1
        let refitted : Window := { old with layout := Panes.manualRefit g st old old.layout }
        have refitValid : refitted.Valid := by
          have hIds : refitted.layout.root.paneIds = old.layout.root.paneIds := Panes.manualRefit_ids ..
          have hOrder : refitted.layout.paneIds = old.layout.paneIds := by
            change refitted.layout.paneOrder.getD refitted.layout.root.paneIds =
              old.layout.paneOrder.getD old.layout.root.paneIds
            rw [show refitted.layout.paneOrder = old.layout.paneOrder from Panes.manualRefit_paneOrder .., hIds]
          exact ⟨hIds.symm ▸ oldValid.layoutHasPane, hOrder.symm ▸ oldValid.paneOrder,
            hOrder.symm ▸ hIds.symm ▸ oldValid.paneCells, oldValid.activePane, oldValid.lastPanes⟩
        let refitCore := replaceWindow (replaceWindow (Panes.clearPaneMark mid p.id) new) refitted
        let refitNext := { refitCore with options := Options.reparentPane refitCore.options p.id dst.id }
        have eqNext : refitNext = replaceWindow baseNext refitted := by
          simp only [refitNext, refitCore, baseNext, baseCore, replaceWindow, List.map_map, Function.comp_def]
          congr 1
          apply List.map_congr_left
          intro w _
          cases h1 : (if w.id == new.id then new else w).id == old.id <;>
            simp only [refitted, h1, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true]
        change Server.WellFormed refitNext
        rw [eqNext]
        have oldMem : old ∈ baseNext.windows := by
          simp only [baseNext, baseCore, replaceWindow, List.mem_map]
          refine ⟨if src.id == new.id then new else src,
            ⟨src, by simpa [Panes.clearPaneMark, windows] using sm, rfl⟩, ?_⟩
          have ne : old.id ≠ new.id := fun eq => different ((Panes.removeTiledPane_key trim).symm.trans (eq.trans nid))
          have key : src.id = old.id := (Panes.removeTiledPane_key trim).symm
          simp [key, ne]
        apply replaceWindow_samePanes_wellFormed baseWf refitValid
        intro w hw eq
        have same := Panes.same_of_mem_nodup_map baseWf.windowIds hw oldMem eq
        subst w
        exact .refl _
    cases h : remaining with
    | none =>
      have one : src.panes.length = 1 := by simpa [h] using failure
      have output := finishPair none (by simp) (fun _ => one)
      have selected := Panes.transfer_select_wellFormed (t := t) (dst := dst) (detached := Panes.has cmd 'd') output
      dsimp only at selected
      simp only [Option.map_none]
      cases d : Panes.has cmd 'd' with
      | true => simpa only [d, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Panes.success] using selected
      | false =>
        cases s : (t.session >>= sessionById
            { Panes.destroyWindow g (replaceWindow (Panes.clearPaneMark mid p.id) new)
                { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp } with
              options := Options.reparentPane
                (Panes.destroyWindow g (replaceWindow (Panes.clearPaneMark mid p.id) new)
                  { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }).options
                p.id dst.id }) with
        | none => simpa only [d, s, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Panes.success] using selected
        | some s' =>
          cases l : s'.links.find? (·.window == dst.id) <;>
            simpa only [d, s, l, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Panes.success] using selected
    | some old =>
      have h' : rest = some old := hrest.trans h
      have notOne : src.panes.length ≠ 1 := by intro eq; simp [rest, eq] at h'
      have trim : Panes.removeTiledPane src p.id = some old := by simpa [rest, notOne] using h'
      by_cases hsb : (Panes.scrollbarExtraOption g st old).isNone = true
      · simp only [hsb, ite_true, Panes.outside]
        exact wf
      · have output := finishPair (some { old with layout := Panes.manualRefit g st old old.layout })
          (fun _ eq => by cases eq; exact ⟨old, trim, rfl, notOne⟩) (by simp)
        have selected := Panes.transfer_select_wellFormed (t := t) (dst := dst) (detached := Panes.has cmd 'd') output
        dsimp only at selected
        simp only [hsb, Bool.false_eq_true, ite_false, Option.map_some]
        cases d : Panes.has cmd 'd' with
        | true => simpa only [d, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Panes.success] using selected
        | false =>
          cases s : (t.session >>= sessionById
              { replaceWindow (replaceWindow (Panes.clearPaneMark mid p.id) new)
                  { old with layout := Panes.manualRefit g st old old.layout } with
                options := Options.reparentPane
                  (replaceWindow (replaceWindow (Panes.clearPaneMark mid p.id) new)
                    { old with layout := Panes.manualRefit g st old old.layout }).options
                  p.id dst.id }) with
          | none => simpa only [d, s, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Panes.success] using selected
          | some s' =>
            cases l : s'.links.find? (·.window == dst.id) <;>
              simpa only [d, s, l, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Panes.success] using selected

theorem transferPaneGrouped_live_of_perm (g : Given) {st : State} (cmd : Parse.Cmd)
    (t : Find.FindState) {src dst : Window} {source : Pane} {target : Nat} {after : Layout}
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (sm : src ∈ st.windows) (dm : dst ∈ st.windows) (pm : source ∈ src.panes)
    (afterIds : after.root.paneIds.Perm (st.nextPane :: dst.panes.map Pane.id))
    (safe : src.id ≠ dst.id → src.panes.length = 1 → SafeDispositionRenumber g st)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Server.WellFormed (Panes.transferPaneGrouped g st cmd t src dst source target after dispose).state ∧
      Groups.GroupsOK (Panes.transferPaneGrouped g st cmd t src dst source target after dispose).state := by
  unfold Panes.transferPaneGrouped
  simp only [Id.run, Pure.pure]
  by_cases plain : (src.id == dst.id || src.panes.length != 1) = true
  · simp only [plain, ite_true]
    have hNonempty : src.id = dst.id ∨ src.panes.length ≠ 1 := by simpa using plain
    have wfOut : Server.WellFormed (Panes.transferPane g st cmd t src dst source target after).state := by
      by_cases hEq : src.id = dst.id
      · have eq := Panes.same_of_mem_nodup_map wf.windowIds sm dm hEq
        subst dst
        exact transferWithin_wellFormed_of_perm g cmd t wf sm pm afterIds
      · exact transferAcross_wellFormed_of_perm g cmd t wf sm dm pm hEq afterIds
    have grpOut : Groups.GroupsOK (Panes.transferPane g st cmd t src dst source target after).state := by
      have hSel (s0 : State) {s : Session} (hs : s ∈ s0.sessions) (idx : Nat) (hg0 : Groups.GroupsOK s0) :
          Groups.GroupsOK (replaceSession s0 (Panes.selectSessionLink s idx)) := by
        apply hg0.of_roster_subset
        intro row hr
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        obtain ⟨b, hb, hbEq⟩ := List.mem_map.mp ha
        by_cases hit : (b.id == (Panes.selectSessionLink s idx).id) = true
        · simp only [hit, ite_true] at hbEq; subst hbEq
          have selMeta : (Panes.selectSessionLink s idx).id = s.id ∧
              (Panes.selectSessionLink s idx).group = s.group ∧
              (Panes.selectSessionLink s idx).groupPosition = s.groupPosition := by
            unfold Panes.selectSessionLink; split <;> exact ⟨rfl, rfl, rfl⟩
          exact List.mem_map.mpr ⟨s, hs, Prod.ext selMeta.1.symm (Prod.ext selMeta.2.1.symm selMeta.2.2.symm)⟩
        · simp only [hit, Bool.false_eq_true, ite_false] at hbEq; subst hbEq
          exact List.mem_map.mpr ⟨b, hb, rfl⟩
      have gMid : ∀ w', Groups.GroupsOK (if Panes.transferKeepsFocus cmd dst source.id then (st, w') else Panes.activate st w' source.id).1 := fun w' => by
        split
        · exact groups
        · exact Groups.groupsOK_of_sessions (Panes.activate_sessions ..) groups
      unfold Panes.transferPane
      simp only [Id.run, Pure.pure]
      by_cases hSame : (src.id == dst.id) = true
      · simp only [hSame, ite_true, Bool.true_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
        split
        · split
          · split
            · rename_i s hs
              split
              · exact hSel _ (by
                  cases ts : t.session with
                  | none => simp [ts] at hs
                  | some id => exact List.mem_of_find?_eq_some (by simpa [ts, sessionById] using hs)) _ (gMid _)
              · exact gMid _
            · exact gMid _
          · exact gMid _
        · exact groups
      · have hNe1 : src.panes.length ≠ 1 := by
          rcases hNonempty with hEq | hNe
          · exact (hSame (beq_iff_eq.mpr hEq)).elim
          · exact hNe
        have hOneF : (src.panes.length == 1) = false := beq_eq_false_iff_ne.mpr hNe1
        have hBne1 : (src.panes.length != 1) = true := bne_iff_ne.mpr hNe1
        simp only [hSame, hOneF, hBne1, Bool.false_or, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
        cases hRem : Panes.removeTiledPane src source.id with
        | none => exact groups
        | some old =>
          simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false]
          by_cases hsb : (Panes.scrollbarExtraOption g st old).isNone = true
          · simp only [hsb, ite_true, Panes.outside]; exact groups
          simp only [hsb, Bool.false_eq_true, ite_false, Option.map_some]
          split
          · split
            · rename_i s hs
              split
              · exact hSel _ (by
                  cases ts : t.session with
                  | none => simp [ts] at hs
                  | some id => exact List.mem_of_find?_eq_some (by simpa [ts, sessionById] using hs)) _ (gMid _)
              · exact gMid _
            · exact gMid _
          · exact gMid _
    exact ⟨wfOut, grpOut⟩
  · simp only [plain, Bool.false_eq_true, ite_false]
    have different : src.id ≠ dst.id := fun h => plain (by simp [h])
    have single : src.panes.length = 1 := by
      by_cases h : src.panes.length = 1
      · exact h
      · exact False.elim (plain (by simp [h]))
    have hSafe := safe different single
    let base := Panes.clearPaneMark st source.id
    have wfBase : Server.WellFormed base :=
      (Panes.clearPaneMark_preserves st source.id).wf wf
    have baseSafe : SafeDispositionRenumber g base := hSafe
    have selProp :
        let triple := if Panes.has cmd 'd' then (base, [], none) else
          match t.session >>= sessionById base with
          | none => (base, [], none)
          | some s =>
            match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
                (fun () => s.links.find? (·.window == dst.id)) with
            | none => (base, [], none)
            | some l =>
              let (next, evs) := Groups.selectSlot base s l.index
              (next, evs, some s.id)
        (Server.WellFormed triple.1 ∧ Groups.GroupsOK triple.1) ∧
          SafeDispositionRenumber g triple.1 ∧ Panes.WindowsSub st triple.1 := by
      dsimp only
      split
      · exact ⟨⟨wfBase, groups⟩, baseSafe, .refl st⟩
      · cases hS : t.session >>= sessionById base with
        | none => exact ⟨⟨wfBase, groups⟩, baseSafe, .refl st⟩
        | some s =>
          dsimp only
          have sMem : s ∈ base.sessions := by
            cases ts : t.session with
            | none => simp [ts] at hS
            | some sid => exact List.mem_of_find?_eq_some (by simpa [ts, sessionById] using hS)
          cases ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => exact ⟨⟨wfBase, groups⟩, baseSafe, .refl st⟩
          | some l =>
            have live := Groups.selectSlot_preserves_live (Groups.live_nil wfBase groups) sMem l.index
            have sf : SafeDispositionRenumber g (Groups.selectSlot base s l.index).1 := by
              have opts := Groups.selectSlot_options base s l.index
              rcases baseSafe with (off | dist) | guarded
              · left; left
                intro id hid
                rw [opts] at hid
                have eq := off id hid
                simpa only [Sessions.optionNumber, opts] using eq
              · left; right
                intro a ha
                unfold Groups.selectSlot at ha
                cases hL : linkAt s l.index with
                | none => simp [hL] at ha; exact dist a ha
                | some lk =>
                  simp only [hL] at ha
                  by_cases eq : (l.index == s.current) = true
                  · simp [eq] at ha; exact dist a ha
                  · simp only [eq, Bool.false_eq_true, ite_false] at ha
                    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
                    unfold Sessions.select at hx
                    simp only [eq, Bool.false_eq_true, ite_false] at hx
                    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                    dsimp only
                    split
                    · have hLinks : (Sessions.selectIndex s l.index (some (base.nextWindow, base.clock + 1))).links = s.links := by
                        unfold Sessions.selectIndex; split <;> rfl
                      simpa only [hLinks] using dist s sMem
                    · exact dist y hy
              · exact Or.inr guarded
            exact ⟨⟨live.1.close, live.2⟩, sf, Panes.selectSlot_windowsSub base s l.index⟩
    cases hSel : (if Panes.has cmd 'd' then (base, [], none) else
        match t.session >>= sessionById base with
        | none => (base, [], none)
        | some s =>
          match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => (base, [], none)
          | some l =>
            let (next, evs) := Groups.selectSlot base s l.index
            (next, evs, some s.id)) with
    | mk selected rest =>
      rcases rest with ⟨selectEvs, targetSid⟩
      rw [hSel] at selProp
      dsimp only at selProp ⊢
      have killedSpec := killWindowId_live_with_guard g selected src.id true
        (Groups.live_nil selProp.1.1 selProp.1.2) selProp.2.1 (dispose := dispose) (contract := contract)
      cases hKill : Groups.killWindowId g selected src.id true dispose with
      | error failed =>
        rw [hKill] at killedSpec
        exact atomicOutside_live ⟨wf, groups⟩ killedSpec
      | ok res =>
        rw [hKill] at killedSpec
        rcases res with ⟨killed, killEvs⟩
        dsimp only at killedSpec ⊢
        have wfKilled : Server.WellFormed killed := killedSpec.1.1.close
        have winSub := selProp.2.2.trans (Panes.killWindowId_windowsSub g selected src.id true (dispose := dispose) (contract := contract) hKill)
        cases hSrcAlive : windowById killed src.id with
        | some _ => simp [Panes.silentError, wf, groups]
        | none =>
          simp only [Option.isSome, Bool.false_eq_true, ite_false]
          cases hDstLive : windowById killed dst.id with
          | none => exact ⟨wf, groups⟩
          | some liveDst =>
            dsimp only
            cases hSaved : st.options.panes.find? (·.id == source.id) with
            | none => exact ⟨wf, groups⟩
            | some saved =>
              dsimp only
              have liveDstMem : liveDst ∈ killed.windows := List.mem_of_find?_eq_some hDstLive
              have liveDstId : liveDst.id = dst.id := by
                simpa [windowById] using List.find?_some hDstLive
              have dstEq : liveDst = dst :=
                Panes.same_of_mem_nodup_map wf.windowIds (winSub.1 liveDst liveDstMem) dm liveDstId
              subst liveDst
              have savedId : saved.id = source.id := by
                simpa using List.find?_some hSaved
              have pFresh : source.id ∉ Panes.paneRegistry killed := by
                intro mem
                obtain ⟨pair, hpair, hpEq⟩ := List.mem_map.mp mem
                obtain ⟨u, hu, huP⟩ := List.mem_flatMap.mp hpair
                obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp huP
                have qId : q.id = source.id := (congrArg Prod.fst hqEq).trans hpEq
                have uInSt : u ∈ st.windows := winSub.1 u hu
                have uEq : u = src := Panes.paneWindow_unique wf uInSt sm
                  (List.mem_map.mpr ⟨q, hq, qId⟩) (List.mem_map_of_mem pm)
                subst u
                have absent := List.find?_eq_none.mp hSrcAlive src hu
                simp at absent
              have pBound : source.id < killed.nextPane :=
                winSub.2.symm ▸ wf.paneBound source.id
                  (List.mem_map_of_mem (f := Prod.fst) (Panes.owner_of_pane sm (List.mem_map_of_mem pm)))
              let order := Layout.insertPane target source.id (Panes.has cmd 'b') (dst.layout.paneIds.filter (· != source.id))
              let layout : Layout :=
                { after with
                  paneOrder := some order
                  root := after.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i)
                  next := dst.layout.next }
              let updated := Panes.transferLayoutPane dst (Panes.manualRefit g killed dst layout) source target (Panes.has cmd 'b')
              have notHere : source.id ∉ dst.panes.map Pane.id := fun hit =>
                different (congrArg Window.id (Panes.paneWindow_unique wf sm dm (List.mem_map_of_mem pm) hit))
              have orderPerm : order.Perm (source.id :: (dst.panes.map Pane.id).filter (· != source.id)) := by
                rw [(wf.windowsValid dst dm).paneOrder]
                exact Panes.insertPane_ids _ _ _ _
              have cells : order.Perm (Panes.manualRefit g killed dst layout).root.paneIds := by
                rw [Panes.manualRefit_ids]
                exact orderPerm.trans (moveDestination_cells_of_perm wf dm afterIds (by simp [notHere])).symm
              have baseValid : updated.Valid := Panes.moveDestination_valid (wf.windowsValid dst dm)
                (by simpa [layout, Panes.manualRefit_paneOrder, Layout.paneIds] using orderPerm)
                (by simpa [layout, Panes.manualRefit_paneOrder, Layout.paneIds] using cells)
              have listed : (updated.panes.map Pane.id).Perm (source.id :: dst.panes.map Pane.id) := by
                rw [baseValid.paneOrder]
                have lo : updated.layout.paneIds = order := by
                  change updated.panes.map Pane.id = order
                  simp only [updated, Panes.transferLayoutPane_ids, (wf.windowsValid dst dm).paneOrder, order]
                rw [lo]
                simpa [Panes.filter_keep_other notHere] using orderPerm
              have included := listed.mem_iff.mpr (List.mem_cons_self ..)
              generalize hPair : (if Panes.transferKeepsFocus cmd dst source.id then (killed, updated) else Panes.activate killed updated source.id) = pair
              rcases pair with ⟨mid, new⟩
              have validNew : new.Valid := by
                rw [← show (mid, new).2 = new from rfl, ← hPair]
                split
                · exact baseValid
                · exact Panes.activate_valid baseValid included
              have newId : new.id = dst.id := by
                rw [← show (mid, new).2 = new from rfl, ← hPair]
                split
                · rfl
                · exact Panes.activate_id _ _ _
              have newOrder : new.panes.map Pane.id = updated.panes.map Pane.id := by
                rw [← show (mid, new).2 = new from rfl, ← hPair]
                split
                · rfl
                · exact Panes.activate_ids _ _ _
              have wfMid : Server.WellFormed mid := by
                rw [← show (mid, new).1 = mid from rfl, ← hPair]
                split
                · exact wfKilled
                · exact Panes.activate_wf _ _ wfKilled
              have midWin : mid.windows = killed.windows := by
                rw [← show (mid, new).1 = mid from rfl, ← hPair]
                split
                · rfl
                · exact Panes.activate_windows _ _ _
              have midNext : mid.nextPane = killed.nextPane := by
                rw [← show (mid, new).1 = mid from rfl, ← hPair]
                split
                · rfl
                · unfold Panes.activate; split <;> rfl
              have midSess : mid.sessions = killed.sessions := by
                rw [← show (mid, new).1 = mid from rfl, ← hPair]
                split
                · rfl
                · exact Panes.activate_sessions _ _ _
              have wfOut := Panes.replaceWindow_addPane_wellFormed wfMid (midWin.symm ▸ liveDstMem)
                newId validNew (newOrder.symm ▸ listed)
                (by simpa [Panes.paneRegistry, midWin] using pFresh) (midNext.symm ▸ pBound) savedId
              exact ⟨wfOut, Groups.groupsOK_of_sessions midSess killedSpec.1.2⟩

theorem transferPaneForGroups_live_of_perm (g : Given) {st : State} (cmd : Parse.Cmd)
    (t : Find.FindState) {src dst : Window} {source : Pane} {target : Nat} {after : Layout}
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (sm : src ∈ st.windows) (dm : dst ∈ st.windows) (pm : source ∈ src.panes)
    (afterIds : after.root.paneIds.Perm (st.nextPane :: dst.panes.map Pane.id))
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (safe : (dispose.isSome || st.sessions.any (·.group.isSome)) = true → src.id ≠ dst.id → src.panes.length = 1 →
      SafeDispositionRenumber g st) :
    Server.WellFormed (Panes.transferPaneForGroups g st cmd t src dst source target after dispose).state ∧
      Groups.GroupsOK (Panes.transferPaneForGroups g st cmd t src dst source target after dispose).state := by
  unfold Panes.transferPaneForGroups
  split
  · next hGrp => exact transferPaneGrouped_live_of_perm g cmd t wf groups sm dm pm afterIds (safe hGrp) (dispose := dispose) (contract := contract)
  · next hNo =>
    have hUng : ∀ s ∈ st.sessions, s.group = none := by
      intro s hs
      cases hg : s.group with
      | none => rfl
      | some grp => exfalso; exact hNo (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨s, hs, by simp [hg]⟩)))
    have wfOut : Server.WellFormed (Panes.transferPane g st cmd t src dst source target after).state := by
      by_cases hEq : src.id = dst.id
      · have eq := Panes.same_of_mem_nodup_map wf.windowIds sm dm hEq
        subst dst
        exact transferWithin_wellFormed_of_perm g cmd t wf sm pm afterIds
      · exact transferAcross_wellFormed_of_perm g cmd t wf sm dm pm hEq afterIds
    exact ⟨wfOut, Groups.allUngrouped_groupsOK
      (Panes.transferPane_ungrouped g cmd t src dst source target after hUng)⟩

theorem breakPaneForGroups_created_ids {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {source : Find.FindState} {w : Window} {id : Nat} {created : Window}
    (wf : Server.WellFormed st)
    (hz : resolveTarget g st inv (Panes.flag cmd 's') .pane {} = .found source)
    (hw : Panes.targetWindow st source = some w) (hp : source.pane = some id)
    (more : w.panes.length ≠ 1)
    (dispose : Option Groups.Dispose := none)
    (hc : windowById (Panes.breakPaneForGroups dispose g st inv (Panes.withoutFlags cmd [Parse.Args.ascii 'P'])).state
      st.nextWindow = some created) :
    created.layout.root.paneIds = [id] ∧ created.layout.paneOrder = none := by
  have flagS : Panes.flag (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 's' = Panes.flag cmd 's' := by
    have findFilt : ∀ (fs : List (UInt8 × Parse.FlagUse)),
        (fs.filter fun p => ![Parse.Args.ascii 'P'].contains p.1).find?
          (fun entry => entry.1 == Parse.Args.ascii 's') =
        fs.find? (fun entry => entry.1 == Parse.Args.ascii 's') := by
      intro fs
      have hne : Parse.Args.ascii 's' ≠ Parse.Args.ascii 'P' := by decide
      induction fs with
      | nil => rfl
      | cons f fs ih =>
        cases hf : (f.1 == Parse.Args.ascii 'P') with
        | true =>
          have hne2 : (f.1 == Parse.Args.ascii 's') = false :=
            beq_eq_false_iff_ne.mpr fun eq => hne (eq.symm.trans (beq_iff_eq.mp hf))
          simp only [List.filter_cons, List.contains_cons, List.contains_nil, Bool.or_false,
            hf, hne2, Bool.not_true, Bool.false_eq_true, ite_false, List.find?_cons]
          simpa only [List.contains_cons, List.contains_nil, Bool.or_false] using ih
        | false =>
          cases hfs : (f.1 == Parse.Args.ascii 's') with
          | true =>
            simp only [List.filter_cons, List.contains_cons, List.contains_nil, Bool.or_false,
              hf, hfs, Bool.not_false, ite_true, List.find?_cons]
          | false =>
            simp only [List.filter_cons, List.contains_cons, List.contains_nil, Bool.or_false,
              hf, hfs, Bool.not_false, ite_true, List.find?_cons]
            simpa only [List.contains_cons, List.contains_nil, Bool.or_false] using ih
    cases cmd with
    | mk entry line group flags args =>
      unfold Panes.flag Panes.flagUse Panes.withoutFlags
      exact congrArg (Option.bind · (·.values.getLast?)) (congrArg (Option.map Prod.snd) (findFilt flags))
  have noWin (st' : State) (hW : st'.windows = st.windows) :
      windowById st' st.nextWindow = none := by
    apply List.find?_eq_none.mpr
    intro u hu
    rw [hW] at hu
    have lt := wf.windowBound u hu
    simp [Nat.ne_of_lt lt]
  have absurdWin (st' : State) (hW : st'.windows = st.windows)
      (h : windowById st' st.nextWindow = some created) : False := by
    rw [noWin st' hW] at h; cases h
  have fromNew (st0 : State) (hW : st0.windows = st.windows) (hN : st0.nextWindow = st.nextWindow)
      (remaining : Window) (p : Pane) (hpId : p.id = id) (nm : Option Bytes)
      (stOut : State)
      (hOutW : ∀ u ∈ stOut.windows, u ∈ (insertWindow (replaceWindow (Panes.clearPaneMark (freshWindow st0).2 p.id) remaining)
        { id := st0.nextWindow
          name := Panes.breakName p nm
          layout := { Layout.init w.layout.root.sx w.layout.root.sy with
            root := .pane p.id w.layout.root.sx w.layout.root.sy
            next := (freshWindow st0).2.nextPane }
          panes := [p]
          focus := ⟨p.id, []⟩ }).windows)
      (hFound : windowById stOut st.nextWindow = some created) :
      created.layout.root.paneIds = [id] ∧ created.layout.paneOrder = none := by
    let newW : Window :=
      { id := st0.nextWindow
        name := Panes.breakName p nm
        layout := { Layout.init w.layout.root.sx w.layout.root.sy with
          root := .pane p.id w.layout.root.sx w.layout.root.sy
          next := (freshWindow st0).2.nextPane }
        panes := [p]
        focus := ⟨p.id, []⟩ }
    have mem := hOutW created (List.mem_of_find?_eq_some hFound)
    have eqId : created.id = st.nextWindow := by simpa [windowById] using List.find?_some hFound
    have perm := insertOrdered_perm (fun a b : Window => a.id < b.id) newW
      (replaceWindow (Panes.clearPaneMark (freshWindow st0).2 p.id) remaining).windows
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | hOld
    · simp [newW, Layout.init, hpId]
    · exfalso
      obtain ⟨old, hOldMem, hRepl⟩ := List.mem_map.mp hOld
      have hOldIn : old ∈ st.windows := by simpa [freshWindow, Panes.clearPaneMark, hW] using hOldMem
      by_cases hHit : (old.id == remaining.id) = true
      · simp only [hHit, ite_true] at hRepl
        have lt := wf.windowBound old hOldIn
        have eqO : old.id = remaining.id := beq_iff_eq.mp hHit
        rw [← hRepl] at eqId
        omega
      · simp only [hHit, Bool.false_eq_true, ite_false] at hRepl
        have lt := wf.windowBound old hOldIn
        rw [← hRepl] at eqId
        omega
  have printWindows (t : Find.FindState) (step : Step) :
      (Panes.printResult g st inv (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) t step).state.windows =
        step.state.windows ∨
      (Panes.printResult g st inv (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) t step).state.windows =
        st.windows := by
    unfold Panes.printResult
    split
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  unfold Panes.breakPaneForGroups at hc
  split at hc
  · unfold Panes.breakPaneGrouped Panes.withTarget at hc
    rw [flagS, hz] at hc
    simp only at hc
    split at hc
    · rename_i target hT
      simp only [Id.run, Pure.pure] at hc
      split at hc
      · exact (absurdWin _ rfl hc).elim
      · simp only [hw, hp, bind, Option.bind_some] at hc
        cases hP : paneIn w id with
        | none => rw [hP] at hc; exact (absurdWin _ rfl hc).elim
        | some p =>
          have pId : p.id = id := by simpa [paneIn] using List.find?_some hP
          rw [hP] at hc; dsimp only at hc
          cases hSrc : Option.bind source.session (sessionById st) with
          | none => rw [hSrc] at hc; exact (absurdWin _ rfl hc).elim
          | some src =>
            cases hDst : Option.bind target.session (sessionById st) with
            | none => rw [hSrc, hDst] at hc; exact (absurdWin _ rfl hc).elim
            | some dst =>
              rw [hSrc, hDst] at hc; dsimp only at hc
              split at hc
              · exact (absurdWin _ rfl hc).elim
              · cases hBI : Panes.breakIndexGrouped st dst source target (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) with
                | none => simp only [hBI] at hc; exact (absurdWin _ rfl hc).elim
                | some pack =>
                  rcases pack with ⟨mid, dst', old, req⟩
                  simp only [hBI] at hc
                  have midWN : mid.windows = st.windows ∧ mid.nextWindow = st.nextWindow := by
                    unfold Panes.breakIndexGrouped at hBI
                    by_cases ab : (Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'a' ||
                        Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'b') = true
                    · simp only [ab, ite_true] at hBI
                      cases hSh : Groups.shuffleLinks st dst
                          ((target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current)
                          (Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'b') with
                      | none => rw [hSh] at hBI; cases hBI
                      | some sp =>
                        rw [hSh] at hBI
                        rcases sp with ⟨sMid, sDst, sIdx, sKey⟩
                        simp only [bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hBI
                        obtain ⟨rfl, _, _, _⟩ := hBI
                        unfold Groups.shuffleLinks at hSh
                        obtain ⟨⟨rSt, rS, rI, rK⟩, hRaw, hEq⟩ := Option.bind_eq_some_iff.mp hSh
                        have eqSt : replaceSession rSt _ = sMid := congrArg Prod.fst (Option.some.inj hEq)
                        rw [← eqSt]
                        have dm : dst ∈ st.sessions := by
                          cases ts : target.session with
                          | none => simp [ts] at hDst
                          | some sid => exact List.mem_of_find?_eq_some (by simpa [ts, sessionById] using hDst)
                        have hState := (Sessions.shuffle_spec wf dm hRaw).state
                        exact ⟨hState ▸ rfl, hState ▸ rfl⟩
                    · have abF : (Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'a' ||
                          Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'b') = false :=
                        Bool.eq_false_iff.mpr ab
                      simp only [abF, Bool.false_eq_true, ite_false, pure, Option.some.injEq, Prod.mk.injEq] at hBI
                      obtain ⟨rfl, _, _, _⟩ := hBI
                      exact ⟨rfl, rfl⟩
                  have midW : mid.windows = st.windows := midWN.1
                  have midN : mid.nextWindow = st.nextWindow := midWN.2
                  cases hIdx : req.orElse (fun () => Sessions.vacancy dst' (Sessions.baseIndex g mid dst') true) with
                  | none => simp only [hIdx] at hc; exact (absurdWin _ midW hc).elim
                  | some idx =>
                    have notOne : (w.panes.length == 1) = false := beq_eq_false_iff_ne.mpr more
                    simp only [hIdx, notOne, Bool.false_eq_true, ite_false] at hc
                    unfold Panes.breakNewGrouped at hc
                    simp only [Id.run, Pure.pure] at hc
                    cases hOcc : linkAt dst' idx with
                    | some _ => simp only [hOcc] at hc; exact (absurdWin _ midW hc).elim
                    | none =>
                      simp only [hOcc, Option.isSome, Bool.false_eq_true, ite_false] at hc
                      cases hRem : Panes.removeTiledPane w p.id with
                      | none => simp only [hRem] at hc; exact (absurdWin _ rfl hc).elim
                      | some rem =>
                        simp only [hRem] at hc
                        have syncSub : ∀ s0 sid, Panes.WindowsSub s0 (Groups.syncFrom s0 sid).1 := fun s0 sid => by
                          unfold Groups.syncFrom
                          cases sessionById s0 sid with
                          | none => exact .refl s0
                          | some s =>
                            have loop : ∀ (ps : List Session) (acc : State × List Groups.Event),
                                Panes.WindowsSub acc.1 (ps.foldl (fun (state, events) peer =>
                                  let (state, emitted) := Groups.syncOne state sid peer.id none
                                  (state, events ++ emitted)) acc).1 := by
                              intro ps
                              induction ps with
                              | nil => intro acc; exact .refl _
                              | cons p rest ih =>
                                intro acc
                                exact (Panes.syncOne_windowsSub acc.1 sid p.id none).trans (ih _)
                            exact loop _ _
                        let nm := Panes.flag (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'n' >>= Panes.cleanTitle
                        let next0 := replaceSession (if nm.isSome then
                            Panes.setNumber { insertWindow (Panes.takePane g (freshWindow mid).2 w p (some rem))
                              { id := mid.nextWindow, name := Panes.breakName p nm,
                                layout := { Layout.init w.layout.root.sx w.layout.root.sy with
                                  root := .pane p.id w.layout.root.sx w.layout.root.sy, next := (freshWindow mid).2.nextPane },
                                panes := [p], focus := ⟨p.id, []⟩ } with
                              options := Options.reparentPane (Options.addWindow mid.options mid.nextWindow) p.id mid.nextWindow }
                              (.window mid.nextWindow) "automatic-rename" 0
                            else { insertWindow (Panes.takePane g (freshWindow mid).2 w p (some rem))
                              { id := mid.nextWindow, name := Panes.breakName p nm,
                                layout := { Layout.init w.layout.root.sx w.layout.root.sy with
                                  root := .pane p.id w.layout.root.sx w.layout.root.sy, next := (freshWindow mid).2.nextPane },
                                panes := [p], focus := ⟨p.id, []⟩ } with
                              options := Options.reparentPane (Options.addWindow mid.options mid.nextWindow) p.id mid.nextWindow })
                            (Sessions.insertLink dst' ⟨idx, mid.nextWindow⟩)
                        have hSub : Panes.WindowsSub next0
                            (if Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'd' then
                              ((Groups.syncFrom next0 dst'.id).1, [])
                            else
                              match sessionById (Groups.syncFrom next0 dst'.id).1 dst'.id with
                              | some live => Groups.selectSlot (Groups.syncFrom next0 dst'.id).1 live idx
                              | none => ((Groups.syncFrom next0 dst'.id).1, [])).1 := by
                          split
                          · exact syncSub next0 dst'.id
                          · cases sessionById (Groups.syncFrom next0 dst'.id).1 dst'.id with
                            | none => exact syncSub next0 dst'.id
                            | some live => exact (syncSub next0 dst'.id).trans (Panes.selectSlot_windowsSub _ live idx)
                        have hBaseW : next0.windows =
                            (insertWindow (replaceWindow (Panes.clearPaneMark (freshWindow mid).2 p.id) rem)
                              { id := mid.nextWindow, name := Panes.breakName p nm,
                                layout := { Layout.init w.layout.root.sx w.layout.root.sy with
                                  root := .pane p.id w.layout.root.sx w.layout.root.sy, next := (freshWindow mid).2.nextPane },
                                panes := [p], focus := ⟨p.id, []⟩ }).windows := by
                          dsimp only [next0]; split <;> rfl
                        have finW : ∀ u ∈
                            (if Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'd' then
                              ((Groups.syncFrom next0 dst'.id).1, [])
                            else
                              match sessionById (Groups.syncFrom next0 dst'.id).1 dst'.id with
                              | some live => Groups.selectSlot (Groups.syncFrom next0 dst'.id).1 live idx
                              | none => ((Groups.syncFrom next0 dst'.id).1, [])).1.windows,
                            u ∈ (insertWindow (replaceWindow (Panes.clearPaneMark (freshWindow mid).2 p.id) rem)
                              { id := mid.nextWindow
                                name := Panes.breakName p nm
                                layout := { Layout.init w.layout.root.sx w.layout.root.sy with
                                  root := .pane p.id w.layout.root.sx w.layout.root.sy
                                  next := (freshWindow mid).2.nextPane }
                                panes := [p]
                                focus := ⟨p.id, []⟩ }).windows :=
                          fun u hu => hBaseW ▸ hSub.1 u hu
                        unfold Panes.printResult at hc
                        split at hc
                        · split at hc
                          · exact (absurdWin _ rfl hc).elim
                          · rw [Panes.setCurrent_state] at hc
                            exact fromNew mid midW midN rem p pId nm _ finW hc
                        · rw [Panes.setCurrent_state] at hc
                          exact fromNew mid midW midN rem p pId nm _ finW hc
    · unfold Panes.failedTarget at hc; split at hc <;> exact (absurdWin _ rfl hc).elim
    · exact (absurdWin _ rfl hc).elim
  · unfold Panes.breakPane Panes.withTarget at hc
    rw [flagS, hz] at hc
    simp only at hc
    split at hc
    · rename_i target hT
      simp only [Id.run, Pure.pure] at hc
      split at hc
      · exact (absurdWin _ rfl hc).elim
      · simp only [hw, hp, bind, Option.bind_some] at hc
        cases hP : paneIn w id with
        | none => rw [hP] at hc; exact (absurdWin _ rfl hc).elim
        | some p =>
          have pId : p.id = id := by simpa [paneIn] using List.find?_some hP
          rw [hP] at hc; dsimp only at hc
          cases hSrc : Option.bind source.session (sessionById st) with
          | none => rw [hSrc] at hc; exact (absurdWin _ rfl hc).elim
          | some src =>
            cases hDst : Option.bind target.session (sessionById st) with
            | none => rw [hSrc, hDst] at hc; exact (absurdWin _ rfl hc).elim
            | some dst =>
              rw [hSrc, hDst] at hc; dsimp only at hc
              split at hc
              · exact (absurdWin _ rfl hc).elim
              · cases hBI : Panes.breakIndex st dst source target (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) with
                | none => simp only [hBI] at hc; exact (absurdWin _ rfl hc).elim
                | some pack =>
                  rcases pack with ⟨mid, dst', old, req⟩
                  simp only [hBI] at hc
                  have midWN : mid.windows = st.windows ∧ mid.nextWindow = st.nextWindow := by
                    unfold Panes.breakIndex at hBI
                    by_cases ab : (Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'a' ||
                        Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'b') = true
                    · simp only [ab, ite_true] at hBI
                      by_cases hb : Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'b' = true
                      · simp only [hb, ite_true] at hBI
                        split at hBI
                        · cases hBI
                        · simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hBI
                          obtain ⟨rfl, _, _, _⟩ := hBI
                          exact ⟨rfl, rfl⟩
                      · have hbF : Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'b' = false :=
                          Bool.eq_false_iff.mpr hb
                        simp only [hbF, Bool.false_eq_true, ite_false] at hBI
                        split at hBI
                        · cases hBI
                        · simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hBI
                          obtain ⟨rfl, _, _, _⟩ := hBI
                          exact ⟨rfl, rfl⟩
                    · have abF : (Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'a' ||
                          Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'b') = false :=
                        Bool.eq_false_iff.mpr ab
                      simp only [abF, Bool.false_eq_true, ite_false, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hBI
                      obtain ⟨rfl, _, _, _⟩ := hBI
                      exact ⟨rfl, rfl⟩
                  have midW : mid.windows = st.windows := midWN.1
                  have midN : mid.nextWindow = st.nextWindow := midWN.2
                  have notOne : (w.panes.length == 1) = false := beq_eq_false_iff_ne.mpr more
                  simp only [notOne, Bool.false_eq_true, ite_false] at hc
                  unfold Panes.breakNew at hc
                  simp only [Id.run, Pure.pure] at hc
                  let nm := Panes.flag (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'n' >>= Panes.cleanTitle
                  let dstLink := Panes.attachLink dst'
                    ⟨if req < 0 then Panes.firstFree dst'.links (Panes.number g mid (.session dst'.id) "base-index").toNat else req.toNat, mid.nextWindow⟩
                    (Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'd')
                  cases hOcc : linkAt dst' (if req < 0 then Panes.firstFree dst'.links (Panes.number g mid (.session dst'.id) "base-index").toNat else req.toNat) with
                  | some _ => simp only [hOcc, Option.isSome, ite_true] at hc; exact (absurdWin _ midW hc).elim
                  | none =>
                    simp only [hOcc, Option.isSome, Bool.false_eq_true, ite_false] at hc
                    cases hRem : Panes.removeTiledPane w p.id with
                    | none => simp only [hRem] at hc; exact (absurdWin _ rfl hc).elim
                    | some rem =>
                      simp only [hRem] at hc
                      unfold Panes.printResult at hc
                      have hSyncW : ∀ (s0 : State) (s : Session), (Panes.synchronizeGroup s0 s).windows = s0.windows := fun s0 s => by
                        unfold Panes.synchronizeGroup; cases s.group <;> rfl
                      let baseW := insertWindow (replaceWindow (Panes.clearPaneMark (freshWindow mid).2 p.id) rem)
                        { id := mid.nextWindow
                          name := Panes.breakName p nm
                          layout := { Layout.init w.layout.root.sx w.layout.root.sy with
                            root := .pane p.id w.layout.root.sx w.layout.root.sy
                            next := (freshWindow mid).2.nextPane }
                          panes := [p]
                          focus := ⟨p.id, []⟩ }
                      let win0 := { baseW with options := Options.reparentPane (Options.addWindow baseW.options mid.nextWindow) p.id mid.nextWindow }
                      have finW : ∀ u ∈
                          (Panes.synchronizeGroup
                            (if nm.isSome then Panes.setNumber win0 (.window mid.nextWindow) "automatic-rename" 0 else win0)
                            dstLink).windows,
                          u ∈ baseW.windows := by
                        intro u hu
                        rw [hSyncW] at hu
                        have hBaseW : (if nm.isSome then Panes.setNumber win0 (.window mid.nextWindow) "automatic-rename" 0 else win0).windows =
                            baseW.windows := by
                          split <;> rfl
                        simpa only [hBaseW] using hu
                      split at hc
                      · split at hc
                        · exact (absurdWin _ rfl hc).elim
                        · rw [Panes.setCurrent_state] at hc
                          dsimp only [Panes.success] at hc
                          exact fromNew mid midW midN rem p pId nm _ finW hc
                      · rw [Panes.setCurrent_state] at hc
                        dsimp only [Panes.success] at hc
                        exact fromNew mid midW midN rem p pId nm _ finW hc
    · unfold Panes.failedTarget at hc; split at hc <;> exact (absurdWin _ rfl hc).elim
    · exact (absurdWin _ rfl hc).elim

end Tmuxspec.Server.Exec
