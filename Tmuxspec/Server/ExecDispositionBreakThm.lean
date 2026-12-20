import Tmuxspec.Server.ExecDispositionPaneThm

namespace Tmuxspec.Server.Exec

open Groups Sessions Panes
open Parse (bytes)

private theorem breakSync_dispositionGroups {original st next : State} {dst updated : Session} {link : Winlink}
    (live : Live next) (lookup : sessionById next updated.id = some updated)
    (sessions : next.sessions = (replaceSession st updated).sessions)
    (inserted : updated = Sessions.insertLink dst link)
    (kept : OtherGroupLinks original st dst.group) :
    DispositionGroups original (syncFrom next updated.id).1 := by
  have edited : updated.group = dst.group := by subst updated; rfl
  apply syncFrom_dispositionGroups (pin := none) live lookup (by simp)
  have frame : OtherGroupLinks st next updated.group := by
    simpa only [OtherGroupLinks, sessions] using
      (OtherGroupLinks.replace (st := st) (row := updated))
  have originalFrame : OtherGroupLinks original st updated.group := edited.symm ▸ kept
  exact originalFrame.trans frame

private theorem breakExistingGrouped_dispositionGroups (g : Given) {original st : State}
    (inv : Invocation) (cmd : Parse.Cmd) {src dst : Session} {sourceIndex index : Nat}
    {w : Window} {p : Pane} (name : Option Bytes)
    (originalLive : Live original) (before : Live st) (dm : dst ∈ st.sessions) (wm : w ∈ st.windows)
    (links : OtherGroupLinks original st dst.group)
    (sameGroup : Sessions.sameGroup src dst = true → DispositionGroups original st)
    (occupied : (linkAt dst index).isSome = true → DispositionGroups original st)
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    DispositionGroups original (Panes.breakExistingGrouped g original st inv cmd src dst sourceIndex index w p name dispose).state := by
  refine (breakExistingGrouped_property
    (p := p) (sourceIndex := sourceIndex) (index := index) g inv cmd name
    ⟨originalLive.1.close, originalLive.2⟩ before.1.close before.2 dm wm dispose contract
    (DispositionGroups original) (.refl _) sameGroup occupied ?_ ?_ ?_ ?_).2.2
  · intro next dst' live lookup replaced inserted
    exact breakSync_dispositionGroups live lookup (congrArg State.sessions replaced) inserted links
  · intro a b sessions earlier
    exact earlier.trans (.of_sessions sessions)
  · intro a s earlier member
    exact earlier.trans (dispositionGroups_of_unchanged_links (selectSlot_groupsPreserved member index))
  · intro a s l out live earlier member hosted ran
    have detached := detachLink_dispositionGroups (pin := none) live member hosted (by simp) dispose contract
    rw [ran] at detached
    exact earlier.trans detached.2

private theorem breakNewGrouped_dispositionGroups (g : Given) {original st : State}
    (inv : Invocation) (cmd : Parse.Cmd) {dst : Session} {index : Nat}
    {w : Window} {p : Pane} (name : Option Bytes)
    (originalLive : Live original) (before : Live st)
    (dm : dst ∈ st.sessions) (wm : w ∈ st.windows) (pm : p ∈ w.panes) (more : w.panes.length ≠ 1)
    (links : OtherGroupLinks original st dst.group)
    (occupied : (linkAt dst index).isSome = true → DispositionGroups original st) :
    DispositionGroups original (Panes.breakNewGrouped g original st inv cmd dst index w p name).state := by
  refine (breakNewGrouped_property (index := index) g inv cmd name ⟨originalLive.1.close, originalLive.2⟩
    before.1.close before.2 dm wm pm more (DispositionGroups original) (.refl _) occupied ?_ ?_).2.2
  · intro next dst' live lookup sessions inserted
    exact breakSync_dispositionGroups live lookup sessions inserted links
  · intro a s earlier member
    exact earlier.trans (dispositionGroups_of_unchanged_links (selectSlot_groupsPreserved member index))

private theorem breakPaneGrouped_dispositionGroups {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (before : Live st)
    (safe : ¬ ((Panes.has cmd 'a' = true ∨ Panes.has cmd 'b' = true) ∧ Panes.BreakSameGroup g st inv cmd))
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    DispositionGroups st (Panes.breakPaneGrouped dispose g st inv cmd).state := by
  unfold breakPaneGrouped withTarget
  split
  · rename_i source sourceFound
    split
    · rename_i target targetFound
      simp only [Id.run, Pure.pure]
      split
      · exact DispositionGroups.refl _
      · split
        next w windowFound =>
          split
          next p paneFound =>
            split
            next src srcFound =>
              split
              next dst dstFound =>
                split
                · exact DispositionGroups.refl _
                · split
                  next mid dst' old requested indexResult =>
                    have wm := targetWindow_mem windowFound
                    have pm := paneBound_mem paneFound
                    have dm : dst ∈ st.sessions := by
                      cases sid : target.session with
                      | none => simp [sid] at dstFound
                      | some id => exact List.mem_of_find?_eq_some (by simpa [sid, sessionById] using dstFound)
                    have indexInfo :
                        Live mid ∧ OtherGroupLinks st mid dst'.group ∧
                        dst' ∈ mid.sessions ∧ dst'.id = dst.id ∧ dst'.group = dst.group ∧
                        mid.windows = st.windows ∧
                        (mid = st ∨
                          ((Panes.has cmd 'a' = true ∨ Panes.has cmd 'b' = true) ∧
                            ∃ i, requested = some i ∧ linkAt dst' i = none)) := by
                      unfold breakIndexGrouped at indexResult
                      by_cases ab : (Panes.has cmd 'a' || Panes.has cmd 'b') = true
                      · simp only [ab, ite_true] at indexResult
                        cases hShuf : Groups.shuffleLinks st dst
                            ((target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current)
                            (Panes.has cmd 'b') with
                        | none =>
                          rw [hShuf] at indexResult
                          cases indexResult
                        | some pack =>
                          rw [hShuf] at indexResult
                          rcases pack with ⟨sMid, sDst, sIdx, sKey⟩
                          simp only [bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at indexResult
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := indexResult
                          have pres := Groups.shuffleLinks_preserves before dm hShuf
                          have mRes := Groups.shuffleLinks_cwd_env before dm hShuf
                          have links := shuffleLinks_otherGroupLinks before dm hShuf
                          have winEq : sMid.windows = st.windows := by
                            unfold Groups.shuffleLinks at hShuf
                            obtain ⟨⟨rSt, rS, rI, rK⟩, hRaw, hEq⟩ := Option.bind_eq_some_iff.mp hShuf
                            have eqSt : replaceSession rSt _ = sMid :=
                              congrArg Prod.fst (Option.some.inj hEq)
                            rw [← eqSt]
                            exact (Sessions.shuffle_spec before.1.close dm hRaw).state ▸ rfl
                          refine ⟨pres.1, mRes.2.1.symm ▸ links, pres.2.1, mRes.1, mRes.2.1,
                            winEq, Or.inr ⟨Bool.or_eq_true_iff.mp ab, sIdx, rfl, pres.2.2.1⟩⟩
                      · have abF : (Panes.has cmd 'a' || Panes.has cmd 'b') = false := Bool.eq_false_iff.mpr ab
                        simp only [abF, Bool.false_eq_true, ite_false, pure, Option.some.injEq, Prod.mk.injEq] at indexResult
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := indexResult
                        exact ⟨before, OtherGroupLinks.refl _ _, dm, rfl, rfl, rfl, Or.inl rfl⟩
                    obtain ⟨midLive, links, dm', idEq, grpEq, winEq, branch⟩ := indexInfo
                    let base := Sessions.baseIndex g mid dst'
                    cases hIdx : requested.orElse (fun () => Sessions.vacancy dst' base true) with
                    | none =>
                      rcases branch with rfl | ⟨_, i, rfl, _⟩
                      · exact DispositionGroups.refl _
                      · simp [Option.orElse] at hIdx
                    | some idx =>
                      dsimp only
                      have occupied : (linkAt dst' idx).isSome = true → DispositionGroups st mid := by
                        rcases branch with rfl | ⟨_, i, rfl, vacant⟩
                        · exact fun _ => .refl _
                        · have idxEq : i = idx := Option.some.inj (by simpa [Option.orElse] using hIdx)
                          subst idx
                          simp [vacant]
                      split
                      · rename_i isOne
                        have lenOne : w.panes.length = 1 := beq_iff_eq.mp isOne
                        have group : Sessions.sameGroup src dst' = true → DispositionGroups st mid := by
                          rcases branch with rfl | ⟨ab, i, rfl, vacant⟩
                          · exact fun _ => .refl _
                          · intro sg
                            exact False.elim (safe ⟨ab, source, target, w, src, dst,
                              sourceFound, targetFound, windowFound, lenOne, srcFound, dstFound,
                              by simpa [Sessions.sameGroup, idEq, grpEq] using sg⟩)
                        exact breakExistingGrouped_dispositionGroups g inv cmd _ before midLive
                          dm' (winEq.symm ▸ wm) links group occupied dispose contract
                      · rename_i notOne
                        have lenNe : w.panes.length ≠ 1 := fun h => notOne (beq_iff_eq.mpr h)
                        exact breakNewGrouped_dispositionGroups g inv cmd _ before midLive
                          dm' (winEq.symm ▸ wm) pm lenNe links occupied
                  next => exact DispositionGroups.refl _
              next => exact DispositionGroups.refl _
            next => exact DispositionGroups.refl _
          next => exact DispositionGroups.refl _
        next => exact DispositionGroups.refl _
    · dsimp only [failedTarget]; split <;> exact DispositionGroups.refl _
    · exact DispositionGroups.refl _
  · dsimp only [failedTarget]; split <;> exact DispositionGroups.refl _
  · exact DispositionGroups.refl _

private theorem breakMixed_dispositionGroups {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {w : Window} {l : Floating.Layout} {id : Nat}
    (before : Live st)
    (safe : let args := Panes.withoutFlags cmd [Parse.Args.ascii 'P']
      ¬ ((Panes.has args 'a' = true ∨ Panes.has args 'b' = true) ∧ Panes.BreakSameGroup g st inv args))
    (dispose : Dispose) (contract : DisposeContract (some dispose)) :
    DispositionGroups st (Panes.breakMixed g st inv cmd w l id (some dispose)).state := by
  unfold Panes.breakMixed
  dsimp only [Id.run, Pure.pure]
  split
  · exact .refl _
  · have hRes : DispositionGroups st
        (Panes.breakPaneForGroups (some dispose) g st inv (Panes.withoutFlags cmd [Parse.Args.ascii 'P'])).state := by
      simp only [Panes.breakPaneForGroups, Option.isSome_some, Bool.true_or, ite_true]
      exact breakPaneGrouped_dispositionGroups before safe (some dispose) contract
    have hPrintedSess (step : Step) :
        (withTarget g st inv cmd 't' .window { windowIndex := true } fun target =>
          match target.session.bind (sessionById step.state), paneById step.state id with
          | some session, some (owner, _) =>
            match session.links.find? (·.window == owner.id) with
            | some link => Panes.printResult g st inv cmd (linkTarget session link id) step
            | none => step
          | _, _ => step).state.sessions = step.state.sessions ∨
        (withTarget g st inv cmd 't' .window { windowIndex := true } fun target =>
          match target.session.bind (sessionById step.state), paneById step.state id with
          | some session, some (owner, _) =>
            match session.links.find? (·.window == owner.id) with
            | some link => Panes.printResult g st inv cmd (linkTarget session link id) step
            | none => step
          | _, _ => step).state.sessions = st.sessions := by
      simp only [withTarget]
      split
      · split
        · split
          · exact printResult_sessions g st inv cmd _ step
          · exact Or.inl rfl
        · exact Or.inl rfl
      · unfold failedTarget
        split <;> exact Or.inr rfl
      · exact Or.inr rfl
    have hPrinted (step : Step)
        (hStep : DispositionGroups st step.state) :
        DispositionGroups st (withTarget g st inv cmd 't' .window { windowIndex := true } fun target =>
          match target.session.bind (sessionById step.state), paneById step.state id with
          | some session, some (owner, _) =>
            match session.links.find? (·.window == owner.id) with
            | some link => Panes.printResult g st inv cmd (linkTarget session link id) step
            | none => step
          | _, _ => step).state := by
      rcases hPrintedSess step with h | h
      · exact hStep.trans (.of_sessions h)
      · exact .of_sessions h
    split
    · refine Panes.unzoomMixedBreakError_property _ _ _ _ _ _ _ (DispositionGroups st) hRes ?_
      exact hRes.trans (.of_sessions (Panes.unzoomMixedAt_sessions ..))
    · split
      · exact hPrinted _ hRes
      · split
        · next changed _ =>
          split
          · next created _ =>
            split
            · next layout _ =>
              let res0 := breakPaneForGroups (some dispose) g st inv (withoutFlags cmd [Parse.Args.ascii 'P'])
              let root := Cell.pane id l.width l.height
              let final := replaceWindow (updateFloatingWindow res0.state (unzoom changed)
                (layout.fixStatus (Formats.paneStatus (zoomContext g) st w)))
                { created with layout := { created.layout with root } }
              exact hPrinted { res0 with state := final, events := leaveZoomEvents g st w ++ res0.events } hRes
            · exact .refl _
          · exact hRes
        · exact hRes

theorem windowDisposition_breakPane_accepts {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (valid : Server.WellFormed full.state) (groups : GroupsOK full.state)
    (name : Sessions.entryName cmd = bytes "break-pane")
    (ran : windowDispositionStep params full inv cmd = some raw) :
    @decide _ (decideDispositionPublication full.state raw.state) = true := by
  apply windowDispositionStep_accepts_of_core valid ran
  let st := full.state
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let dispose := some (windowSessionDispose g params.deferWindowSizes)
  let args := Panes.paneRunArgs g st inv cmd
  have before := live_nil valid groups
  have contract : DisposeContract dispose := windowSessionDispose_contract g params.deferWindowSizes
  have spelling : Panes.textOf (Sessions.entryName cmd) = "break-pane" := by rw [name]; decide +kernel
  have paneName : Panes.textOf (Panes.entryName cmd) = "break-pane" := by
    simpa only [panes_entryName_eq] using spelling
  intro floating step picked
  change runWindowDispositionCore g st inv cmd params.deferWindowSizes floating = some step at picked
  cases guard : dispositionInputGuard g st inv cmd with
  | some reason =>
    have eq : Sessions.outside st reason = step := by simpa [runWindowDispositionCore, guard] using picked
    rw [← eq]
    exact @decide_eq_true _ (decideDispositionPublication st st) ⟨valid, .refl _⟩
  | none =>
    have ⟨plain, mixed⟩ := dispositionInputGuard_break guard spelling
    cases floating
    · have eq : Panes.paneTransition g st inv cmd (Panes.breakPaneGrouped dispose) = step := by
        simpa [runWindowDispositionCore, guard, spelling, dispose] using picked
      rw [← eq]
      apply paneTransition_disposition_accepts valid (by simp [Panes.isZoomToggle, paneName])
      exact ⟨(breakPaneGrouped_live args.1 inv args.2 valid groups dispose contract).1,
        breakPaneGrouped_dispositionGroups before (dispositionBreakSameGroup_sound plain) dispose contract⟩
    · cases safe : floatingUnsafeReason g st inv cmd with
      | some reason =>
        have eq : Sessions.outside st reason = step := by
          simpa [runWindowDispositionCore, guard, safe, dispose] using picked
        rw [← eq]
        exact @decide_eq_true _ (decideDispositionPublication st st) ⟨valid, .refl _⟩
      | none =>
        have live : Panes.runFloatingUnchecked g st inv cmd dispose = some step := by
          simpa [runWindowDispositionCore, guard, safe, dispose] using picked
        have wf := (runFloatingUnchecked_wellFormed valid groups safe
          (dispose := dispose) (contract := contract) (safeDispose := fun _ _ => Or.inr rfl) live).1
        unfold Panes.runFloatingUnchecked at live
        obtain ⟨body, pickedBody, rfl⟩ := Option.map_eq_some_iff.mp live
        apply @decide_eq_true _ (decideDispositionPublication st _)
        refine ⟨wf, finishFloating_dispositionGroups _ ?_⟩
        have broken : ∀ w layout id, DispositionGroups st
            (Panes.breakMixed (Panes.floatingTargetGiven g st cmd) st inv cmd w layout id dispose).state :=
          fun _ _ _ => breakMixed_dispositionGroups before (dispositionBreakSameGroup_sound mixed) _ contract
        simp [Panes.floatTransition, paneName, Bind.bind, Option.bind, Pure.pure] at pickedBody
        repeat' first
          | contradiction
          | (cases pickedBody; first
              | exact broken _ _ _
              | exact DispositionGroups.of_sessions (Panes.convertToFloat_sessions ..))
          | dsimp only at pickedBody
          | split at pickedBody

end Tmuxspec.Server.Exec
