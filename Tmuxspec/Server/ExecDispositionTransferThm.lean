import Tmuxspec.Server.ExecDispositionPaneThm

namespace Tmuxspec.Server.Exec

open Groups Sessions Panes
open Tmuxspec.LayoutIds
open Parse (bytes)

private theorem transferPaneGrouped_dispositionGroups {g : Given} {st : State}
    (cmd : Parse.Cmd) (t : Find.FindState) (src dst : Window) (source : Pane) (target : Nat)
    (after : Layout) (before : Live st) (guarded : g.guardGroupRenumber = true)
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    DispositionGroups st (Panes.transferPaneGrouped g st cmd t src dst source target after dispose).state := by
  unfold Panes.transferPaneGrouped
  simp only [Id.run, Pure.pure]
  by_cases keep : (src.id == dst.id || src.panes.length != 1) = true
  · simp only [keep, ite_true]
    exact dispositionGroups_of_unchanged_links (transferPane_groupsPreserved_of_keep g st cmd t src dst source target after keep)
  · simp only [keep, Bool.false_eq_true, ite_false]
    let base := Panes.clearPaneMark st source.id
    have baseLive : Live base := live_nil ((Panes.clearPaneMark_preserves st source.id).wf before.1.close) before.2
    have picked :
        let choice := if Panes.has cmd 'd' then (base, [], none) else
          match t.session >>= sessionById base with
          | none => (base, [], none)
          | some s =>
            match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
                (fun () => s.links.find? (·.window == dst.id)) with
            | none => (base, [], none)
            | some l =>
              let (next, evs) := selectSlot base s l.index
              (next, evs, some s.id)
        Live choice.1 ∧ DispositionGroups st choice.1 := by
      dsimp only
      split
      · exact ⟨baseLive, .of_sessions rfl⟩
      · cases found : t.session >>= sessionById base with
        | none => exact ⟨baseLive, .of_sessions rfl⟩
        | some s =>
          dsimp only
          have member : s ∈ base.sessions := by
            obtain ⟨sid, _, lookup⟩ := Option.bind_eq_some_iff.mp found
            exact (session_lookup lookup).1
          cases ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => exact ⟨baseLive, .of_sessions rfl⟩
          | some l =>
            exact ⟨selectSlot_preserves_live baseLive member l.index,
              dispositionGroups_of_unchanged_links (selectSlot_groupsPreserved member l.index)⟩
    cases selected : (if Panes.has cmd 'd' then (base, [], none) else
        match t.session >>= sessionById base with
        | none => (base, [], none)
        | some s =>
          match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => (base, [], none)
          | some l =>
            let (next, evs) := selectSlot base s l.index
            (next, evs, some s.id)) with
    | mk sel rest =>
      obtain ⟨evs, sid⟩ := rest
      rw [selected] at picked
      dsimp only at picked
      have selectedState := congrArg Prod.fst selected
      dsimp only [base] at selectedState
      erw [selectedState]
      have outcome := killWindowId_dispositionGroups src.id true picked.1 guarded dispose contract
      cases killed : killWindowId g sel src.id true dispose with
      | error failed =>
        rw [killed] at outcome
        obtain ⟨_, _, rfl⟩ := outcome
        exact .refl _
      | ok result =>
        rw [killed] at outcome
        obtain ⟨next, notes⟩ := result
        dsimp only at outcome ⊢
        have kept := picked.2.trans outcome.2
        cases windowById next src.id with
        | some _ => exact .refl _
        | none =>
          cases windowById next dst.id with
          | none => exact .refl _
          | some liveDst =>
            cases st.options.panes.find? (·.id == source.id) with
            | none => exact .refl _
            | some saved =>
              have sessions (w : Window) :
                  (if Panes.transferKeepsFocus cmd dst source.id then (next, w)
                    else Panes.activate next w source.id).1.sessions = next.sessions := by
                split
                · rfl
                · exact Panes.activate_sessions ..
              exact kept.trans (.of_sessions (sessions _))

private theorem joinOrMoveGrouped_disposition {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} (move : Bool) (before : Live st) (guarded : g.guardGroupRenumber = true)
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    let step := Panes.joinOrMoveGrouped move dispose g st inv cmd
    Server.WellFormed step.state ∧ DispositionGroups st step.state := by
  apply Panes.withTarget_prop (P := fun s => Server.WellFormed s ∧ DispositionGroups st s)
    ⟨before.1.close, .refl _⟩
  intro sourceTarget
  apply Panes.withWindow_prop (P := fun s => Server.WellFormed s ∧ DispositionGroups st s)
    ⟨before.1.close, .refl _⟩
  intro target dst dstFound
  simp only [Id.run, Pure.pure]
  repeat' first | exact ⟨before.1.close, DispositionGroups.refl _⟩ | split
  rename_i src srcFound _ pane paneFound _ _ _ _ _ _ _ _ _ _ _ after ran
  have dm := Panes.targetWindow_mem dstFound
  have valid := before.1.close.windowsValid dst dm
  have ids : after.root.paneIds.Perm (st.nextPane :: dst.panes.map Pane.id) := by
    have shape := Panes.split_root_ids ran
    rw [ids_refit] at shape
    exact shape.trans ((valid.paneCells.symm.trans (List.Perm.of_eq valid.paneOrder.symm)).cons _)
  exact ⟨(transferPaneGrouped_live_of_perm g cmd target before.1.close before.2
      (Panes.targetWindow_mem srcFound) dm (Panes.paneBound_mem paneFound) ids
      (fun _ _ => Or.inr guarded) (dispose := dispose) (contract := contract)).1,
    transferPaneGrouped_dispositionGroups cmd target _ _ _ _ _ before guarded dispose contract⟩

private theorem joinMixed_dispositionGroups {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {t : Find.FindState} {src dst : Window} {p : Pane} {id : Nat}
    (before : Live st) (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (guarded : g.guardGroupRenumber = true) (dispose : Dispose)
    (contract : DisposeContract (some dispose)) :
    DispositionGroups st (Panes.joinMixed g st inv cmd t src dst p id (some dispose)).state := by
  let dest := floatLayoutOf g st dst
  let origin := floatLayoutOf g st src
  let same := src.id == dst.id
  let dstPlain := if dst.floating.isSome then mixedUnzoom dst dest else unzoom dst
  let srcPlain := if same then dstPlain else if src.floating.isSome then mixedUnzoom src origin else unzoom src
  let unz1 := replaceWindow st dstPlain
  let unzoomed := if same then unz1 else replaceWindow unz1 srcPlain
  have dstId : dstPlain.id = dst.id := by
    dsimp only [dstPlain]; split
    · exact mixedUnzoom_id dst dest
    · rfl
  have dstPanes : dstPlain.panes = dst.panes := by
    dsimp only [dstPlain]; split
    · exact mixedUnzoom_panes dst dest
    · rfl
  have dstVal : dstPlain.Valid := by
    dsimp only [dstPlain]; split
    · exact mixedUnzoom_valid dst dest (before.1.close.windowsValid dst dm)
    · have v := before.1.close.windowsValid dst dm
      exact ⟨v.layoutHasPane, v.paneOrder, v.paneCells, v.activePane, v.lastPanes⟩
  have wf1 : Server.WellFormed unz1 := replaceWindow_unzoom_wellFormed before.1.close dm dstId dstPanes dstVal
  have srcIn1 : src.id ≠ dst.id → src ∈ unz1.windows := by
    intro ne
    exact List.mem_map.mpr ⟨src, sm, by simp [dstId, ne]⟩
  have unzWF : Server.WellFormed unzoomed := by
    dsimp only [unzoomed]
    by_cases hs : same = true
    · simp only [hs, ite_true]; exact wf1
    · simp only [hs, Bool.false_eq_true, ite_false]
      have ne : src.id ≠ dst.id := fun h => hs (beq_iff_eq.mpr h)
      have srcId : srcPlain.id = src.id := by
        dsimp only [srcPlain]; simp only [hs, Bool.false_eq_true, ite_false]
        split
        · exact mixedUnzoom_id src origin
        · rfl
      have srcPanes : srcPlain.panes = src.panes := by
        dsimp only [srcPlain]; simp only [hs, Bool.false_eq_true, ite_false]
        split
        · exact mixedUnzoom_panes src origin
        · rfl
      have srcVal : srcPlain.Valid := by
        dsimp only [srcPlain]; simp only [hs, Bool.false_eq_true, ite_false]
        split
        · exact mixedUnzoom_valid src origin (before.1.close.windowsValid src sm)
        · have v := before.1.close.windowsValid src sm
          exact ⟨v.layoutHasPane, v.paneOrder, v.paneCells, v.activePane, v.lastPanes⟩
      exact replaceWindow_unzoom_wellFormed wf1 (srcIn1 ne) srcId srcPanes srcVal
  have unzSess : unzoomed.sessions = st.sessions := by
    dsimp only [unzoomed, unz1]; split <;> rfl
  have unzGood : Live unzoomed :=
    live_nil unzWF (groupsOK_of_sessions unzSess before.2)
  unfold joinMixed
  by_cases hM : (origin.modal == some p.id || dest.modal == some id) = true
  · simp only [dest, origin, hM, ite_true, Id.run, Pure.pure]
    exact DispositionGroups.refl _
  · simp only [dest, origin, hM, Bool.false_eq_true, ite_false]
    let dest1 := dstPlain.floating.getD dest
    let origin1 := srcPlain.floating.getD origin
    by_cases hEq : (p.id == id) = true
    · simp only [hEq, ite_true]
      by_cases hFl : dest1.root.isFloat id = true
      · simp only [dest1, dstPlain, dest, hFl, ite_true, Id.run, Pure.pure]
        have hRet := retileFloating_sessions g unzoomed cmd dstPlain dest1 id
        rw [unzSess] at hRet
        exact DispositionGroups.of_sessions hRet
      · simp only [dest1, dstPlain, dest, hFl, Bool.false_eq_true, ite_false, Id.run, Pure.pure]
        exact DispositionGroups.of_sessions unzSess
    · simp only [hEq, Bool.false_eq_true, ite_false]
      by_cases hFl : dest1.root.isFloat id = true
      · simp only [dest1, dstPlain, dest, hFl, ite_true, Id.run, Pure.pure]
        exact DispositionGroups.of_sessions unzSess
      · simp only [dest1, dstPlain, dest, hFl, Bool.false_eq_true, ite_false]
        · cases hP : splitSize g unzoomed inv cmd t (mixedSplitReference cmd dest1
              (((dest1.root.lookup id).map (fun (r, _) => Floating.dimension r (axis cmd))).getD 0)) with
          | none =>
            simp only [Id.run, Pure.pure]
            exact DispositionGroups.refl _
          | some parsed =>
            simp only []
            cases parsed with
            | error err =>
              simp only [Id.run, Pure.pure]
              exact DispositionGroups.of_sessions unzSess
            | ok size =>
              by_cases hsb : (!Panes.scrollbarExtraReady g unzoomed dstPlain id) = true
              · simp only [unzoomed, unz1, srcPlain, origin, dest1, dstPlain, same, dest, hsb, ite_true, Id.run, Pure.pure]
                exact DispositionGroups.refl _
              simp only [unzoomed, unz1, srcPlain, origin, dest1, dstPlain, same, dest, hsb, Bool.false_eq_true, ite_false]
              cases hRoot : reserveMixedTile g unzoomed dstPlain cmd dest1.root id st.nextPane size with
              | none =>
                simp only [unzoomed, unz1, srcPlain, origin, dest1, dstPlain, same, dest, hRoot, Id.run, Pure.pure]
                exact DispositionGroups.of_sessions unzSess
              | some root =>
                simp only [unzoomed, unz1, srcPlain, origin, dest1, dstPlain, same, dest, hRoot]
                let backed := addFloatingSlot dstPlain st.nextPane
                  (Layout.insertPane id st.nextPane (Panes.has cmd 'b') dstPlain.layout.paneIds)
                let res := transferPaneForGroups g unzoomed cmd t srcPlain dstPlain p id backed (some dispose)
                have hTr : DispositionGroups st res.state :=
                  (DispositionGroups.of_sessions unzSess).trans (by
                    simpa only [res, Panes.transferPaneForGroups, Option.isSome_some, Bool.true_or, ite_true] using
                      transferPaneGrouped_dispositionGroups cmd t srcPlain dstPlain p id backed
                        unzGood guarded (some dispose) contract)
                by_cases hBad : (res.status != .ok) = true
                · simp only [res, backed, unzoomed, unz1, srcPlain, dstPlain, same, dest, origin, hBad, ite_true, Id.run, Pure.pure]
                  exact hTr
                · simp only [res, backed, unzoomed, unz1, srcPlain, dstPlain, same, dest, origin, hBad, Bool.false_eq_true, ite_false]
                  cases hTgt : windowById res.state dst.id with
                  | none =>
                    simp only [Id.run, Pure.pure]
                    exact DispositionGroups.refl _
                  | some target =>
                    simp only []
                    cases hD2 : (if same then removeFloatMetadata { dest1 with root } p.id else some { dest1 with root }) with
                    | none =>
                      simp only [Id.run, Pure.pure]
                      exact DispositionGroups.refl _
                    | some d2 =>
                      simp only [Id.run, Pure.pure]
                      have postSess (base : State) :
                          (if (src.id == dst.id) = true then base else
                            match windowById base src.id, removeFloatMetadata origin1 p.id with
                            | some changed, some l => updateFloatingWindow base (unzoom changed)
                                ((Panes.manualRefitMixed g base changed l).fixStatus
                                  (Formats.paneStatus (zoomContext g) base changed))
                            | _, _ => base).sessions = base.sessions := by
                        split
                        · rfl
                        · split <;> rfl
                      exact hTr.trans (DispositionGroups.of_sessions (postSess _))

private theorem textOf_joinPane : Panes.textOf (bytes "join-pane") = "join-pane" := by decide +kernel
private theorem textOf_movePane : Panes.textOf (bytes "move-pane") = "move-pane" := by decide +kernel

private theorem floatTransition_transfer_dispositionGroups {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} {dispose : Dispose}
    (before : Live st) (guarded : g.guardGroupRenumber = true)
    (contract : DisposeContract (some dispose))
    (name : Panes.textOf (Panes.entryName cmd) = "join-pane" ∨
      Panes.textOf (Panes.entryName cmd) = "move-pane")
    (ran : Panes.floatTransition g st inv cmd (some dispose) = some step) :
    DispositionGroups st step.state := by
  have joined (t : Find.FindState) (src dst : Window) (pane : Pane) (id : Nat)
      (sm : src ∈ st.windows) (dm : dst ∈ st.windows) :
      DispositionGroups st
        (Panes.joinMixed (Panes.floatingTargetGiven g st cmd) st inv cmd t src dst pane id (some dispose)).state :=
    joinMixed_dispositionGroups (g := Panes.floatingTargetGiven g st cmd) before sm dm guarded dispose contract
  unfold Panes.floatTransition at ran
  rcases name with spelling | spelling
  · rw [spelling] at ran
    dsimp only [Bind.bind, Option.bind, Pure.pure] at ran
    rw [show ("join-pane" == "new-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show ("join-pane" == "break-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show (!["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
        "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
        "previous-layout"].contains "join-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "join-pane") = false from rfl,
      ite_eq_right Bool.false_ne_true] at ran
    cases ht : Panes.zoomTarget (Panes.floatingTargetGiven g st cmd) st inv cmd 't' .pane with
    | none => rw [ht] at ran; cases ran
    | some pair =>
      obtain ⟨t, w⟩ := pair
      rw [ht] at ran; dsimp only at ran
      rw [show ("join-pane" == "swap-pane") = false from rfl,
        show ("join-pane" == "join-pane") = true from rfl,
        Bool.false_or, Bool.true_or, ite_eq_left rfl] at ran
      cases hs : Panes.zoomTarget (Panes.floatingTargetGiven g st cmd) st inv cmd 's' .pane
          { defaultMarked := true } with
      | none => rw [hs] at ran; cases ran
      | some spair =>
        obtain ⟨source, src⟩ := spair
        rw [hs] at ran; dsimp only at ran
        cases hsp : source.pane with
        | none => rw [hsp] at ran; cases ran
        | some pid =>
          rw [hsp] at ran; dsimp only at ran
          cases hp : paneIn src pid with
          | none => rw [hp] at ran; cases ran
          | some pane =>
            rw [hp] at ran; dsimp only at ran
            by_cases hnone : (src.floating.isNone && w.floating.isNone) = true
            · rw [ite_eq_left hnone] at ran; cases ran
            · rw [ite_eq_right hnone, ite_eq_right Bool.false_ne_true] at ran
              cases ran
              exact joined t src w pane _ (Panes.zoomTarget_window_mem hs) (Panes.zoomTarget_window_mem ht)
  · rw [spelling] at ran
    dsimp only [Bind.bind, Option.bind, Pure.pure] at ran
    rw [show ("move-pane" == "new-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show ("move-pane" == "break-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show (!["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
        "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
        "previous-layout"].contains "move-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
      show (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "move-pane") = false from rfl,
      ite_eq_right Bool.false_ne_true] at ran
    cases ht : Panes.zoomTarget (Panes.floatingTargetGiven g st cmd) st inv cmd 't' .pane with
    | none => rw [ht] at ran; cases ran
    | some pair =>
      obtain ⟨t, w⟩ := pair
      rw [ht] at ran; dsimp only at ran
      rw [show ("move-pane" == "swap-pane") = false from rfl,
        show ("move-pane" == "join-pane") = false from rfl,
        show ("move-pane" == "move-pane") = true from rfl,
        Bool.false_or, Bool.false_or, Bool.true_and] at ran
      by_cases hmv : (!Panes.has cmd 'M' && !Panes.floatMoveFlags.any (Panes.has cmd)) = true
      · rw [ite_eq_left hmv] at ran
        cases hs : Panes.zoomTarget (Panes.floatingTargetGiven g st cmd) st inv cmd 's' .pane
            { defaultMarked := true } with
        | none => rw [hs] at ran; cases ran
        | some spair =>
          obtain ⟨source, src⟩ := spair
          rw [hs] at ran; dsimp only at ran
          cases hsp : source.pane with
          | none => rw [hsp] at ran; cases ran
          | some pid =>
            rw [hsp] at ran; dsimp only at ran
            cases hp : paneIn src pid with
            | none => rw [hp] at ran; cases ran
            | some pane =>
              rw [hp] at ran; dsimp only at ran
              by_cases hnone : (src.floating.isNone && w.floating.isNone) = true
              · rw [ite_eq_left hnone] at ran; cases ran
              · rw [ite_eq_right hnone, ite_eq_right Bool.false_ne_true] at ran
                cases ran
                exact joined t src w pane _ (Panes.zoomTarget_window_mem hs) (Panes.zoomTarget_window_mem ht)
      · rw [ite_eq_right hmv,
          show ("move-pane" == "select-layout") = false from rfl,
          Bool.false_and, Bool.false_and, ite_eq_right Bool.false_ne_true] at ran
        cases hl : w.floating with
        | none => rw [hl] at ran; cases ran
        | some l =>
          rw [hl] at ran; dsimp only at ran
          rw [show ("move-pane" == "split-window") = false from rfl, ite_eq_right Bool.false_ne_true,
            show ("move-pane" == "resize-pane") = false from rfl, ite_eq_right Bool.false_ne_true] at ran
          by_cases hfl : (!Panes.has cmd 'M' && Panes.floatMoveFlags.any (Panes.has cmd)) = true
          · rw [ite_eq_left hfl] at ran
            cases ran
            apply Panes.withTarget_prop (P := DispositionGroups st) (.refl _)
            intro _
            exact DispositionGroups.of_sessions (Panes.moveFloating_sessions ..)
          · rw [ite_eq_right hfl,
              show ("move-pane" == "kill-pane") = false from rfl, ite_eq_right Bool.false_ne_true,
              show ("move-pane" == "rotate-window") = false from rfl, ite_eq_right Bool.false_ne_true,
              show ("move-pane" == "resize-window") = false from rfl, ite_eq_right Bool.false_ne_true,
              ite_eq_right Bool.false_ne_true,
              show ("move-pane" == "next-layout") = false from rfl, ite_eq_right Bool.false_ne_true,
              show ("move-pane" == "previous-layout") = false from rfl, ite_eq_right Bool.false_ne_true,
              show ("move-pane" == "select-pane" || "move-pane" == "last-pane") = false from rfl,
              ite_eq_right Bool.false_ne_true] at ran
            cases ran

theorem windowDisposition_joinOrMovePane_accepts {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (valid : Server.WellFormed full.state) (groups : GroupsOK full.state)
    (name : Sessions.entryName cmd = bytes "join-pane" ∨ Sessions.entryName cmd = bytes "move-pane")
    (ran : windowDispositionStep params full inv cmd = some raw) :
    @decide _ (decideDispositionPublication full.state raw.state) = true := by
  apply windowDispositionStep_accepts_of_core valid ran
  let st := full.state
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let dispose := some (windowSessionDispose g params.deferWindowSizes)
  let args := Panes.paneRunArgs g st inv cmd
  have before := live_nil valid groups
  have contract : DisposeContract dispose := windowSessionDispose_contract g params.deferWindowSizes
  have spelling : Panes.textOf (Sessions.entryName cmd) = "join-pane" ∨
      Panes.textOf (Sessions.entryName cmd) = "move-pane" := by
    rcases name with join | move
    · left; rw [join]; exact textOf_joinPane
    · right; rw [move]; exact textOf_movePane
  have paneName : Panes.textOf (Panes.entryName cmd) = "join-pane" ∨
      Panes.textOf (Panes.entryName cmd) = "move-pane" := by
    simpa only [panes_entryName_eq] using spelling
  have guard : dispositionInputGuard g st inv cmd = none := by
    rcases spelling with join | move <;> simp [dispositionInputGuard, *]
  intro floating step picked
  change runWindowDispositionCore g st inv cmd params.deferWindowSizes floating = some step at picked
  cases floating
  · let move := Panes.textOf (Sessions.entryName cmd) == "move-pane"
    have eq : Panes.paneTransition g st inv cmd (Panes.joinOrMoveGrouped move dispose) = step := by
      rcases spelling with join | moving <;>
        simpa [runWindowDispositionCore, guard, move, dispose, *] using picked
    rw [← eq]
    apply paneTransition_disposition_accepts valid (by
      rcases paneName with join | moving <;> simp [Panes.isZoomToggle, *])
    have guarded : args.1.guardGroupRenumber = true := paneRunArgs_guardGroupRenumber g st inv cmd
    exact joinOrMoveGrouped_disposition move before guarded dispose contract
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
      exact @decide_eq_true _ (decideDispositionPublication st _) ⟨wf,
        finishFloating_dispositionGroups _ (floatTransition_transfer_dispositionGroups before rfl contract paneName pickedBody)⟩

end Tmuxspec.Server.Exec
