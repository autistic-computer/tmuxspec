import Tmuxspec.Server.ExecDispositionPaneThm

namespace Tmuxspec.Server.Exec

open Groups Sessions
open Parse (bytes)

private theorem publishGroupedLink_frame {st : State} {dst : Session} {link : Winlink} {idx : Nat}
    (before : Live st) (member : dst ∈ st.sessions) :
    let out := (publishGroupedLink st dst link idx).1
    OtherGroupLinks st out dst.group ∧ SessionTreesRetained st.options out.options ∧
      ∃ updated ∈ out.sessions, updated.id = dst.id ∧ updated.group = dst.group := by
  let staged := prepareSlot st dst idx
  let inserted := insertLink staged.2.1 ⟨idx, link.window⟩
  let updated := if (linkAt dst idx).isSome then
    {inserted with linkAlerts := inserted.linkAlerts.filter (·.1 != idx)} else inserted
  have p := prepareSlot_spec (idx := idx) (StagedWF.of_open before.1 dst.id) member
  have group : staged.2.1.group = dst.group :=
    congrArg (fun val => val.2.1) (prepared_membership st dst idx)
  have uId : updated.id = dst.id := by unfold updated inserted insertLink; split <;> exact p.id
  have uGroup : updated.group = dst.group := by unfold updated inserted insertLink; split <;> exact group
  have out : (publishGroupedLink st dst link idx).1 = replaceSession staged.1 updated := by
    unfold publishGroupedLink
    change (match staged with
      | (state, dest, removed) =>
        let inserted := insertLink dest ⟨idx, link.window⟩
        let updated := if (linkAt dst idx).isSome then
          {inserted with linkAlerts := inserted.linkAlerts.filter (·.1 != idx)} else inserted
        (replaceSession state updated, removed)).1 = _
    dsimp only [updated, inserted]
  dsimp only
  rw [out]
  refine ⟨?_, prepareSlot_retains st dst idx, updated,
    replaceSession_member p.member (uId.trans p.id.symm), uId, uGroup⟩
  have tail : OtherGroupLinks staged.1 (replaceSession staged.1 updated) dst.group :=
    uGroup ▸ (OtherGroupLinks.replace (row := updated))
  apply OtherGroupLinks.trans _ tail
  intro a ha other
  have ne : a.id ≠ dst.id := by
    intro id
    rw [p.sessions] at ha
    rcases replaceSession_member_cases ha with rfl | ⟨_, different⟩
    · exact other group
    · exact different (id.trans p.id.symm)
  have hm := (p.other a ne).1 ha
  exact ⟨a, hm, rfl, rfl⟩

private theorem selectGroupedLink_groupsPreserved (st : State) (sid idx : Nat) (force detached : Bool) :
    Clients.GroupsPreserved st (selectGroupedLink st sid idx force detached).1 := by
  unfold selectGroupedLink
  split
  · exact Clients.GroupsPreserved.refl _
  · split
    · exact Clients.GroupsPreserved.refl _
    · cases found : sessionById st sid with
      | none => exact Clients.GroupsPreserved.refl _
      | some s => exact selectSlot_groupsPreserved (session_lookup found).1 idx

private theorem installMark_groupsPreserved (st : State) (mark : Option TrackedMark) :
    Clients.GroupsPreserved st (installMark st mark) := by
  cases mark with
  | none => exact Clients.GroupsPreserved.refl _
  | some m =>
    unfold installMark rememberMark
    dsimp only
    split
    · rename_i old found
      exact groupsPreserved_replaceSession ⟨old, (session_lookup found).1, rfl, rfl, rfl, rfl⟩
    · exact Clients.GroupsPreserved.refl _

private theorem attachGroupedLink_dispositionGroups {original st : State}
    {src dst owner : Session} {link : Winlink} {idx : Nat}
    (before : Live st) (member : dst ∈ st.sessions) (ownerMem : owner ∈ st.sessions) (hosted : link ∈ owner.links)
    (different : (linkAt dst idx).any (·.window == link.window) = false) (detached : Bool)
    (kept : OtherGroupLinks original st dst.group) :
    let after := (attachGroupedLink st src dst link idx detached).1
    Live after ∧ DispositionGroups original after ∧ SessionTreesRetained st.options after.options := by
  have wf := attachGroupedLink_live (src := src) before member ownerMem hosted different detached
  refine ⟨wf, ?_⟩
  have frame := publishGroupedLink_frame (link := link) (idx := idx) before member
  have live := publishGroupedLink_live (link := link) (idx := idx) before member ownerMem hosted different
  unfold attachGroupedLink
  cases pub : publishGroupedLink st dst link idx with
  | mk mid removed =>
    rw [pub] at frame live
    dsimp only at frame live ⊢
    obtain ⟨other, retained, updated, hUpdated, updatedId, updatedGroup⟩ := frame
    have loaded : sessionById mid updated.id = some updated :=
      Panes.find_member_key live.1.close.sessionIds hUpdated
    have syncedGroups := syncFrom_dispositionGroups (pin := none) live loaded (by simp)
      (updatedGroup.symm ▸ kept.trans other)
    have syncedOptions := syncFrom_retains mid dst.id none
    rw [updatedId] at syncedGroups
    cases synced : syncFrom mid dst.id with
    | mk copied events =>
      rw [synced] at syncedGroups syncedOptions
      dsimp only at syncedGroups syncedOptions ⊢
      let mark := (trackedMark copied).map (retargetMark ⟨src.id, link.index⟩ ⟨dst.id, idx⟩)
      let marked := installMark copied mark
      let force := (linkAt dst idx).isSome && dst.current == idx
      have marks := dispositionGroups_of_unchanged_links (installMark_groupsPreserved copied mark)
      have selected := dispositionGroups_of_unchanged_links (selectGroupedLink_groupsPreserved marked dst.id idx force detached)
      have selectOpts : (selectGroupedLink marked dst.id idx force detached).1.options = marked.options := by
        unfold selectGroupedLink
        split
        · rfl
        · split
          · rfl
          · cases sessionById marked dst.id with
            | none => rfl
            | some s => exact selectSlot_options marked s idx
      change DispositionGroups original (selectGroupedLink marked dst.id idx force detached).1 ∧
        SessionTreesRetained st.options (selectGroupedLink marked dst.id idx force detached).1.options
      cases sel : selectGroupedLink marked dst.id idx force detached with
      | mk final emitted =>
        rw [sel] at selected selectOpts
        change DispositionGroups original final ∧ SessionTreesRetained st.options final.options
        refine ⟨syncedGroups.trans (marks.trans selected), ?_⟩
        rw [selectOpts]
        change SessionTreesRetained st.options (installMark copied mark).options
        rw [installMark_options]
        exact retained.trans syncedOptions

private theorem detachRelocated_dispositionGroups {st : State} (before : Live st) (sid : Nat)
    (link : Winlink) (dispose : Option Dispose) (contract : DisposeContract dispose) :
    Outcomes (detachRelocatedLink st sid link true dispose)
      (fun out => Live out.1 ∧ DispositionGroups st out.1 ∧ SessionTreesRetained st.options out.1.options)
      DeferredOutside := by
  unfold detachRelocatedLink
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  cases source : sessionById st sid with
  | none => exact ⟨_, _, rfl⟩
  | some row =>
    dsimp only [require, bind, Except.bind]
    cases found : (linkAt row link.index).filter (·.window == link.window) with
    | none => exact ⟨_, _, rfl⟩
    | some l =>
      have atIndex := (Option.filter_eq_some_iff.mp found).1
      have kept := detachLink_dispositionGroups before (session_lookup source).1 (link_lookup atIndex).1
        (pin := none) (by simp) dispose contract
      have frames := detachLink_retains st row l none (dispose := dispose) (contract := contract)
      change Outcomes (detachLink st row l none dispose) _ _
      exact (outcomes_and kept frames).mono (fun _ good => ⟨good.1.1, good.1.2, good.2⟩) (fun _ err => err)

private structure DispositionLinkSlot (st : State) (src dst : Session) (cmd : Parse.Cmd)
    (out : State × Session × Option Nat × Winlink) : Prop extends GroupLinkSlot src out where
  dstId : out.2.1.id = dst.id
  dstGroup : out.2.1.group = dst.group
  options : out.1.options = st.options
  kept : OtherGroupLinks st out.1 dst.group
  branch : out.1 = st ∨
    ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ ∃ i, out.2.2.1 = some i ∧ linkAt out.2.1 i = none)

private theorem groupLinkSlot_disposition {st : State} {src dst : Session} {l : Winlink}
    (target : Find.FindState) (cmd : Parse.Cmd) (before : Live st)
    (hsrc : src ∈ st.sessions) (hdst : dst ∈ st.sessions) (hl : l ∈ src.links) :
    Outcomes (groupLinkSlot st src dst l target cmd) (DispositionLinkSlot st src dst cmd) (OrdinaryFailure st) := by
  have base := groupLinkSlot_outcomes target cmd before hsrc hdst hl
  unfold groupLinkSlot at base ⊢
  by_cases ab : (has cmd 'a' || has cmd 'b') = true
  · simp only [ab, ite_true] at base ⊢
    let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    change Outcomes (match shuffleLinks st dst anchor (has cmd 'b') with
      | some (state, shifted, i, key) =>
        pure (state, shifted, some i, if src.id == dst.id then {l with index := key l.index} else l)
      | _ => throw (failure st none)) _ _ at base ⊢
    cases shift : shuffleLinks st dst anchor (has cmd 'b') with
    | none => exact Or.inl ⟨_, _, rfl⟩
    | some chosen =>
      obtain ⟨state, updated, index, key⟩ := chosen
      rw [shift] at base
      dsimp only [Outcomes, pure, Except.pure] at base ⊢
      have pres := shuffleLinks_preserves before hdst shift
      have fields := shuffleLinks_roster_options before hdst shift
      exact ⟨base, fields.2.2.1, fields.2.2.2.1, fields.2.1, shuffleLinks_otherGroupLinks before hdst shift,
        Or.inr ⟨Bool.or_eq_true_iff.mp ab, index, rfl, pres.2.2.1⟩⟩
  · simp only [ab] at base ⊢
    exact ⟨base, rfl, rfl, rfl, .refl _ _, Or.inl rfl⟩

private theorem groupRelocationPlan_disposition (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (source : Find.FindState) (before : Live st)
    (resolved : resolve g st inv (flag cmd 's') .window = .ok source)
    (noShuffleSame : ¬ ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ TargetsSameGroup g st inv cmd))
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    Outcomes (groupRelocationPlan g st inv cmd source true dispose)
      (fun a => Live a.1 ∧ DispositionGroups st a.1 ∧ SessionTreesRetained st.options a.1.options ∧
        ∃ src, source.session.bind (sessionById st) = some src ∧ a.2.1 = src.id)
      (fun e => (Live e.state ∧ DispositionGroups st e.state) ∨ DeferredOutside e) := by
  have ord (e : Step) (h : OrdinaryFailure st e) :
      (Live e.state ∧ DispositionGroups st e.state) ∨ DeferredOutside e := by
    rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inl ⟨before, .refl _⟩
  unfold groupRelocationPlan
  refine ((resolvedSession_outcomes st source).mono (fun _ h => h) ord).bind_eq fun src srcEq hs => ?_
  have srcBind : source.session.bind (sessionById st) = some src := by
    unfold resolvedSession at srcEq
    cases h : source.session.bind (sessionById st) with
    | none => simp [h, require] at srcEq
    | some x => simp [h, require] at srcEq; exact srcEq ▸ rfl
  refine ((resolvedLink_outcomes st src source).mono (fun _ h => h) ord).bind fun l hl => ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .window {windowIndex := true}).mono
    (fun _ h => h) ord).bind_eq fun target tgtEq _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) ord).bind_eq fun dst dstEq hd => ?_
  have dstBind : target.session.bind (sessionById st) = some dst := by
    unfold resolvedSession at dstEq
    cases h : target.session.bind (sessionById st) with
    | none => simp [h, require] at dstEq
    | some x => simp [h, require] at dstEq; exact dstEq ▸ rfl
  refine ((groupLinkSlot_disposition target cmd before hs hd hl).mono (fun _ h => h) ord).bind
    fun ⟨state, dst', idx, link⟩ good => ?_
  dsimp only
  have sgEq : sameGroup src dst' = sameGroup src dst := by unfold sameGroup; rw [good.dstId, good.dstGroup]
  have baseCase (same : state = st) : Live state ∧ DispositionGroups st state := same.symm ▸ ⟨before, .refl _⟩
  by_cases grouped : sameGroup src dst' = true
  · simp only [grouped, ite_true]
    rcases good.branch with same | ⟨ab, _⟩
    · exact Or.inl (baseCase same)
    · exact (noShuffleSame ⟨ab, source, src, target, dst, resolved, srcBind, tgtEq, dstBind, sgEq.symm.trans grouped⟩).elim
  · simp only [grouped, Bool.false_eq_true, ite_false]
    cases slot : idx.orElse (fun () => vacancy dst' (baseIndex g state dst') true) with
    | none =>
      rcases good.branch with same | ⟨_, i, chosen, _⟩
      · exact Or.inl (baseCase same)
      · dsimp only at chosen; rw [chosen] at slot; cases slot
    | some i =>
      dsimp only
      have onError (occupied : (linkAt dst' i).isSome = true) : Live state ∧ DispositionGroups st state := by
        rcases good.branch with same | ⟨_, j, chosen, vacant⟩
        · exact baseCase same
        · dsimp only at chosen vacant
          rw [chosen] at slot
          cases slot
          simp [vacant] at occupied
      by_cases equal : (linkAt dst' i).any (·.window == link.window) = true
      · simp only [equal, ite_true]
        apply Or.inl (onError ?_)
        cases hit : linkAt dst' i with
        | none => simp [hit] at equal
        | some _ => rfl
      · simp only [equal, Bool.false_eq_true, ite_false]
        by_cases blocked : ((linkAt dst' i).isSome && !has cmd 'k') = true
        · simp only [blocked, ite_true]
          exact Or.inl (onError (Bool.and_eq_true_iff.mp blocked).1)
        · simp only [blocked, Bool.false_eq_true, ite_false]
          obtain ⟨owner, ownerMem, _, hosted⟩ := good.source
          have attached := attachGroupedLink_dispositionGroups (src := src) good.live good.destination ownerMem hosted
            (Bool.eq_false_iff.mpr equal) (has cmd 'd') (good.dstGroup.symm ▸ good.kept)
          cases attachedEq : attachGroupedLink state src dst' link i (has cmd 'd') with
          | mk after events =>
            rw [attachedEq] at attached
            dsimp only at attached ⊢
            have retained : SessionTreesRetained st.options after.options := by
              have options : state.options = st.options := good.options
              rw [← options]
              exact attached.2.2
            refine ((detachRelocated_dispositionGroups attached.1 src.id link dispose contract).mono
              (fun _ h => h) (fun _ h => Or.inr h)).bind fun ⟨final, _⟩ done => ?_
            exact ⟨done.1, attached.2.1.trans done.2.1, retained.trans done.2.2, src, srcBind, rfl⟩

private theorem relocateGroupedWindow_move_disposition {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} (before : Live st)
    (noRenumber : has cmd 'r' = false)
    (guard : ¬ RelocationInputException g st inv cmd true)
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    let raw := relocateGroupedWindow g st inv cmd true (dispose := dispose)
    Live raw.state ∧ DispositionGroups st raw.state := by
  have guards : ¬ (((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ TargetsSameGroup g st inv cmd) ∨
      (has cmd 's' = false ∧ SrcRenumberOn g st inv cmd)) := by
    simpa [RelocationInputException, noRenumber] using guard
  unfold relocateGroupedWindow
  have run {body : CommandM Step}
      (bodyGood : Outcomes body (fun raw => Live raw.state ∧ DispositionGroups st raw.state)
         (fun e => (Live e.state ∧ DispositionGroups st e.state) ∨ DeferredOutside e)) :
      Live (atomicOutside st (finish body)).state ∧ DispositionGroups st (atomicOutside st (finish body)).state := by
    cases body with
    | ok step =>
      unfold finish atomicOutside
      split
      · exact ⟨before, .refl _⟩
      · exact bodyGood
    | error step =>
      rcases bodyGood with kept | ⟨_, _, rfl⟩
      · unfold finish atomicOutside
        split
        · exact ⟨before, .refl _⟩
        · exact kept
      · exact ⟨before, .refl _⟩
  have inner := run (body := do
      let source ← resolve g st inv (flag cmd 's') .window
      if true && has cmd 'r' then
        let target ← resolve g st inv (flag cmd 't') .session {quiet := true}
        let dst ← resolvedSession st target
        return ok (renumberOne g st dst)
      let (state, sid, events) ← groupRelocationPlan g st inv cmd source true dispose
      let state := if has cmd 's' then state else renumberLocalIf g state sid
      return groupStep state events) (by
    refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ ordinary => ?_)).bind_eq
      fun source resolved _ => ?_
    · rcases ordinary with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inl ⟨before, .refl _⟩
    · simp only [noRenumber, Bool.and_false, Bool.false_eq_true, ite_false]
      refine (groupRelocationPlan_disposition g st inv cmd source before resolved (fun bad => guards (Or.inl bad))
        dispose contract).bind fun ⟨state, sid, events⟩ good => ?_
      obtain ⟨live, groups, retained, src, found, identity⟩ := good
      cases explicit : has cmd 's' with
      | true =>
        simp only [ite_true]
        exact ⟨live, groups⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have off : optionNumber g st (.session src.id) "renumber-windows" = 0 :=
          Classical.byContradiction fun on => guards (Or.inr ⟨explicit, source, src, resolved, found, on⟩)
        dsimp only at identity
        have unchanged : renumberLocalIf g state sid = state :=
          renumberLocalIf_off live retained (identity.symm ▸ off)
        change Live (renumberLocalIf g state sid) ∧ DispositionGroups st (renumberLocalIf g state sid)
        rw [unchanged]
        exact ⟨live, groups⟩)
  exact ⟨recalculateSizes_live inner.1, inner.2.trans (.of_sessions (recalculateSizes_sessions g _))⟩

theorem windowDisposition_moveWindow_accepts {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (valid : Server.WellFormed full.state) (groups : GroupsOK full.state)
    (name : entryName cmd = bytes "move-window")
    (ran : windowDispositionStep params full inv cmd = some raw) :
    @decide _ (decideDispositionPublication full.state raw.state) = true := by
  apply windowDispositionStep_accepts_of_core valid ran
  let st := full.state
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let dispose := some (windowSessionDispose g params.deferWindowSizes)
  have contract : DisposeContract dispose := windowSessionDispose_contract g params.deferWindowSizes
  have spelling : Panes.textOf (entryName cmd) = "move-window" := by rw [name]; decide +kernel
  intro floating step picked
  change runWindowDispositionCore g st inv cmd params.deferWindowSizes floating = some step at picked
  cases guard : dispositionInputGuard g st inv cmd with
  | some reason =>
    have eq : Sessions.outside st reason = step := by simpa [runWindowDispositionCore, guard] using picked
    rw [← eq]
    exact @decide_eq_true _ (decideDispositionPublication st st) ⟨valid, .refl _⟩
  | none =>
    cases floating
    · have safe := dispositionInputGuard_move guard spelling
      have clear : dispositionMoveWindowUnsafe g st inv cmd = false := by
        cases bad : dispositionMoveWindowUnsafe g st inv cmd
        · rfl
        · simp [dispositionInputGuard, spelling, bad] at guard
      have noRenumber := (Bool.or_eq_false_iff.mp clear).1
      let moved := relocateGroupedWindow g st inv cmd true (dispose := dispose)
      have kept := relocateGroupedWindow_move_disposition (live_nil valid groups) noRenumber safe dispose contract
      have eq : commandBoundary st cmd moved = step := by
        simpa [runWindowDispositionCore, guard, spelling, moved, dispose] using picked
      rw [← eq]
      apply @decide_eq_true _ (decideDispositionPublication st _)
      unfold commandBoundary
      split
      · exact ⟨valid, .refl _⟩
      · split
        · exact ⟨kept.1.1.close, kept.2⟩
        · exact ⟨valid, .refl _⟩
      · exact ⟨kept.1.1.close, kept.2⟩
    · cases safe : floatingUnsafeReason g st inv cmd with
      | some reason =>
        have eq : Sessions.outside st reason = step := by
          simpa [runWindowDispositionCore, guard, safe, dispose] using picked
        rw [← eq]
        exact @decide_eq_true _ (decideDispositionPublication st st) ⟨valid, .refl _⟩
      | none =>
        have paneName : Panes.textOf (Panes.entryName cmd) = "move-window" := by
          simpa only [panes_entryName_eq] using spelling
        simp [runWindowDispositionCore, guard, safe, Panes.runFloatingUnchecked,
          Panes.floatTransition, paneName] at picked

end Tmuxspec.Server.Exec
