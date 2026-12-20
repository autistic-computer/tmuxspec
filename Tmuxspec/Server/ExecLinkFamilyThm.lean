import Tmuxspec.Server.ExecExeThm
import Tmuxspec.Server.ExecByteThm
import Tmuxspec.Server.ExecRejectionThm
import Tmuxspec.Server.GroupsRunThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open Sessions

private theorem recalculateSizes_keeps_status (g : Given) (step : Step) :
    (recalculateSizes g step).status = step.status := by
  have status (ids : List Nat) (start : Step) :
      (ids.foldl (recalculateWindow g) start).status = start.status := by
    induction ids generalizing start with
    | nil => rfl
    | cons id rest ih => exact (ih _).trans (recalculateWindow_status g start id)
  unfold recalculateSizes
  split
  · exact status _ _
  · rfl

private theorem errorWF_recalculateSizes (g : Given) (step : Step)
    (valid : step.status = .error → Server.WellFormed step.state)
    (error : (recalculateSizes g step).status = .error) :
    Server.WellFormed (recalculateSizes g step).state := by
  have status := (recalculateSizes_keeps_status g step).symm.trans error
  unfold recalculateSizes
  split
  · rename_i enabled
    have ok : step.status = .ok := beq_iff_eq.mp (Bool.and_eq_true_iff.mp enabled).2
    rw [ok] at status
    contradiction
  · exact valid status

private theorem errorWF_atomic {st : State} {step : Step}
    (valid : step.status = .error → Server.WellFormed step.state)
    (error : (atomicOutside st step).status = .error) :
    Server.WellFormed (atomicOutside st step).state := by
  cases status : step.status with
  | outside reason => simp [atomicOutside, status] at error
  | ok => simp [atomicOutside, status] at error
  | error => simpa [atomicOutside, status] using valid status

private theorem finish_errorWF {st : State} {run : CommandM Step}
    (kept : Outcomes run (fun step => step.status ≠ .error)
      (fun failed => Server.WellFormed (atomicOutside st failed).state))
    (error : (atomicOutside st (finish run)).status = .error) :
    Server.WellFormed (atomicOutside st (finish run)).state := by
  cases run with
  | error => exact kept
  | ok step =>
    apply errorWF_atomic _ error
    intro status
    exact (kept status).elim

private theorem ordinary_atomic_wf {st : State} {failed : Step}
    (valid : Server.WellFormed st) (ordinary : OrdinaryFailure st failed) :
    Server.WellFormed (atomicOutside st failed).state :=
  (ordinary_atomic (cmd := default) valid ordinary).1

private theorem linkWindow_error_wellFormed (g : Given) {st : State} (inv : Invocation)
    (cmd : Parse.Cmd) (valid : Server.WellFormed st) (error : (linkWindow g st inv cmd).status = .error) :
    Server.WellFormed (linkWindow g st inv cmd).state := by
  unfold linkWindow relocate
  apply errorWF_recalculateSizes g _ _ error
  unfold relocateRaw
  apply finish_errorWF
  refine ((resolve_outcomes g st inv (flag cmd 's') .window).mono (fun _ h => h)
    (fun _ h => ordinary_atomic_wf valid h)).bind fun source _ => ?_
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  refine ((resolvedSession_outcomes st source).mono (fun _ h => h)
    (fun _ h => ordinary_atomic_wf valid h)).bind fun src memSrc => ?_
  refine ((resolvedLink_outcomes st src source).mono (fun _ h => h)
    (fun _ h => ordinary_atomic_wf valid h)).bind fun link memLink => ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true }).mono (fun _ h => h)
    (fun _ h => ordinary_atomic_wf valid h)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h)
    (fun _ h => ordinary_atomic_wf valid h)).bind fun dst memDst => ?_
  change Outcomes (relocateWithSlot g st cmd false src dst link target) _ _
  rw [relocateWithSlot_eq]
  exact ((relocationBody_outcomes g cmd false target valid memSrc memDst memLink).mono
    (fun _ h => h) (fun _ h => h.1)).bind fun ⟨_, _⟩ _ => by
      intro status
      cases status

private theorem linkGroupedWindow_error_wellFormed (g : Given) {st : State} (inv : Invocation)
    (cmd : Parse.Cmd) (valid : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (error : (relocateGroupedWindow g st inv cmd false).status = .error) :
    Server.WellFormed (relocateGroupedWindow g st inv cmd false).state := by
  unfold relocateGroupedWindow
  apply errorWF_recalculateSizes g _ _ error
  apply finish_errorWF
  refine ((resolve_outcomes g st inv (flag cmd 's') .window).mono (fun _ h => h)
    (fun _ h => ordinary_atomic_wf valid h)).bind fun source _ => ?_
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  refine ((Groups.groupRelocationPlan_live g st inv cmd source false (Groups.live_nil valid groups)).mono
    (fun _ h => h) (fun _ h => ?_)).bind fun ⟨_, _, _⟩ _ => ?_
  · rcases h with live | ⟨_, _, rfl⟩
    · unfold atomicOutside
      split
      · exact valid
      · exact live.1.close
    · exact valid
  · intro status
    cases status

theorem familyStepChecked_linkWindow_error_wellFormed {params : Params} {full : Full}
    {inv : Invocation} {cmd : Parse.Cmd} {step : Step}
    (before : FullInvariant full) (name : entryName cmd = bytes "link-window")
    (ran : familyStepChecked params full inv cmd = some (.ok step)) (error : step.status = .error) :
    Server.WellFormed step.state := by
  let st := full.state
  let g := givenForCommand params full inv cmd
  have selectedCommand : command (entryName cmd) = some linkWindow := by
    rw [name]
    simp [command, bytes_beq]
  change (runWithGroupsChecked g st inv cmd).orElse _ = some (.ok step) at ran
  cases grouped : st.sessions.any (·.group.isSome) with
  | false =>
    have selected : groupCommand (entryName cmd) g st inv cmd = none := by
      simp [groupCommand, name, grouped, bytes_beq]
    simp only [runWithGroupsChecked, selected, selectedCommand, Option.map_some, Option.orElse_some,
      checkStep] at ran
    split at ran
    · have eq := Except.ok.inj (Option.some.inj ran)
      subst step
      let raw := linkWindow g st inv cmd
      change Server.WellFormed (commandBoundary st cmd raw).state
      change (commandBoundary st cmd raw).status = .error at error
      cases status : raw.status with
      | outside reason => simp [commandBoundary, status] at error
      | ok => simp [commandBoundary, status] at error
      | error =>
        unfold commandBoundary
        simp only [status]
        split
        · exact linkWindow_error_wellFormed g inv cmd before.1.server status
        · exact before.1.server
    · cases ran
  | true =>
    have selected : groupCommand (entryName cmd) g st inv cmd =
        some (relocateGroupedWindow g st inv cmd false) := by
      simp [groupCommand, name, grouped, bytes_beq]
    simp only [runWithGroupsChecked, selected, Option.orElse_some, checkGroupedStep] at ran
    split at ran
    · cases ran
    · have eq := Except.ok.inj (Option.some.inj ran)
      subst step
      exact errorWF_atomic (linkGroupedWindow_error_wellFormed g inv cmd before.1.server before.2.1) error

private theorem renumberHistory_eq (s : Session) (links : List Winlink) :
    (s.lastWindows.filterMap fun idx => do
      let old ← linkAt s idx
      let link ← links.find? (·.window == old.window)
      return link.index) =
    (WindowHistory s).filterMap (fun wid => (links.find? (·.window == wid)).map Winlink.index) := by
  rw [WindowHistory, List.filterMap_filterMap]
  congr 1
  funext idx
  cases old : linkAt s idx with
  | none => rfl
  | some l =>
    cases hit : links.find? (·.window == l.window) <;>
      simp [bind, Option.bind, Option.map, hit, pure]

private theorem renumberCollision_duplicate {g : Given} {st : State} {s : Session}
    (found : sessionById st s.id = some s) (collision : renumberCollision g st s = true) :
    ∃ t, sessionById (renumber g st s) s.id = some t ∧ ¬ t.lastWindows.Nodup := by
  obtain ⟨fits, repeats⟩ := Bool.and_eq_true_iff.mp collision
  have enough : s.links.length ≤ maxIndex - baseIndex g st s + 1 := of_decide_eq_true fits
  have repeated : ¬ (WindowHistory s).Nodup := by simpa using repeats
  let base := baseIndex g st s
  let links := newLinkIndices s.links base
  let key := fun idx =>
    ((s.links.zip links).find? fun (old, _) => old.index == idx).map (·.2.index) |>.getD idx
  let lookup := fun wid => (links.find? (·.window == wid)).map Winlink.index
  let t := rebuildIndex s links (key s.current) ((WindowHistory s).filterMap lookup)
  have total : ∀ wid ∈ WindowHistory s, ∃ idx, lookup wid = some idx := by
    intro wid hw
    obtain ⟨i, _, matchWindow⟩ := List.mem_filterMap.mp hw
    obtain ⟨l, hit, eq⟩ := Option.map_eq_some_iff.mp matchWindow
    have hl := (link_lookup hit).1
    have inZip : l ∈ (s.links.zipIdx base).map Prod.fst := by
      simpa only [List.zipIdx_map_fst] using hl
    obtain ⟨⟨q, idx⟩, hq, same⟩ := List.mem_map.mp inZip
    change q = l at same
    subst q
    have indexed : (⟨idx, l.window⟩ : Winlink) ∈ links :=
      List.mem_map.mpr ⟨(l, idx), hq, rfl⟩
    obtain ⟨r, hr⟩ := find_key_exists (key := Winlink.window) ⟨_, indexed, eq⟩
    exact ⟨r.index, by simp [lookup, hr]⟩
  have reflects (xs : List Nat) (defined : ∀ x ∈ xs, ∃ y, lookup x = some y)
      (distinct : (xs.filterMap lookup).Nodup) : xs.Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      obtain ⟨y, hy⟩ := defined x List.mem_cons_self
      rw [List.filterMap_cons_some hy, List.nodup_cons] at distinct
      exact List.nodup_cons.mpr
        ⟨fun hm => distinct.1 (List.mem_filterMap.mpr ⟨x, hm, hy⟩),
          ih (fun v hv => defined v (List.mem_cons_of_mem x hv)) distinct.2⟩
  refine ⟨t, ?_, fun distinct => repeated (reflects _ total distinct)⟩
  unfold renumber
  rw [ite_eq_right (Nat.not_lt_of_ge enough)]
  change sessionById (replaceSession _ (rebuildIndex s links (key s.current) _)) s.id = some t
  rw [renumberHistory_eq, sessionById_replaceSession]
  change (sessionById st s.id).map (fun old => if s.id == s.id then t else old) = some t
  simp only [found, beq_self_eq_true, Option.map_some, ite_true]

private theorem renumberOne_collision_duplicate {g : Given} {st : State} {s : Session}
    (found : sessionById st s.id = some s) (collision : renumberCollision g st s = true) :
    ∃ t ∈ (Groups.renumberOne g st s).sessions, ¬ t.lastWindows.Nodup := by
  obtain ⟨t, lookup, duplicate⟩ := renumberCollision_duplicate found collision
  have fits : s.links.length ≤ maxIndex - baseIndex g st s + 1 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp collision).1
  unfold Groups.renumberOne
  simp only [Nat.not_lt_of_ge fits, ite_false, lookup]
  exact ⟨_, replaceSession_member (session_lookup lookup).1 rfl, duplicate⟩

private theorem renumberIf_collision_duplicate {g : Given} {st : State} {sid : Nat}
    (grouped : Bool) (hit : renumberIfCollision g st sid = true) :
    ∃ s ∈ (if grouped then Groups.renumberLocalIf g st sid else renumberIf g st sid).sessions,
      ¬ s.lastWindows.Nodup := by
  cases found : sessionById st sid with
  | none => simp [renumberIfCollision, found] at hit
  | some s =>
    have hit' : (optionNumber g st (.session sid) "renumber-windows" != 0 &&
        renumberCollision g st s) = true := by simpa [renumberIfCollision, found] using hit
    obtain ⟨active, collision⟩ := Bool.and_eq_true_iff.mp hit'
    have lookup : sessionById st s.id = some s := (session_lookup found).2.symm ▸ found
    cases grouped
    · simp only [Bool.false_eq_true, ite_false, renumberIf, found, active, ite_true]
      obtain ⟨t, ht, duplicate⟩ := renumberCollision_duplicate lookup collision
      exact ⟨t, (session_lookup ht).1, duplicate⟩
    · simpa only [ite_true, Groups.renumberLocalIf, found, active] using
        renumberOne_collision_duplicate lookup collision

private def DuplicateHistoryStep (step : Step) : Prop :=
  step.status = .ok ∧ ∃ s ∈ step.state.sessions, ¬ s.lastWindows.Nodup

private theorem DuplicateHistoryStep.resize {g : Given} {step : Step}
    (duplicate : DuplicateHistoryStep step) : DuplicateHistoryStep (recalculateSizes g step) :=
  ⟨(recalculateSizes_keeps_status g step).trans duplicate.1,
    (Groups.recalculateSizes_sessions g step).symm ▸ duplicate.2⟩

private theorem DuplicateHistoryStep.fault {step : Step} (duplicate : DuplicateHistoryStep step) :
    boundaryFault step = true := by
  obtain ⟨s, member, repeated⟩ := duplicate.2
  have hit : step.state.sessions.any (fun s => !decide s.lastWindows.Nodup) = true :=
    List.any_eq_true.mpr ⟨s, member, by simp [repeated]⟩
  simp [boundaryFault, hit]

private theorem DuplicateHistoryStep.invalid {step : Step} (duplicate : DuplicateHistoryStep step) :
    ¬ Server.WellFormed step.state := by
  intro valid
  obtain ⟨s, member, repeated⟩ := duplicate.2
  exact repeated (valid.sessionsValid s member).lastWindows.1

private theorem plainLinkWindow_duplicate (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (hit : implicitRelocationCollision g st inv cmd false = true) :
    DuplicateHistoryStep (linkWindow g st inv cmd) := by
  unfold implicitRelocationCollision at hit
  simp only [Bool.false_and, Bool.or_false] at hit
  by_cases explicit : has cmd 's' = true
  · simp [explicit, pure, Except.pure, Except.toOption] at hit
  · simp only [explicit, ite_false] at hit
    unfold linkWindow relocate
    apply DuplicateHistoryStep.resize
    unfold relocateRaw
    cases srcTarget : resolve g st inv (flag cmd 's') .window with
    | error e => simp [srcTarget, bind, Except.bind, Except.toOption] at hit
    | ok source =>
      simp only [srcTarget, bind, Except.bind] at hit ⊢
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      cases srcFound : resolvedSession st source with
      | error e => simp [srcFound, Except.toOption] at hit
      | ok src =>
        simp only [srcFound] at hit ⊢
        cases linkFound : resolvedLink st src source with
        | error e => simp [linkFound, Except.toOption] at hit
        | ok link =>
          simp only [linkFound] at hit ⊢
          cases dstTarget : resolve g st inv (flag cmd 't') .window { windowIndex := true } with
          | error e => simp [dstTarget, Except.toOption] at hit
          | ok target =>
            simp only [dstTarget] at hit ⊢
            cases dstFound : resolvedSession st target with
            | error e => simp [dstFound, Except.toOption] at hit
            | ok dst =>
              simp only [dstFound] at hit ⊢
              change DuplicateHistoryStep (atomicOutside st (finish
                (relocateWithSlot g st cmd false src dst link target)))
              rw [relocateWithSlot_eq]
              cases linked : relocationBody g st cmd false src dst link target with
              | error e => simp [linked, Except.toOption] at hit
              | ok result =>
                obtain ⟨state, events⟩ := result
                simp only [linked, pure, Except.pure, Except.toOption, Option.getD_some] at hit
                simp only [linked, bind, Except.bind, explicit, ite_false, pure, Except.pure, finish]
                refine ⟨rfl, ?_⟩
                exact renumberIf_collision_duplicate false hit

private def groupedLinkWindowRenumberCollision (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) : Bool :=
  if has cmd 's' then false
  else ((resolve g st inv (flag cmd 's') .window).toOption.bind fun source =>
    (groupRelocationPlan g st inv cmd source false).toOption).any fun (state, sid, _) =>
      renumberIfCollision g state sid

def linkWindowRenumberCollision (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) : Bool :=
  if st.sessions.any (·.group.isSome) then groupedLinkWindowRenumberCollision g st inv cmd
  else implicitRelocationCollisionInput g st inv cmd false

private theorem groupedLinkWindow_outcomes (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (valid : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    let raw := relocateGroupedWindow g st inv cmd false
    if groupedLinkWindowRenumberCollision g st inv cmd then DuplicateHistoryStep raw
    else Server.WellFormed raw.state := by
  have atomic {step : Step} (wellFormed : Server.WellFormed step.state) :
      Server.WellFormed (atomicOutside st step).state := by
    unfold atomicOutside
    split <;> first | exact wellFormed | exact valid
  unfold groupedLinkWindowRenumberCollision relocateGroupedWindow
  dsimp only
  cases resolved : resolve g st inv (flag cmd 's') .window with
  | error e =>
    have ord := resolve_outcomes g st inv (flag cmd 's') .window
    rw [resolved] at ord
    simp only [resolved, bind, Except.bind, Except.toOption, Option.bind_none, Option.any_none,
      ite_self, Bool.false_eq_true, ite_false, finish]
    exact (recalculateSizes_effect g _ (atomic (Groups.ordinary_live (Groups.live_nil valid groups) ord).1.close)).2
  | ok source =>
    have plan := Groups.groupRelocationPlan_live g st inv cmd source false (Groups.live_nil valid groups)
    simp only [resolved, bind, Except.bind, Bool.false_and, Bool.false_eq_true, ite_false,
      Except.toOption, Option.bind_some]
    cases attached : groupRelocationPlan g st inv cmd source false with
    | error e =>
      rw [attached] at plan
      simp only [attached, Except.toOption, Option.any_none, ite_self, Bool.false_eq_true,
        ite_false, finish]
      apply (recalculateSizes_effect g _ ?_).2
      rcases plan with live | ⟨_, _, rfl⟩
      · exact atomic live.1.close
      · exact valid
    | ok result =>
      obtain ⟨state, sid, events⟩ := result
      rw [attached] at plan
      simp only [attached, Except.toOption, Option.any_some]
      by_cases explicit : has cmd 's' = true
      · simp only [explicit, ite_true, Bool.false_eq_true, ite_false, pure, Except.pure, finish]
        exact (recalculateSizes_effect g _ plan.1.close).2
      · simp only [explicit, ite_false, pure, Except.pure, finish]
        cases collision : renumberIfCollision g state sid with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact (recalculateSizes_effect g _ (Groups.renumberLocalIf_live plan collision).1.close).2
        | true =>
          exact DuplicateHistoryStep.resize ⟨rfl, renumberIf_collision_duplicate true collision⟩

private theorem plainRenumberInputFault {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {tag : InvariantCheck} {run : Executor} {collision : Bool}
    (restriction : familyRestriction inv cmd = none) (readOnly : isFamilyReadOnly cmd = false)
    (ungrouped : groupCommand (entryName cmd) (givenForCommand params full inv cmd) full.state inv cmd = none)
    (command : Sessions.command (entryName cmd) = some run)
    (safe : collision = false → Preserved full.state cmd
      (run (givenForCommand params full inv cmd) full.state inv cmd))
    (unsafeHistory : collision = true → DuplicateHistoryStep
      (run (givenForCommand params full inv cmd) full.state inv cmd)) :
    FamilyInputFault params full inv cmd tag ↔ collision = true ∧ tag = .family := by
  unfold FamilyInputFault
  simp only [restriction, true_and, ungrouped, command]
  cases collision with
  | false =>
    have valid := safe rfl
    simp [valid.2, wellFormed_no_fault valid.1, valid.1]
  | true =>
    have duplicate := unsafeHistory rfl
    have boundary : commandBoundary full.state cmd
        (run (givenForCommand params full inv cmd) full.state inv cmd) =
        run (givenForCommand params full inv cmd) full.state inv cmd := by
      simp only [commandBoundary, duplicate.1]
    simp [boundary, duplicate.fault, duplicate.invalid, duplicate.1, FamilyPublicationFault, readOnly]

private theorem groupedRenumberInputFault {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {tag : InvariantCheck} {raw : Step} {collision : Bool}
    (restriction : familyRestriction inv cmd = none)
    (grouped : groupCommand (entryName cmd) (givenForCommand params full inv cmd) full.state inv cmd = some raw)
    (before : Server.WellFormed full.state)
    (safe : collision = false → Server.WellFormed raw.state)
    (unsafeHistory : collision = true → DuplicateHistoryStep raw) :
    FamilyInputFault params full inv cmd tag ↔ collision = true ∧ tag = .groupedSession := by
  unfold FamilyInputFault
  simp only [restriction, true_and, grouped]
  cases collision with
  | false =>
    have valid := safe rfl
    have atomic : Server.WellFormed (atomicOutside full.state raw).state := by
      unfold atomicOutside
      split <;> first | exact valid | exact before
    simp [wellFormed_no_fault valid, atomic, FamilyPublicationFault]
  | true => simp [(unsafeHistory rfl).fault]

theorem runFamily_linkWindow_rejected_iff_renumberCollision {params : Params} {full : Full}
    {inv : Invocation} {cmd : Parse.Cmd} {tag : InvariantCheck}
    (before : FullInvariant full) (name : entryName cmd = bytes "link-window") :
    runFamily params full inv cmd = .rejected tag ↔
      linkWindowRenumberCollision (givenForCommand params full inv cmd) full.state inv cmd = true ∧
      tag = (if full.state.sessions.any (·.group.isSome) then .groupedSession else .family) := by
  rw [runFamily_rejected_iff_input_fault]
  let st := full.state
  let g := givenForCommand params full inv cmd
  have restriction : familyRestriction inv cmd = none := by simp [familyRestriction, name, bytes_beq]
  cases route : st.sessions.any (·.group.isSome) with
  | false =>
    have readOnly : isFamilyReadOnly cmd = false := by
      unfold isFamilyReadOnly
      rw [name]
      simp only [show (bytes "link-window" == bytes "select-pane") = false by decide +kernel,
        Bool.false_and, Bool.or_false] <;> decide +kernel
    have ungrouped : groupCommand (entryName cmd) g st inv cmd = none := by
      simp [groupCommand, name, route, bytes_beq]
    have selected : command (entryName cmd) = some linkWindow := by simp [command, name, bytes_beq]
    simp only [linkWindowRenumberCollision, show full.state.sessions.any (·.group.isSome) = false from route,
      Bool.false_eq_true, ite_false, ← implicitRelocationCollision_eq_input]
    exact plainRenumberInputFault restriction readOnly ungrouped selected
      (relocation_implicit_preserved g st inv cmd false before.1.server rfl)
      (plainLinkWindow_duplicate g st inv cmd)
  | true =>
    have grouped : groupCommand (entryName cmd) g st inv cmd =
        some (relocateGroupedWindow g st inv cmd false) := by
      simp [groupCommand, name, route, bytes_beq]
    simp only [linkWindowRenumberCollision, show full.state.sessions.any (·.group.isSome) = true from route,
      ite_true]
    have result := groupedLinkWindow_outcomes g st inv cmd before.1.server before.2.1
    exact groupedRenumberInputFault (collision := groupedLinkWindowRenumberCollision g st inv cmd)
      restriction grouped before.1.server
      (fun hit => by simpa only [hit, Bool.false_eq_true, ite_false] using result)
      (fun hit => by simpa only [hit, ite_true] using result)

private theorem explicitMoveWindow_outcomes (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (grouped : Bool) (explicit : has cmd 'r' = true)
    (valid : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    let raw := if grouped then relocateGroupedWindow g st inv cmd true else moveWindow g st inv cmd
    if explicitRenumberCollision g st inv cmd then DuplicateHistoryStep raw else Preserved st cmd raw := by
  let reindex := fun dst => if grouped then Groups.renumberOne g st dst else renumber g st dst
  have body : (if grouped then relocateGroupedWindow g st inv cmd true else moveWindow g st inv cmd) =
      recalculateSizes g (atomicOutside st (finish (do
        let _ ← resolve g st inv (flag cmd 's') .window
        let target ← resolve g st inv (flag cmd 't') .session { quiet := true }
        let dst ← resolvedSession st target
        return ok (reindex dst)))) := by
    cases grouped <;> simp only [reindex, Bool.false_eq_true, ite_false, ite_true, moveWindow,
      relocate, relocateRaw, relocateGroupedWindow, Bool.true_and, explicit]
  have failed {step : Step} (ordinary : OrdinaryFailure st step) :
      Preserved st cmd (recalculateSizes g (atomicOutside st step)) :=
    recalculateSizes_preserved (ordinary_atomic valid ordinary)
  dsimp only
  rw [body]
  unfold explicitRenumberCollision
  simp only [explicit, Bool.not_true, Bool.false_eq_true, ite_false]
  cases src : resolve g st inv (flag cmd 's') .window with
  | error e =>
    have result := resolve_outcomes g st inv (flag cmd 's') .window
    rw [src] at result
    simpa only [src, bind, Except.bind, Except.toOption, Option.getD_none, Bool.false_eq_true,
      ite_false, finish] using failed result
  | ok source =>
    simp only [src, bind, Except.bind]
    cases dst : resolve g st inv (flag cmd 't') .session { quiet := true } with
    | error e =>
      have result := resolve_outcomes g st inv (flag cmd 't') .session { quiet := true }
      rw [dst] at result
      simpa only [dst, Except.toOption, Option.getD_none, Bool.false_eq_true, ite_false, finish] using failed result
    | ok target =>
      simp only [dst]
      obtain ⟨checked, row⟩ : ∃ checked, resolvedSession st target = checked := ⟨_, rfl⟩
      cases checked with
      | error e =>
        have result := resolvedSession_outcomes st target
        rw [row] at result
        simpa only [row, Except.toOption, Option.getD_none, Bool.false_eq_true, ite_false, finish] using failed result
      | ok session =>
        have found := resolvedSession_byId row
        have member := (session_lookup found).1
        simp only [row, pure, Except.pure, Except.toOption, Option.getD_some, finish]
        by_cases collision : renumberCollision g st session = true
        · simp only [collision, ite_true]
          apply DuplicateHistoryStep.resize
          refine ⟨rfl, ?_⟩
          cases grouped
          · obtain ⟨s, hs, duplicate⟩ := renumberCollision_duplicate found collision
            exact ⟨s, (session_lookup hs).1, duplicate⟩
          · exact renumberOne_collision_duplicate found collision
        · simp only [collision, ite_false]
          have hit := Bool.eq_false_iff.mpr collision
          have wellFormed : Server.WellFormed (reindex session) := by
            cases grouped
            · exact (renumber_open_if_safe (OpenWF.of_wellFormed valid []) member hit).close
            · exact (Groups.renumberOne_open_if_safe (Groups.live_nil valid groups) member hit).1.close
          exact recalculateSizes_preserved (ok_preserved st cmd wellFormed rfl)

theorem runFamily_moveWindow_explicit_renumber_rejected_iff {params : Params} {full : Full}
    {inv : Invocation} {cmd : Parse.Cmd} {tag : InvariantCheck}
    (before : FullInvariant full) (name : entryName cmd = bytes "move-window")
    (explicit : has cmd 'r' = true) :
    runFamily params full inv cmd = .rejected tag ↔
      explicitRenumberCollision (givenForCommand params full inv cmd) full.state inv cmd = true ∧
      tag = (if full.state.sessions.any (·.group.isSome) then .groupedSession else .family) := by
  rw [runFamily_rejected_iff_input_fault]
  let st := full.state
  let g := givenForCommand params full inv cmd
  have restriction : familyRestriction inv cmd = none := by simp [familyRestriction, name, bytes_beq]
  cases route : st.sessions.any (·.group.isSome) with
  | false =>
    have readOnly : isFamilyReadOnly cmd = false := by
      unfold isFamilyReadOnly
      rw [name]
      simp only [show (bytes "move-window" == bytes "select-pane") = false by decide +kernel,
        Bool.false_and, Bool.or_false] <;> decide +kernel
    have ungrouped : groupCommand (entryName cmd) g st inv cmd = none := by
      simp [groupCommand, name, route, bytes_beq]
    have selected : command (entryName cmd) = some moveWindow := by simp [command, name, bytes_beq]
    simp only [show full.state.sessions.any (·.group.isSome) = false from route, Bool.false_eq_true, ite_false]
    have result := explicitMoveWindow_outcomes g st inv cmd false explicit before.1.server before.2.1
    exact plainRenumberInputFault (collision := explicitRenumberCollision g st inv cmd)
      restriction readOnly ungrouped selected
      (fun hit => by simpa only [hit, Bool.false_eq_true, ite_false] using result)
      (fun hit => by simpa only [hit, Bool.false_eq_true, ite_false, ite_true] using result)
  | true =>
    have grouped : groupCommand (entryName cmd) g st inv cmd =
        some (relocateGroupedWindow g st inv cmd true) := by
      simp [groupCommand, name, route, bytes_beq]
    simp only [show full.state.sessions.any (·.group.isSome) = true from route, ite_true]
    have result := explicitMoveWindow_outcomes g st inv cmd true explicit before.1.server before.2.1
    refine groupedRenumberInputFault (collision := explicitRenumberCollision g st inv cmd)
      restriction grouped before.1.server (fun hit => ?_)
      (fun hit => by simpa only [hit, ite_true] using result)
    simp only [hit, ite_true, Bool.false_eq_true, ite_false] at result
    exact result.1

private def implicitLinkParams : Params :=
  let rows := Options.catalog.rows.filter fun row =>
    (["base-index", "default-shell", "default-size", "key-table", "renumber-windows"].map bytes).contains row.name
  { catalog := { rows, renames := [] }, keyDefaults := {} }

private def implicitLinkBoot : Exe :=
  { boot implicitLinkParams with
    inputs := { (boot implicitLinkParams).inputs with build := Queue.Cases.fixtureBuilder } }

private def implicitLinkPrefix : List Request :=
  [Request.caller none (some (bytes "/tmp")) (some (bytes "/tmp")),
   Request.run none (["new-session", "-d", "-s", "a"].map bytes),
   Request.run none (["link-window", "-d", "-s", "a:0", "-t", "a:1"].map bytes),
   Request.run none (["select-window", "-t", "a:1"].map bytes),
   Request.run none (["set-option", "-g", "renumber-windows", "on"].map bytes)]

private def implicitLinkInput : Exe :=
  implicitLinkPrefix.foldl (fun exe request => (step exe request).1) implicitLinkBoot

private def implicitLinkCommand : Parse.Cmd :=
  .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "link-window")) 0 0
    [(Parse.Args.ascii 't', ⟨1, false, [bytes "a:2"]⟩)] []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem linkWindow_implicit_source_family_counterexample :
    let exe := implicitLinkInput
    let cmd := implicitLinkCommand
    let g := givenForCommand exe.params exe.full {} cmd
    let raw := linkWindow g exe.full.state {} cmd
    exe.Reachable ∧ FullInvariant exe.full ∧ entryName cmd = bytes "link-window" ∧ has cmd 's' = false ∧
      exe.full.state.sessions.map (fun s => (s.links.map Winlink.window, s.current, s.lastWindows)) =
        [([0, 0], 1, [0])] ∧
      Groups.RelocationInputException g exe.full.state {} cmd false ∧
      familyStepChecked exe.params exe.full {} cmd = some (.ok raw) ∧ raw.status = .ok ∧
      raw.state.sessions.map Session.lastWindows = [[0, 0]] ∧
      ¬ Server.WellFormed raw.state ∧ runFamily exe.params exe.full {} cmd = .rejected .family ∧
      linkWindowRenumberCollision g exe.full.state {} cmd = true := by
  let exe := implicitLinkInput
  let st := exe.full.state
  let cmd := implicitLinkCommand
  let g := givenForCommand exe.params exe.full {} cmd
  let raw := linkWindow g st {} cmd
  have start : implicitLinkBoot.Reachable := Reachable.boot
  have reached : exe.Reachable := exe_fold_reachable start implicitLinkPrefix
  have ungrouped : Groups.AllUngrouped st := by
    intro row member
    have clear : st.sessions.all (·.group.isNone) = true := by decide +kernel
    exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp clear row member)
  have before : FullInvariant exe.full := ⟨reachable_wellFormed reached, Groups.allUngrouped_groupsOK ungrouped,
    Groups.allUngrouped_synchronized ungrouped⟩
  have name : entryName cmd = bytes "link-window" := by decide +kernel
  have implicit : has cmd 's' = false := by decide +kernel
  have hit : Groups.RelocationInputException g st {} cmd false := by
    unfold Groups.RelocationInputException
    refine Or.inr ⟨implicit, ?_⟩
    let resolved := resolve g st {} (flag cmd 's') .window
    let source := resolved.toOption.getD {}
    let session := source.session.bind (sessionById st)
    let row := session.getD default
    have sourceFound : resolved.isOk = true := by decide +kernel
    have resolvedOk : resolved = .ok source := by
      cases found : resolved with
      | error reason => simp [found, Except.isOk, Except.toBool] at sourceFound
      | ok target => simp only [source, found, Except.toOption, Option.getD_some]
    have sessionFound : session.isSome = true := by decide +kernel
    have sessionOk : session = some row :=
      (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp sessionFound) default).symm
    have renumberOn : optionNumber g st (.session row.id) "renumber-windows" ≠ 0 := by decide +kernel
    exact ⟨source, row, resolvedOk, sessionOk, renumberOn⟩
  have status : raw.status = .ok := by decide +kernel
  have boundary : commandBoundary st cmd raw = raw := by simp only [commandBoundary, status]
  have fault : boundaryFault raw = true := by decide +kernel
  have invalid : @decide _ (decideState raw.state) = false := by decide +kernel
  have accepted : familyStepChecked exe.params exe.full {} cmd = some (.ok raw) := by
    have grouped : st.sessions.any (·.group.isSome) = false := by decide +kernel
    have selected : groupCommand (entryName cmd) g st {} cmd = none := by
      simp [groupCommand, name, grouped, bytes_beq]
    have plain : command (entryName cmd) = some linkWindow := by
      simp [name, command, bytes_beq]
    change (runWithGroupsChecked g st {} cmd).orElse _ = some (.ok raw)
    simp only [runWithGroupsChecked, selected, plain, Option.map_some, Option.orElse_some, checkStep,
      show linkWindow g st {} cmd = raw from rfl, boundary, fault, Bool.true_or, ite_true]
  have rejected : runFamily exe.params exe.full {} cmd = .rejected .family := by
    have restricted : familyRestriction {} cmd = none := by decide +kernel
    have readOnly : isFamilyReadOnly cmd = false := by decide +kernel
    simp only [runFamily, restricted, ite_true, accepted, readOnly, Bool.false_eq_true, ite_false,
      checkFamily, status, invalid]
  exact ⟨reached, before, name, implicit, by decide +kernel, hit, accepted, status, by decide +kernel,
    @of_decide_eq_false _ (decideState raw.state) invalid, rejected,
    ((runFamily_linkWindow_rejected_iff_renumberCollision before name).mp rejected).1⟩

end Tmuxspec.Server.Exec
