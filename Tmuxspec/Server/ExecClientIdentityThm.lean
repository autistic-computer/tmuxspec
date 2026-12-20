import Tmuxspec.Server.ExecDispositionThm
import Tmuxspec.Server.ExecGroupsOKThm
import Tmuxspec.Server.ExecReadOnlyDispatch

namespace Tmuxspec.Server.Exec

private theorem clientIdentityWF_of_created {st next : State} (before : Clients.ClientIdentityWF st)
    (rows : next.clients.map Client.created = st.clients.map Client.created)
    (clock : st.clock ≤ next.clock) : Clients.ClientIdentityWF next := by
  refine ⟨by rw [rows]; exact before.distinct, ?_⟩
  intro c mem
  have stamped := List.mem_map_of_mem (f := Client.created) mem
  rw [rows] at stamped
  obtain ⟨old, seen, eq⟩ := List.mem_map.mp stamped
  rw [← eq]
  exact Nat.le_trans (before.bounded old seen) clock

theorem initial_clientIdentityWF (params : Params) : Clients.ClientIdentityWF (initial params).state :=
  ⟨List.nodup_nil, by simp [initial, Access.initializeAcl, Server.initial]⟩

theorem addClient_clientIdentityWF {full next : Full} {name : Bytes} {session : Option Nat}
    {utf8 : Bool} {peer : Peer} {index : Nat}
    (before : Clients.ClientIdentityWF full.state)
    (added : addClient full name session utf8 peer = some (next, index)) :
    Clients.ClientIdentityWF next.state := by
  unfold addClient at added
  split at added
  · cases added
    exact appendClient_identityWF _ _ _ _ _ before
  · contradiction

theorem finishDisposition_clientIdentityWF (st : State) (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.finishDisposition st) := by
  apply clientIdentityWF_of_created before
  · change (st.clients.map _).map Client.created = st.clients.map Client.created
    rw [List.map_map]
    rfl
  · exact Nat.le_refl _

theorem publishDisposition_clientIdentityWF {full : Full} {raw : Step} {result : Result} {check : Bool}
    (rawWF : Clients.ClientIdentityWF raw.state)
    (ran : publishDisposition full raw check = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  cases status : raw.status <;> cases check <;>
    simp only [publishDisposition, status, Bool.false_eq_true, ite_false, ite_true] at ran
  all_goals first
    | (split at ran
       · cases ran; exact finishDisposition_clientIdentityWF _ rawWF
       · cases ran)
    | (cases ran; exact finishDisposition_clientIdentityWF _ rawWF)
    | cases ran

theorem submitEvents_clientIdentityWF {p : Queue.Params} {q next : Queue.QState} {events : List Hooks.Payload}
    (before : Clients.ClientIdentityWF q.state) (ran : Queue.submitEvents p q events = .ok next) :
    Clients.ClientIdentityWF next.state := by
  unfold Queue.submitEvents at ran
  obtain ⟨_, _, same⟩ := except_bind_eq_ok ran
  cases same
  exact before

theorem submitAlertInput_clientIdentityWF {p : Queue.Params} {q next : Queue.QState} {input : Alerts.Input}
    (before : Clients.ClientIdentityWF q.state) (ran : Queue.submitInput p q input = .ok next) :
    Clients.ClientIdentityWF next.state := by
  have shape := Queue.submitInput_shape p q input next ran
  have clients := congrArg (fun s : State => s.clients.map Client.created) shape
  have clock := congrArg State.clock shape
  exact clientIdentityWF_of_created (next := next.state) before clients (Nat.le_of_eq clock.symm)

private theorem clientIdentityWF_of_created_sublist {st next : State} (before : Clients.ClientIdentityWF st)
    (rows : (next.clients.map Client.created).Sublist (st.clients.map Client.created))
    (clock : st.clock ≤ next.clock) : Clients.ClientIdentityWF next := by
  refine ⟨rows.nodup before.distinct, ?_⟩
  intro c mem
  obtain ⟨old, seen, eq⟩ := List.mem_map.mp (rows.subset (List.mem_map_of_mem (f := Client.created) mem))
  rw [← eq]
  exact Nat.le_trans (before.bounded old seen) clock

private theorem killOne_clientIdentityWF (st : State) (sid : Nat) (primary fallback : Option Nat)
    (before : Clients.ClientIdentityWF st) : Clients.ClientIdentityWF (Clients.killOne st sid primary fallback).state := by
  let edit := Clients.disposeClient sid (Clients.survivingId st sid primary) (Clients.survivingId st sid fallback)
  have identity {old new : Client} (ran : edit old = some new) : new.created = old.created := by
    unfold edit Clients.disposeClient at ran
    split at ran
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran
      rfl
    · cases ran
      rfl
  refine clientIdentityWF_of_created_sublist (next := (Clients.killOne st sid primary fallback).state) before ?_ (Nat.le_refl _)
  change ((st.clients.filterMap edit).map Client.created).Sublist (st.clients.map Client.created)
  induction st.clients with
  | nil => exact .slnil
  | cons client rest ih =>
    cases ran : edit client with
    | none => simpa only [List.filterMap_cons, ran, List.map_cons] using ih.cons client.created
    | some next =>
      simpa only [List.filterMap_cons, ran, List.map_cons, identity ran] using ih.cons_cons client.created

theorem killSelected_clientIdentityWF (g : Given) (st : State) (filter : Option Bytes) (ids : List Nat)
    (rows : List (Nat × Client)) (before : Clients.ClientIdentityWF st)
    {change : Clients.Change st} {events : List Bytes} {output : List (Nat × Bytes)}
    (ran : Clients.killSelected g st filter ids rows = .ok (change, events, output)) :
    Clients.ClientIdentityWF change.state := by
  change Clients.killSelected.go g filter st rows ids = .ok (change, events, output) at ran
  induction ids generalizing st rows events output with
  | nil => cases ran; exact before
  | cons sid rest ih =>
    rw [Clients.killSelected.go] at ran
    cases found : sessionById st sid with
    | none => exact ih st rows before (by simpa only [found] using ran)
    | some row =>
      rw [found] at ran
      let chosen := Clients.sessionDisposition g st sid
      let dispose := Clients.sessionDisposer g st sid
      let moved := rows.filterMap fun (_, c) =>
        if c.session == some sid then (dispose c).bind (fun next => next.session.map (c, ·)) else none
      let kept := rows.filterMap fun (i, c) => (dispose c).map (i, ·)
      let dropped := Clients.killOne st sid chosen.1 chosen.2
      let edit := fun (acc : Clients.Change st) (row : Client × Nat) =>
        acc.next (Clients.updateSession g acc.state row.2 row.1 none false true)
      let stage := moved.foldl edit dropped
      have stageWF : Clients.ClientIdentityWF stage.state := by
        have go (moves : List (Client × Nat)) (acc : Clients.Change st)
            (wf : Clients.ClientIdentityWF acc.state) :
            Clients.ClientIdentityWF (moves.foldl edit acc).state := by
          induction moves generalizing acc with
          | nil => exact wf
          | cons row rest ih =>
            rw [List.foldl_cons]
            exact ih _ (clientIdentityWF_of_created wf rfl (Nat.le_succ _))
        exact go moved dropped (killOne_clientIdentityWF st sid chosen.1 chosen.2 before)
      have enter {f : Clients.Change stage.state × List Bytes × List (Nat × Bytes) →
          Except String (Clients.Change st × List Bytes × List (Nat × Bytes))}
          (path : (Clients.killSelected.go g filter stage.state kept rest >>= f) = .ok (change, events, output))
          (frame : ∀ tail ev out, Clients.ClientIdentityWF tail.state →
            f (tail, ev, out) = .ok (change, events, output) → Clients.ClientIdentityWF change.state) :
          Clients.ClientIdentityWF change.state := by
        obtain ⟨⟨tail, ev, out⟩, tailRan, restRan⟩ := except_bind_eq_ok path
        exact frame tail ev out (ih stage.state kept stageWF tailRan) restRan
      have takeBranch (path :
          (do
            let (tail, ev, out) ← Clients.killSelected.go g filter stage.state kept rest
            let gone := rows.filter fun (entry : Nat × Client) => (dispose entry.2).isNone
            let killed := (Sessions.destroySession st row).2
            let groupEvent := if row.group.isSome then ["session-removed-from-group"] else []
            pure (stage.next tail,
              Clients.events (moved.map (fun _ => "client-session-changed") ++ killed.take 1 ++ groupEvent ++
                killed.drop 1 ++ gone.map (fun _ => "client-closed")) ++ ev,
              gone.map (fun (entry : Nat × Client) => (entry.1, Parse.bytes "%exit")) ++ out)) = .ok (change, events, output)) :
          Clients.ClientIdentityWF change.state := by
        apply enter path
        intro tail ev out wf final
        cases final
        exact wf
      cases pick : filter with
      | none => exact takeBranch (by simpa only [pick] using ran)
      | some format =>
        simp only [pick] at ran
        split at ran
        · split at ran
          · exact ih st rows before (by simpa [← pick, Bind.bind, Except.bind, Pure.pure, Except.pure] using ran)
          · exact takeBranch (by simpa only [← pick] using ran)
        · cases ran

private theorem applyResizePlan_clock (st : State) (plan : Sizes.ResizePlan) (given : Option Given) :
    (Sizes.applyResizePlan st plan given).1.state.clock = st.clock := by
  induction plan generalizing st with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨id, size⟩ := pair
    unfold Sizes.applyResizePlan
    split
    · exact ih st
    · rename_i w found
      exact ih (Sizes.resizeOne st w (List.mem_of_find?_eq_some found) size given).state

theorem killSession_clientIdentityWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.killSession g st inv cmd).change.state := by
  unfold Clients.killSession
  dsimp only [Id.run, Pure.pure]
  split
  next target resolved =>
    split
    · exact before
    · split
      next row found =>
        split
        · exact clientIdentityWF_of_created before rfl (Nat.le_refl _)
        · split
          · exact before
          · rename_i change events output killed
            have wf := killSelected_clientIdentityWF g st _ _ _ before killed
            unfold Clients.settleKill Clients.resizeSettled
            split
            · exact before
            · split
              · exact wf
              · split
                · exact before
                · apply clientIdentityWF_of_created wf
                  · exact congrArg (List.map Client.created) (applyResizePlan_clients _ _ _)
                  · apply Nat.le_of_eq
                    symm
                    exact applyResizePlan_clock _ _ _
      next => exact before
  next => exact before

private theorem lockResize_clock (g : Given) (st : State) : (Locks.resize g st).change.state.clock = st.clock := by
  unfold Locks.resize
  split
  · rfl
  · exact applyResizePlan_clock _ _ _

private theorem lockWithResize_clientIdentityWF {st : State} (g : Given) (res : Locks.Result st)
    (before : Clients.ClientIdentityWF res.reply.change.state) :
    Clients.ClientIdentityWF (Locks.withResize res (Locks.resize g)).reply.change.state := by
  unfold Locks.withResize
  split
  · exact clientIdentityWF_of_created before (congrArg (List.map Client.created) (lockResize_clients g _))
      (Nat.le_of_eq (lockResize_clock g _).symm)
  · exact before

private theorem recountLockRows_clientIdentityWF (st : State) (f : Client × Nat → Client)
    (sessions : ∀ row, (f row).session = row.1.session)
    (last : ∀ row, (f row).lastSession = row.1.lastSession)
    (created : ∀ row, (f row).created = row.1.created) (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Locks.recountRows st f sessions last).state := by
  apply clientIdentityWF_of_created before
  · change ((st.clients.zipIdx.map (Locks.recountClient ∘ f)).map Client.created) = _
    rw [List.map_map]
    change (st.clients.zipIdx.map _) = _
    rw [show (Client.created ∘ Locks.recountClient ∘ f) = Client.created ∘ Prod.fst from
      funext created, ← List.map_map, List.zipIdx_map_fst]
  · exact Nat.le_refl _

private theorem lockSelected_clientIdentityWF (g : Given) (st : State) (scope : Locks.Scope)
    (before : Clients.ClientIdentityWF st) (events : List Bytes := []) :
    Clients.ClientIdentityWF (Locks.lockSelected g st scope events).reply.change.state := by
  unfold Locks.lockSelected
  split
  · exact before
  · refine recountLockRows_clientIdentityWF _ _ (Locks.lockRow_session g st scope)
      (Locks.lockRow_lastSession g st scope) ?_ before
    intro row
    unfold Locks.lockRow
    split
    · cases row.1.session
      · rfl
      · simp only [Option.elim]
        unfold Locks.lockOne
        dsimp only
        split <;> rfl
    · rfl

private theorem changeClient_clientIdentityWF (st : State) (index : Nat) (f : Client → Client)
    (created : ∀ c, (f c).created = c.created) (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.changeClient st index f).state := by
  apply clientIdentityWF_of_created before
  · change (st.clients.modify index (fun c => { f c with session := c.session, lastSession := c.lastSession })).map
        Client.created = st.clients.map Client.created
    generalize st.clients = roster
    induction roster generalizing index with
    | nil => simp
    | cons c rest ih =>
      cases index
      · simp [List.modify, created]
      · simpa only [List.modify_succ_cons, List.map_cons] using congrArg (List.cons c.created) (ih _)
  · exact Nat.le_refl _

theorem lockEventResult_clientIdentityWF (g : Given) (st : State) (event : LockEvent)
    (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (lockEventResult g st event).reply.change.state := by
  cases event with
  | activity session now => exact clientIdentityWF_of_created before rfl (Nat.le_refl _)
  | expire session now =>
    apply lockWithResize_clientIdentityWF
    unfold Locks.expire
    cases sessionById st session with
    | none => exact before
    | some s =>
      dsimp only
      split
      · split
        · exact clientIdentityWF_of_created before rfl (Nat.le_refl _)
        · exact lockSelected_clientIdentityWF g (Locks.clearDeadline st session).state (.session (some session))
            (clientIdentityWF_of_created before rfl (Nat.le_refl _))
      · exact before
  | unlock client now live length =>
    apply lockWithResize_clientIdentityWF
    unfold Locks.unlock
    dsimp only [Id.run, Pure.pure]
    split
    · exact before
    · split
      next c seen =>
        split
        · exact before
        · have changed := changeClient_clientIdentityWF st client (fun row =>
            Locks.wake row now (live && c.session.isSome)) (fun _ => rfl) before
          split
          · exact clientIdentityWF_of_created
              (recountLockRows_clientIdentityWF _ Prod.fst (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) changed)
              rfl (Nat.le_refl _)
          · exact changed
      next => exact before

private theorem clientSnapshot_clientIdentityWF (params : Params) (full : Full)
    (before : Clients.ClientIdentityWF full.state) :
    Clients.ClientIdentityWF (clientSnapshot full params).state := by
  apply clientIdentityWF_of_created before
  · unfold clientSnapshot
    change ((full.state.clients.zipIdx.map _).map Client.created) = full.state.clients.map Client.created
    rw [List.map_map]
    change (full.state.clients.zipIdx.map (Client.created ∘ Prod.fst)) = _
    rw [← List.map_map, List.zipIdx_map_fst]
  · exact Nat.le_refl _

private theorem refreshLockTimer_clientIdentityWF {g : Given} {inv : Invocation} {cmd : Parse.Cmd}
    {st : State} {reply : Clients.Result st} (before : Clients.ClientIdentityWF reply.change.state) :
    Clients.ClientIdentityWF (refreshLockTimer g inv cmd reply).change.state := by
  unfold refreshLockTimer
  split
  · dsimp only
    split
    · exact clientIdentityWF_of_created before rfl (Nat.le_refl _)
    · exact before
  · exact before

theorem runEnvironment_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (before : Clients.ClientIdentityWF full.state)
    (ran : runEnvironment params full inv cmd = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  unfold runEnvironment at ran
  split at ran
  · unfold diagnose at ran
    split at ran
    · cases ran; exact before
    · cases ran
  · simp only [complete, Outcome.step.injEq] at ran
    rw [← ran]
    split <;> exact before

theorem runBuffer_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (before : Clients.ClientIdentityWF full.state)
    (ran : runBuffer params full inv cmd = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  unfold runBuffer at ran
  split at ran
  · unfold diagnose at ran
    split at ran
    · cases ran; exact before
    · cases ran
  · split at ran
    · cases ran
    · split at ran
      · cases ran
      · simp only [complete, Outcome.step.injEq] at ran
        rw [← ran]
        split <;> exact before

private theorem diagnose_clientIdentityWF {full : Full} {diagnostic : Diagnostic} {result : Result}
    (before : Clients.ClientIdentityWF full.state) (ran : diagnose full diagnostic = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  cases diagnostic <;> cases ran
  exact before

theorem runOptions_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (before : Clients.ClientIdentityWF full.state)
    (ran : runOptions params full inv cmd = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  have optionEffects (g : Given) (st : State) (pushed : Option Bytes) (valid : Clients.ClientIdentityWF st) :
      Clients.ClientIdentityWF (OptionEffects.applyState g st pushed) := by
    unfold OptionEffects.applyState
    split
    · exact clientIdentityWF_of_created valid rfl (Nat.le_refl _)
    · split
      · apply clientIdentityWF_of_created valid
        · change (st.clients.map _).map Client.created = _
          rw [List.map_map]
          rfl
        · exact Nat.le_refl _
      · split
        · exact clientIdentityWF_of_created valid rfl (Nat.le_refl _)
        · unfold OptionEffects.markRename
          split <;> exact clientIdentityWF_of_created valid rfl (Nat.le_refl _)
  unfold runOptions at ran
  split at ran
  · exact diagnose_clientIdentityWF before ran
  · rename_i t out pushed styles _
    let afterOpts := { full.state with
      options := replaceOptions full.state.options out.world, scrollbarStyles := styles }
    let next := if isOptionShow (Sessions.entryName cmd) then full else
      let restored := (restoreManualWindows params full.state afterOpts).state
      let state := OptionEffects.applyState (given params { full with state := restored }) restored pushed
      { full with state, keys := OptionEffects.applyKeyStore state pushed inv.client full.keys }
    have hNext : Clients.ClientIdentityWF next.state := by
      dsimp only [next]
      split
      · exact before
      · apply optionEffects
        unfold restoreManualWindows
        apply clientIdentityWF_of_created before
        · exact congrArg (List.map Client.created) (applyResizePlan_clients _ _ _)
        · apply Nat.le_of_eq
          symm
          exact applyResizePlan_clock _ _ _
    dsimp only at ran
    split at ran
    · simp only [List.any_nil, Bool.false_eq_true, ite_false, complete, Outcome.step.injEq] at ran
      rw [← ran]
      exact hNext
    · split at ran
      · cases ran
      · simp only [complete, Outcome.step.injEq] at ran
        rw [← ran]
        exact hNext

private theorem finishKeys_clientIdentityWF (params : Params) (full : Full) (cmd : Parse.Cmd)
    (reply : Keys.Reply) (before : Clients.ClientIdentityWF full.state) :
    Clients.ClientIdentityWF (finishKeys params full cmd reply).state := by
  by_cases bind : (Sessions.entryName cmd == Parse.bytes "bind-key") = true
  · simpa only [finishKeys, bind, ite_true] using before
  · by_cases unbind : (Sessions.entryName cmd == Parse.bytes "unbind-key") = true
    · simp only [finishKeys, bind, unbind, Bool.false_eq_true, ite_true, ite_false]
      split
      · unfold resetKeyClients
        apply clientIdentityWF_of_created before
        · change (full.state.clients.map _).map Client.created = _
          rw [List.map_map]
          apply List.map_congr_left
          intro c _
          simp only [Function.comp_apply]
          repeat' first | rfl | split
        · exact Nat.le_refl _
      · exact before
    · simp [finishKeys, bind, unbind]
      exact before

theorem runKeys_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (before : Clients.ClientIdentityWF full.state)
    (ran : runKeys params full inv cmd = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  unfold runKeys at ran
  split at ran
  · exact diagnose_clientIdentityWF before ran
  · split at ran
    · cases ran
    · rename_i reply _
      have wf := finishKeys_clientIdentityWF params full cmd reply before
      split at ran
      · cases ran
      · cases ran
        exact wf
      · split at ran
        · cases ran
        · split at ran
          · split at ran
            · exact diagnose_clientIdentityWF before ran
            · cases ran
              exact wf
          · cases ran
            exact wf

theorem executeCommand_readonly_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} {check : Bool} (readonly : isReadOnly cmd = true)
    (before : Clients.ClientIdentityWF full.state) (ran : executeCommand params full inv cmd check = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  rw [unchecked_command_readonly readonly check result ran]
  exact before

private theorem applyResizePlan_clientIdentityWF (st : State) (plan : Sizes.ResizePlan) (given : Option Given)
    (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Sizes.applyResizePlan st plan given).1.state :=
  clientIdentityWF_of_created before (congrArg (List.map Client.created) (applyResizePlan_clients st plan given))
    (Nat.le_of_eq (applyResizePlan_clock st plan given).symm)

private theorem finishAccessExits_clientIdentityWF (q : QueueState) (before : Clients.ClientIdentityWF q.state) :
    Clients.ClientIdentityWF (finishAccessExits q).state := by
  unfold finishAccessExits
  split
  · refine clientIdentityWF_of_created_sublist
      (next := (Clients.retainClients q.state (fun row => !retiringIndex q row.2)).state) before ?_ (Nat.le_refl _)
    have retained := ((List.filter_sublist (p := fun row : Client × Nat => !retiringIndex q row.2)
      (l := q.state.clients.zipIdx)).map Prod.fst).map Client.created
    change ((q.state.clients.zipIdx.filter (fun row => !retiringIndex q row.2)).map Prod.fst |>.map Client.created).Sublist _
    simpa only [List.zipIdx_map_fst] using retained
  · exact before

private theorem sweepUnattached_clientIdentityWF (g : Given) (st : State) (rows : List (Nat × Client)) (ids : List Nat)
    (before : Clients.ClientIdentityWF st)
    {change : Clients.Change st} {events : List Bytes} {output : List (Nat × Bytes)}
    {visits : List (State × Session)}
    (ran : Clients.sweepUnattached g st rows ids = .ok (change, events, output, visits)) :
    Clients.ClientIdentityWF change.state := by
  induction ids generalizing st rows events output visits with
  | nil => cases ran; exact before
  | cons sid rest ih =>
    rw [Clients.sweepUnattached] at ran
    cases found : sessionById st sid with
    | none => exact ih st rows before (by simpa only [found] using ran)
    | some row =>
      rw [found] at ran
      by_cases destroy : Clients.destroysUnattached g st row = true
      · simp only [destroy, Bool.not_true, Bool.false_eq_true, ite_false] at ran
        obtain ⟨⟨removed, notices, exits⟩, removedRan, laterRan⟩ := except_bind_eq_ok ran
        obtain ⟨⟨tail, later, laterExits, restVisits⟩, tailRan, final⟩ := except_bind_eq_ok laterRan
        have ready := killSelected_clientIdentityWF g st none [sid] rows before removedRan
        have finalWF := ih removed.state _ ready tailRan
        cases final
        exact finalWF
      · have skip := Bool.eq_false_iff.mpr destroy
        simp only [skip, Bool.not_false, ite_true] at ran
        exact ih st rows before (by simpa [Bind.bind, Except.bind, Pure.pure, Except.pure] using ran)

theorem exitSweep_clientIdentityWF (g : Given) (lost : Bool) (st : State)
    (before : Clients.ClientIdentityWF st) : Clients.ClientIdentityWF (exitSweep g lost st).1.state := by
  unfold exitSweep
  split
  · exact before
  · split
    · rename_i ran
      split
      · exact sweepUnattached_clientIdentityWF g st _ _ before ran
      · exact before
    · exact before

theorem lossSweep_clientIdentityWF (params : Params) (inputs : QueueInputs) (recipients : State)
    (q : QueueState) (before : Clients.ClientIdentityWF q.state) :
    Clients.ClientIdentityWF (lossSweep params inputs recipients q).1.state :=
  exitSweep_clientIdentityWF (queueSizing params q) true q.state before

theorem settleQueue_clientIdentityWF (params : Params) (inputs : QueueInputs) (q : QueueState)
    (prior : Option State) (before : Clients.ClientIdentityWF q.state) :
    Clients.ClientIdentityWF (settleQueue params inputs q prior).state := by
  let finished := finishAccessExits q
  let exiting := settlementLosses q
  let lost := exiting.foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
  let baseQueue := { lost with latestWindowClients := latestAfterRemoval finished.state lost.latestWindowClients }
  let base := { q with state := finished.state, queue := baseQueue }
  let g := queueSizing params base
  let recalc := settleRecalc g q base
  let swept := exitSweep g (exitLost q) recalc.change.state
  let manual := drainResizePlan params { q with state := swept.1.state, queue := baseQueue }
  have live : Clients.ClientIdentityWF base.state := finishAccessExits_clientIdentityWF q before
  have sized : Clients.ClientIdentityWF recalc.change.state := by
    dsimp only [recalc, settleRecalc]
    cases accessControlLoss q
    · simp only [Bool.false_eq_true, ite_false]
      unfold queuedRecalculation
      dsimp only
      have first : Clients.ClientIdentityWF (Sizes.recalculate g base.state (exitResizePlan g base (accessExiting q))).change.state :=
        applyResizePlan_clientIdentityWF _ _ _ live
      split
      · exact applyResizePlan_clientIdentityWF _ _ _ first
      · exact first
    · simp only [ite_true]
      exact applyResizePlan_clientIdentityWF _ _ _ live
  exact applyResizePlan_clientIdentityWF _ manual (some g) (exitSweep_clientIdentityWF g (exitLost q) _ sized)

private theorem resizeSettled_clientIdentityWF {st : State} (g : Given) (change : Clients.Change st)
    (events : List Bytes) (output : List (Nat × Bytes)) (target : Option Find.FindState)
    (before : Clients.ClientIdentityWF st) (changed : Clients.ClientIdentityWF change.state) :
    Clients.ClientIdentityWF (Clients.resizeSettled g change events output target).change.state := by
  unfold Clients.resizeSettled
  split
  · exact changed
  · split
    · exact before
    · exact applyResizePlan_clientIdentityWF _ _ _ changed

theorem settleClients_clientIdentityWF {st : State} (g : Given) (change : Clients.Change st)
    (events : List Bytes) (output : List (Nat × Bytes)) (target : Option Find.FindState)
    (before : Clients.ClientIdentityWF st) (changed : Clients.ClientIdentityWF change.state) :
    Clients.ClientIdentityWF (Clients.settle g change events output target).change.state := by
  unfold Clients.settle
  split
  · dsimp only
    split
    · exact before
    · rename_i next emitted exited visits ran
      split
      · exact before
      · exact resizeSettled_clientIdentityWF g _ _ _ _ before
          (sweepUnattached_clientIdentityWF g _ _ _ changed ran)
  · exact resizeSettled_clientIdentityWF g change events output target before changed

private theorem retainClients_clientIdentityWF (st : State) (keep : Client × Nat → Bool)
    (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.retainClients st keep).state := by
  refine clientIdentityWF_of_created_sublist (next := (Clients.retainClients st keep).state) before ?_ (Nat.le_refl _)
  change ((st.clients.zipIdx.filter keep).map Prod.fst |>.map Client.created).Sublist _
  simpa only [List.zipIdx_map_fst] using
    (((List.filter_sublist (p := keep) (l := st.clients.zipIdx)).map Prod.fst).map Client.created)

private theorem eraseClient_clientIdentityWF (st : State) (index : Nat) (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.eraseClient st index).state :=
  clientIdentityWF_of_created_sublist before ((Clients.eraseClient_sublist _ _).map Client.created) (Nat.le_refl _)

private theorem change_next_state {st : State} (first : Clients.Change st) (last : Clients.Change first.state) :
    (first.next last).state = last.state := rfl

theorem detachClient_clientIdentityWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.detach g st inv cmd).change.state := by
  unfold Clients.detach
  simp only [Id.run, Pure.pure]
  repeat' first
    | exact before
    | (first
       | apply settleClients_clientIdentityWF _ _ _ _ _ before
       | apply resizeSettled_clientIdentityWF _ _ _ _ _ before
       first
       | exact retainClients_clientIdentityWF _ _ before
       | exact eraseClient_clientIdentityWF _ _ before
       | (split <;> first
          | exact retainClients_clientIdentityWF _ _ before
          | (split <;> first
             | exact retainClients_clientIdentityWF _ _ before
             | exact eraseClient_clientIdentityWF _ _ before)))
    | split

private theorem setReadonly_created (c : Client) (enabled : Bool) :
    (Clients.setReadonly c enabled).created = c.created := rfl

private theorem updateSession_clientIdentityWF (g : Given) (st : State) (sid : Nat)
    (c : Client) (cwd : Option Bytes) (env touch : Bool) (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.updateSession g st sid c cwd env touch).state := by
  cases touch
  · exact clientIdentityWF_of_created before rfl (Nat.le_refl _)
  · exact clientIdentityWF_of_created before rfl (Nat.le_succ _)

private theorem setSession_clientIdentityWF (g : Given) (st : State) (i sid : Nat) (attach : Bool)
    (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.setSession g st i sid attach).state := by
  unfold Clients.setSession
  split
  · exact before
  · apply clientIdentityWF_of_created before
    · change (st.clients.modify i _).map Client.created = st.clients.map Client.created
      generalize st.clients = roster
      induction roster generalizing i with
      | nil => simp
      | cons c rest ih =>
        cases i
        · rfl
        · simpa only [List.modify_succ_cons, List.map_cons] using congrArg (List.cons c.created) (ih _)
    · exact Nat.le_refl _

private theorem selectDestination_clientIdentityWF (st : State) (sid : Nat) (target : Find.FindState)
    (before : Clients.ClientIdentityWF st) : Clients.ClientIdentityWF (Clients.selectDestination st sid target).1.state := by
  have selected (w : Window) (id : Nat) :
      Clients.ClientIdentityWF (Panes.selectId st target w id false).state := by
    unfold Panes.selectId
    split
    · exact before
    · have frame : (Panes.activate st w id).1.clients = st.clients ∧
          (Panes.activate st w id).1.clock = st.clock := by
        unfold Panes.activate
        split <;> exact ⟨rfl, rfl⟩
      cases active : Panes.activate st w id with
      | mk current pane =>
        rw [active] at frame
        exact clientIdentityWF_of_created before (congrArg (List.map Client.created) frame.1)
          (Nat.le_of_eq frame.2.symm)
  have pane (link : Winlink) : Clients.ClientIdentityWF (Clients.selectPane st target link).1.state := by
    unfold Clients.selectPane
    repeat' first | exact before | exact selected _ _ | split
  have selectLink (current : State) (wf : Clients.ClientIdentityWF current) :
      Clients.ClientIdentityWF (Clients.selectLink current sid target.link).1.state :=
    clientIdentityWF_of_created wf rfl (Nat.le_refl _)
  unfold Clients.selectDestination
  dsimp only
  cases found : (sessionById st sid).bind (fun row => target.link.bind (fun ref => linkAt row ref.index)) with
  | none => simpa only [found, Option.elim, change_next_state, Clients.unchanged] using selectLink st before
  | some link =>
    simpa only [found, Option.elim, change_next_state] using
      selectLink (Clients.selectPane st target link).1.state (pane link)

theorem attachClient_clientIdentityWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.attach g st inv cmd).change.state := by
  unfold Clients.attach
  simp only [Id.run, Pure.pure, change_next_state]
  repeat' first
    | exact before
    | exact updateSession_clientIdentityWF g st _ _ _ _ _ before
    | (apply changeClient_clientIdentityWF
       · intro old
         exact Clients.configureOptional_created old (Sessions.flag cmd 'f')
       · apply updateSession_clientIdentityWF
         exact selectDestination_clientIdentityWF _ _ _ before)
    | split
  apply settleClients_clientIdentityWF _ _ _ _ _ before
  try dsimp only [Clients.Change.next]
  apply retainClients_clientIdentityWF
  try dsimp only [Clients.Change.next]
  apply updateSession_clientIdentityWF
  try dsimp only [Clients.Change.next]
  apply setSession_clientIdentityWF
  try dsimp only [Clients.Change.next]
  split
  · apply changeClient_clientIdentityWF
    · intro old
      exact setReadonly_created old true
    · apply changeClient_clientIdentityWF
      · intro old
        exact Clients.configureOptional_created old (Sessions.flag cmd 'f')
      · apply updateSession_clientIdentityWF
        exact selectDestination_clientIdentityWF _ _ _ before
  · apply changeClient_clientIdentityWF
    · intro old
      exact Clients.configureOptional_created old (Sessions.flag cmd 'f')
    · apply updateSession_clientIdentityWF
      exact selectDestination_clientIdentityWF _ _ _ before

theorem switchClient_clientIdentityWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (keyTables : Option (List Bytes)) (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.switch g st inv cmd keyTables).change.state := by
  have readonly (i : Nat) :
      Clients.ClientIdentityWF (if Sessions.has cmd 'r' then Clients.changeClient st i
        (fun old => Clients.setReadonly old (!Clients.clientHas old "read-only"))
        else Clients.unchanged st).state := by
    split
    · exact changeClient_clientIdentityWF _ _ _ (fun _ => rfl) before
    · exact before
  have select (current : State) (sid : Nat) (target : Find.FindState) (navigation : Bool)
      (wf : Clients.ClientIdentityWF current) :
      Clients.ClientIdentityWF (if navigation then (Clients.unchanged current, [])
        else Clients.selectDestination current sid target).1.state := by
    split
    · exact wf
    · exact selectDestination_clientIdentityWF _ _ _ wf
  unfold Clients.switch
  simp only [Id.run, Pure.pure, change_next_state]
  repeat' first
    | exact before
    | exact readonly _
    | (apply changeClient_clientIdentityWF
       · intro _
         rfl
       · exact readonly _)
    | split
  apply settleClients_clientIdentityWF _ _ _ _ _ before
  try dsimp only [Clients.Change.next]
  apply updateSession_clientIdentityWF
  try dsimp only [Clients.Change.next]
  apply setSession_clientIdentityWF
  try dsimp only [Clients.Change.next]
  apply select
  exact readonly _

private theorem paneRequests_created (st : State) (row : Client × List Bytes) (requests : List Bytes) :
    (requests.foldl (Clients.paneRequest st) row).1.created = row.1.created := by
  have one (entry : Client × List Bytes) (request : Bytes) :
      (Clients.paneRequest st entry request).1.created = entry.1.created := by
    unfold Clients.paneRequest
    dsimp only [Id.run, Pure.pure]
    repeat' first | rfl | split
  induction requests generalizing row with
  | nil => rfl
  | cons request rest ih => rw [List.foldl_cons, ih, one]

private theorem subscriptionRequests_created (c : Client) (requests : List Bytes) :
    (requests.foldl Clients.subscriptionRequest c).created = c.created := by
  have one (client : Client) (request : Bytes) :
      (Clients.subscriptionRequest client request).created = client.created := by
    unfold Clients.subscriptionRequest
    split <;> rfl
  induction requests generalizing c with
  | nil => rfl
  | cons request rest ih => rw [List.foldl_cons, ih, one]

theorem refreshClient_clientIdentityWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.refresh g st inv cmd).change.state := by
  let flags := fun c : Client => (Sessions.flag cmd 'f').elim
    ((Sessions.flag cmd 'F').elim c (Clients.applyFlags c))
    (Clients.applyFlags ((Sessions.flag cmd 'F').elim c (Clients.applyFlags c)))
  have ready (i : Nat) : Clients.ClientIdentityWF (if Sessions.has cmd 'F' || Sessions.has cmd 'f'
      then Clients.changeClient st i flags else Clients.unchanged st).state := by
    split
    · apply changeClient_clientIdentityWF _ _ _ _ before
      intro old
      rw [Clients.configureOptional_created, Clients.configureOptional_created]
    · exact before
  unfold Clients.refresh
  simp only [Id.run, Pure.pure, change_next_state]
  repeat' first
    | exact before
    | exact ready _
    | (apply changeClient_clientIdentityWF
       · intro old
         exact paneRequests_created _ (old, []) _
       · exact ready _)
    | (apply changeClient_clientIdentityWF
       · intro old
         exact subscriptionRequests_created old _
       · exact ready _)
    | split
  all_goals
    try dsimp only [Clients.Change.next]
    apply applyResizePlan_clientIdentityWF
    try dsimp only [Clients.Change.next]
    apply changeClient_clientIdentityWF
    · intro _
      first | rfl | (cases ‹Clients.SizeRequest› <;> rfl)
    · exact ready _

private theorem accessEdit_clientIdentityWF (st : State) (edit : Access.Edit)
    (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Access.apply st edit).state := by
  have write (acl : Access.Registry) (revisit : Bool) :
      Clients.ClientIdentityWF (Access.writeRegistry st acl revisit).state := by
    refine clientIdentityWF_of_created before ?_ (Nat.le_refl _)
    change ((st.clients.map (fun c => if revisit then Access.recheck acl c else c)).map Client.created) =
      st.clients.map Client.created
    rw [List.map_map]
    congr 1
    funext old
    dsimp only [Function.comp_apply]
    split
    · unfold Access.recheck
      split <;> (try split) <;> rfl
    · rfl
  cases edit
  · exact before
  · exact write _ _
  · exact write _ _

theorem runAccess_clientIdentityWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Access.runAccess g st inv cmd).change.state := by
  unfold Access.runAccess
  split
  all_goals first | exact before | exact accessEdit_clientIdentityWF _ _ before

theorem runLocks_clientIdentityWF {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {result : Locks.Result st} (before : Clients.ClientIdentityWF st)
    (ran : Locks.run g st inv cmd = some result) :
    Clients.ClientIdentityWF (Locks.withResize result (Locks.resize g)).reply.change.state := by
  apply lockWithResize_clientIdentityWF
  unfold Locks.run at ran
  dsimp only [Id.run, Pure.pure] at ran
  repeat' first
    | contradiction
    | (cases ran; exact before)
    | (cases ran; exact lockSelected_clientIdentityWF _ _ _ before _)
    | split at ran

private theorem attachExisting_clientIdentityWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (session : Session) (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (Clients.attachExisting g st inv cmd session).change.state := by
  unfold Clients.attachExisting
  split
  · exact before
  · exact attachClient_clientIdentityWF _ _ _ _ before

set_option maxHeartbeats 1000000 in
private theorem runClientDetailed_clientIdentityWF {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {tables : Option (List Bytes)} {result : Clients.Result st} (before : Clients.ClientIdentityWF st)
    (ran : Clients.runDetailed g st inv cmd tables = some result) :
    Clients.ClientIdentityWF result.change.state := by
  have listClient (inv : Invocation) : Clients.ClientIdentityWF (Clients.listClients g st inv cmd).change.state := by
    unfold Clients.listClients
    repeat' first | exact before | split
  have listCommand (inv : Invocation) : Clients.ClientIdentityWF (Clients.listCommands g st inv cmd).change.state := by
    have output (lines : Except Format.Reason (List Bytes)) :
        let reply : Clients.Result st := match lines with
          | .error reason => Clients.outside st (formatFailure "format expansion" reason)
          | .ok content =>
            let events := Clients.events (Sessions.automaticHook g st inv {} "after-list-commands")
            { change := Clients.unchanged st, lines := content, events }
        Clients.ClientIdentityWF reply.change.state := by
      cases lines <;> exact before
    unfold Clients.listCommands
    split
    · exact before
    · exact output _
  have terminal (inv : Invocation) (name : String) :
      Clients.ClientIdentityWF (Clients.terminalCommand g st inv cmd name).change.state := by
    unfold Clients.terminalCommand
    repeat' first | exact before | split
  have clear : Clients.ClientIdentityWF (Clients.killServer st).change.state :=
    ⟨List.nodup_nil, by simp [Clients.killServer, Clients.clear, Clients.prune, Clients.pruneState, Clients.recount]⟩
  unfold Clients.runDetailed at ran
  dsimp only at ran
  split at ran
  · cases ran
  split at ran
  · cases ran
    exact before
  rw [← Option.some.inj ran]
  repeat' first
    | exact before
    | exact attachClient_clientIdentityWF _ _ _ _ before
    | exact attachExisting_clientIdentityWF _ _ _ _ _ before
    | exact switchClient_clientIdentityWF _ _ _ _ _ before
    | exact detachClient_clientIdentityWF _ _ _ _ before
    | exact refreshClient_clientIdentityWF _ _ _ _ before
    | exact killSession_clientIdentityWF _ _ _ _ before
    | exact listClient _
    | exact listCommand _
    | exact terminal _ _
    | exact clear
    | split
  cases found : Sessions.newSessionAttachTarget g st inv cmd with
  | none =>
    simp only [found, Option.elim]
    exact before
  | some destination =>
    simpa only [found, Option.elim] using attachExisting_clientIdentityWF g st inv cmd destination before

private theorem clientCommand_clientIdentityWF {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {tables : List Bytes} {result : Locks.Result st} (before : Clients.ClientIdentityWF st)
    (ran : clientCommand g st inv cmd tables = some result) :
    Clients.ClientIdentityWF result.reply.change.state := by
  unfold clientCommand at ran
  split at ran
  · obtain ⟨raw, h, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact runLocks_clientIdentityWF before h
  · split at ran
    · obtain ⟨raw, h, rfl⟩ := Option.map_eq_some_iff.mp ran
      unfold Access.run at h
      split at h
      · cases h
        exact runAccess_clientIdentityWF _ _ _ _ before
      · contradiction
    · obtain ⟨raw, h, rfl⟩ := Option.map_eq_some_iff.mp ran
      exact refreshLockTimer_clientIdentityWF
        (Clients.scheduleSessionExits_clientIdentityWF _ _ _ before (runClientDetailed_clientIdentityWF before h))

private theorem switchZoom_clientIdentityWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (before : Clients.ClientIdentityWF step.state) :
    Clients.ClientIdentityWF (switchZoom g st inv cmd step).1 := by
  unfold switchZoom
  dsimp only
  repeat' first
    | exact before
    | exact clientIdentityWF_of_created before rfl (Nat.le_refl _)
    | split

theorem runClients_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (before : Clients.ClientIdentityWF full.state)
    (ran : runClients params full inv cmd = .step result) : Clients.ClientIdentityWF result.full.state := by
  unfold runClients at ran
  split at ran
  · cases ran
  · dsimp only at ran
    split at ran
    · cases ran
    · rename_i response called
      have raw := clientCommand_clientIdentityWF (clientSnapshot_clientIdentityWF params full before) called
      have zoom := switchZoom_clientIdentityWF (given params full) (clientSnapshot full params).state
        inv cmd (response.step inv) raw
      cases hStatus : (response.step inv).status <;> simp only [hStatus] at ran
      · cases ran
        dsimp only
        split
        · exact before
        · exact zoom
      · cases ran
        dsimp only
        split
        · exact before
        · exact zoom
      · cases ran

theorem dropClientAt_clientIdentityWF (st : State) (index : Nat) (before : Clients.ClientIdentityWF st) :
    Clients.ClientIdentityWF (dropClientAt st index).state :=
  clientIdentityWF_of_created_sublist before ((Clients.eraseClient_sublist _ _).map Client.created) (Nat.le_refl _)

theorem advanceQueue_clientIdentityWF (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan) (check omitProved : Bool)
    (delegate : ∀ config current,
      Queue.Preserves (liveQueueParams config inputs p current check omitProved) Clients.ClientIdentityWF)
    (before : Clients.ClientIdentityWF q.state) :
    match advanceQueue params inputs p q action scan check omitProved with
    | .ok (next, _) => Clients.ClientIdentityWF next.state
    | .error result => result.Holds Clients.ClientIdentityWF := by
  apply advanceQueue_state_preserves params inputs p q action scan check omitProved
    (P := Clients.ClientIdentityWF) delegate _ before
  intro g i plan
  obtain ⟨clock, clients⟩ := applyClientKey_activity g q.state i plan
  apply clientIdentityWF_of_created before _ (by omega)
  rw [clients]
  clear clock clients
  generalize q.state.clients = rows
  induction rows generalizing i with
  | nil => cases i <;> rfl
  | cons client rows ih =>
    cases i with
    | zero => rfl
    | succ i => simpa only [List.modify_succ_cons, List.map_cons] using congrArg (List.cons client.created) (ih i)

theorem drainCommands_clientIdentityWF (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (fuel : Nat) (q : QueueState) (scan : Queue.Scan) (check omitProved : Bool)
    (delegate : ∀ config state, Queue.Preserves (liveQueueParams config inputs p state check omitProved)
      Clients.ClientIdentityWF)
    (before : Clients.ClientIdentityWF q.state) :
    (drainCommands params inputs p fuel q scan check omitProved).Holds Clients.ClientIdentityWF := by
  induction fuel generalizing q scan with
  | zero =>
    unfold drainCommands
    split
    · apply queueResultWithKeys_holds
      unfold Queue.stopped
      split <;> exact before
    all_goals trivial
  | succ fuel ih =>
    have next := advanceQueue_clientIdentityWF params inputs p q (Queue.action p q.queue scan) scan
      check omitProved delegate before
    unfold drainCommands
    split
    · next state scan ran => rw [ran] at next; exact ih state scan next
    · next result ran => rw [ran] at next; exact next

def QueuePreservesClientIdentity (_params : Params) (inputs : QueueInputs) (omitProved : Bool) : Prop :=
  ∀ config p q, Queue.Preserves (liveQueueParams config inputs p q true omitProved) Clients.ClientIdentityWF

theorem settleAndDrain_clientIdentityWF (params : Params) (inputs : QueueInputs) (prior : Option State)
    (fuel : Nat) (q : QueueState) (blocked omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF q.state) :
    (settleAndDrain params inputs prior fuel q blocked omitProved).Holds Clients.ClientIdentityWF := by
  have hold (state : QueueState) (blocked : Bool) (wf : Clients.ClientIdentityWF state.state) :
      (if blocked then QueueResult.blocked state else QueueResult.done state).Holds Clients.ClientIdentityWF := by
    cases blocked <;> exact wf
  induction fuel generalizing q blocked with
  | zero =>
    unfold settleAndDrain
    dsimp only
    by_cases held : exitHeld params q = true
    · simp only [held, ↓reduceIte] <;> trivial
    simp only [held, Bool.false_eq_true, ↓reduceIte]
    exact hold _ _ (settleQueue_clientIdentityWF params inputs q prior before)
  | succ fuel ih =>
    unfold settleAndDrain
    dsimp only
    by_cases order : (clientRetirementOrder q || exitHeld params q) = true
    · simp only [order, ↓reduceIte] <;> trivial
    simp only [order, Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    let sized := settleQueue params inputs q prior
    cases h : OptionEffects.finishRenames (formatContext params (noteState sized).environment) sized.state with
    | error reason => trivial
    | ok renames =>
      dsimp only
      let settled : QueueState := rekeyAfter prior sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue }
      let p := liveQueueParams params inputs (queueParams params inputs (noteState settled)) settled
      have renamed : Clients.ClientIdentityWF settled.state :=
        clientIdentityWF_of_created (settleQueue_clientIdentityWF params inputs q prior before)
          (congrArg (List.map Client.created) renames.clients) (Nat.le_of_eq (OptionEffects.finishRenames_clock h).symm)
      generalize (if accessFinished q then retiredSessionClientPayloads p.given q (finishAccessExits q).state settled.state
        ((settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue).latestWindowClients
        (latestAfterRemoval (finishAccessExits q).state
          ((settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue).latestWindowClients) else []) = exitPayloads
      split
      · exact hold _ _ renamed
      · split
        · trivial
        · next afterAlerts posted =>
          have shape := Alerts.settleSelections_shape p.given ⟨settled.state, settled.queue.alerts, [], []⟩
          have alerted : Clients.ClientIdentityWF afterAlerts.state := by
            rw [postAlerts_state posted]
            have clients := congrArg (fun s : State => s.clients.map Client.created) shape
            have clock := congrArg State.clock shape
            exact clientIdentityWF_of_created renamed clients (Nat.le_of_eq clock.symm)
          split
          · trivial
          · next afterEvents submitted =>
            have eventsWF := submitEvents_clientIdentityWF alerted submitted
            split
            · exact eventsWF
            · have drainedWF := drainCommands_clientIdentityWF params inputs p p.fuel
                  ⟨afterEvents, settled.keys, settled.clientKeys⟩ (Queue.startScan afterEvents.state) true omitProved (fun config current => delegate config p current) eventsWF
              split
              · next drained done =>
                rw [done] at drainedWF
                exact withNotices_holds _ (ih _ false drainedWF)
              · next drained stopped =>
                rw [stopped] at drainedWF
                exact withNotices_holds _ (ih _ true drainedWF)
              all_goals trivial

theorem settleResult_clientIdentityWF (params : Params) (inputs : QueueInputs) (prior : Option State)
    (out : QueueResult) (omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : out.Holds Clients.ClientIdentityWF) :
    (settleResult params inputs prior out omitProved).Holds Clients.ClientIdentityWF := by
  cases out <;> first | trivial | exact settleAndDrain_clientIdentityWF _ _ _ _ _ _ _ delegate before

private theorem checkQueueStores_clientIdentityWF (out : QueueResult)
    (before : out.Holds Clients.ClientIdentityWF) :
    (checkQueueStores out).Holds Clients.ClientIdentityWF := by
  cases out <;> first | trivial | (simp only [checkQueueStores]; split <;> first | exact before | trivial)

theorem runLockEvent_clientIdentityWF (params : Params) (inputs : QueueInputs) (q : QueueState)
    (event : LockEvent) (omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF q.state) :
    (runLockEvent params inputs q event checkQueueStores omitProved).Holds Clients.ClientIdentityWF := by
  unfold runLockEvent
  dsimp only
  split
  all_goals first
    | trivial
    | (apply checkQueueStores_clientIdentityWF
       apply settleResult_clientIdentityWF _ _ _ _ _ delegate
       exact lockEventResult_clientIdentityWF _ _ _ before)

theorem runSubmitted_clientIdentityWF (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (submitted : Queue.QState) (keys : Keys.Store) (first : Nat) (omitProved : Bool)
    {clientKeys : ClientKeyQueue}
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF submitted.state) :
    (runSubmitted params inputs p submitted keys first omitProved clientKeys).Holds Clients.ClientIdentityWF := by
  unfold runSubmitted
  apply drainCommands_clientIdentityWF _ _ _ _ _ _ _ _ (fun config current => delegate config p current)
  rw [authorizeSubmission_state]
  exact before

private theorem finishSubmitted_clientIdentityWF (params : Params) (inputs : QueueInputs) (prior : State)
    (p : Queue.Params) (submitted : Queue.QState) (keys : Keys.Store) (first : Nat) (omitProved : Bool)
    {clientKeys : ClientKeyQueue}
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF submitted.state) :
    (checkQueueStores (settleResult params inputs (some prior)
      (runSubmitted params inputs p submitted keys first omitProved clientKeys) omitProved)).Holds Clients.ClientIdentityWF :=
  checkQueueStores_clientIdentityWF _
    (settleResult_clientIdentityWF _ _ _ _ _ delegate
      (runSubmitted_clientIdentityWF _ _ _ _ _ _ _ delegate before))

theorem runText_clientIdentityWF (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (text : Bytes) (omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF q.state) :
    (runText params inputs q client text checkQueueStores omitProved).Holds Clients.ClientIdentityWF :=
  finishSubmitted_clientIdentityWF params inputs _ _ _ _ _ omitProved delegate before

theorem runArgv_clientIdentityWF (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (argv : List Bytes) (omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF q.state) :
    (runArgv params inputs q client argv checkQueueStores omitProved).Holds Clients.ClientIdentityWF :=
  finishSubmitted_clientIdentityWF params inputs _ _ _ _ _ omitProved delegate before

theorem runAlertInput_clientIdentityWF (params : Params) (inputs : QueueInputs) (q : QueueState)
    (input : Alerts.Input) (omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF q.state) :
    (runAlertInput params inputs q input checkQueueStores omitProved).Holds Clients.ClientIdentityWF := by
  unfold runAlertInput
  dsimp only
  split
  · trivial
  · next submitted ran =>
    exact finishSubmitted_clientIdentityWF params inputs _ _ _ _ _ omitProved delegate
      (submitAlertInput_clientIdentityWF (q := (clearOutput q none).toQState) before ran)

private theorem finishEvents_clientIdentityWF (params : Params) (inputs : QueueInputs) (q : QueueState)
    (p : Queue.Params) (prior : State) (events : List Hooks.Payload) (omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF q.state) :
    (match Queue.submitEvents p q.toQState events with
    | .error reason => QueueResult.outside reason
    | .ok submitted => checkQueueStores (settleResult params inputs (some prior)
        (runSubmitted params inputs p submitted q.keys q.queue.nextId omitProved q.clientKeys) omitProved)).Holds
      Clients.ClientIdentityWF := by
  split
  · trivial
  · next submitted ran =>
    exact finishSubmitted_clientIdentityWF params inputs prior p submitted _ _ omitProved delegate
      (submitEvents_clientIdentityWF before ran)

private theorem finishEventsRekeyed_clientIdentityWF (params : Params) (inputs : QueueInputs) (q : QueueState)
    (p : Queue.Params) (prior : State) (events : List Hooks.Payload) (omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF q.state) :
    (match Queue.submitEvents p q.toQState events with
    | .error reason => QueueResult.outside reason
    | .ok submitted => checkQueueStores (settleResult params inputs (some prior)
        (rekeyResult (some prior) q
          (runSubmitted params inputs p submitted q.keys q.queue.nextId omitProved q.clientKeys)) omitProved)).Holds
      Clients.ClientIdentityWF := by
  split
  · trivial
  · next submitted ran =>
    exact checkQueueStores_clientIdentityWF _
      (settleResult_clientIdentityWF _ _ _ _ _ delegate
        ((rekeyResult_holds (some prior) q).mpr
          (runSubmitted_clientIdentityWF _ _ _ _ _ _ _ delegate (submitEvents_clientIdentityWF before ran))))

theorem runExternalEvents_clientIdentityWF (params : Params) (inputs : QueueInputs) (q : QueueState)
    (events : List Hooks.Payload) (omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF q.state) :
    (runExternalEvents params inputs q events checkQueueStores omitProved).Holds Clients.ClientIdentityWF :=
  finishEvents_clientIdentityWF params inputs (clearOutput q none) _ q.state events omitProved delegate before

private theorem drainDeadClient_clientIdentityWF (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (dead fuel : Nat) (q : QueueState) (omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF q.state) :
    (drainDeadClient params inputs p dead fuel q omitProved).Holds Clients.ClientIdentityWF := by
  induction fuel generalizing q with
  | zero =>
    unfold drainDeadClient
    split
    · exact before
    · split <;> first | exact before | trivial
  | succ fuel ih =>
    unfold drainDeadClient
    split
    · exact before
    · next item _ =>
      split
      · exact before
      · have sound := advanceQueueCore_preserves params inputs p q
            (.fire (some dead) item [some dead]) ⟨[some dead], false⟩ true omitProved
            (P := Clients.ClientIdentityWF) (delegate params p q) before
        split
        · next next scan ran =>
          rw [ran] at sound
          exact ih (silenced q next) sound
        · next result ran =>
          rw [ran] at sound
          exact sound

theorem disconnectClient_clientIdentityWF (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Nat) (omitProved : Bool)
    (delegate : QueuePreservesClientIdentity params inputs omitProved)
    (before : Clients.ClientIdentityWF q.state) :
    (disconnectClient params inputs q client checkQueueStores omitProved).Holds Clients.ClientIdentityWF := by
  unfold disconnectClient
  cases found : q.state.clients[client]? with
  | none => trivial
  | some old =>
    dsimp only
    let lost := Queue.clientLost (clearOutput q none).queue client
    let after := (dropClientAt q.state client).state
    generalize (if inputs.notes && old.session.isSome then
        (renderAdditional q.state (dropClientAt q.state client).state
          (q.state.clients.zipIdx.filterMap fun (c, i) =>
            if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none)
          [(q.state, .clientDetached old.name)]).flatMap
          fun (i, lines) => lines.map (i, ·)
      else []) = detachNotices
    let reindexed := { reindexQueue client q.state.clients.length lost with
      latestWindowClients := latestAfterRemoval after lost.latestWindowClients
      notices := lost.notices ++ detachNotices }
    let detached : QueueState := ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩
    let p := liveQueueParams params inputs (queueParams params inputs (noteState detached)) detached
    have sound := drainDeadClient_clientIdentityWF params inputs p (q.state.clients.length - 1)
      p.fuel detached omitProved delegate (dropClientAt_clientIdentityWF q.state client before)
    split
    · trivial
    · trivial
    · trivial
    all_goals
      rename_i mid ran
      rw [ran] at sound
      split
      · trivial
      · exact withNotices_holds _ (finishEventsRekeyed_clientIdentityWF params inputs (quietNotices (lossSweep params inputs
          q.state { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue }).1) _ _ _ omitProved
          delegate (lossSweep_clientIdentityWF params inputs q.state
            { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue } sound))

theorem jsonLayout_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (before : Clients.ClientIdentityWF full.state)
    (ran : jsonLayout params full inv cmd = some step) : Clients.ClientIdentityWF step.state := by
  unfold jsonLayout at ran
  split at ran
  · contradiction
  · cases head : (Sessions.positionals cmd).head? with
    | none => simp [head, bind, Option.bind] at ran
    | some raw =>
      simp only [head, bind, Option.bind] at ran
      split at ran
      · contradiction
      · rw [← Option.some.inj ran]
        simp only [Panes.withWindow, Panes.withTarget, jsonLayoutWindow]
        repeat' first
          | exact before
          | exact clientIdentityWF_of_created before rfl (Nat.le_refl _)
          | split
          | (unfold Panes.failedTarget; split)

theorem reachable_clientIdentityWF_of {params : Params} {full : Full}
    (delegate : ∀ inputs, QueuePreservesClientIdentity params inputs false)
    (command : ∀ state inv argv result, Clients.ClientIdentityWF state.state →
      dispatchCandidate params state inv argv = .step result → Clients.ClientIdentityWF result.full.state)
    (reached : Reachable params full) : Clients.ClientIdentityWF full.state := by
  have resultWF {out : QueueResult} {q : QueueState}
      (wf : out.Holds Clients.ClientIdentityWF) (ran : out = .done q ∨ out = .blocked q) :
      Clients.ClientIdentityWF q.state := by
    rcases ran with done | blocked
    · rwa [done] at wf
    · rwa [blocked] at wf
  induction reached with
  | initial => exact initial_clientIdentityWF params
  | boot => exact initial_clientIdentityWF params
  | client _ added ih => exact addClient_clientIdentityWF ih added
  | queueClient _ added ih =>
    have identity := addClient_clientIdentityWF ih added
    exact identity
  | stepCandidate _ _ ran ih => exact command _ _ _ _ ih ran
  | @text q inputs client line next _ _ ran ih =>
    exact resultWF (runText_clientIdentityWF params inputs q client line false (delegate inputs) ih) ran
  | @argv q inputs client args next _ _ ran ih =>
    exact resultWF (runArgv_clientIdentityWF params inputs q client args false (delegate inputs) ih) ran
  | @lockEvent q next inputs event _ ran ih =>
    exact resultWF (runLockEvent_clientIdentityWF params inputs q event false (delegate inputs) ih) ran
  | @alertInput q next inputs input _ ran ih =>
    exact resultWF (runAlertInput_clientIdentityWF params inputs q input false (delegate inputs) ih) ran
  | @externalEvents q next inputs events _ ran ih =>
    exact resultWF (runExternalEvents_clientIdentityWF params inputs q events false (delegate inputs) ih) ran
  | @disconnect q next inputs client _ ran ih =>
    exact resultWF (disconnectClient_clientIdentityWF params inputs q client false (delegate inputs) ih) ran

private theorem runFamily_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {check : Bool} {result : Result} (before : Clients.ClientIdentityWF full.state)
    (raw : ∀ step, (if check then familyStepChecked params full inv cmd
        else (familyStep params full inv cmd false).map Except.ok) = some (.ok step) →
      Clients.ClientIdentityWF step.state)
    (ran : runFamily params full inv cmd check = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  unfold runFamily at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases ran
    · rename_i step selected
      have identity := raw step selected
      split at ran
      · cases status : step.status <;> simp only [status] at ran <;> cases ran <;> exact before
      · split at ran
        · cases status : step.status <;> simp only [checkFamily, status] at ran
          case outside => cases ran
          all_goals split at ran <;> cases ran <;> exact identity
        · cases status : step.status <;> simp only [publishFamily, status] at ran <;> cases ran <;> exact identity

private theorem publishJson_clientIdentityWF {full : Full} {step : Step} {result : Result} {check : Bool}
    (identity : Clients.ClientIdentityWF step.state)
    (ran : (if check then runJson full step else publishJson full step) = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  cases check
  · cases status : step.status <;> simp only [Bool.false_eq_true, ite_false, publishJson, status] at ran <;>
      cases ran <;> exact identity
  · cases status : step.status <;> simp only [ite_true, runJson, status] at ran
    case outside => cases ran
    all_goals split at ran <;> cases ran <;> exact identity

theorem executeCommand_clientIdentityWF_of {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {check omitProved : Bool} {result : Result} (before : Clients.ClientIdentityWF full.state)
    (family : ∀ (verified : Bool) step, (if verified then familyStepChecked params full inv cmd
        else (familyStep params full inv cmd false).map Except.ok) = some (.ok step) →
      Clients.ClientIdentityWF step.state)
    (panes : ∀ step, checkedPaneStep params full inv cmd = some step → Clients.ClientIdentityWF step.state)
    (disposition : ∀ step, windowDispositionStep params full inv cmd = some step →
      Clients.ClientIdentityWF step.state)
    (ran : executeCommand params full inv cmd check omitProved = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  cases row : coverageFor (Sessions.entryName cmd) with
  | none => simp [executeCommand, row, beyond, familyOutside] at ran
  | some covered =>
    cases covered with
    | outside reason => simp [executeCommand, row, beyond, familyOutside] at ran
    | modelled | partly _ =>
      simp only [executeCommand, row] at ran
      split at ran
      · exact runMaintenance_clientIdentityWF before ran
      split at ran
      · rw [runDisplayMessage_frame ran]
        exact before
      split at ran
      · exact runOptions_clientIdentityWF before ran
      · split at ran
        · exact runEnvironment_clientIdentityWF before ran
        · split at ran
          · exact runBuffer_clientIdentityWF before ran
          · split at ran
            · exact runClients_clientIdentityWF before ran
            · split at ran
              · exact runKeys_clientIdentityWF before ran
              · split at ran
                · exact publishDisposition_clientIdentityWF (disposition _ ‹_ = some _›) ran
                · split at ran
                  · exact publishJson_clientIdentityWF (panes _ ‹_ = some _›) ran
                  · exact runFamily_clientIdentityWF before (family _) ran

private theorem recalculateSizes_clock (g : Given) (step : Step) :
    (Sessions.recalculateSizes g step).state.clock = step.state.clock := by
  have window (step : Step) (id : Nat) : (Sessions.recalculateWindow g step id).state.clock = step.state.clock := by
    unfold Sessions.recalculateWindow
    cases windowById step.state id with
    | none => rfl
    | some w =>
      dsimp only
      split
      · rfl
      · split <;> rfl
  unfold Sessions.recalculateSizes
  split
  · have loop (ids : List Nat) (step : Step) :
        (ids.foldl (Sessions.recalculateWindow g) step).state.clock = step.state.clock := by
      induction ids generalizing step with
      | nil => rfl
      | cons id rest ih => exact (ih _).trans (window _ _)
    exact loop _ _
  · rfl

private theorem alertNavigation_clock (g : Given) (st : State) (s : Session) (previous : Bool) :
    st.clock ≤ (Alerts.navigation g st s previous).state.clock := by
  unfold Alerts.navigation
  cases selected : Alerts.nextAlert s previous with
  | none => exact Nat.le_refl _
  | some idx =>
    have ticked : st.clock ≤ (Sessions.select st s idx).1.clock := by
      unfold Sessions.select
      split
      · exact Nat.le_refl _
      · exact Nat.le_succ _
    dsimp only
    rw [recalculateSizes_clock]
    exact ticked

private theorem alertCommand_clock (p : Queue.Params) {st : State} {prep : Queue.Prepared} {step : Step}
    (ran : Queue.alertCommand p st prep = some step) : st.clock ≤ step.state.clock := by
  unfold Queue.alertCommand at ran
  dsimp only at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases hs : prep.target.session with
      | none => simp [hs] at ran
      | some sid =>
        cases hf : sessionById st sid with
        | none => simp [hs, hf] at ran
        | some s =>
          simp only [hs, hf, Bind.bind, Option.bind, Option.some.injEq] at ran
          rw [← ran]
          exact alertNavigation_clock p.given st s _

private theorem alertNavigateStep_clientIdentityWF (base : Queue.Params) {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {inv : Invocation} {step : Step}
    (before : Clients.ClientIdentityWF st) (ran : alertNavigateStep base st data prep inv = some step) :
    Clients.ClientIdentityWF step.state := by
  apply clientIdentityWF_of_created before (congrArg (List.map Client.created) (alertNavigateStep_clients base ran))
  unfold alertNavigateStep at ran
  dsimp only at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases hr : Sessions.resolve base.given st inv (prep.command.flag 't')
        (if prep.command.name == Parse.bytes "select-window" then .window else .session) with
      | error errStep =>
        simp only [hr, Option.some.injEq] at ran
        subst step
        simpa only [resolve_error_state _ _ _ _ _ _ hr] using Nat.le_refl st.clock
      | ok target =>
        simp only [hr] at ran
        cases hs : target.session with
        | none => simp only [hs, Option.some.injEq] at ran; subst step; exact Nat.le_refl _
        | some sid => simp only [hs] at ran; exact alertCommand_clock base ran

private theorem stageCommandEvents_clientIdentityWF (p : Queue.Params) (before : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (step : Step) (occurrences : List Events.Occurrence) (extra : List Hooks.Payload)
    (identity : Clients.ClientIdentityWF step.state) :
    Clients.ClientIdentityWF (Queue.stageCommandEvents p before data prep step occurrences extra).1.state :=
  clientIdentityWF_of_created identity
    (congrArg (List.map Client.created) (stageCommandEvents_info p before data prep step occurrences extra).1)
    (Nat.le_of_eq (commandAlertEffects_clock p before data prep step occurrences).symm)

private theorem finalizeDelegateResult_clientIdentityWF (params : Params) (inputs : QueueInputs)
    (keys : Keys.Store) (st : State) (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation)
    (result : Result) (before : Clients.ClientIdentityWF st) (after : Clients.ClientIdentityWF result.full.state) :
    Clients.ClientIdentityWF (finalizeDelegateResult params inputs keys st data prep inv result).1.state := by
  unfold finalizeDelegateResult
  dsimp only
  split
  · exact before
  · split
    · exact before
    · split
      · exact before
      · split
        · exact before
        · apply stageCommandEvents_clientIdentityWF
          unfold resizeCommand
          dsimp only [asStep]
          exact applyResizePlan_clientIdentityWF _ _ _ after

private theorem finishSpecialStep_clientIdentityWF (params : Params) (st : State) (data : Queue.QueueData)
    (base : Queue.Params) (prep : Queue.Prepared) (inv : Invocation) (step : Step) (next : Queue.QueueData)
    (before : Clients.ClientIdentityWF st) (after : Clients.ClientIdentityWF step.state) :
    Clients.ClientIdentityWF (finishSpecialStep params st data base prep inv step next).1.state := by
  unfold finishSpecialStep
  cases step.status with
  | outside _ => exact after
  | ok | error =>
    dsimp only
    split
    · exact stageCommandEvents_clientIdentityWF _ _ _ _ _ _ _ after
    · exact before

theorem queueDelegateWithCheck_clientIdentityWF_of (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    {st : State} {data : Queue.QueueData} {prep : Queue.Prepared} {inv : Invocation}
    {step : Step} {next : Queue.QueueData} {check omitProved : Bool}
    (before : Clients.ClientIdentityWF st)
    (command : ∀ result, queuedCommandWith id params st data prep inv inputs keys check omitProved = .step result →
      Clients.ClientIdentityWF result.full.state)
    (ran : queueDelegateWithCheck check params inputs keys st data prep inv omitProved = some (step, next)) :
    Clients.ClientIdentityWF step.state := by
  let base := delegateParams params inputs keys st data
  let full := queueFull st data keys
  have resultState {pair : Step × Queue.QueueData} (picked : some pair = some (step, next))
      (holds : Clients.ClientIdentityWF pair.1.state) : Clients.ClientIdentityWF step.state :=
    have same : pair.1 = step := congrArg Prod.fst (Option.some.inj picked)
    same ▸ holds
  have monitor (pair : Step × Queue.QueueData) (h : Queue.monitorStep base st data prep = some pair) :
      Clients.ClientIdentityWF (finishSpecialStep params st data base prep inv pair.1 pair.2).1.state := by
    obtain ⟨raw, queue⟩ := pair
    exact finishSpecialStep_clientIdentityWF _ _ _ _ _ _ _ _ before
      (clientIdentityWF_of_created before (congrArg (List.map Client.created) (monitorStep_clients base h))
        (Nat.le_of_eq (monitorStep_clock base h).symm))
  have showHooks (pair : Step × Queue.QueueData) (h : Queue.hookShowStep base st data prep = some pair) :
      Clients.ClientIdentityWF (finishSpecialStep params st data base prep inv pair.1 pair.2).1.state := by
    obtain ⟨raw, queue⟩ := pair
    exact finishSpecialStep_clientIdentityWF _ _ _ _ _ _ _ _ before ((hookShowStep_preserves base h).1.symm ▸ before)
  let navigateResult (raw : Step) : Step × Queue.QueueData :=
    match raw.status with
    | .outside _ => (raw, data)
    | .ok | .error =>
      let navFull : Full :=
        { full with state := raw.state, environment := reconcileEnvironment raw.state full.environment }
      finalizeDelegateResult params inputs keys st data prep inv (familyResult navFull raw)
  have navigate (raw : Step) (selected : alertNavigateStep base st data prep inv = some raw) :
      Clients.ClientIdentityWF (navigateResult raw).1.state := by
    have live := alertNavigateStep_clientIdentityWF base before selected
    cases status : raw.status with
    | outside _ => simpa only [navigateResult, status] using live
    | ok | error =>
      simp only [navigateResult, status]
      exact finalizeDelegateResult_clientIdentityWF _ _ _ _ _ _ _ _ before live
  unfold queueDelegateWithCheck at ran
  dsimp only at ran
  split at ran
  · cases ran
    exact before
  · split at ran
    · rename_i raw queue selected
      exact resultState ran (monitor (raw, queue) selected)
    · split at ran
      · rename_i raw queue selected
        exact resultState ran (showHooks (raw, queue) selected)
      · split at ran
        · rename_i raw selected
          cases status : raw.status <;>
            simp only [status] at ran <;>
            apply resultState ran <;>
            simpa only [navigateResult, status] using navigate raw selected
        · cases ran
          exact before
  · rename_i result dispatched
    split at ran
    · cases ran
      exact before
    · split at ran
      · rename_i raw queue selected
        split at selected
        · exact resultState ran (showHooks (raw, queue) selected)
        · cases selected
      · split at ran
        · rename_i raw selected
          cases status : raw.status <;>
            simp only [status] at ran <;>
            apply resultState ran <;>
            simpa only [navigateResult, status] using navigate raw selected
        · exact resultState ran
            (finalizeDelegateResult_clientIdentityWF _ _ _ _ _ _ _ _ before (command _ dispatched))

theorem dispatchCandidate_clientIdentityWF_of_execute {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {result : Result} {check omitProved : Bool} (before : Clients.ClientIdentityWF full.state)
    (command : ∀ cmd, execute params full inv cmd check omitProved = .step result →
      Clients.ClientIdentityWF result.full.state)
    (ran : dispatchCandidate params full inv argv check omitProved = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  unfold dispatchCandidate at ran
  split at ran
  · exact diagnose_clientIdentityWF before ran
  · exact command _ ran

theorem liveQueueParams_clientIdentityWF_of (params : Params) (inputs : QueueInputs) (omitProved : Bool)
    (command : ∀ params full inv cmd result, Clients.ClientIdentityWF full.state →
      execute params full inv cmd true omitProved = .step result → Clients.ClientIdentityWF result.full.state) :
    QueuePreservesClientIdentity params inputs omitProved := by
  intro config p q st data prep inv step next before ran
  change queueDelegateWithCheck true config inputs q.keys st data prep inv omitProved = some (step, next) at ran
  apply queueDelegateWithCheck_clientIdentityWF_of config inputs q.keys before _ ran
  intro result queued
  unfold queuedCommandWith at queued
  dsimp only at queued
  split at queued
  · exact command _ _ _ _ _ before queued
  · exact dispatchCandidate_clientIdentityWF_of_execute before (fun cmd => command _ _ _ cmd _ before) queued

theorem reachable_clientIdentityWF_of_execute {params : Params} {full : Full}
    (command : ∀ params full inv cmd result, Clients.ClientIdentityWF full.state →
      execute params full inv cmd true false = .step result → Clients.ClientIdentityWF result.full.state)
    (reached : Reachable params full) : Clients.ClientIdentityWF full.state :=
  reachable_clientIdentityWF_of
    (fun inputs => liveQueueParams_clientIdentityWF_of params inputs false command)
    (fun _ _ _ _ before ran =>
      dispatchCandidate_clientIdentityWF_of_execute before (fun cmd => command _ _ _ cmd _ before) ran)
    reached

theorem reachable_clientIdentityWF_of_raw {params : Params} {full : Full}
    (family : ∀ params full inv cmd checked step, Clients.ClientIdentityWF full.state →
      familyStep params full inv cmd checked = some step → Clients.ClientIdentityWF step.state)
    (floating : ∀ params full inv cmd step, Clients.ClientIdentityWF full.state →
      floatingStep params full inv cmd = some step → Clients.ClientIdentityWF step.state)
    (disposition : ∀ params full inv cmd step, Clients.ClientIdentityWF full.state →
      windowDispositionStep params full inv cmd = some step → Clients.ClientIdentityWF step.state)
    (reached : Reachable params full) : Clients.ClientIdentityWF full.state := by
  apply reachable_clientIdentityWF_of_execute _ reached
  intro params full inv cmd result before ran
  obtain ⟨raw, ran, settled⟩ := execute_step ran
  suffices h : Clients.ClientIdentityWF raw.full.state by
    rcases settled with rfl | rfl
    · exact h
    · obtain ⟨styles, eq⟩ := settleState_eq (formatContext params raw.full.environment) _ full.state raw.full.state
      show Clients.ClientIdentityWF (settleState _ _ _ _)
      rw [eq]
      exact ⟨h.distinct, h.bounded⟩
  apply executeCommand_clientIdentityWF_of before _ _ (fun _ => disposition _ _ _ _ _ before) ran
  · intro checked step chosen
    cases checked
    · simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at chosen
      obtain ⟨raw, rawRan, same⟩ := chosen
      exact Except.ok.inj same ▸ family _ _ _ _ false raw before rawRan
    · exact family _ _ _ _ true step before (familyStepChecked_legacy chosen)
  · intro step ran
    unfold checkedPaneStep at ran
    cases chosen : floatingStep params full inv cmd with
    | none => exact jsonLayout_clientIdentityWF before (by simpa only [chosen, Option.orElse] using ran)
    | some raw =>
      simp only [chosen, Option.orElse_some, Option.some.injEq] at ran
      rw [← ran]
      exact floating _ _ _ _ _ before chosen

end Tmuxspec.Server.Exec
