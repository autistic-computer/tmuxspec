import Tmuxspec.Find.IdThm
import Tmuxspec.Server.ExecCoverageFirstCases
import Tmuxspec.Server.ExecCoverageForms
import Tmuxspec.Server.ExecGroupsOKThm
import Tmuxspec.Server.ExecReadOnlyDispatch
import Tmuxspec.Server.SizesThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open CoverageScenes

theorem deleteBuffer_noFault (store : Buffers.Store) (name : Option Bytes) :
    (Buffers.delete_buffer store name).fault = none := by
  unfold Buffers.delete_buffer Buffers.requireForChange Buffers.requireBuffer
  split <;> rfl

theorem delete_buffer_steps (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Sessions.entryName cmd = bytes "delete-buffer") :
    outcomeSteps (runBuffer params full inv cmd) = true := by
  have prepared : prepareBuffer params full inv cmd =
      .ok (bufferTarget params full inv,
        { limit := bufferLimit params full, now := full.state.clock
          allowStdio := (inv.client.bind (full.state.clients[·]?)).all (fun c => !c.control && c.session.isNone)
          expand := fun vars fmt => (bufferFormat params full inv vars fmt).getD [] }) := by
    unfold prepareBuffer bufferContext
    rw [name]
    simp [bytes_beq, Pure.pure, Except.pure, Bind.bind, Except.bind]
  have bufferName : Buffers.entryName cmd = bytes "delete-buffer" := name
  simp [bytes_beq, runBuffer, prepared, Buffers.run, bufferName,
    deleteBuffer_noFault, outcomeSteps, complete]

theorem start_server_steps (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Sessions.entryName cmd = bytes "start-server") :
    outcomeSteps (runClients params full inv cmd) = true := by
  have handled : Clients.handles (bytes "start-server") = true := by decide +kernel
  have decoded : (String.fromUTF8? (ByteArray.mk (bytes "start-server").toArray)).getD "" =
    "start-server" := by decide +kernel
  have blocked : Clients.readOnlyCommand (bytes "start-server") = false := by decide +kernel
  have noExits (g : Given) (name : Bytes) (st : State) :
      Clients.scheduleSessionExits g name ({ change := Clients.unchanged st } : Clients.Result st) =
        { change := Clients.unchanged st } :=
    Clients.scheduleSessionExits_sameClientCount g name _ rfl
  unfold runClients
  rw [name]
  simp only [Clients.runDetailed, name, handled, decoded, Bool.not_true, Bool.false_eq_true, ite_false]
  cases readOnly : (Clients.callingClient (clientSnapshot full params).state inv).any
    (fun c => Clients.clientHas c "read-only") <;>
    simp [bytes_beq, blocked, clientCommand, Locks.handled, Locks.Result.step, refreshLockTimer, Clients.runDetailed,
      name, handled, decoded, Clients.Result.step, Clients.fail, Clients.failed,
      Clients.success, Sessions.failure, outcomeSteps, noExits]

private def ordinary (step : Step) : Prop :=
  step.status = .ok ∨ step.status = .error

private theorem best_client_attached (srv : Find.Server) (s : Find.Session) (i : Nat)
    (found : Find.Resolution.bestClient srv s = some i) :
    (srv.clients[i]?).any (·.session.isSome) = true := by
  unfold Find.Resolution.bestClient at found
  obtain ⟨row, ran, rfl⟩ := Option.map_eq_some_iff.mp found
  let test := fun p : Find.Client × Nat => p.1.session.isSome &&
    (s.attached == 0 || p.1.session == some s.id)
  let better := fun (p q : Find.Client × Nat) => Find.Resolution.newer p.1.activity q.1.activity
  have mem := (Find.Strong.fold_best_mem test better srv.clients.zipIdx none ran).resolve_right (by simp)
  have attached := (Bool.and_eq_true_iff.mp
    (Find.Strong.fold_best_accepts test better srv.clients.zipIdx none (by simp) ran)).1
  obtain ⟨c, j⟩ := row
  have atClient := List.mk_mem_zipIdx_iff_getElem?.mp mem
  simpa only [atClient, Option.any_some, test] using attached

private theorem find_client_attached (srv : Find.Server) (ctx : Find.Context)
    (target : Option Bytes) (i : Nat) (found : Find.findClient srv ctx target = some i) :
    (srv.clients[i]?).any (·.session.isSome) = true := by
  have fromSession (candidate : Option Find.Session)
      (got : candidate.bind (Find.Resolution.bestClient srv) = some i) :
      (srv.clients[i]?).any (·.session.isSome) = true := by
    obtain ⟨s, _, best⟩ := Option.bind_eq_some_iff.mp got
    exact best_client_attached srv s i best
  cases target with
  | none =>
    change Find.Resolution.currentClient srv ctx = some i at found
    unfold Find.Resolution.currentClient at found
    cases hc : ctx.client with
    | none =>
      simp only [hc, Find.Resolution.clientAt, Option.bind_none] at found
      exact fromSession _ found
    | some key =>
      cases atClient : Find.Resolution.clientAt srv (some key) with
      | none =>
        simp only [hc, atClient] at found
        exact fromSession _ found
      | some c =>
        simp only [hc, atClient] at found
        split at found
        · cases found
          simp only [Find.Resolution.clientAt, Option.bind_some] at atClient
          rw [atClient]
          exact ‹c.session.isSome = true›
        · split at found <;> exact fromSession _ found
  | some text =>
    simp only [Find.findClient] at found
    obtain ⟨⟨c, key⟩, selected, rfl⟩ := Option.map_eq_some_iff.mp found
    have atClient := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some selected)
    have matched := List.find?_some selected
    rw [atClient]
    exact (Bool.and_eq_true_iff.mp matched).1

private theorem lock_selected_steps (g : Given) (st : State) (inv : Invocation)
    (scope : Locks.Scope) (events : List Bytes)
    (attached : ∀ row ∈ st.clients.zipIdx, Locks.selected scope row = true →
      row.1.session.isSome = true) :
    ordinary ((Locks.withResize (Locks.lockSelected g st scope events) (Locks.resize g)).step inv) := by
  have noUnattached : st.clients.zipIdx.any (fun row => Locks.selected scope row && !row.1.control &&
      !Clients.clientHas row.1 "suspended" && row.1.session.isNone) = false := by
    apply Bool.eq_false_iff.mpr
    intro existsUnattached
    obtain ⟨row, mem, selected⟩ := List.any_eq_true.mp existsUnattached
    simp only [Bool.and_eq_true] at selected
    have present := attached row mem selected.1.1.1
    cases h : row.1.session <;> simp [h] at present selected
  let locked := (Locks.lockChanges g st scope).state
  obtain ⟨plan, planned⟩ := Sizes.planResize_total g locked (locked.windows.map Window.id)
  dsimp only [locked] at planned
  apply Or.inl
  simp [Locks.lockSelected, noUnattached, Locks.withResize, Locks.resize, planned,
    Locks.Result.step, Clients.Result.step, Locks.rebase]

theorem lock_commands_steps (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (named : Sessions.entryName cmd = bytes "lock-client" ∨
      Sessions.entryName cmd = bytes "lock-server") :
    outcomeSteps (runClients params full inv cmd) = true := by
  let st := (clientSnapshot full params).state
  let g := given params full
  have handled : Locks.handled (Sessions.entryName cmd) = true := by
    rcases named with name | name <;> rw [name] <;> decide +kernel
  have selected : ∃ result, Locks.run g st inv cmd = some result ∧
      ordinary ((Locks.withResize result (Locks.resize g)).step inv) := by
    rcases named with name | name
    · have decode := show (bytes "lock-client" == bytes "lock-client") = true by decide +kernel
      have clientLock : Locks.handled (bytes "lock-client") = true := by decide +kernel
      simp only [Locks.run, name, clientLock, Bool.not_true, Bool.false_eq_true, ite_false, decode,
        ite_true, Id.run, Pure.pure]
      cases chosen : Clients.lookupClient g st inv (Sessions.flag cmd 't') with
      | error msg => exact ⟨_, rfl, Or.inr rfl⟩
      | ok row =>
        obtain ⟨i, c⟩ := row
        have found : ∃ key, Clients.currentClient g st inv (Sessions.flag cmd 't') = some key ∧
            st.clients[key]? = some c ∧ key = i := by
          unfold Clients.lookupClient at chosen
          cases client : Clients.currentClient g st inv (Sessions.flag cmd 't') with
          | none => simp [client] at chosen
          | some key =>
            cases atClient : st.clients[key]? with
            | none => simp [client, atClient] at chosen
            | some saved =>
              simp [client, atClient] at chosen
              obtain ⟨rfl, rfl⟩ := chosen
              exact ⟨_, rfl, atClient, rfl⟩
        obtain ⟨key, client, atClient, sameIndex⟩ := found
        subst i
        have attached := find_client_attached (toFind g st) ⟨inv.client, inv.current⟩
          ((Sessions.flag cmd 't').map Parse.Lex.cString) key client
        have live : c.session.isSome = true := by simpa [toFind, atClient, findClient] using attached
        refine ⟨_, rfl, lock_selected_steps g st inv (.client key) _ ?_⟩
        rintro ⟨other, index⟩ mem choose
        have same : index = key := beq_iff_eq.mp choose
        subst index
        have same := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp mem).symm.trans atClient)
        exact same.symm ▸ live
    · have decode := show (bytes "lock-server" == bytes "lock-client") = false by decide +kernel
      have notSession : (bytes "lock-server" == bytes "lock-session") = false := by decide +kernel
      have serverLock : Locks.handled (bytes "lock-server") = true := by decide +kernel
      simp only [Locks.run, name, serverLock, Bool.not_true, Bool.false_eq_true, ite_false, decode,
        notSession, Id.run, Pure.pure]
      exact ⟨_, rfl, lock_selected_steps g st inv .server _ (fun _ _ h => h)⟩
  obtain ⟨result, ran, status⟩ := selected
  have chosen : clientCommand g st inv cmd (full.keys.tables.map Prod.fst) =
      some (Locks.withResize result (Locks.resize g)) := by
    simp only [clientCommand, handled, ite_true, ran, Option.map_some]
  have permitted : (Sessions.entryName cmd == bytes "attach-session" &&
      Sessions.has cmd 'x') = false := by
    rcases named with name | name <;> simp [name, bytes_beq]
  unfold runClients
  simp only [permitted, Bool.false_eq_true, ite_false]
  simp only [show clientCommand (given params full) (clientSnapshot full params).state inv cmd
    (full.keys.tables.map Prod.fst) = some (Locks.withResize result (Locks.resize g)) from chosen]
  rcases status with status | status <;> simp only [status, outcomeSteps]

theorem clear_prompt_history_steps (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (name : Sessions.entryName cmd = bytes "clear-prompt-history") :
    outcomeSteps (runMaintenance params full inv cmd) = true := by
  have decoded : Panes.textOf (Sessions.entryName cmd) = "clear-prompt-history" := by
    rw [name]
    decide +kernel
  have status : ordinary
      (Maintenance.perform (givenForCommand params full inv cmd) full.state inv cmd) := by
    unfold Maintenance.perform
    dsimp only
    split
    · exact Or.inr rfl
    · simp only [decoded, Maintenance.promptHistory, ite_true]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
  unfold runMaintenance Maintenance.run
  rcases status with status | status <;>
    simp [status, publishFamily, outcomeSteps]

private theorem target_ordinary {g : Given} {st : State} (wf : Server.WellFormed st)
    (inv : Invocation) (cmd : Parse.Cmd) (key : Char) (kind : Find.FindType) (flags : Find.Flags)
    (next : Find.FindState → Step) (found : ∀ t, ordinary (next t)) :
    ordinary (Panes.withTarget g st inv cmd key kind flags next) := by
  unfold Panes.withTarget
  split
  · exact found _
  · unfold Panes.failedTarget
    split <;> exact Or.inr rfl
  · exact (resolve_wellFormed_ne_fatal wf inv (Panes.flag cmd key) kind flags ‹_›).elim

private theorem window_ordinary {g : Given} {st : State} (wf : Server.WellFormed st)
    (inv : Invocation) (cmd : Parse.Cmd) (kind : Find.FindType)
    (next : Find.FindState → Window → Step) (found : ∀ t w, ordinary (next t w)) :
    ordinary (Panes.withWindow g st inv cmd kind next) := by
  apply target_ordinary wf
  intro t
  split
  · exact found _ _
  · exact Or.inr rfl

private theorem without_zoom (cmd : Parse.Cmd) :
    Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'Z']) 'Z' = false := by
  cases cmd with
  | mk index line group flags args =>
    have removed : ((flags.filter fun p => ![Parse.Args.ascii 'Z'].contains p.1).find?
        (fun p => p.1 == Parse.Args.ascii 'Z')) = none := by
      apply List.find?_eq_none.mpr
      intro p kept
      have h := (List.mem_filter.mp kept).2
      simpa using h
    simp only [Panes.has, Panes.flagUse, Panes.withoutFlags, removed, Option.map_none, Option.any_none]

private theorem last_pane_ordinary {g : Given} {st : State} (wf : Server.WellFormed st)
    (inv : Invocation) (cmd : Parse.Cmd) (noZoom : Panes.has cmd 'Z' = false) :
    ordinary (Panes.lastPane g st inv cmd) := by
  apply window_ordinary wf
  intro t w
  simp only [noZoom, Bool.false_eq_true, ite_false, Panes.lastSelection]
  split
  · exact Or.inr rfl
  · unfold Panes.inputControl
    split
    · exact Or.inl rfl
    · unfold Panes.selectId
      split <;> exact Or.inl rfl

private theorem apply_swap_ordinary (st : State) (src dst : Window) (a b : Pane) (detached : Bool) :
    ordinary (Panes.applySwap st src dst a b detached) := by
  unfold Panes.applySwap
  split
  · exact Or.inl rfl
  · split <;> exact Or.inl rfl

private theorem swap_pane_ordinary {g : Given} {st : State} (wf : Server.WellFormed st)
    (inv : Invocation) (cmd : Parse.Cmd) (noZoom : Panes.has cmd 'Z' = false) :
    ordinary (Panes.swapPane g st inv cmd) := by
  apply target_ordinary wf
  intro s
  apply window_ordinary wf
  intro t w
  simp only [noZoom, Bool.false_eq_true, ite_false]
  split
  · exact Or.inr rfl
  · exact apply_swap_ordinary _ _ _ _ _ _

private theorem rotate_window_ordinary {g : Given} {st : State} (wf : Server.WellFormed st)
    (inv : Invocation) (cmd : Parse.Cmd) (noZoom : Panes.has cmd 'Z' = false) :
    ordinary (Panes.rotateWindow g st inv cmd) := by
  apply window_ordinary wf
  intro t w
  exact Or.inl rfl

private def totalPaneEdits : List String :=
  ["last-pane", "rotate-window", "swap-pane"]

private theorem pane_run_args_no_zoom (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (named : Panes.textOf (Panes.entryName cmd) ∈ totalPaneEdits) :
    Panes.has (Panes.paneRunArgs g st inv cmd).2 'Z' = false := by
  have edit (name : String) (h : name ∈ totalPaneEdits) :
      (name == "split-window") = false ∧ (name == "list-panes" || name == "display-message") = false := by
    simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide
  obtain ⟨notSplit, notRead⟩ := edit _ named
  unfold Panes.paneRunArgs Panes.zoomFastPath Panes.zoomReadOnly Panes.zoomArguments
  simp only [notRead, notSplit, Bool.false_eq_true, ite_false]
  cases zoom : Panes.has cmd 'Z'
  · simp only [Bool.not_false, Bool.true_and]
    split <;> exact zoom
  · simp only [zoom, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
    exact without_zoom cmd

private theorem plain_pane_edit (g : Given) {st : State} (wf : Server.WellFormed st)
    (inv : Invocation) (cmd : Parse.Cmd)
    (named : Panes.textOf (Panes.entryName cmd) ∈ totalPaneEdits) :
    ∃ raw, Panes.runWithGroups g st inv cmd = some raw ∧ ordinary raw ∧ Server.WellFormed raw.state := by
  let args := Panes.paneRunArgs g st inv cmd
  have noZoom := pane_run_args_no_zoom g st inv cmd named
  have handler : ∃ exec, Panes.groupedExecutor st (Panes.textOf (Panes.entryName cmd)) = some exec ∧
      ordinary (exec args.1 st inv args.2) ∧ Server.WellFormed (exec args.1 st inv args.2).state := by
    simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with name | name | name
    · exact ⟨Panes.lastPane, by simp [name, Panes.groupedExecutor, Panes.executor],
        last_pane_ordinary wf inv _ noZoom, (Panes.lastPane_preserves _ inv _ wf).wf wf⟩
    · exact ⟨Panes.rotateWindow, by simp [name, Panes.groupedExecutor, Panes.executor],
        rotate_window_ordinary wf inv _ noZoom, (Panes.rotateWindow_preserves _ inv _ wf).wf wf⟩
    · exact ⟨Panes.swapPane, by simp [name, Panes.groupedExecutor, Panes.executor],
        swap_pane_ordinary wf inv _ noZoom, Panes.swapPane_wellFormed wf⟩
  obtain ⟨exec, chosen, status, shape⟩ := handler
  have notToggle : Panes.isZoomToggle cmd = false := by
    simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with name | name | name <;> simp [Panes.isZoomToggle, name]
  let body := exec args.1 st inv args.2
  change ordinary body at status
  let finished := Panes.finish st (Panes.textOf (Panes.entryName cmd)) body
  refine ⟨Panes.paneTransition g st inv cmd exec, by simp [Panes.runWithGroups, chosen], ?_, ?_⟩
  simp only [Panes.paneTransition, notToggle, Bool.false_eq_true, ite_false,
    Panes.completePaneStep]
  · have done : ordinary finished := by
      rcases status with ok | err
      · exact Or.inl (by simp [finished, Panes.finish, ok])
      · exact Or.inr (by simp [finished, Panes.finish, err] <;> split <;> exact err)
    change ordinary (Panes.decoratePaneStep g st inv cmd finished)
    unfold Panes.decoratePaneStep
    split
    · exact done
    · have notSplit : (Panes.textOf (Panes.entryName cmd) == "split-window") = false := by
        simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at named
        rcases named with name | name | name <;> simp [name]
      rcases done with ok | err
      · simp only [Panes.finishZoomPlan, ok, Id.run, Pure.pure, beq_self_eq_true,
          Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, notSplit, Bool.false_and]
        split <;> simp [ordinary, Panes.success, ok]
      · simp only [Panes.finishZoomPlan, err, Id.run, Pure.pure, reduceCtorEq,
          Bool.false_eq_true, ite_false, notSplit, Bool.false_and]
        repeat' first | exact Or.inr rfl | exact Or.inr err | exact Or.inl rfl | split
  · simp only [Panes.paneTransition, notToggle, Bool.false_eq_true, ite_false,
      Panes.completePaneStep]
    exact decoratePaneStep_wellFormed wf (Panes.finish_property wf shape)

private theorem last_pane_mixed_ordinary {g : Given} {st : State} (wf : Server.WellFormed st)
    (inv : Invocation) (cmd : Parse.Cmd) (w : Window) (l : Floating.Layout) :
    ordinary (Panes.floatEditSelect g st inv cmd w l false) := by
  have status := last_pane_ordinary (g := g) wf inv _ (without_zoom cmd)
  unfold Panes.floatEditSelect
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, Id.run, Pure.pure]
  repeat' first | exact status | exact Or.inl rfl | split

private theorem rotate_window_mixed_ordinary {g : Given} {st : State} (wf : Server.WellFormed st)
    (inv : Invocation) (cmd : Parse.Cmd) (w : Window) (l : Floating.Layout) :
    ordinary (Panes.rotateMixed g st inv cmd w l) := by
  have status := rotate_window_ordinary (g := g) wf inv _ (without_zoom cmd)
  unfold Panes.rotateMixed
  dsimp only [Id.run, Pure.pure]
  split <;> exact status

private theorem swap_pane_mixed_ordinary (g : Given) (st : State) (cmd : Parse.Cmd)
    (src dst : Window) (a b : Pane) :
    ordinary (Panes.swapMixed g st cmd src dst a b) := by
  unfold Panes.swapMixed
  dsimp only [Id.run, Pure.pure]
  repeat' first | exact Or.inr rfl | exact Or.inl rfl | apply apply_swap_ordinary | split

private theorem mixed_pane_edit {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {raw : Step} (wf : Server.WellFormed st)
    (named : Panes.textOf (Panes.entryName cmd) ∈ totalPaneEdits)
    (ran : Panes.floatTransition g st inv cmd = some raw) :
    ordinary raw := by
  let given := Panes.floatingTargetGiven g st cmd
  simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at named
  rcases named with name | name | name
  · cases hit : Panes.zoomTarget given st inv cmd 't' .window with
    | none => simp [Panes.floatTransition, name, given, hit] at ran
    | some target =>
      obtain ⟨t, w⟩ := target
      cases layout : w.floating with
      | none => simp [Panes.floatTransition, name, given, hit, layout] at ran
      | some l =>
        simp [Panes.floatTransition, name, given, hit, layout] at ran
        rw [← ran]
        exact last_pane_mixed_ordinary wf _ _ _ _
  · cases hit : Panes.zoomTarget given st inv cmd 't' .window with
    | none => simp [Panes.floatTransition, name, given, hit] at ran
    | some target =>
      obtain ⟨t, w⟩ := target
      cases layout : w.floating with
      | none => simp [Panes.floatTransition, name, given, hit, layout] at ran
      | some l =>
        simp [Panes.floatTransition, name, given, hit, layout] at ran
        rw [← ran]
        exact rotate_window_mixed_ordinary wf _ _ _ _
  · cases hit : Panes.zoomTarget given st inv cmd 't' .pane with
    | none => simp [Panes.floatTransition, name, given, hit] at ran
    | some target =>
      obtain ⟨t, dst⟩ := target
      cases source : Panes.zoomTarget given st inv cmd 's' .pane { defaultMarked := true } with
      | none => simp [Panes.floatTransition, name, given, hit, source] at ran
      | some origin =>
        obtain ⟨s, src⟩ := origin
        cases pane : s.pane.bind (paneIn src) with
        | none => simp [Panes.floatTransition, name, given, hit, source, pane] at ran
        | some a =>
          by_cases tiled : src.floating = none ∧ dst.floating = none
          · simp [Panes.floatTransition, name, given, hit, source, pane, tiled] at ran
          · cases point : paneIn dst (t.pane.getD dst.focus.active) with
            | none => simp [Panes.floatTransition, name, given, hit, source, pane, tiled, point] at ran
            | some b =>
              simp [Panes.floatTransition, name, given, hit, source, pane, tiled, point] at ran
              rw [← ran]
              exact swap_pane_mixed_ordinary _ _ _ _ _ _ _

private theorem floating_pane_edit {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (wf : Server.WellFormed full.state)
    (named : Panes.textOf (Panes.entryName cmd) ∈ totalPaneEdits)
    (ran : floatingStep params full inv cmd = some raw) :
    ordinary raw := by
  have safe : floatingUnsafeReason (givenForCommand params full inv cmd) full.state inv cmd = none := by
    simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with name | name | name <;>
      simp [floatingUnsafeReason, panes_entryName_eq, name]
  unfold floatingStep at ran
  dsimp only at ran
  split at ran
  · contradiction
  · split at ran
    · rw [safe] at ran
      obtain ⟨step, transition, rfl⟩ := Option.map_eq_some_iff.mp ran
      have status := mixed_pane_edit wf named transition
      unfold Panes.finishFloating
      rcases status with ok | err
      · exact Or.inl (by simp [Panes.finish, ok])
      · unfold Panes.finish
        simp only [err]
        repeat' first | exact Or.inr rfl | split
    · contradiction

private theorem pane_edit_steps {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (reached : Reachable params full) (name : String)
    (key : Sessions.entryName cmd = bytes name) (listed : name ∈ totalPaneEdits) :
    outcomeSteps (executeCommand params full inv cmd) = true := by
  have wf := (reachable_wellFormed reached).server
  have textName : Panes.textOf (Panes.entryName cmd) = name := by
    rw [← panes_entryName_eq, key]
    simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl <;> decide +kernel
  have named : Panes.textOf (Panes.entryName cmd) ∈ totalPaneEdits := textName.symm ▸ listed
  have noJson : jsonLayout params full inv cmd = none := by
    simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl <;> simp [jsonLayout, key, bytes_beq, bytes_eq_iff]
  have route : executeCommand params full inv cmd =
      match floatingStep params full inv cmd with
      | some raw => runJson full raw
      | none => runFamily params full inv cmd := by
    have covered : coverageFor (Sessions.entryName cmd) = some .modelled := by
      rw [key]
      simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl <;> decide +kernel
    have checked : checkedPaneStep params full inv cmd = floatingStep params full inv cmd := by
      unfold checkedPaneStep
      rw [noJson]
      cases floatingStep params full inv cmd <;> rfl
    simp only [executeCommand, covered, checked, Bool.not_false, Bool.and_self, ite_true,
      Bool.false_and, Bool.true_and]
    simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl <;>
      simp [key, bytes_beq, bytes_eq_iff, Maintenance.handled, isOptions, isOptionShow, isEnvironment,
        isBuffer, routesToClients, isClientCommand, isKeys, Keys.isSend, windowDispositionStep,
        windowDispositionTarget, windowDispositionCommand] <;>
      cases floatingStep params full inv cmd <;> rfl
  rw [route]
  cases handled : floatingStep params full inv cmd with
  | some raw =>
    have shape := (floatingStep_wellFormed wf (reachable_groupsOK reached) handled).1
    rcases floating_pane_edit wf named handled with status | status <;>
      simp [runJson, status, @decide_eq_true _ (Sessions.decideState raw.state) shape, outcomeSteps]
  | none =>
    obtain ⟨raw, ran, status, shape⟩ :=
      plain_pane_edit (givenForCommand params full inv cmd) wf inv cmd named
    have checked : familyStepChecked params full inv cmd = some (.ok raw) := by
      simp only [familyStepChecked, ran]
      simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl <;>
        simp [Sessions.runWithGroupsChecked, Sessions.groupCommand, Sessions.command,
          key, bytes_beq, bytes_eq_iff]
    have restriction : familyRestriction inv cmd = none := by
      simp only [totalPaneEdits, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl <;> simp [familyRestriction, key, bytes_beq]
    cases readOnly : isFamilyReadOnly cmd <;> rcases status with status | status <;>
      simp [runFamily, restriction, checked, readOnly, status, checkFamily,
        @decide_eq_true _ (Sessions.decideState raw.state) shape, outcomeSteps]

theorem show_environment_steps (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (reached : Reachable params full) (name : Sessions.entryName cmd = bytes "show-environment") :
    outcomeSteps (runEnvironment params full inv cmd) = true := by
  have envName : Env.Command.entryName cmd = bytes "show-environment" := name
  have lifted (t : Find.FindState) (h : target params full inv cmd .session true = .ok t) :
      outcomeSteps (runEnvironment params full inv cmd) = true := by
    unfold runEnvironment environmentReply
    simp only [h, Bind.bind, Except.bind, Pure.pure, Except.pure, name, Env.run, envName]
    simp [bytes_beq, outcomeSteps, complete]
  cases raw : target params full inv cmd .session true with
  | ok found => exact lifted found raw
  | error failure =>
    cases failure with
    | error msg => simp only [runEnvironment, environmentReply, raw, Bind.bind, Except.bind, diagnose]; rfl
    | outside reason =>
      have nonfatal := reachable_resolve_total reached inv (Sessions.flag cmd 't') .session { canFail := true }
      unfold target targetWith at raw
      cases hit : resolveTarget (given params full) full.state inv (Sessions.flag cmd 't') .session { canFail := true } with
      | found t => simp only [hit] at raw; cases raw
      | failed err reported t =>
        cases reported <;> simp only [hit, Bool.false_eq_true, ite_false, ite_true] at raw <;> cases raw
      | fatal => exact (nonfatal hit).elim

theorem buffer_server_frame {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {result : Result} (ran : runBuffer params full inv cmd = .step result) :
    result.full.state = full.state := by
  unfold runBuffer at ran
  split at ran
  · rw [preserves_diagnose _ _ _ ran]
  · split at ran
    · cases ran
    · split at ran
      · cases ran
      · unfold complete at ran
        cases ran
        dsimp only
        split <;> rfl

theorem has_session_dispatch {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} (before : Server.WellFormed full.state)
    (parsed : prepare full argv = .ok cmd) (name : Sessions.entryName cmd = bytes "has-session") :
    ∃ result, dispatch params full inv argv = .step result := by
  let g := givenForCommand params full inv cmd
  let live := Sessions.withLiveTarget full.state inv
  have nonfatal : resolveTarget g full.state live (Sessions.flag cmd 't') .session {} ≠ .fatal :=
    resolve_wellFormed_ne_fatal before live (Sessions.flag cmd 't') .session {}
  have readOnly : isFamilyReadOnly cmd = true := by simp [isFamilyReadOnly, name]
  have restricted : familyRestriction inv cmd = none := by
    simp [familyRestriction, name, bytes_beq]
  have sessionCommand : Sessions.command (bytes "has-session") = some Sessions.hasSession := by
    unfold Sessions.command
    simp [bytes_beq]
  have noGroup := groupCommand_readonly_none g full.state inv cmd (Or.inl name)
  let raw := Sessions.hasSession g full.state inv cmd
  have rawRan : familyStep params full inv cmd false = some (Sessions.commandBoundary full.state cmd raw) := by
    rw [name] at noGroup
    dsimp only [g] at noGroup
    simp [familyStep, runSessionUnchecked, name, noGroup, sessionCommand, raw, g]
  have ordinary : raw.status = .ok ∨ raw.status = .error := by
    cases hit : resolveTarget g full.state live (Sessions.flag cmd 't') .session {} with
    | fatal => exact (nonfatal hit).elim
    | found t =>
      dsimp only [live] at hit
      exact Or.inl (by simp [raw, Sessions.hasSession, Sessions.resolve, hit, Sessions.finish,
        Sessions.ok, bind, Except.bind, pure, Except.pure])
    | failed error reported t =>
      dsimp only [live] at hit
      exact Or.inr (by simp [raw, Sessions.hasSession, Sessions.resolve, hit, Sessions.finish,
        Sessions.failure, bind, Except.bind])
  have total : outcomeSteps (runFamily params full inv cmd) = true := by
    simp only [runFamily, restricted, ite_true, familyStepChecked_readonly_sound readOnly before,
      rawRan, Option.map_some, readOnly]
    rcases ordinary with ok | error
    · simp [Sessions.commandBoundary, ok, outcomeSteps]
    · by_cases changes : Sessions.errorChangesState cmd raw = true <;>
        simp [Sessions.commandBoundary, error, changes, outcomeSteps]
  have covered : coverageFor (Sessions.entryName cmd) = some .modelled := by
    rw [name]; decide +kernel
  have runs : executeCommand params full inv cmd = runFamily params full inv cmd := by
    have notNew : (Sessions.entryName cmd == bytes "new-session") = false := by
      rw [name]
      decide +kernel
    have notMaintenance : Maintenance.handled (Sessions.entryName cmd) = false := by
      rw [name]; decide +kernel
    have notDisplay : (Sessions.entryName cmd == bytes "display-message") = false := by
      rw [name]; decide +kernel
    simp only [executeCommand, routesToClients, covered, notNew, notMaintenance, notDisplay,
      Bool.false_eq_true, ite_false, Bool.false_and, Bool.or_false]
    change routes params full inv cmd true = _
    exact family_routing readOnly true
  have read : isReadOnly cmd = true := by simp [isReadOnly, readOnly]
  have preserves := unchecked_command_readonly (params := params) (full := full) (inv := inv) read true
  simp only [dispatch, dispatchCandidate, parsed, execute_of_not_settles (settles_of_readOnly read)]
  cases execution : executeCommand params full inv cmd with
  | outside _ | rejected _ => rw [← runs, execution] at total; contradiction
  | step result =>
    refine ⟨result, ?_⟩
    simp only [validate, preserves _ execution, before, decide_true, ite_true]

theorem coverage_modelled_total_except_has_session {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} (reached : Reachable params full)
    (parsed : prepare full argv = .ok cmd) (row : coverageFor (Sessions.entryName cmd) = some .modelled)
    (other : Sessions.entryName cmd ≠ bytes "has-session") :
    ∃ result, dispatch params full inv argv = .step result := by
  have modelled : ∀ row ∈ coverage, row.2 = .modelled →
      row.1 = "delete-buffer" ∨ row.1 = "has-session" ∨ row.1 = "show-environment" ∨
      row.1 = "start-server" ∨ row.1 = "clear-prompt-history" ∨
      (row.1 = "lock-client" ∨ row.1 = "lock-server") ∨ row.1 ∈ totalPaneEdits := by
    decide +kernel
  unfold coverageFor at row
  cases found : coverage.find? (fun row => bytes row.1 == Sessions.entryName cmd) with
  | none => simp [found] at row
  | some listed =>
    have label : listed.2 = .modelled := by simpa only [found, Option.map_some, Option.some.injEq] using row
    have key : Sessions.entryName cmd = bytes listed.1 := by
      have tested := List.find?_some found
      exact (beq_iff_eq.mp tested).symm
    have choices := modelled listed (List.mem_of_find?_eq_some found) label
    have publish : outcomeSteps (executeCommand params full inv cmd) = true := by
      have routed : coverageFor (Sessions.entryName cmd) = some .modelled :=
        by simp only [coverageFor, found, Option.map_some, label]
      rcases choices with h | h | h | h | h | lock | pane
      · simp only [executeCommand, routed]
        have name : Sessions.entryName cmd = bytes "delete-buffer" := key.trans (congrArg bytes h)
        simp only [name, show isOptions (bytes "delete-buffer") = false from by decide +kernel,
          show Maintenance.handled (bytes "delete-buffer") = false from by decide +kernel,
          show (bytes "delete-buffer" == bytes "display-message") = false from by decide +kernel,
          show isEnvironment (bytes "delete-buffer") = false from by decide +kernel,
          show isBuffer (bytes "delete-buffer") = true from by decide +kernel, Bool.false_eq_true, ite_false, ite_true]
        exact delete_buffer_steps _ _ _ _ name
      · exact (other (key.trans (congrArg bytes h))).elim
      · simp only [executeCommand, routed]
        have name : Sessions.entryName cmd = bytes "show-environment" := key.trans (congrArg bytes h)
        simp only [name, show isOptions (bytes "show-environment") = false from by decide +kernel,
          show Maintenance.handled (bytes "show-environment") = false from by decide +kernel,
          show (bytes "show-environment" == bytes "display-message") = false from by decide +kernel,
          show isEnvironment (bytes "show-environment") = true from by decide +kernel, Bool.false_eq_true, ite_false, ite_true]
        exact show_environment_steps _ _ _ _ reached name
      · simp only [executeCommand, routed]
        have name : Sessions.entryName cmd = bytes "start-server" := key.trans (congrArg bytes h)
        simp only [routesToClients, name, show isOptions (bytes "start-server") = false from by decide +kernel,
          show Maintenance.handled (bytes "start-server") = false from by decide +kernel,
          show (bytes "start-server" == bytes "display-message") = false from by decide +kernel,
          show isEnvironment (bytes "start-server") = false from by decide +kernel,
          show isBuffer (bytes "start-server") = false from by decide +kernel,
          show isClientCommand (bytes "start-server") = true from by decide +kernel, Bool.false_eq_true, ite_false, ite_true]
        exact start_server_steps _ _ _ _ name
      · have name : Sessions.entryName cmd = bytes "clear-prompt-history" := key.trans (congrArg bytes h)
        have handled : Maintenance.handled (bytes "clear-prompt-history") = true := by decide +kernel
        simp only [executeCommand, routed]
        simp only [name, handled, ite_true]
        exact clear_prompt_history_steps _ _ _ _ name
      · have lockNames := lock.imp (fun h => key.trans (congrArg bytes h))
          (fun h => key.trans (congrArg bytes h))
        have runs : executeCommand params full inv cmd = runClients params full inv cmd := by
          simp only [executeCommand, routed]
          rcases lockNames with name | name <;>
            simp [name, bytes_beq, bytes_eq_iff, Maintenance.handled,
              isOptions, isOptionShow, isEnvironment, isBuffer, routesToClients, isClientCommand]
        rw [runs]
        exact lock_commands_steps _ _ _ _ lockNames
      · exact pane_edit_steps reached listed.1 key pane
    rw [dispatch_eq_candidate (reachable_wellFormed reached)]
    simp only [dispatchCandidate, parsed]
    apply execute_steps_iff.mpr
    cases raw : executeCommand params full inv cmd with
    | outside _ | rejected _ => rw [raw] at publish; contradiction
    | step result => exact ⟨_, rfl⟩

theorem coverage_modelled_total {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} (reached : Reachable params full)
    (parsed : prepare full argv = .ok cmd) (row : coverageFor (Sessions.entryName cmd) = some .modelled) :
    ∃ result, dispatch params full inv argv = .step result := by
  by_cases name : Sessions.entryName cmd = bytes "has-session"
  · exact has_session_dispatch (reachable_wellFormed reached).server parsed name
  · exact coverage_modelled_total_except_has_session reached parsed row name

example : ∃ result, dispatch params empty {} (["has-session", "-t", "absent"].map bytes) = .step result := by
  let argv := ["has-session", "-t", "absent"].map bytes
  have checked : (match prepare empty argv with
    | .ok cmd => coverageFor (Sessions.entryName cmd) == some .modelled
    | .error _ => false) = true := by
    rw [empty_checked]
    decide +kernel
  cases parsed : prepare empty argv with
  | error _ => rw [parsed] at checked; cases checked
  | ok cmd =>
    rw [parsed] at checked
    exact coverage_modelled_total (.initial : Reachable params empty) parsed (beq_iff_eq.mp checked)

example : ∃ result, dispatch params single {} (["has-session", "-t", "main"].map bytes) = .step result := by
  let argv := ["has-session", "-t", "main"].map bytes
  have checked : (match prepare single argv with
    | .ok cmd => Sessions.entryName cmd == bytes "has-session"
    | .error _ => false) = true := by
    rw [single_checked]
    decide +kernel
  cases parsed : prepare single argv with
  | error _ => rw [parsed] at checked; cases checked
  | ok cmd =>
    rw [parsed] at checked
    exact has_session_dispatch (reachable_wellFormed (Start.reachable .single)).server parsed (beq_iff_eq.mp checked)

example : resolveTarget (given params single) single.state {} (some (bytes "main")) .session {} ≠ .fatal :=
  resolve_wellFormed_ne_fatal (reachable_wellFormed (Start.reachable .single)).server
    {} (some (bytes "main")) .session {}

end Tmuxspec.Server.Exec
