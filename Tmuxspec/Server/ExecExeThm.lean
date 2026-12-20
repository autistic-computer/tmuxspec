import Tmuxspec.Server.ExecExe
import Tmuxspec.Server.ExecThm

namespace Tmuxspec.Server.Exec

def Exe.Reachable (exe : Exe) : Prop := Exec.Reachable exe.params exe.full

theorem commandReply_reachable {exe : Exe} {client : Option Nat} {out : QueueResult}
    (before : exe.Reachable)
    (after : ∀ q, out = .done q ∨ out = .blocked q → Reachable exe.params (noteState q)) :
    (commandReply exe client out).1.Reachable := by
  cases out with
  | done q =>
    simp only [commandReply]
    split
    · exact before
    · split
      · exact before
      · exact after q (Or.inl rfl)
  | blocked q =>
    simp only [commandReply]
    split
    · exact before
    · split
      · exact before
      · exact after q (Or.inr rfl)
  | outside _ | rejected _ | exhausted => exact before

theorem exe_step_reachable {exe : Exe} (before : exe.Reachable) (request : Request) :
    (step exe request).1.Reachable := by
  cases request with
  | reset shell editor owner => exact Reachable.boot
  | client name session utf8 peer =>
    cases added : addClient exe.full name session utf8 peer with
    | none =>
      simp only [step, added]
      split <;> exact before
    | some next =>
      obtain ⟨full, index⟩ := next
      simp only [step, added]
      let latest := (full.state.clients[index]?).elim exe.queue.queue.latestWindowClients
        (markLatest full.state exe.queue.queue.latestWindowClients)
      let nextQ : QueueState := { exe.queue with
        state := full.state, keys := full.keys
        queue := { exe.queue.queue with latestWindowClients := latest } }
      let event := Hooks.forClient (given exe.params full) full.state (Parse.bytes "client-created") index
      have hMid : Reachable exe.params (noteState nextQ) := Reachable.queueClient before added
      cases hEv : runExternalEvents exe.params exe.inputs nextQ [event] with
      | done q' => exact Reachable.externalEvents hMid (Or.inl hEv)
      | blocked q' => exact Reachable.externalEvents hMid (Or.inr hEv)
      | outside _ => exact before
      | rejected _ => exact before
      | exhausted => exact before
  | lockEvent event =>
    exact commandReply_reachable before fun _ ran => Reachable.lockEvent before ran
  | alert input =>
    exact commandReply_reachable before fun _ ran => Reachable.alertInput before ran
  | submitEvents events =>
    exact commandReply_reachable before fun _ ran => Reachable.externalEvents before ran
  | disconnect client =>
    simp only [step]
    split
    · exact commandReply_reachable before fun _ ran => Reachable.disconnect before ran
    · exact before
  | run client args =>
    simp only [step]
    split
    · next valid =>
      exact commandReply_reachable before fun q ran => Reachable.argv before valid ran
    · exact before
  | text client line =>
    simp only [step]
    split
    · next valid =>
      exact commandReply_reachable before fun q ran => Reachable.text before valid ran
    · exact before
  | file _ _ | shell _ _ _ | notes _ | state | coverage | bad | account _ _ _ => exact before
  | caller _ _ _ | callerEnv _ _ =>
    simp only [step, updateCaller]
    split <;> exact before

theorem exe_fold_reachable {exe : Exe} (before : exe.Reachable) (requests : List Request) :
    (requests.foldl (fun exe req => (step exe req).1) exe).Reachable := by
  induction requests generalizing exe with
  | nil => exact before
  | cons req rest ih => exact ih (exe_step_reachable before req)

theorem exe_reachable (params : Params) (requests : List Request) :
    (requests.foldl (fun exe req => (step exe req).1) (boot params)).Reachable :=
  have start : (boot params).Reachable := by
    change Reachable params (noteState (queued (Exec.initial params)))
    exact Reachable.boot
  exe_fold_reachable start requests

def Exe.QueueWellFormed (exe : Exe) : Prop := QueueStateOK exe.queue.state exe.queue.queue

theorem commandReply_queueWellFormed {exe : Exe} {client : Option Nat} {out : QueueResult}
    (before : exe.QueueWellFormed) (after : out.HoldsState QueueStateOK) :
    (commandReply exe client out).1.QueueWellFormed := by
  cases out with
  | done q | blocked q =>
    simp only [commandReply]
    split
    · exact before
    · split
      · exact before
      · exact after
  | outside _ | rejected _ | exhausted => exact before

theorem addClient_clients_le {full next : Full} {name : Bytes} {session : Option Nat}
    {utf8 : Bool} {peer : Peer} {id : Nat}
    (added : addClient full name session utf8 peer = some (next, id)) :
    full.state.clients.length ≤ next.state.clients.length := by
  unfold addClient at added
  split at added
  · simp only [Option.some.injEq, Prod.mk.injEq] at added
    obtain ⟨rfl, _⟩ := added
    change full.state.clients.length ≤ (full.state.clients ++ [_]).length
    simp
  · cases added

theorem validCaller_lt {exe : Exe} {client : Option Nat} (h : validCaller exe client = true) :
    ∀ cid, client = some cid → cid < exe.queue.state.clients.length := by
  intro cid hEq
  subst hEq
  simp only [validCaller, Option.all_some] at h
  exact match Nat.lt_or_ge cid exe.queue.state.clients.length with
    | .inl lt => lt
    | .inr ge => by simp [List.getElem?_eq_none ge] at h

theorem exe_step_queueWellFormed {exe : Exe} (before : exe.QueueWellFormed)
    (srv : Server.WellFormed exe.full.state) (request : Request) :
    (step exe request).1.QueueWellFormed := by
  cases request with
  | reset shell editor owner => exact queued_queueStateOK _
  | client name session utf8 peer =>
    cases added : addClient exe.full name session utf8 peer with
    | none =>
      simp only [step, added]
      split <;> exact before
    | some next =>
      obtain ⟨full, index⟩ := next
      simp only [step, added]
      let latest := (full.state.clients[index]?).elim exe.queue.queue.latestWindowClients
        (markLatest full.state exe.queue.queue.latestWindowClients)
      let nextQ : QueueState := { exe.queue with
        state := full.state, keys := full.keys
        queue := { exe.queue.queue with latestWindowClients := latest } }
      let event := Hooks.forClient (given exe.params full) full.state (Parse.bytes "client-created") index
      have hSame : Queue.StructSame exe.queue.queue nextQ.queue :=
        ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      have hQOK : QueueOK nextQ.queue := structSame_queueOK ⟨before.1, before.2.1⟩ hSame
      have okMid : QueueStateOK nextQ.state nextQ.queue :=
        ⟨hQOK.1, hQOK.2, (before.2.2.mono (addClient_clients_le added)).of_structSame hSame⟩
      have hRes := runExternalEvents_queueStateOK exe.params exe.inputs nextQ [event] okMid
      cases hEv : runExternalEvents exe.params exe.inputs nextQ [event] with
      | done q' => rw [hEv] at hRes; exact hRes
      | blocked q' => rw [hEv] at hRes; exact hRes
      | outside _ => exact before
      | rejected _ => exact before
      | exhausted => exact before
  | lockEvent event =>
    exact commandReply_queueWellFormed before (runLockEvent_queueStateOK _ _ _ _ before)
  | alert input =>
    exact commandReply_queueWellFormed before (runAlertInput_queueStateOK _ _ _ _ srv before)
  | submitEvents events =>
    exact commandReply_queueWellFormed before (runExternalEvents_queueStateOK _ _ _ _ before)
  | disconnect client =>
    simp only [step]
    split
    · exact commandReply_queueWellFormed before (disconnectClient_queueWellFormed _ _ _ _ before)
    · exact before
  | run client args =>
    simp only [step]
    split
    · next valid =>
      exact commandReply_queueWellFormed before (runArgv_queueStateOK _ _ _ _ _ (validCaller_lt valid) before)
    · exact before
  | text client line =>
    simp only [step]
    split
    · next valid =>
      exact commandReply_queueWellFormed before (runText_queueStateOK _ _ _ _ _ (validCaller_lt valid) before)
    · exact before
  | file _ _ | shell _ _ _ | notes _ | state | coverage | bad | account _ _ _ => exact before
  | caller _ _ _ | callerEnv _ _ =>
    simp only [step, updateCaller]
    split <;> exact before

theorem exe_fold_queueWellFormed {exe : Exe} (reach : exe.Reachable) (before : exe.QueueWellFormed)
    (requests : List Request) :
    (requests.foldl (fun exe req => (step exe req).1) exe).QueueWellFormed := by
  induction requests generalizing exe with
  | nil => exact before
  | cons req rest ih =>
    exact ih (exe_step_reachable reach req)
      (exe_step_queueWellFormed before (reachable_wellFormed reach).server req)

theorem exe_queueWellFormed (params : Params) (requests : List Request) :
    (requests.foldl (fun exe req => (step exe req).1) (boot params)).QueueWellFormed :=
  exe_fold_queueWellFormed (by change Reachable params (noteState (queued (Exec.initial params))); exact Reachable.boot)
    (by change QueueStateOK (queued (Exec.initial params)).state (queued (Exec.initial params)).queue; exact queued_queueStateOK _) requests

theorem Exe.Reachable.wellFormed {exe : Exe} (reached : exe.Reachable) : WellFormed exe.full :=
  reachable_wellFormed reached

theorem Exe.Reachable.ids_fresh {exe : Exe} (reached : exe.Reachable) :
    (∀ s ∈ exe.full.state.sessions, s.id < exe.full.state.nextSession) ∧
    (∀ w ∈ exe.full.state.windows, w.id < exe.full.state.nextWindow) ∧
    (∀ id ∈ (paneOwners exe.full.state.windows).map Prod.fst, id < exe.full.state.nextPane) :=
  reachable_ids_fresh reached

theorem Exe.Reachable.resolve_total {exe : Exe} (reached : exe.Reachable)
    (inv : Invocation) (input : Option Bytes) (kind : Find.FindType) (flags : Find.Flags) :
    resolveTarget (given exe.params exe.full) exe.full.state inv input kind flags ≠ .fatal :=
  reachable_resolve_total reached inv input kind flags

theorem pending_removal_outside {params : Params} {inputs : QueueInputs} {st : State}
    {data : Queue.QueueData} {keys : Keys.Store} {prep : Queue.Prepared} {inv : Invocation} {result : Result}
    {check omitProved : Bool}
    (ran : queuedCommandWith id params st data prep inv inputs keys check omitProved = .step result)
    (removed : result.full.state.clients.length < st.clients.length)
    (pending : (data.queues.any (fun (_, items) =>
      items.any (fun item => item.id != prep.parent.id)) || !data.jobs.isEmpty) = true) :
    queueDelegateWithCheck check params inputs keys st data prep inv omitProved =
      some ({ state := st, status := .outside (Parse.bytes "not yet modelled") }, data) := by
  simp [queueDelegateWithCheck, ran, removed, pending]

theorem commandReply_outside_keeps_state (exe : Exe) (client : Option Nat) (out : QueueResult)
    (reason : Bytes) (reply : (commandReply exe client out).2 = .outside reason) :
    (commandReply exe client out).1 = exe := by
  cases out with
  | done q | blocked q =>
    simp only [commandReply] at reply ⊢
    split at reply
    · rename_i blocked
      simp [blocked]
    · rename_i running
      split at reply
      · rename_i reuse
        simp [running, reuse]
      · cases reply
  | outside _ | rejected _ | exhausted => rfl

theorem outside_keeps_state (exe : Exe) (req : Request) (reason : Bytes)
    (reply : (step exe req).2 = .outside reason) : (step exe req).1 = exe := by
  cases req <;> simp only [step] at reply ⊢
  case client name session utf8 peer =>
    cases added : addClient exe.full name session utf8 peer <;> simp only [added] at reply ⊢
    · split at reply <;> cases reply
    · split at reply
      · cases reply
      · cases reply
      · simp_all only
      · simp_all only
      · rfl
  case lockEvent event => exact commandReply_outside_keeps_state _ _ _ _ reply
  case alert input => exact commandReply_outside_keeps_state _ _ _ _ reply
  case submitEvents events => exact commandReply_outside_keeps_state _ _ _ _ reply
  case disconnect client =>
    cases valid : validCaller exe (some client) with
    | false => simp only [valid, Bool.false_eq_true, ite_false] at reply; cases reply
    | true =>
      simp only [valid, ite_true] at reply ⊢
      exact commandReply_outside_keeps_state _ _ _ _ reply
  case run client args =>
    cases valid : validCaller exe client with
    | false => simp only [valid, Bool.false_eq_true, ite_false] at reply; cases reply
    | true =>
      simp only [valid, ite_true] at reply ⊢
      exact commandReply_outside_keeps_state _ _ _ _ reply
  case text client line =>
    cases valid : validCaller exe client with
    | false => simp only [valid, Bool.false_eq_true, ite_false] at reply; cases reply
    | true =>
      simp only [valid, ite_true] at reply ⊢
      exact commandReply_outside_keeps_state _ _ _ _ reply
  all_goals first | cases reply | (unfold updateCaller at reply; split at reply <;> cases reply)

end Tmuxspec.Server.Exec
