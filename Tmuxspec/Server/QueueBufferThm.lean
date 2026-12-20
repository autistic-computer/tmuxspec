import Tmuxspec.Server.AlertsQueue

namespace Tmuxspec.Server.Queue

open Parse (bytes)

def BufferOK (q : QueueData) : Prop := q.buffers.namesDistinct ∧ q.buffers.liveOrdersDistinct

def ExceptPreserves (view : α → β) (value : β) (out : Except ε α) : Prop :=
  ∀ next, out = .ok next → view next = value

theorem ExceptPreserves.ok (view : α → β) (a : α) :
    ExceptPreserves view (view a) (.ok a : Except ε α) := by
  intro next eq
  cases eq
  rfl

theorem ExceptPreserves.bind {view : α → β} {value : β} {out : Except ε α}
    {nextView : γ → β} {run : α → Except ε γ}
    (first : ExceptPreserves view value out)
    (next : ∀ a, ExceptPreserves nextView (view a) (run a)) :
    ExceptPreserves nextView value (out.bind run) := by
  cases out with
  | error reason => intro _ eq; cases eq
  | ok a => exact fun result eq => (next a result eq).trans (first a rfl)

theorem foldl_frame (view : α → β) (f : α → γ → α)
    (same : ∀ a x, view (f a x) = view a) (xs : List γ) (a : α) :
    view (xs.foldl f a) = view a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (ih (f a x)).trans (same a x)

theorem foldlM_frame (view : α → β) (f : α → γ → Except ε α)
    (same : ∀ a x, ExceptPreserves view (view a) (f a x)) (xs : List γ) (a : α) :
    ExceptPreserves view (view a) (xs.foldlM f a) := by
  induction xs generalizing a with
  | nil => exact ExceptPreserves.ok _ _
  | cons x xs ih => exact (same a x).bind ih

@[simp] theorem append_buffers (q : QueueData) (key : Option Nat) (ctx : Nat) (bodies : List Body) :
    (append q key ctx bodies).buffers = q.buffers := rfl

@[simp] theorem insertAfter_buffers (q : QueueData) (anchor : Nat) (client : Option Nat)
    (ctx : Nat) (bodies : List Body) : (insertAfter q anchor client ctx bodies).1.buffers = q.buffers := by
  unfold insertAfter
  split <;> rfl

@[simp] theorem continueItems_buffers (q : QueueData) (ids : List Nat) :
    (continueItems q ids).buffers = q.buffers :=
  foldl_frame QueueData.buffers (fun data id => changePhase data id .continued) (fun _ _ => rfl) ids q

@[simp] theorem reply_buffers (q : QueueData) (client : Option Nat) (line : Except (Option Bytes) Bytes) :
    (reply q client line).buffers = q.buffers := by
  unfold reply
  split <;> try rfl
  cases client <;> dsimp only <;> first | rfl | (split <;> rfl)

@[simp] theorem print_buffers (st : State) (q : QueueData) (client : Option Nat) (line : Bytes) :
    (print st q client line).buffers = q.buffers := by
  unfold print
  split <;> exact reply_buffers _ _ _

@[simp] theorem error_buffers (st : State) (q : QueueData) (client : Option Nat) (cmd : Option Command)
    (message : Bytes) : (error st q client cmd message).buffers = q.buffers := by
  unfold error
  split <;> dsimp only <;> split <;> exact reply_buffers _ _ _

@[simp] theorem guard_buffers (p : Params) (st : State) (q : QueueData) (client : Option Nat)
    (kind : String) (control : Bool) : (guard p st q client kind control).buffers = q.buffers := by
  unfold guard
  split <;> dsimp only <;> try rfl
  cases control <;> repeat first | rfl | dsimp only | split

@[simp] theorem clientLost_buffers (q : QueueData) (client : Nat) :
    (clientLost q client).buffers = q.buffers := by
  simp [clientLost, clientLostChannels, clientLostEvents]

@[simp] theorem emit_buffers (q : QueueData) (client : Option Nat) (stream : Stream) (line : Bytes) :
    (emit q client stream line).buffers = q.buffers := rfl

@[simp] theorem parseInto_buffers (p : Params) (ctx : Parse.Ctx) (q : QueueData) (verbose : Bool)
    (text : Bytes) : (parseInto p ctx q verbose text).1.buffers = q.buffers := rfl

@[simp] theorem changePhase_buffers (q : QueueData) (id : Nat) (phase : Phase) :
    (changePhase q id phase).buffers = q.buffers := rfl

@[simp] theorem setRetval_buffers (q : QueueData) (id code : Nat) :
    (setRetval q id code).buffers = q.buffers := rfl

@[simp] theorem setItems_buffers (q : QueueData) (key : Option Nat) (rows : List Item) :
    (setItems q key rows).buffers = q.buffers := rfl

theorem enqueueHook_buffers (p : Params) (st : State) (q : QueueData) (name : Bytes)
    (target : Find.FindState) (formats : Hooks.Fields) (anchor : Option Item)
    (onlyOwner : Option Options.Node) (expandText : Bool) :
    ExceptPreserves QueueData.buffers q.buffers
      (enqueueHook p st q name target formats anchor onlyOwner expandText) := by
  unfold enqueueHook
  dsimp only
  split
  · change ExceptPreserves _ _ (Except.bind _ _)
    apply ExceptPreserves.bind (view := fun pair : QueueData × Option Nat => pair.1.buffers)
    · apply foldlM_frame
      intro acc item next ran
      obtain ⟨data, tail⟩ := acc
      obtain ⟨index, text⟩ := item
      dsimp only at ran ⊢
      cases expandText
      all_goals
        repeat first
          | (cases ran <;> (simp <;> done))
          | simp only [Bool.false_eq_true, ite_false, ite_true, Bind.bind, Except.bind, Pure.pure,
              Except.pure, throw, MonadExceptOf.throw] at ran
          | dsimp only at ran
          | split at ran
          | split
    · rintro ⟨data, tail⟩
      exact ExceptPreserves.ok _ _
  · exact ExceptPreserves.ok _ _

theorem notifyEventWaiters_buffers (p : Params) (st : State) (q : QueueData) (payload : Hooks.Payload) :
    ExceptPreserves QueueData.buffers q.buffers (notifyEventWaiters p st q payload) := by
  unfold notifyEventWaiters
  apply ExceptPreserves.bind (view := fun pair : QueueData × List EventWaiter => pair.1.buffers)
  · apply foldlM_frame
    intro acc waiter next ran
    obtain ⟨data, saved⟩ := acc
    dsimp only at ran ⊢
    split at ran
    · cases ran; rfl
    · have folded : (if waiter.verbose then
          (eventPrintFields payload).foldl (fun q (key, value) =>
            print st q ((itemAt data waiter.item).bind Item.client) (key ++ [61] ++ value)) data
          else data).buffers = data.buffers := by
        split
        · exact foldl_frame QueueData.buffers _ (fun _ item => by cases item; exact print_buffers ..) _ _
        · rfl
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
      repeat first
        | (cases ran <;> simpa only [continueItems_buffers] using folded)
        | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
        | dsimp only at ran
        | split at ran
  · rintro ⟨data, kept⟩
    exact ExceptPreserves.ok _ _

theorem enqueueEvent_buffers (p : Params) (st : State) (q : QueueData) (payload : Hooks.Payload)
    (hooks : Bool) : ExceptPreserves QueueData.buffers q.buffers (enqueueEvent p st q payload hooks) := by
  unfold enqueueEvent
  dsimp only
  split
  · exact (enqueueHook_buffers p _ q _ _ _ none none false).bind
      (fun data => notifyEventWaiters_buffers p st data payload)
  · exact notifyEventWaiters_buffers p st q payload

@[simp] theorem presentAlert_buffers (data : QueueData) (item : Alerts.Presentation) :
    (presentAlert data item).buffers = data.buffers := by
  unfold presentAlert
  cases item.message <;> split <;> rfl

theorem stageCommandEvents_buffers (p : Params) (before : State) (q : QueueData) (prep : Prepared)
    (step : Step) (occurrences : List Events.Occurrence) (extra : List Hooks.Payload) :
    (stageCommandEvents p before q prep step occurrences extra).2.buffers = q.buffers :=
  foldl_frame QueueData.buffers _ presentAlert_buffers _ _

theorem submitEvents_buffers (p : Params) (q : QState) (events : List Hooks.Payload) :
    ExceptPreserves (fun s : QState => s.queue.buffers) q.queue.buffers (submitEvents p q events) := by
  unfold submitEvents
  apply ExceptPreserves.bind (view := QueueData.buffers)
  · exact foldlM_frame _ _ (fun data event => enqueueEvent_buffers p _ data event _) _ _
  · intro data
    exact ExceptPreserves.ok _ _

theorem postAlerts_buffers (p : Params) (q : QState) (effect : Alerts.Effect) :
    ExceptPreserves (fun s : QState => s.queue.buffers) q.queue.buffers (postAlerts p q effect) := by
  unfold postAlerts
  apply ExceptPreserves.bind (view := QueueData.buffers)
  · have same := foldl_frame QueueData.buffers _ presentAlert_buffers effect.presentation
        { q.queue with alerts := effect.timers }
    rw [← same]
    exact foldlM_frame _ _ (fun data event => enqueueEvent_buffers p _ data event _) _ _
  · intro data
    exact ExceptPreserves.ok _ _

theorem fireCommandHook_buffers (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (client : Option Nat) :
    ExceptPreserves QueueData.buffers q.buffers (fireCommandHook p st q prep name target client) := by
  have inserted : ExceptPreserves QueueData.buffers q.buffers (insertHook p st q prep name target client) := by
    unfold insertHook
    dsimp only
    split
    · exact ExceptPreserves.ok _ _
    · split
      · rename_i owner entry _
        apply ExceptPreserves.bind (view := fun pair : QueueData × Nat => pair.1.buffers)
        · have unchanged (owner) : (trackHook p q owner name).buffers = q.buffers := by
            unfold trackHook
            split <;> rfl
          rw [← unchanged owner]

          apply foldlM_frame
          intro acc item next ran
          obtain ⟨data, tail⟩ := acc
          obtain ⟨key, scalar⟩ := item
          dsimp only at ran ⊢
          split at ran
          · split at ran
            · cases ran; simp
            · split at ran
              · contradiction
              · cases ran; simp [parseInto]
          · contradiction
        · rintro ⟨data, tail⟩
          exact ExceptPreserves.ok _ _
      · exact ExceptPreserves.ok _ _
  unfold fireCommandHook
  apply inserted.bind
  intro data
  split
  · exact ExceptPreserves.ok _ _
  · exact notifyEventWaiters_buffers p st data (commandEvent name prep.command)

theorem finish_buffers (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (prep : Prepared) (metadata : Metadata) (result : Disposition) :
    ExceptPreserves QueueData.buffers q.buffers (finish p st q key prep metadata result) := by
  unfold finish
  apply ExceptPreserves.bind (view := QueueData.buffers)
  · unfold applyHooks
    dsimp only
    split
    · exact fireCommandHook_buffers p st q prep _ _ _
    · split
      · exact fireCommandHook_buffers p st q prep _ _ _
      · exact ExceptPreserves.ok _ _
  · intro data next ran
    cases ran
    cases result <;> exact guard_buffers ..

theorem finishDelegated_buffers (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (prep : Prepared) (metadata : Metadata) (step : Step) :
    ExceptPreserves (fun s : QState => s.queue.buffers) q.buffers
      (finishDelegated p st q key prep metadata step) := by
  have recorded : (recordStep q st prep step).buffers = q.buffers := by
    have folded := foldl_frame QueueData.buffers (fun data line => print st data prep.client line)
      (fun _ _ => print_buffers ..) step.lines (writeCurrent q prep.parent.context step.current
        (step.current.bind (saveContextTarget step.state)))
    have current : (writeCurrent q prep.parent.context step.current
        (step.current.bind (saveContextTarget step.state))).buffers = q.buffers := by
      unfold writeCurrent
      split <;> rfl
    unfold recordStep
    cases step.error <;> simp only [Option.elim] <;> split <;> simp [folded, current]
  have events (data : QueueData) :
      ExceptPreserves QueueData.buffers data.buffers (delegatedEvents p st data prep step) := by
    unfold delegatedEvents
    split
    · exact ExceptPreserves.ok _ _
    · exact foldlM_frame _ _ (fun data event => enqueueEvent_buffers p _ data event _) _ _
  unfold finishDelegated
  dsimp only
  split
  · intro next ran
    cases ran
  all_goals
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [← recorded]
    apply (events _).bind
    intro data
    apply (foldlM_frame QueueData.buffers _ (fun data name =>
      fireCommandHook_buffers p step.state data prep name _ prep.client) _ data).bind
    intro extra
    apply (finish_buffers p step.state (registerPaneWait extra prep.parent.id (splitWaitPane st prep step))
      key prep metadata _).bind
    intro done next ran
    repeat first
      | (cases ran <;> first | rfl | exact guard_buffers ..)
      | dsimp only at ran
      | split at ran

theorem prepare_buffers {p : Params} {st : State} {q data : QueueData} {item : Item}
    {cmd : Command} {metadata : Metadata} {prep : Prepared} {inv : Invocation} {failed : Bool}
    (ran : prepare p st q item cmd metadata = .ok (data, prep, inv, failed)) :
    data.buffers = q.buffers := by
  have framed (q : QueueData) (client : Option Nat) (message : Option Bytes) :
      (message.elim q (error st q client (some cmd))).buffers = q.buffers := by
    cases message <;> simp
  unfold prepare at ran
  repeat first
    | (cases ran <;> (simp only [framed, error_buffers] <;> done))
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
    | dsimp only at ran
    | split at ran

@[simp] theorem parseBranch_buffers (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (value : Parse.Value) (anchor : Option Item) :
    (parseBranch p st q prep value anchor).1.buffers = q.buffers := by
  cases value <;> rfl

@[simp] theorem insertBranch_buffers (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (branch : Option Parse.Value) (timing : Option Bool) :
    (insertBranch p st q prep branch timing).1.buffers = q.buffers := by
  cases branch with
  | none => rfl
  | some value =>
    unfold insertBranch
    dsimp only
    split
    all_goals
      repeat first
        | (simp only [parseBranch_buffers, insertAfter_buffers, append_buffers, error_buffers,
            emit_buffers, freshContext] <;> done)
        | dsimp only
        | split

@[simp] theorem sourceCompleted_buffers (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (tail : Nat) (failed : Bool) (client : Option Nat) :
    (sourceCompleted p st q prep tail failed client).buffers = q.buffers := by
  unfold sourceCompleted
  repeat first | rfl | simp only [insertAfter_buffers] | dsimp only | split

theorem plan_buffers {p : Params} {st : State} {q data : QueueData} {prep : Prepared} {disp : Disposition}
    (ran : plan p st q prep = .ok (.complete data disp)) : data.buffers = q.buffers := by
  have errors (xs : List Bytes) (data : QueueData) :=
    foldl_frame QueueData.buffers (fun data msg => error st data prep.client (some prep.command) msg)
      (fun _ _ => error_buffers ..) xs data
  have lines (xs : List Nat) (data : QueueData) :=
    foldl_frame QueueData.buffers (fun data id => print st data prep.client (waiterName st data id))
      (fun _ _ => print_buffers ..) xs data
  have waiters (xs : List EventWaiter) (data : QueueData) :=
    foldl_frame QueueData.buffers (fun data w => print st data prep.client (waiterName st data w.item))
      (fun _ _ => print_buffers ..) xs data
  have printing (xs : List Bytes) (data : QueueData) :=
    foldl_frame QueueData.buffers (fun data msg => print st data prep.client msg)
      (fun _ _ => print_buffers ..) xs data
  have optional (q : QueueData) (message : Option Bytes) :
      (message.elim q (error st q prep.client (some prep.command))).buffers = q.buffers := by
    cases message <;> simp
  have mapped {out : Except Bytes (QueueData × Disposition)}
      (h : out.map (fun (q, d) => Plan.complete q d) = .ok (.complete data disp)) :
      out = .ok (data, disp) := by
    cases out with
    | error reason => cases h
    | ok pair => obtain ⟨q, d⟩ := pair; cases h; rfl
  have wake (name client : Bytes) : (wakeNamed st q name client).buffers = q.buffers := by
    unfold wakeNamed
    repeat first | rfl | simp only [continueItems_buffers, error_buffers, setChannel] | dsimp only | split
  unfold plan at ran
  dsimp only at ran
  split at ran
  all_goals
    first
    | replace ran := mapped ran
    | (split at ran <;> first | (replace ran := mapped ran) | cases ran)
    | cases ran
  all_goals
    try unfold ifShell at ran
    try unfold runShell at ran
    try unfold sourceFile at ran
    try unfold waitForEvent at ran
    try unfold waitFor at ran
    try unfold explicitHook at ran
    try unfold showMonitors at ran
    repeat first
      | (have same := congrArg (fun row : QueueData × Disposition => row.1.buffers) (Except.ok.inj ran)
         rw [← same] <;> first
         | rfl
         | (simp only [enqueueJob, insertBranch_buffers, sourceCompleted_buffers, errors, waiters, wake,
             lines, printing, continueItems_buffers, error_buffers, print_buffers, hookFailure, optional,
             setChannel] <;> done)
         | (rename_i prior; exact enqueueEvent_buffers p st q _ _ _ prior)
         | (rename_i prior; exact enqueueHook_buffers p st q _ _ _ _ _ _ _ prior))
      | (cases ran <;> done)
      | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, MonadExceptOf.throw] at ran
      | dsimp only at ran
      | split at ran

theorem completeSourceFile_buffers {p : Params} {st : State} {prep : Prepared} {q : QueueData}
    {batch : SourceBatch} {path : Bytes} {out : QueueData × SourceBatch}
    (ran : completeSourceFile p st prep q batch path = .ok out) : out.1.buffers = q.buffers := by
  have printing (xs : List Bytes) (data : QueueData) :=
    foldl_frame QueueData.buffers (fun data msg => print st data prep.parent.client msg)
      (fun _ _ => print_buffers ..) xs data
  unfold completeSourceFile at ran
  repeat first
    | (cases ran <;> (simp only [error_buffers, insertAfter_buffers, printing, parseInto_buffers,
        freshContext] <;> done))
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
    | dsimp only at ran
    | split at ran

@[simp] theorem shellOutput_buffers (p : Params) (st : State) (q : QueueData)
    (job : Job) (command : Bytes) (result : JobResult) :
    (shellOutput p st q job command result).buffers = q.buffers := by
  let prep := job.prepared
  let client := prep.parent.client
  let explicit := if prep.command.has 't' then
      prep.target.pane.filter (fun id => (paneById st id).isSome) else none
  let printLine := fun (data : QueueData) (line : Bytes) =>
    match explicit with
    | some pane => emit data none (.pane pane) line
    | none =>
      if job.background then
        let client := prep.targetClient.filter (fun id => (clientAt st (some id)).any (fun (c : Client) => c.session.isSome))
        match (Find.fromClient (toFind p.given st) client {}).bind (·.pane) with
        | none => data
        | some pane => emit data none (.pane pane) line
      else print st data client line
  have frame (lines : List Bytes) : (lines.foldl printLine q).buffers = q.buffers := by
    apply foldl_frame
    intro data line
    unfold printLine
    cases explicit <;> repeat first | rfl | exact print_buffers .. | dsimp only | split
  have returned (data : QueueData) (code : Nat) :
      (client.elim data (fun id => setRetval data id code)).buffers = data.buffers := by
    cases client <;> rfl
  unfold shellOutput
  cases result <;> dsimp only
  all_goals
    split
    · rw [returned]
      exact frame _
    · exact frame _

theorem completeJob_buffers {p : Params} {st : State} {q next : QueueData} {job : Job}
    (ran : completeJob p st q job = .ok next) : next.buffers = q.buffers := by
  unfold completeJob at ran
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
  split at ran
  · cases ran
    split <;> simp [insertBranch_buffers]
  · cases ran
    split <;> simp [shellOutput_buffers]
  · split at ran
    · cases ran
      split <;> simp only [changePhase_buffers, sourceCompleted_buffers]
    · split at ran
      · contradiction
      · rename_i out done
        have same := completeSourceFile_buffers done
        obtain ⟨data, batch⟩ := out
        dsimp only at ran same
        split at ran
        · cases ran
          split <;> simpa only [changePhase_buffers, sourceCompleted_buffers] using same
        · cases ran
          exact same

def DelegateBufferSafe (p : Params) : Prop :=
  ∀ st q prep inv step data,
    Server.WellFormed st → BufferOK q → delegated p st q prep inv = some (step, data) → BufferOK data

theorem fireCommand_bufferOK {p : Params} {st : State} {q : QueueData} {key : Option Nat}
    {item : Item} {cmd : Command} {next : QState} (safe : DelegateBufferSafe p)
    (wf : Server.WellFormed st) (ok : BufferOK q) (ran : fireCommand p st q key item cmd = .ok next) :
    BufferOK next.queue := by
  unfold fireCommand at ran
  simp only [Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair prepared
    obtain ⟨data, prep, inv, failed⟩ := pair
    dsimp only at ran
    have preparedOK : BufferOK data := by
      unfold BufferOK at ok ⊢
      rw [prepare_buffers prepared, guard_buffers]
      exact ok
    split at ran <;> try contradiction
    rename_i action choice
    cases action with
    | complete changed disp =>
      have same : changed.buffers = data.buffers := by
        split at choice
        · cases choice; rfl
        · exact plan_buffers choice
      unfold enact at ran
      simp only [Except.map] at ran
      split at ran
      · contradiction
      · rename_i out done
        cases ran
        unfold BufferOK at preparedOK ⊢
        rwa [finish_buffers p st changed key prep (p.metadata cmd.name) disp _ done, same]
    | delegate =>
      unfold enact runDelegated at ran
      have frame : (takeCommandDone p data key).1.buffers = data.buffers := by
        unfold takeCommandDone
        repeat first | rfl | dsimp only | split
      dsimp only at ran
      cases invoked : delegated p st (takeCommandDone p data key).1 prep inv with
      | none => simp [invoked] at ran
      | some pair =>
        obtain ⟨step, changed⟩ := pair
        simp only [invoked] at ran
        have ok' := safe st _ prep inv step changed wf (by simpa only [BufferOK, frame] using preparedOK) invoked
        have same := finishDelegated_buffers p st _ key prep (p.metadata cmd.name) step next ran
        have restored : ((takeCommandDone p data key).2.elim changed
            (fun item => setItems changed key (items changed key ++ [item]))).buffers = changed.buffers := by
          cases (takeCommandDone p data key).2 <;> rfl
        simpa only [BufferOK, same, restored] using ok'

theorem runCallback_buffers {p : Params} {st : State} {q next : QueueData} {item : Item}
    {cb : Callback} (ran : runCallback p st q item cb = .ok next) :
    next.buffers = q.buffers := by
  have control (data : QueueData) (client : Option Nat) (line : Bytes) :
      (controlLine data client line).buffers = data.buffers := by
    unfold controlLine
    split <;> repeat first | rfl | dsimp only | split
  have causes (xs : List Bytes) (data : QueueData) :
      (xs.foldl (fun data cause =>
        if (clientAt st item.client).any (·.control) then
          controlLine data item.client (bytes "%config-error " ++ cause)
        else print st data item.client cause) data).buffers = data.buffers :=
    foldl_frame QueueData.buffers _ (fun _ _ => by split <;> first | exact control .. | exact print_buffers ..) xs data
  cases cb <;> simp only [runCallback] at ran
  all_goals
    repeat first
      | (cases ran <;> first | rfl | (simp only [causes, guard_buffers, control, print_buffers,
          reply_buffers, error_buffers]; done))
      | dsimp only at ran
      | split at ran

set_option maxHeartbeats 1200000 in
theorem fireItem_bufferOK {p : Params} {st : State} {q : QueueData} {key : Option Nat}
    {item : Item} {next : QState} (safe : DelegateBufferSafe p)
    (wf : Server.WellFormed st) (ok : BufferOK q) (ran : fireItem p st q key item = .ok next) :
    BufferOK next.queue := by
  let numbered : QueueData := { q with number := q.number + 1 }
  have numberedOK : BufferOK numbered := ok
  cases phase : item.phase with
  | waiting => simp only [fireItem, phase] at ran; cases ran; exact ok
  | continued => simp only [fireItem, phase] at ran; cases ran; exact ok
  | fresh =>
    cases body : item.body with
    | command cmd =>
      simp only [fireItem, phase, body] at ran
      split at ran
      · cases ran; exact ok
      · exact fireCommand_bufferOK (q := numbered) (item := item) (cmd := cmd) safe wf numberedOK ran
    | callback cb =>
      have mapped : (runCallback p st numbered item cb).map
          (fun data => (⟨st, setItems data key ((items data key).drop 1)⟩ : QState)) = .ok next := by
        simpa only [fireItem, phase, body] using ran
      cases executed : runCallback p st numbered item cb with
      | error reason => simp [executed, Except.map] at mapped
      | ok data =>
        simp only [executed, Except.map, Except.ok.injEq] at mapped
        rw [← mapped]
        have same := runCallback_buffers executed
        simpa only [BufferOK, setItems_buffers, same] using numberedOK

theorem advance_bufferOK {p : Params} {q : QState} (safe : DelegateBufferSafe p)
    (act : Action) (scan : Scan) (wf : Server.WellFormed q.state) (ok : BufferOK q.queue) :
    match advance p q act scan with
    | .ok (next, _) => BufferOK next.queue
    | .error (.done next) | .error (.blocked next) => BufferOK next.queue
    | .error (.outside _) | .error .exhausted => True := by
  cases act with
  | stop =>
    unfold advance stopped
    cases (q.queue.queues.any (fun entry => !entry.2.isEmpty)) <;> exact ok
  | outside => trivial
  | rescan => exact ok
  | complete job =>
    simp only [advance]
    cases ran : completeJob p q.state q.queue job with
    | error _ => trivial
    | ok data => simpa only [BufferOK, ran, completeJob_buffers ran] using ok
  | fire key item rest =>
    simp only [advance]
    cases ran : fireItem p q.state q.queue key item with
    | error _ => trivial
    | ok next => exact fireItem_bufferOK safe wf ok ran

@[simp] theorem submit_buffers (p : Params) (q : QState) (client : Option Nat) (text : Bytes)
    (ctx : Context) : (submit p q client text ctx).queue.buffers = q.queue.buffers := rfl

@[simp] theorem submitArgv_buffers (p : Params) (q : QState) (client : Option Nat) (argv : List Bytes) :
    (submitArgv p q client argv).queue.buffers = q.queue.buffers := by
  unfold submitArgv
  dsimp only
  split <;> rfl

theorem sampleMonitor_buffers (p : Params) (st : State) (q : QueueData) (monitor : Hooks.Monitor) :
    ExceptPreserves (fun pair : QueueData × Hooks.Monitor => pair.1.buffers) q.buffers
      (sampleMonitor p st q monitor) := by
  unfold sampleMonitor
  dsimp only
  split
  · exact ExceptPreserves.ok _ _
  · apply ExceptPreserves.bind
      (view := fun triple : QueueData × Hooks.Count × List (Find.FindState × Bytes) => triple.1.buffers)
    · apply foldlM_frame
      intro acc target next ran
      obtain ⟨data, count, values⟩ := acc
      dsimp only at ran ⊢
      split at ran
      · split at ran
        · rename_i value _ _
          let event := monitorPayload monitor st target value
            ((get monitor.previous (monitorKey monitor.spec.subject target)).getD [])
          have firstHook := enqueueHook_buffers p st data event.name event.target (Hooks.formats event)
            none (some monitor.owner) true
          cases hooked : enqueueHook p st data event.name event.target (Hooks.formats event)
              none (some monitor.owner) true with
          | error reason => simp only [event, hooked, Bind.bind, Except.bind] at ran; cases ran
          | ok mid =>
            have first := firstHook mid hooked
            cases notified : notifyEventWaiters p st mid event with
            | error reason =>
              simp only [event, hooked, notified, Bind.bind, Except.bind] at ran
              cases ran
            | ok out =>
              have second := notifyEventWaiters_buffers p st mid event out notified
              simp only [event, hooked, notified, Bind.bind, Except.bind] at ran
              cases ran
              exact second.trans first
        · cases ran; rfl
      · cases ran
    · rintro ⟨data, count, values⟩
      exact ExceptPreserves.ok _ _

theorem sampleMonitors_buffers (p : Params) (st : State) (q : QueueData) :
    ExceptPreserves QueueData.buffers q.buffers (sampleMonitors p st q) := by
  unfold sampleMonitors
  apply ExceptPreserves.bind (view := fun pair : QueueData × List Hooks.Monitor => pair.1.buffers)
  · apply foldlM_frame
    rintro ⟨data, samples⟩ monitor
    exact (sampleMonitor_buffers p st data monitor).bind fun ⟨next, monitor⟩ =>
      ExceptPreserves.ok _ _
  · rintro ⟨data, monitors⟩
    exact ExceptPreserves.ok _ _

theorem submitInput_buffers (p : Params) (q : QState) (input : Alerts.Input) :
    ExceptPreserves (fun s : QState => s.queue.buffers) q.queue.buffers (submitInput p q input) := by
  unfold submitInput
  dsimp only
  split
  · apply (postAlerts_buffers p q _).bind
    intro state
    cases input
    case tick =>
      dsimp only
      apply (sampleMonitors_buffers p state.state state.queue).bind
      intro data
      exact ExceptPreserves.ok _ _
    all_goals exact ExceptPreserves.ok _ _
  · intro x ran; cases ran

end Tmuxspec.Server.Queue
