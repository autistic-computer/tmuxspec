import Tmuxspec.Server.Queue

namespace Tmuxspec.Server.Queue

open Tmuxspec.Parse (bytes)

theorem get_put_same [BEq α] [LawfulBEq α] (xs : List (α × β)) (key : α) (v : β) :
    get (put xs key v) key = some v := by
  induction xs with
  | nil => simp [get, put]
  | cons head tail ih =>
    obtain ⟨k, x⟩ := head
    by_cases h : k = key
    · subst k
      simp [get, put]
    · simpa [get, put, h] using ih

theorem items_set (q : QueueData) (key : Option Nat) (rest : List Item) :
    items (setItems q key rest) key = rest := by
  simp [items, setItems, get_put_same]

@[simp] theorem reply_contexts (q : QueueData) (client : Option Nat) (line : Except (Option Bytes) Bytes) :
    (reply q client line).contexts = q.contexts := by
  cases client <;> by_cases captured : q.capture <;> simp [reply, captured]
  all_goals split <;> rfl

@[simp] theorem reply_output (q : QueueData) (client : Option Nat) (line : Except (Option Bytes) Bytes) :
    (reply q client line).output = q.output := by
  cases client <;> by_cases captured : q.capture <;> simp [reply, captured]
  all_goals split <;> rfl

theorem print_contexts (st : State) (q : QueueData) (client : Option Nat) (line : Bytes) :
    (print st q client line).contexts = q.contexts := by
  unfold print
  split <;> simp [emit]

theorem error_contexts (st : State) (q : QueueData) (client : Option Nat)
    (cmd : Option Command) (line : Bytes) :
    (error st q client cmd line).contexts = q.contexts := by
  unfold error
  dsimp only
  split <;> (try dsimp only) <;> split <;> simp [emit, setRetval]

theorem guard_contexts (p : Params) (st : State) (q : QueueData) (client : Option Nat)
    (kind : String) (control : Bool) :
    (guard p st q client kind control).contexts = q.contexts := by
  cases client <;> by_cases captured : q.capture <;> simp [guard, captured, emit]
  all_goals split <;> rfl

theorem guard_absent (p : Params) (st : State) (q : QueueData) (client : Option Nat)
    (kind : String) (control : Bool) (h : (clientAt st client).any (·.control) = false) :
    guard p st q client kind control = q := by
  cases client <;> simp [guard, h]

def guardLine (p : Params) (num : Nat) (kind : String) (control : Bool) : Bytes :=
  bytes s!"%{kind} {p.time num} {num} {if control then 1 else 0}"

theorem guard_number (p : Params) (st : State) (q : QueueData) (client : Option Nat)
    (kind : String) (control : Bool) :
    (guard p st q client kind control).number = q.number := by
  cases client <;> by_cases cap : q.capture <;> simp [guard, cap, emit]
  all_goals split <;> rfl

theorem guard_capture (p : Params) (st : State) (q : QueueData) (client : Option Nat)
    (kind : String) (control : Bool) :
    (guard p st q client kind control).capture = q.capture := by
  cases client <;> by_cases cap : q.capture <;> simp [guard, cap, emit]
  all_goals split <;> simp [cap]

theorem guard_nextId (p : Params) (st : State) (q : QueueData) (client : Option Nat)
    (kind : String) (control : Bool) :
    (guard p st q client kind control).nextId = q.nextId := by
  cases client <;> by_cases cap : q.capture <;> simp [guard, cap, emit]
  all_goals split <;> rfl

theorem guard_cfgFinished (p : Params) (st : State) (q : QueueData) (client : Option Nat)
    (kind : String) (control : Bool) :
    (guard p st q client kind control).cfgFinished = q.cfgFinished := by
  cases client <;> by_cases cap : q.capture <;> simp [guard, cap, emit]
  all_goals split <;> rfl

theorem guard_output (p : Params) (st : State) (q : QueueData) (id : Nat)
    (kind : String) (control : Bool) :
    (guard p st q (some id) kind control).output =
      q.output ++ if (clientAt st (some id)).any (·.control) then
        [Output.mk (some id) .control (guardLine p q.number kind control)]
      else [] := by
  by_cases active : (clientAt st (some id)).any (·.control) = true <;>
    by_cases cap : q.capture = true <;>
    simp [guard, guardLine, emit, active, cap]

theorem record_contexts (q : QueueData) (st : State) (prep : Prepared) (step : Step) :
    (recordStep q st prep step).contexts =
      (writeCurrent q prep.parent.context step.current
        (step.current.bind (saveContextTarget step.state))).contexts := by
  have accumulate (lines : List Bytes) (d : QueueData) :
      (lines.foldl (fun q line => print st q prep.client line) d).contexts = d.contexts := by
    induction lines generalizing d with
    | nil => rfl
    | cons line rest ih => simp [List.foldl_cons, ih, print_contexts]
  unfold recordStep
  cases step.error <;> simp [error_contexts, accumulate, Option.elim] <;>
    split <;> simp [accumulate]

theorem record_number (q : QueueData) (st : State) (prep : Prepared) (step : Step) :
    (recordStep q st prep step).number = q.number := by
  have rNum (d : QueueData) (c : Option Nat) (line : Except (Option Bytes) Bytes) :
      (reply d c line).number = d.number := by
    cases c <;> by_cases cap : d.capture <;> simp [reply, cap]
    all_goals split <;> rfl
  have pNum (d : QueueData) (line : Bytes) : (print st d prep.client line).number = d.number := by
    unfold print; split <;> simp [emit, rNum]
  have fNum (lines : List Bytes) (d : QueueData) :
      (lines.foldl (fun acc line => print st acc prep.client line) d).number = d.number := by
    induction lines generalizing d with
    | nil => rfl
    | cons l ls ih => rw [List.foldl_cons, ih, pNum]
  have eNum (d : QueueData) (msg : Bytes) :
      (error st d prep.client (some prep.command) msg).number = d.number := by
    unfold error; dsimp only; split <;> (try dsimp only) <;> split <;> simp [emit, setRetval, rNum]
  have wNum : (writeCurrent q prep.parent.context step.current
      (step.current.bind (saveContextTarget step.state))).number = q.number := by
    cases step.current <;> rfl
  unfold recordStep
  cases step.error with
  | none =>
    simp only [Option.elim]
    split <;> simp [rNum, fNum, wNum]
  | some msg =>
    simp only [Option.elim, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [eNum, fNum, wNum]

theorem record_capture (q : QueueData) (st : State) (prep : Prepared) (step : Step) :
    (recordStep q st prep step).capture = q.capture := by
  have rCap (d : QueueData) (c : Option Nat) (line : Except (Option Bytes) Bytes) :
      (reply d c line).capture = d.capture := by
    cases c <;> by_cases cap : d.capture <;> simp [reply, cap]
    all_goals split <;> rfl
  have pCap (d : QueueData) (line : Bytes) : (print st d prep.client line).capture = d.capture := by
    unfold print; split <;> simp [emit, rCap]
  have fCap (lines : List Bytes) (d : QueueData) :
      (lines.foldl (fun acc line => print st acc prep.client line) d).capture = d.capture := by
    induction lines generalizing d with
    | nil => rfl
    | cons l ls ih => rw [List.foldl_cons, ih, pCap]
  have eCap (d : QueueData) (msg : Bytes) :
      (error st d prep.client (some prep.command) msg).capture = d.capture := by
    unfold error; dsimp only; split <;> (try dsimp only) <;> split <;> simp [emit, setRetval, rCap]
  have wCap : (writeCurrent q prep.parent.context step.current
      (step.current.bind (saveContextTarget step.state))).capture = q.capture := by
    cases step.current <;> rfl
  unfold recordStep
  cases step.error with
  | none =>
    simp only [Option.elim]
    split <;> simp [rCap, fCap, wCap]
  | some msg =>
    simp only [Option.elim, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [eCap, fCap, wCap]

theorem record_control (q : QueueData) (st : State) (prep : Prepared) (step : Step) (cid : Nat) :
    (contextAt (recordStep q st prep step) cid).control = (contextAt q cid).control := by
  rw [contextAt, record_contexts]
  cases hCur : step.current with
  | none => rfl
  | some cur =>
    unfold writeCurrent
    by_cases hEq : prep.parent.context = cid
    · subst hEq; simp [get_put_same, contextAt]
    · have hNe : (prep.parent.context == cid) = false := by simp [hEq]
      have hPut : ∀ (xs : List (Nat × Context)) (k k' : Nat) (v : Context), k ≠ k' →
          get (put xs k v) k' = get xs k' := by
        intro xs k k' v hne
        induction xs with
        | nil => simp [get, put, hne]
        | cons pair rest ih =>
          obtain ⟨a, b⟩ := pair
          by_cases ha : a = k
          · subst ha; simp [get, put, hne]
          · by_cases ha' : a = k'
            · subst ha'; simp [get, put, ha]
            · simpa [get, put, ha, ha'] using ih
      simp [hPut _ _ _ _ hEq, contextAt]

theorem insertHook_suppressed (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (name : Bytes) (target : Option Find.FindState) (client : Option Nat)
    (h : (contextAt q prep.parent.context).noHooks = true) :
    insertHook p st q prep name target client = .ok q := by
  simp [insertHook, h, Pure.pure, Except.pure]

theorem insertHook_absent (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (client : Option Nat)
    (h : ∀ t, hookOption st t name = none) :
    insertHook p st q prep name target client = .ok q := by
  simp [insertHook, h, Pure.pure, Except.pure]

theorem notifyEventWaiters_empty (p : Params) (st : State) (q : QueueData) (payload : Hooks.Payload)
    (empty : q.eventWaiters = []) :
    notifyEventWaiters p st q payload = .ok q := by
  cases q
  dsimp only at empty
  subst empty
  simp [notifyEventWaiters, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem fireCommandHook_suppressed (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (client : Option Nat)
    (h : (contextAt q prep.parent.context).noHooks = true) :
    fireCommandHook p st q prep name target client = .ok q := by
  simp [fireCommandHook, insertHook_suppressed _ _ _ _ _ _ _ h, h, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem fireCommandHook_legacy (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (client : Option Nat)
    (legacy : p.literalCaller = false) :
    fireCommandHook p st q prep name target client = insertHook p st q prep name target client := by
  unfold fireCommandHook
  cases h : insertHook p st q prep name target client <;>
    simp [h, legacy, Bind.bind, Except.bind, Pure.pure, Except.pure]

def emptyHookStep (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) : QueueData :=
  if (contextAt q prep.parent.context).noHooks then q
  else
    let srv := toFind p.given st
    let current := (target.orElse (fun _ => Find.Resolution.fromNothing srv {})).getD {}
    match hookOption st current name with
    | none => q
    | some (owner, _) =>
      (freshContext (trackHook p q owner name) {
        current := validCurrent srv current
        savedTarget := if p.literalCaller then saveContextTarget st (validCurrent srv current) else none
        noHooks := true
        formats := hookFormats name prep.command
        commandLine := (contextAt q prep.parent.context).commandLine }).1

def emptyHookEffect (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (metadata : Metadata) (result : Disposition) : QueueData :=
  let parent := prep.parent
  let ctx := contextAt q parent.context
  let client := if result == .error then parent.client else prep.client
  let srv := toFind p.given st
  let target := ([prep.target, resolvedCurrent st ctx].find? (Find.validState srv)).orElse
    (fun _ => Find.fromClient srv client {})
  if result == .error then emptyHookStep p st q prep (bytes "command-error") target
  else if metadata.afterHook && target.isSome then
    emptyHookStep p st q prep (bytes "after-" ++ prep.command.name) target
  else q

def activeHookName (prep : Prepared) (metadata : Metadata) (status : Disposition) : Option Bytes :=
  if status == .error then some (bytes "command-error")
  else if metadata.afterHook then some (bytes "after-" ++ prep.command.name)
  else none

theorem insertHook_empty_entries (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (client : Option Nat)
    (hEmpty : ∀ t owner entry, hookOption st t name = some (owner, entry) →
      Options.options_array_items entry = []) :
    insertHook p st q prep name target client = .ok (emptyHookStep p st q prep name target) := by
  unfold insertHook emptyHookStep
  cases hNH : (contextAt q prep.parent.context).noHooks with
  | true => simp [Pure.pure, Except.pure]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hOpt : hookOption st ((target.orElse (fun _ => Find.Resolution.fromNothing (toFind p.given st) {})).getD {}) name with
    | none => simp [Pure.pure, Except.pure]
    | some located =>
      obtain ⟨owner, entry⟩ := located
      have hArr : Options.options_array_items entry = [] := hEmpty _ owner entry hOpt
      simp [hArr, List.mergeSort_nil, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem emptyHookStep_eventWaiters (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) :
    (emptyHookStep p st q prep name target).eventWaiters = q.eventWaiters := by
  unfold emptyHookStep
  dsimp only
  split
  · rfl
  · split
    · rfl
    · unfold freshContext trackHook; split <;> rfl

theorem emptyHookStep_fields (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) :
    let d := emptyHookStep p st q prep name target
    d.output = q.output ∧ d.number = q.number ∧ d.capture = q.capture ∧
      d.cfgFinished = q.cfgFinished ∧ d.pendingNotices = q.pendingNotices ∧
      q.nextId ≤ d.nextId := by
  unfold emptyHookStep
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    · unfold freshContext trackHook; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_succ _⟩

theorem emptyHookStep_contextAt_ne (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (id : Nat) (hne : id ≠ q.nextId) :
    contextAt (emptyHookStep p st q prep name target) id = contextAt q id := by
  have hPut : ∀ (xs : List (Nat × Context)) (k k' : Nat) (v : Context), k ≠ k' →
      get (put xs k v) k' = get xs k' := by
    intro xs k k' v hne'
    induction xs with
    | nil => simp [get, put, hne']
    | cons pair rest ih =>
      obtain ⟨a, b⟩ := pair
      by_cases ha : a = k
      · subst ha; simp [get, put, hne']
      · by_cases ha' : a = k'
        · subst ha'; simp [get, put, ha]
        · simpa [get, put, ha, ha'] using ih
  unfold emptyHookStep
  dsimp only
  split
  · rfl
  · split
    · rfl
    · unfold contextAt freshContext trackHook
      split
      · simp only [countHook]; rw [hPut q.contexts q.nextId id _ (Ne.symm hne)]
      · rw [hPut q.contexts q.nextId id _ (Ne.symm hne)]

theorem emptyHookEffect_fields (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (metadata : Metadata) (result : Disposition) :
    let d := emptyHookEffect p st q prep metadata result
    d.output = q.output ∧ d.number = q.number ∧ d.capture = q.capture ∧
      d.cfgFinished = q.cfgFinished ∧ d.pendingNotices = q.pendingNotices ∧
      q.nextId ≤ d.nextId := by
  unfold emptyHookEffect
  dsimp only
  split
  · exact emptyHookStep_fields ..
  · split
    · exact emptyHookStep_fields ..
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem emptyHookEffect_contextAt_ne (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (metadata : Metadata) (result : Disposition) (id : Nat) (hne : id ≠ q.nextId) :
    contextAt (emptyHookEffect p st q prep metadata result) id = contextAt q id := by
  unfold emptyHookEffect
  dsimp only
  split
  · exact emptyHookStep_contextAt_ne _ _ _ _ _ _ id hne
  · split
    · exact emptyHookStep_contextAt_ne _ _ _ _ _ _ id hne
    · rfl

theorem fireCommandHook_empty_entries (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (client : Option Nat)
    (noWaiters : q.eventWaiters = [])
    (hEmpty : ∀ t owner entry, hookOption st t name = some (owner, entry) →
      Options.options_array_items entry = []) :
    fireCommandHook p st q prep name target client = .ok (emptyHookStep p st q prep name target) := by
  unfold fireCommandHook
  rw [insertHook_empty_entries _ _ _ _ _ _ _ hEmpty]
  simp only [Bind.bind, Except.bind]
  split
  · rfl
  · exact notifyEventWaiters_empty p st _ _ ((emptyHookStep_eventWaiters p st q prep name target).trans noWaiters)

theorem applyHooks_empty_entries (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (metadata : Metadata) (status : Disposition) (noWaiters : q.eventWaiters = [])
    (hEmpty : ∀ t name owner entry, activeHookName prep metadata status = some name →
      hookOption st t name = some (owner, entry) → Options.options_array_items entry = []) :
    applyHooks p st q prep metadata status = .ok (emptyHookEffect p st q prep metadata status) := by
  unfold applyHooks emptyHookEffect
  cases status with
  | error =>
    have hE : (Disposition.error == Disposition.error) = true := rfl
    simp only [hE, ↓reduceIte]
    exact fireCommandHook_empty_entries p st q prep _ _ _ noWaiters
      (fun t owner entry h => hEmpty t _ owner entry (by simp [activeHookName]) h)
  | normal =>
    have hE : (Disposition.normal == Disposition.error) = false := rfl
    simp only [hE, Bool.false_eq_true, ↓reduceIte]
    by_cases hM : metadata.afterHook = true
    · simp only [hM, Bool.true_and]
      split
      · exact fireCommandHook_empty_entries p st q prep _ _ _ noWaiters
          (fun t owner entry h => hEmpty t _ owner entry (by simp [activeHookName, hM]) h)
      · rfl
    · simp [hM]
  | wait =>
    have hE : (Disposition.wait == Disposition.error) = false := rfl
    simp only [hE, Bool.false_eq_true, ↓reduceIte]
    by_cases hM : metadata.afterHook = true
    · simp only [hM, Bool.true_and]
      split
      · exact fireCommandHook_empty_entries p st q prep _ _ _ noWaiters
          (fun t owner entry h => hEmpty t _ owner entry (by simp [activeHookName, hM]) h)
      · rfl
    · simp [hM]

theorem fireCommandHook_absent (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (client : Option Nat)
    (noWaiters : q.eventWaiters = []) (h : ∀ t, hookOption st t name = none) :
    fireCommandHook p st q prep name target client = .ok q := by
  unfold fireCommandHook
  rw [insertHook_absent _ _ _ _ _ _ _ h]
  simp only [Bind.bind, Except.bind]
  split
  · rfl
  · exact notifyEventWaiters_empty p st q _ noWaiters

theorem no_hooks (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (metadata : Metadata) (status : Disposition)
    (noWaiters : q.eventWaiters = []) (h : ∀ t name, hookOption st t name = none) :
    applyHooks p st q prep metadata status = .ok q := by
  cases status <;> simp [applyHooks, fireCommandHook_absent, noWaiters, h]

def queueAfter (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (prep : Prepared) (status : Disposition) : QueueData :=
  let q := guard p st q prep.parent.client (if status == .error then "error" else "end")
    (contextAt q prep.parent.context).control
  let rest := (items q key).drop 1
  match status with
  | .wait => changePhase q prep.parent.id .waiting
  | .normal => setItems q key rest
  | .error => setItems q key (prune prep.command.group rest)

theorem finish_empty_entries (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (prep : Prepared) (metadata : Metadata) (status : Disposition)
    (noWaiters : q.eventWaiters = []) (ctxFresh : prep.parent.context ≠ q.nextId)
    (hEmpty : ∀ t name owner entry, activeHookName prep metadata status = some name →
      hookOption st t name = some (owner, entry) → Options.options_array_items entry = []) :
    finish p st q key prep metadata status =
      .ok (queueAfter p st (emptyHookEffect p st q prep metadata status) key prep status) := by
  unfold finish queueAfter
  dsimp only
  rw [applyHooks_empty_entries p st q prep metadata status noWaiters hEmpty]
  rw [emptyHookEffect_contextAt_ne p st q prep metadata status prep.parent.context ctxFresh]
  rfl

theorem finish_without_hooks (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (prep : Prepared) (metadata : Metadata) (status : Disposition)
    (noWaiters : q.eventWaiters = []) (h : ∀ t name, hookOption st t name = none) :
    finish p st q key prep metadata status = .ok (queueAfter p st q key prep status) := by
  unfold finish
  rw [no_hooks p st q prep metadata status noWaiters h]
  rfl

def delegatedEventsList (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (step : Step) : List Hooks.Payload :=
  let lifecycle := prep.command.parsed.toList.flatMap fun cmd =>
    let inv : Invocation := { client := prep.client, current := resolvedCurrent st (contextAt q prep.parent.context) }
    eventsFromOccurrences p st ((Events.lifecycleEvents p.given st inv cmd step).getD [])
  q.pendingHooks.getD (lifecycle ++
    Hooks.clientEvents p.given st step.state prep.command.name step.events prep.targetClient)

theorem enqueueEvent_silent (p : Params) (st : State) (q : QueueData) (payload : Hooks.Payload)
    (hooks : Bool) (noWaiters : q.eventWaiters = [])
    (noReg : hooks = true → Hooks.registered p.given.catalog (payload.snapshot.getD st) payload.name = false) :
    enqueueEvent p st q payload hooks = .ok q := by
  unfold enqueueEvent
  by_cases h : hooks = true
  · simp [h, noReg h, notifyEventWaiters_empty _ _ _ _ noWaiters, Bind.bind, Except.bind]
  · simp [h, notifyEventWaiters_empty _ _ _ _ noWaiters, Bind.bind, Except.bind]

theorem delegatedEvents_silent (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (step : Step) (noWaiters : q.eventWaiters = [])
    (noReg : p.literalCaller = true → !eventHooksSuppressed p q prep.parent = true →
      ∀ ev ∈ delegatedEventsList p st q prep step,
        Hooks.registered p.given.catalog (ev.snapshot.getD step.state) ev.name = false) :
    delegatedEvents p st q prep step =
      .ok (if p.literalCaller then { monitorFilter step.state q with pendingHooks := none } else q) := by
  unfold delegatedEvents
  cases hLit : p.literalCaller with
  | false => simp [Pure.pure, Except.pure]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let q0 : QueueData := { monitorFilter step.state q with pendingHooks := none }
    have hWait0 : q0.eventWaiters = [] := noWaiters
    have hCtxEq : ∀ id, contextAt (monitorFilter step.state q) id = contextAt q id := fun _ => rfl
    have hSupEq : eventHooksSuppressed p q0 prep.parent = eventHooksSuppressed p q prep.parent := rfl
    have hEvsEq : (monitorFilter step.state q).pendingHooks.getD
        ((prep.command.parsed.toList.flatMap fun cmd =>
          eventsFromOccurrences p st ((Events.lifecycleEvents p.given st
            { client := prep.client, current := resolvedCurrent st (contextAt (monitorFilter step.state q) prep.parent.context) }
            cmd step).getD [])) ++
        Hooks.clientEvents p.given st step.state prep.command.name step.events prep.targetClient) =
        delegatedEventsList p st q prep step := rfl
    have foldSilent : ∀ (evs : List Hooks.Payload) (hooks : Bool),
        (hooks = true → ∀ ev ∈ evs, Hooks.registered p.given.catalog (ev.snapshot.getD step.state) ev.name = false) →
        evs.foldlM (fun data event => enqueueEvent p step.state data event hooks) q0 = .ok q0 := by
      intro evs hooks hAll
      induction evs with
      | nil => rfl
      | cons ev rest ih =>
        simp only [List.foldlM_cons, Bind.bind, Except.bind]
        rw [enqueueEvent_silent p step.state q0 ev hooks hWait0 (fun hh => hAll hh ev (List.mem_cons_self ..))]
        exact ih (fun hh e he => hAll hh e (List.mem_cons_of_mem _ he))
    rw [hEvsEq, hSupEq]
    exact foldSilent _ _ (fun hh => noReg hLit hh)

def flushNotices (q : QueueData) : QueueData :=
  if q.pendingNotices.isEmpty then q
  else { q with notices := q.notices ++ q.pendingNotices, pendingNotices := [] }

theorem record_eventWaiters (q : QueueData) (st : State) (prep : Prepared) (step : Step) :
    (recordStep q st prep step).eventWaiters = q.eventWaiters := by
  have rW (d : QueueData) (c : Option Nat) (line : Except (Option Bytes) Bytes) :
      (reply d c line).eventWaiters = d.eventWaiters := by
    cases c <;> by_cases cap : d.capture <;> simp [reply, cap]
    all_goals split <;> rfl
  have pW (d : QueueData) (line : Bytes) : (print st d prep.client line).eventWaiters = d.eventWaiters := by
    unfold print; split <;> simp [emit, rW]
  have fW (lines : List Bytes) (d : QueueData) :
      (lines.foldl (fun acc line => print st acc prep.client line) d).eventWaiters = d.eventWaiters := by
    induction lines generalizing d with
    | nil => rfl
    | cons l ls ih => rw [List.foldl_cons, ih, pW]
  have eW (d : QueueData) (msg : Bytes) :
      (error st d prep.client (some prep.command) msg).eventWaiters = d.eventWaiters := by
    unfold error; dsimp only; split <;> (try dsimp only) <;> split <;> simp [emit, setRetval, rW]
  have wW : (writeCurrent q prep.parent.context step.current
      (step.current.bind (saveContextTarget step.state))).eventWaiters = q.eventWaiters := by
    cases step.current <;> rfl
  unfold recordStep
  cases step.error with
  | none =>
    simp only [Option.elim]
    split <;> simp [rW, fW, wW]
  | some msg =>
    simp only [Option.elim, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [eW, fW, wW]

def completedAs (step : Step) : Disposition :=
  if step.status == .error then .error else .normal

def delegatedQueue (p : Params) (st : State) (data : QueueData) (key : Option Nat)
    (prep : Prepared) (metadata : Metadata) (step : Step) : QueueData :=
  let recData := recordStep data st prep step
  let ev := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
  let disp := completedAs step
  let hooked := emptyHookEffect p step.state ev prep metadata disp
  let fin := queueAfter p step.state hooked key prep disp
  if !p.literalCaller then fin
  else
    flushNotices (if fin.capture && (clientAt step.state prep.parent.client).isNone then
      guard p st fin prep.parent.client (if disp == .error then "error" else "end")
        (contextAt fin prep.parent.context).control else fin)

def extraEvents (p : Params) (prep : Prepared) (metadata : Metadata) (step : Step) : List Bytes :=
  let automatic := bytes "after-" ++ prep.command.name
  let extra := step.events.filter fun name =>
    name != bytes "command-error" && (!metadata.afterHook || name != automatic)
  if p.literalCaller then extra.filter ((bytes "after-").isPrefixOf ·) else extra

theorem complete_delegated (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (prep : Prepared) (inv : Invocation) (metadata : Metadata) (step : Step) (data : QueueData)
    (hDone : takeCommandDone p q key = (q, none))
    (hExec : delegated p st q prep inv = some (step, data))
    (hEvents : extraEvents p prep metadata step = [])
    (normal : step.status = .ok ∨ step.status = .error)
    (noSplitWait : splitWaitPane st prep step = none)
    (hNoWaiters : data.eventWaiters = [])
    (hCtxFresh : prep.parent.context ≠ data.nextId)
    (hNoLifecycle : p.literalCaller = true →
      !eventHooksSuppressed p (recordStep data st prep step) prep.parent = true →
      ∀ ev ∈ delegatedEventsList p st (recordStep data st prep step) prep step,
        Hooks.registered p.given.catalog (ev.snapshot.getD step.state) ev.name = false)
    (hHooks : ∀ t name owner entry, activeHookName prep metadata (completedAs step) = some name →
      hookOption step.state t name = some (owner, entry) → Options.options_array_items entry = []) :
    runDelegated p st q key prep inv metadata =
      .ok ⟨step.state, delegatedQueue p st data key prep metadata step⟩ := by
  have hRecW : (recordStep data st prep step).eventWaiters = [] :=
    (record_eventWaiters data st prep step).trans hNoWaiters
  have hRecId : (recordStep data st prep step).nextId = data.nextId := by
    have rId (d : QueueData) (c : Option Nat) (line : Except (Option Bytes) Bytes) :
        (reply d c line).nextId = d.nextId := by
      cases c <;> by_cases cap : d.capture <;> simp [reply, cap]
      all_goals split <;> rfl
    have pId (d : QueueData) (line : Bytes) : (print st d prep.client line).nextId = d.nextId := by
      unfold print; split <;> simp [emit, rId]
    have fId (lines : List Bytes) (d : QueueData) :
        (lines.foldl (fun acc line => print st acc prep.client line) d).nextId = d.nextId := by
      induction lines generalizing d with
      | nil => rfl
      | cons l ls ih => rw [List.foldl_cons, ih, pId]
    have eId (d : QueueData) (msg : Bytes) :
        (error st d prep.client (some prep.command) msg).nextId = d.nextId := by
      unfold error; dsimp only; split <;> (try dsimp only) <;> split <;> simp [emit, setRetval, rId]
    have wId : (writeCurrent data prep.parent.context step.current
        (step.current.bind (saveContextTarget step.state))).nextId = data.nextId := by
      cases step.current <;> rfl
    unfold recordStep
    cases step.error with
    | none => simp only [Option.elim]; split <;> simp [rId, fId, wId]
    | some msg => simp only [Option.elim, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rw [eId, fId, wId]
  have hEvW : (if p.literalCaller then { monitorFilter step.state (recordStep data st prep step) with pendingHooks := none }
      else recordStep data st prep step).eventWaiters = [] := by
    cases p.literalCaller <;> simpa [monitorFilter] using hRecW
  have hEvFresh : prep.parent.context ≠ (if p.literalCaller then { monitorFilter step.state (recordStep data st prep step) with pendingHooks := none }
      else recordStep data st prep step).nextId := by
    cases p.literalCaller <;> simpa [monitorFilter, hRecId] using hCtxFresh
  have hDel := delegatedEvents_silent p st (recordStep data st prep step) prep step hRecW hNoLifecycle
  have hExtra :
      (let automatic := bytes "after-" ++ prep.command.name
       let extra := step.events.filter fun name =>
         name != bytes "command-error" && (!metadata.afterHook || name != automatic)
       if p.literalCaller then extra.filter ((bytes "after-").isPrefixOf ·) else extra) = [] := hEvents
  rcases normal with h | h
  · have hDisp : completedAs step = .normal := by simp [completedAs, h]
    have hFin := finish_empty_entries p step.state _ key prep metadata .normal hEvW hEvFresh (hDisp ▸ hHooks)
    unfold runDelegated delegatedQueue
    simp only [hDone, hExec, Option.elim_none, finishDelegated, h, hExtra, noSplitWait, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, registerPaneWait_none,
      List.foldlM_nil, Bind.bind, Except.bind, Pure.pure, Except.pure,
      hDel, hFin, completedAs, flushNotices]
    cases p.literalCaller <;> rfl
  · have hDisp : completedAs step = .error := by simp [completedAs, h]
    have hFin := finish_empty_entries p step.state _ key prep metadata .error hEvW hEvFresh (hDisp ▸ hHooks)
    unfold runDelegated delegatedQueue
    simp only [hDone, hExec, Option.elim_none, finishDelegated, h, hExtra, noSplitWait, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, registerPaneWait_none,
      List.foldlM_nil, Bind.bind, Except.bind, Pure.pure, Except.pure,
      hDel, hFin, completedAs, flushNotices]
    cases p.literalCaller <;> rfl

def bodyOutputFor (id : Nat) (control : Bool) (step : Step) : List Output :=
  step.lines.map (Output.mk (some id) (if control then .control else .stdout)) ++
    step.error.toList.map (Output.mk (some id) (if control then .control else .stderr))

def stepOutputFor (p : Params) (id num : Nat) (beginControl endControl ctxControl : Bool)
    (step : Step) : List Output :=
  (if beginControl then [Output.mk (some id) .control (guardLine p num "begin" ctxControl)] else []) ++
  bodyOutputFor id beginControl step ++
  (if endControl then
    [Output.mk (some id) .control (guardLine p num (if step.status == .error then "error" else "end") ctxControl)]
   else [])

theorem record_output_for (q : QueueData) (st : State) (prep : Prepared) (step : Step)
    (id : Nat) (c : Client) (hId : prep.client = some id)
    (hClient : clientAt st (some id) = some c) (hVisible : c.control = true ∨ c.session = none) :
    (recordStep q st prep step).output = q.output ++ bodyOutputFor id c.control step := by
  have hStream : printStream st c = some (if c.control then .control else .stdout) := by
    rcases hVisible with hc | hs
    · simp [printStream, hc]
    · cases hc : c.control <;> simp [printStream, hc, hs]
  have hErrCond : (c.control || c.session.isNone) = true := by
    rcases hVisible with hc | hs
    · simp [hc]
    · simp [hs]
  have accumulate (lines : List Bytes) (d : QueueData) :
      (lines.foldl (fun q line => print st q prep.client line) d).output =
        d.output ++ lines.map (Output.mk (some id) (if c.control then .control else .stdout)) := by
    induction lines generalizing d with
    | nil => simp
    | cons line rest ih =>
      rw [List.foldl_cons, ih]
      simp [print, emit, hId, hClient, hStream, List.append_assoc]
  rw [hId] at accumulate
  unfold recordStep bodyOutputFor
  cases step.current <;> cases step.error <;>
    simp [Option.elim, accumulate, writeCurrent, error, emit, hId, hClient, hErrCond,
      setRetval, List.append_assoc] <;>
    split <;> simp [accumulate]

theorem record_output (q : QueueData) (st : State) (prep : Prepared) (step : Step)
    (id : Nat) (c : Client) (hId : prep.client = some id)
    (hClient : clientAt st (some id) = some c) (hControl : c.control = false)
    (hSession : c.session = none) :
    (recordStep q st prep step).output = q.output ++
      step.lines.map (Output.mk (some id) .stdout) ++
      step.error.toList.map (Output.mk (some id) .stderr) := by
  simpa [bodyOutputFor, hControl, List.append_assoc] using
    record_output_for q st prep step id c hId hClient (Or.inr hSession)

def Preserves (p : Params) (P : State → Prop) : Prop :=
  ∀ st q prep inv step data, P st → delegated p st q prep inv = some (step, data) → P step.state

theorem finishDelegated_preserves (p : Params) (P : State → Prop) (st : State) (q : QueueData)
    (key : Option Nat) (prep : Prepared) (metadata : Metadata) (step : Step) (next : QState)
    (hStep : P step.state)
    (h : finishDelegated p st q key prep metadata step = .ok next) : P next.state := by
  unfold finishDelegated at h
  cases hs : step.status <;>
    simp [hs, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  all_goals
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h <;> cases h <;> exact hStep

theorem runDelegated_preserves (p : Params) (P : State → Prop) (preserves : Preserves p P)
    (st : State) (q : QueueData) (key : Option Nat) (prep : Prepared) (inv : Invocation)
    (metadata : Metadata) (next : QState) (initial : P st)
    (h : runDelegated p st q key prep inv metadata = .ok next) : P next.state := by
  unfold runDelegated at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i pair hs
    obtain ⟨step, data⟩ := pair
    exact finishDelegated_preserves p P _ _ _ _ _ _ _ (preserves _ _ _ _ _ _ initial hs) h

theorem fireCommand_preserves (p : Params) (P : State → Prop) (preserves : Preserves p P)
    (st : State) (q : QueueData) (key : Option Nat) (item : Item) (cmd : Command) (next : QState)
    (initial : P st) (h : fireCommand p st q key item cmd = .ok next) : P next.state := by
  unfold fireCommand at h
  simp only [Except.bind] at h
  split at h
  · contradiction
  · rename_i details _
    obtain ⟨data, prep, inv, failed⟩ := details
    dsimp only at h
    let choice : Except Bytes Plan :=
      if failed then .ok (.complete data .error) else plan p st data prep
    change choice.bind (enact p st key data prep inv (p.metadata cmd.name)) = .ok next at h
    have preservedChoice (value : Except Bytes Plan)
        (hValue : value.bind (enact p st key data prep inv (p.metadata cmd.name)) = .ok next) :
        P next.state := by
      cases value with
      | error reason => contradiction
      | ok act =>
        cases act with
        | delegate => exact runDelegated_preserves p P preserves _ _ _ _ _ _ _ initial hValue
        | complete out result =>
          have preservedFinish (finished : Except Bytes QueueData)
              (hFinished : finished.map (fun q => (⟨st, q⟩ : QState)) = .ok next) :
              P next.state := by
            cases finished with
            | error reason => contradiction
            | ok data =>
              cases hFinished
              exact initial
          exact preservedFinish (finish p st out key prep (p.metadata cmd.name) result) hValue
    exact preservedChoice choice h

theorem fireItem_preserves (p : Params) (P : State → Prop) (preserves : Preserves p P)
    (st : State) (q : QueueData) (key : Option Nat) (item : Item) (next : QState)
    (initial : P st) (h : fireItem p st q key item = .ok next) : P next.state := by
  cases hp : item.phase with
  | waiting =>
    simp [fireItem, hp] at h
    subst next
    exact initial
  | continued =>
    simp [fireItem, hp] at h
    subst next
    exact initial
  | fresh =>
    cases hb : item.body with
    | command cmd =>
      simp only [fireItem, hp, hb] at h
      split at h
      · cases h
        exact initial
      · exact fireCommand_preserves p P preserves _ _ _ _ _ _ initial h
    | callback cb =>
      simp only [fireItem, hp, hb] at h
      cases hc : runCallback p st { q with number := q.number + 1 } item cb <;>
        simp [hc, Except.map] at h
      subst next
      exact initial

def Result.Holds (P : State → Prop) : Result → Prop
  | .done q | .blocked q => P q.state
  | .outside _ | .exhausted => True

def Result.HoldsQueue (P : QueueData → Prop) : Result → Prop
  | .done q | .blocked q => P q.queue
  | .outside _ | .exhausted => True

theorem stopped_preserves (P : State → Prop) (q : QState) (initial : P q.state) :
    (stopped q).Holds P := by
  unfold stopped
  split <;> exact initial

theorem advance_preserves (p : Params) (P : State → Prop) (preserves : Preserves p P)
    (q : QState) (act : Action) (scan : Scan) (initial : P q.state) :
    match advance p q act scan with
    | .ok (next, _) => P next.state
    | .error result => result.Holds P := by
  cases act with
  | stop => exact stopped_preserves P q initial
  | outside => trivial
  | rescan => exact initial
  | complete job =>
    cases h : completeJob p q.state q.queue job <;> simp [advance, h, Result.Holds, initial]
  | fire key item rest =>
    cases h : fireItem p q.state q.queue key item with
    | error reason => simp [advance, h, Result.Holds]
    | ok next =>
      simpa [advance, h] using fireItem_preserves p P preserves _ _ _ _ _ initial h

theorem drain_preserves (p : Params) (P : State → Prop) (preserves : Preserves p P)
    (fuel : Nat) (q : QState) (scan : Scan) (initial : P q.state) :
    (drain p fuel q scan).Holds P := by
  induction fuel generalizing q scan with
  | zero =>
    unfold drain
    split <;> first | exact stopped_preserves P q initial | trivial
  | succ fuel ih =>
    unfold drain
    have hs := advance_preserves p P preserves q (action p q.queue scan) scan initial
    split
    · rename_i next scan h
      rw [h] at hs
      exact ih next scan hs
    · rename_i result h
      rw [h] at hs
      exact hs

theorem run_preserves (p : Params) (P : State → Prop) (preserves : Preserves p P)
    (q : QState) (client : Option Nat) (text : Bytes) (initial : P q.state) :
    (runText p q client text).Holds P :=
  drain_preserves p P preserves _ _ _ initial

def PreservesAll (p : Params) (P : State → Prop) : Prop :=
  (∀ st inv argv step, P st → p.exec st inv argv = some step → P step.state) ∧
    (∀ exec, p.execQueued = some exec →
      ∀ st q prep inv step data, P st → exec st q prep inv = some (step, data) → P step.state)

theorem PreservesAll.selected {p : Params} {P : State → Prop}
    (h : PreservesAll p P) : Preserves p P := by
  intro st q prep inv step data initial ran
  cases choice : p.execQueued with
  | some exec => exact h.2 exec choice st q prep inv step data initial (by simpa [delegated, choice] using ran)
  | none =>
    cases stepResult : p.exec st inv prep.command.argv with
    | none => simp [delegated, choice, stepResult] at ran
    | some found =>
      have same : found = step := by simpa [delegated, choice, stepResult] using
        (congrArg (fun x : Option (Step × QueueData) => x.map Prod.fst) ran)
      subst step
      exact h.1 _ _ _ _ initial stepResult

theorem run_preserves_all (p : Params) (P : State → Prop) (preserves : PreservesAll p P)
    (q : QState) (initial : P q.state) : (run p q).Holds P :=
  drain_preserves p P preserves.selected _ _ _ initial

theorem runText_preserves_all (p : Params) (P : State → Prop) (preserves : PreservesAll p P)
    (q : QState) (client : Option Nat) (text : Bytes) (initial : P q.state) :
    (runText p q client text).Holds P :=
  run_preserves p P preserves.selected q client text initial

theorem runArgv_preserves_all (p : Params) (P : State → Prop) (preserves : PreservesAll p P)
    (q : QState) (client : Option Nat) (argv : List Bytes) (initial : P q.state) :
    (runArgv p q client argv).Holds P :=
  run_preserves_all p P preserves (submitArgv p q client argv) initial

structure WorkStill (before after : QueueData) : Prop where
  queues : after.queues = before.queues
  jobs : after.jobs = before.jobs
  channels : after.channels = before.channels
  depth : after.sourceDepth = before.sourceDepth
  eventWaiters : after.eventWaiters = before.eventWaiters

theorem WorkStill.trans {a b c : QueueData} (ab : WorkStill a b) (bc : WorkStill b c) :
    WorkStill a c :=
  ⟨bc.queues.trans ab.queues, bc.jobs.trans ab.jobs, bc.channels.trans ab.channels,
    bc.depth.trans ab.depth, bc.eventWaiters.trans ab.eventWaiters⟩

theorem emptyHookStep_work (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) :
    WorkStill q (emptyHookStep p st q prep name target) := by
  unfold emptyHookStep
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · unfold freshContext trackHook; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem emptyHookEffect_work (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (metadata : Metadata) (result : Disposition) :
    WorkStill q (emptyHookEffect p st q prep metadata result) := by
  unfold emptyHookEffect
  dsimp only
  split
  · exact emptyHookStep_work ..
  · split
    · exact emptyHookStep_work ..
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem WorkStill.refl (q : QueueData) : WorkStill q q := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem reply_work (q : QueueData) (client : Option Nat) (line : Except (Option Bytes) Bytes) :
    WorkStill q (reply q client line) := by
  unfold reply
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases client
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem guard_work (p : Params) (st : State) (q : QueueData) (client : Option Nat)
    (kind : String) (control : Bool) :
    WorkStill q (guard p st q client kind control) := by
  cases client with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some id =>
    by_cases active : (clientAt st (some id)).any (·.control) = true <;>
      by_cases capture : q.capture = true <;>
      simp [guard, active, capture] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem print_work (st : State) (q : QueueData) (client : Option Nat) (line : Bytes) :
    WorkStill q (print st q client line) := by
  apply (reply_work q client (.ok line)).trans
  unfold print
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem error_work (st : State) (q : QueueData) (client : Option Nat) (cmd : Option Command)
    (line : Bytes) : WorkStill q (error st q client cmd line) := by
  apply (reply_work q client (.error (some line))).trans
  unfold error
  dsimp only
  split <;> (try dsimp only) <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem record_work (q : QueueData) (st : State) (prep : Prepared) (step : Step) :
    WorkStill q (recordStep q st prep step) := by
  have foldPrint (lines : List Bytes) (d : QueueData) :
      WorkStill d (lines.foldl (fun q line => print st q prep.client line) d) := by
    induction lines generalizing d with
    | nil => exact WorkStill.refl _
    | cons x xs ih => exact (print_work st d prep.client x).trans (ih _)
  have current : WorkStill q (writeCurrent q prep.parent.context step.current
      (step.current.bind (saveContextTarget step.state))) := by
    cases step.current <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply current.trans
  unfold recordStep
  apply (foldPrint step.lines _).trans
  cases h : step.error
  · simp only [h, Option.elim, Option.isNone_none, Bool.and_true]
    split
    · apply reply_work
    · exact WorkStill.refl _
  · simp only [h, Option.elim, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    apply error_work

def numbered (q : QueueData) : QueueData := { q with number := q.number + 1 }

def begun (p : Params) (q : QState) (item : Item) : QueueData :=
  guard p q.state (numbered q.queue) item.client "begin" (contextAt (numbered q.queue) item.context).control

theorem begun_work (p : Params) (q : QState) (item : Item) :
    WorkStill q.queue (begun p q item) :=
  (show WorkStill q.queue (numbered q.queue) from ⟨rfl, rfl, rfl, rfl, rfl⟩).trans
    (guard_work p q.state (numbered q.queue) item.client "begin" _)

theorem begun_contexts (p : Params) (q : QState) (item : Item) :
    (begun p q item).contexts = q.queue.contexts :=
  guard_contexts p q.state (numbered q.queue) item.client "begin" _

theorem begun_number (p : Params) (q : QState) (item : Item) :
    (begun p q item).number = q.queue.number + 1 :=
  guard_number p q.state (numbered q.queue) item.client "begin" _

theorem begun_capture (p : Params) (q : QState) (item : Item) :
    (begun p q item).capture = q.queue.capture :=
  guard_capture p q.state (numbered q.queue) item.client "begin" _

theorem begun_nextId (p : Params) (q : QState) (item : Item) :
    (begun p q item).nextId = q.queue.nextId :=
  guard_nextId p q.state (numbered q.queue) item.client "begin" _

theorem begun_cfgFinished (p : Params) (q : QState) (item : Item) :
    (begun p q item).cfgFinished = q.queue.cfgFinished :=
  guard_cfgFinished p q.state (numbered q.queue) item.client "begin" _

structure DelegateSame (before after : QueueData) : Prop extends WorkStill before after where
  contexts : after.contexts = before.contexts
  nextId : after.nextId = before.nextId
  cfgFinished : after.cfgFinished = before.cfgFinished
  output : after.output = before.output
  number : after.number = before.number
  capture : after.capture = before.capture

theorem DelegateSame.refl (q : QueueData) : DelegateSame q q :=
  ⟨WorkStill.refl q, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem DelegateSame.trans {a b c : QueueData} (ab : DelegateSame a b) (bc : DelegateSame b c) :
    DelegateSame a c :=
  ⟨ab.toWorkStill.trans bc.toWorkStill, bc.contexts.trans ab.contexts, bc.nextId.trans ab.nextId,
    bc.cfgFinished.trans ab.cfgFinished, bc.output.trans ab.output, bc.number.trans ab.number,
    bc.capture.trans ab.capture⟩

def textInput (p : Params) (q : QState) (key : Option Nat) (text : Bytes) : QState :=
  submit p q key text { control := (clientAt q.state key).any (·.control) }

structure ReadyCommand (p : Params) (q : QState) (key : Option Nat)
    (item : Item) (cmd : Command) (prep : Prepared) : Prop where
  fresh : item.phase = .fresh
  body : item.body = .command cmd
  alive : (item.client.isSome && (clientAt q.state item.client).isNone) = false
  parent : prep.parent = item
  command : prep.command = cmd
  prepared : prepare p q.state (begun p q item) item cmd (p.metadata cmd.name) =
    .ok (begun p q item, prep, invocationFor p q.state (begun p q item) item, false)

theorem ReadyCommand.fires {p : Params} {q : QState} {key : Option Nat}
    {item : Item} {cmd : Command} {prep : Prepared} (ready : ReadyCommand p q key item cmd prep)
    {choice : Plan} (choose : plan p q.state (begun p q item) prep = .ok choice) :
    fireItem p q.state q.queue key item =
      enact p q.state key (begun p q item) prep
        (invocationFor p q.state (begun p q item) item) (p.metadata cmd.name) choice := by
  simp only [fireItem, ready.fresh, ready.body, ready.alive, Bool.false_eq_true, ↓reduceIte]
  change fireCommand p q.state (numbered q.queue) key item cmd = _
  unfold fireCommand
  dsimp only
  change (prepare p q.state (begun p q item) item cmd (p.metadata cmd.name)).bind _ = _
  rw [ready.prepared]
  simp [Except.bind, choose]

theorem items_of_only {q : QueueData} {key : Option Nat} {list : List Item}
    (h : q.queues = [(key, list)]) (other : Option Nat) :
    items q other = if key == other then list else [] := by
  by_cases same : key = other <;> simp [items, get, h, same]

theorem action_first {p : Params} {q : QueueData} {key : Option Nat}
    {item : Item} {tail : List Item} (h : q.queues = [(key, item :: tail)])
    (ready : item.phase ≠ .waiting) (before after : List (Option Nat))
    (notBefore : key ∉ before) (progressed : Bool) :
    action p q ⟨before ++ key :: after, progressed⟩ = .fire key item (key :: after) := by
  have skip (k : Option Nat) (ne : key ≠ k) :
      (items q k).head?.any (·.phase != .waiting) = false := by
    simp [items_of_only h, ne]
  have atKey : items q key = item :: tail := by simp [items_of_only h]
  have drop :
      (before ++ key :: after).dropWhile (fun k => !(items q k).head?.any (·.phase != .waiting)) =
        key :: after := by
    induction before with
    | nil => simp [atKey, ready, List.dropWhile]
    | cons k rest ih =>
      have hne : key ≠ k := fun e => notBefore (List.mem_cons.mpr (Or.inl e))
      have hrest : key ∉ rest := fun mem => notBefore (List.mem_cons_of_mem _ mem)
      simp [List.dropWhile, skip k hne, ih hrest]
  simp [action, drop, atKey]

theorem action_singleClient {p : Params} {q : QState} {item : Item} {tail : List Item}
    {c : Client} (clients : q.state.clients = [c]) (only : q.queue.queues = [(some 0, item :: tail)])
    (ready : item.phase ≠ .waiting) :
    action p q.queue (startScan q.state) = .fire (some 0) item [some 0] := by
  rw [show startScan q.state = ⟨[none, some 0], false⟩ from by simp [startScan, clients]]
  exact action_first only ready [none] [] (by simp) false

theorem drain_fires (p : Params) (fuel : Nat) (q next : QState) (scan : Scan)
    (key : Option Nat) (item : Item) (rest : List (Option Nat))
    (selected : action p q.queue scan = .fire key item rest)
    (fired : fireItem p q.state q.queue key item = .ok next) :
    drain p (fuel + 1) q scan =
      drain p fuel next ⟨rest, scan.progressed ||
        (item.phase == .fresh && !((itemAt next.queue item.id).any (·.phase == .waiting)))⟩ := by
  simp [drain, selected, advance, fired]

theorem idle_action (p : Params) (q : QueueData) (key : Option Nat)
    (empty : q.queues = [(key, [])]) (jobs : q.jobs = []) (scan : Scan) :
    action p q scan = if scan.progressed then .rescan else .stop := by
  have itemEmpty (other : Option Nat) : items q other = [] := by simp [items_of_only empty]
  have skipped : scan.keys.dropWhile
      (fun k => !(items q k).head?.any (·.phase != .waiting)) = [] := by
    simp only [itemEmpty, List.head?_nil, Option.any_none, Bool.not_false]
    induction scan.keys <;> simp_all [List.dropWhile]
  simp [action, skipped, jobs]

theorem drain_idle (p : Params) (fuel : Nat) (q : QState) (scan : Scan)
    (key : Option Nat) (empty : q.queue.queues = [(key, [])]) (jobs : q.queue.jobs = []) :
    drain p (fuel + 1) q scan = .done q := by
  have stops : stopped q = .done q := by simp [stopped, empty]
  have initial : action p q.queue (startScan q.state) = .stop := by
    simp [idle_action p q.queue key empty jobs, startScan]
  have ending : drain p fuel q (startScan q.state) = .done q := by
    cases fuel <;> simp [drain, initial, advance, stops]
  cases h : scan.progressed <;>
    simp [drain, idle_action p q.queue key empty jobs, h, advance, stops, ending]

theorem idle_action_all_empty (p : Params) (q : QueueData)
    (empty : ∀ entry ∈ q.queues, entry.2 = []) (jobs : q.jobs = []) (scan : Scan) :
    action p q scan = if scan.progressed then .rescan else .stop := by
  have itemEmpty (other : Option Nat) : items q other = [] := by
    unfold items get
    cases hFind : q.queues.find? (·.1 == other) with
    | none => rfl
    | some entry =>
      have hMem := List.mem_of_find?_eq_some hFind
      simp [empty entry hMem]
  have skipped : scan.keys.dropWhile
      (fun k => !(items q k).head?.any (·.phase != .waiting)) = [] := by
    simp only [itemEmpty, List.head?_nil, Option.any_none, Bool.not_false]
    induction scan.keys <;> simp_all [List.dropWhile]
  simp [action, skipped, jobs]

theorem drain_idle_all_empty (p : Params) (fuel : Nat) (q : QState) (scan : Scan)
    (empty : ∀ entry ∈ q.queue.queues, entry.2 = []) (jobs : q.queue.jobs = []) :
    drain p (fuel + 1) q scan = .done q := by
  have hAny : q.queue.queues.any (fun entry => !entry.2.isEmpty) = false := by
    apply List.any_eq_false.mpr
    intro entry hMem
    simp [empty entry hMem]
  have stops : stopped q = .done q := by simp [stopped, hAny]
  have initial : action p q.queue (startScan q.state) = .stop := by
    simp [idle_action_all_empty p q.queue empty jobs, startScan]
  have ending : drain p fuel q (startScan q.state) = .done q := by
    cases fuel <;> simp [drain, initial, advance, stops]
  cases h : scan.progressed <;>
    simp [drain, idle_action_all_empty p q.queue empty jobs, h, advance, stops, ending]

def endGuardControl (p : Params) (before after : State) (q : QueueData) (client : Option Nat) : Bool :=
  (clientAt after client).any (·.control) ||
    (p.literalCaller && q.capture && (clientAt after client).isNone && (clientAt before client).any (·.control))

def ordinaryNext (p : Params) (q : QState) (key : Option Nat) (prep : Prepared) (step : Step)
    (data : QueueData) : QState :=
  ⟨step.state, delegatedQueue p q.state data key prep (p.metadata prep.command.name) step⟩

structure OrdinaryStep (p : Params) (q : QState) (key : Option Nat)
    (item : Item) (cmd : Command) (prep : Prepared) (step : Step)
    (data : QueueData) : Prop extends
    ReadyCommand p q key item cmd prep where
  choice : plan p q.state (begun p q item) prep = .ok .delegate
  noDone : takeCommandDone p (begun p q item) key = (begun p q item, none)
  exec : delegated p q.state (begun p q item) prep
      (invocationFor p q.state (begun p q item) item) = some (step, data)
  same : DelegateSame (begun p q item) data
  events : extraEvents p prep (p.metadata cmd.name) step = []
  completed : step.status = .ok ∨ step.status = .error
  noSplitWait : splitWaitPane q.state prep step = none
  noWaiters : q.queue.eventWaiters = []
  ctxFresh : prep.parent.context ≠ q.queue.nextId
  noLifecycle : p.literalCaller = true →
    !eventHooksSuppressed p (recordStep data q.state prep step) prep.parent = true →
    ∀ ev ∈ delegatedEventsList p q.state (recordStep data q.state prep step) prep step,
      Hooks.registered p.given.catalog (ev.snapshot.getD step.state) ev.name = false
  hooks : ∀ target name owner entry,
    activeHookName prep (p.metadata cmd.name) (completedAs step) = some name →
    hookOption step.state target name = some (owner, entry) →
    Options.options_array_items entry = []

theorem OrdinaryStep.fires {p : Params} {q : QState} {key : Option Nat}
    {item : Item} {cmd : Command} {prep : Prepared} {step : Step} {data : QueueData}
    (ordinary : OrdinaryStep p q key item cmd prep step data) :
    fireItem p q.state q.queue key item = .ok (ordinaryNext p q key prep step data) := by
  rw [ordinary.toReadyCommand.fires ordinary.choice]
  have hW : data.eventWaiters = [] :=
    ordinary.same.eventWaiters.trans ((begun_work p q item).eventWaiters.trans ordinary.noWaiters)
  have hFresh : prep.parent.context ≠ data.nextId := by
    rw [ordinary.same.nextId, begun_nextId]
    exact ordinary.ctxFresh
  have hC := complete_delegated p q.state (begun p q item) key prep
    (invocationFor p q.state (begun p q item) item) (p.metadata cmd.name) step data
    ordinary.noDone ordinary.exec ordinary.events ordinary.completed ordinary.noSplitWait hW hFresh ordinary.noLifecycle ordinary.hooks
  simpa [enact, ordinaryNext, ordinary.command] using hC

def remainingAfter (step : Step) (cmd : Command) (tail : List Item) : List Item :=
  if step.status == .error then prune cmd.group tail else tail

theorem flushNotices_work (q : QueueData) : WorkStill q (flushNotices q) := by
  unfold flushNotices; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem flushNotices_contexts (q : QueueData) : (flushNotices q).contexts = q.contexts := by
  unfold flushNotices; split <;> rfl

theorem flushNotices_output (q : QueueData) : (flushNotices q).output = q.output := by
  unfold flushNotices; split <;> rfl

theorem flushNotices_number (q : QueueData) : (flushNotices q).number = q.number := by
  unfold flushNotices; split <;> rfl

theorem flushNotices_nextId (q : QueueData) : (flushNotices q).nextId = q.nextId := by
  unfold flushNotices; split <;> rfl

theorem flushNotices_capture (q : QueueData) : (flushNotices q).capture = q.capture := by
  unfold flushNotices; split <;> rfl

theorem record_nextId (q : QueueData) (st : State) (prep : Prepared) (step : Step) :
    (recordStep q st prep step).nextId = q.nextId := by
  have rId (d : QueueData) (c : Option Nat) (line : Except (Option Bytes) Bytes) :
      (reply d c line).nextId = d.nextId := by
    cases c <;> by_cases cap : d.capture <;> simp [reply, cap]
    all_goals split <;> rfl
  have pId (d : QueueData) (line : Bytes) : (print st d prep.client line).nextId = d.nextId := by
    unfold print; split <;> simp [emit, rId]
  have fId (lines : List Bytes) (d : QueueData) :
      (lines.foldl (fun acc line => print st acc prep.client line) d).nextId = d.nextId := by
    induction lines generalizing d with
    | nil => rfl
    | cons l ls ih => rw [List.foldl_cons, ih, pId]
  have eId (d : QueueData) (msg : Bytes) :
      (error st d prep.client (some prep.command) msg).nextId = d.nextId := by
    unfold error; dsimp only; split <;> (try dsimp only) <;> split <;> simp [emit, setRetval, rId]
  have wId : (writeCurrent q prep.parent.context step.current
      (step.current.bind (saveContextTarget step.state))).nextId = q.nextId := by
    cases step.current <;> rfl
  unfold recordStep
  cases step.error with
  | none => simp only [Option.elim]; split <;> simp [rId, fId, wId]
  | some msg => simp only [Option.elim, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rw [eId, fId, wId]

theorem delegatedQueue_work (p : Params) (st : State) (data : QueueData) (key : Option Nat)
    (prep : Prepared) (metadata : Metadata) (step : Step) (item : Item) (tail : List Item)
    (atHead : items data key = item :: tail) :
    let out := delegatedQueue p st data key prep metadata step
    out.queues = put data.queues key (remainingAfter step prep.command tail) ∧
      out.jobs = data.jobs ∧ out.channels = data.channels ∧
      out.sourceDepth = data.sourceDepth ∧ out.eventWaiters = data.eventWaiters := by
  let recData := recordStep data st prep step
  let ev := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
  let disp := completedAs step
  let hooked := emptyHookEffect p step.state ev prep metadata disp
  let endGuard := guard p step.state hooked prep.parent.client
    (if disp == .error then "error" else "end") (contextAt hooked prep.parent.context).control
  have hEvWork : WorkStill recData ev := by dsimp only [ev]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hBefore : WorkStill data endGuard :=
    (((record_work _ _ _ _).trans hEvWork).trans (emptyHookEffect_work ..)).trans (guard_work ..)
  have old : items endGuard key = item :: tail := by simpa [items, hBefore.queues] using atHead
  let fin := queueAfter p step.state hooked key prep disp
  have hFinQ : fin.queues = put data.queues key (remainingAfter step prep.command tail) := by
    by_cases failed : (step.status == .error) = true
    · have hD : disp = .error := by simp [disp, completedAs, failed]
      have hG : guard p step.state hooked prep.parent.client "error" (contextAt hooked prep.parent.context).control = endGuard := by
        simp [endGuard, hD]
      simp [fin, queueAfter, hD, hG, old, setItems, hBefore.queues, remainingAfter, failed]
    · have hD : disp = .normal := by simp [disp, completedAs, failed]
      have hG : guard p step.state hooked prep.parent.client "end" (contextAt hooked prep.parent.context).control = endGuard := by
        simp [endGuard, hD]
      simp [fin, queueAfter, hD, hG, old, setItems, hBefore.queues, remainingAfter, failed]
  have hFinRest : fin.jobs = data.jobs ∧ fin.channels = data.channels ∧
      fin.sourceDepth = data.sourceDepth ∧ fin.eventWaiters = data.eventWaiters := by
    by_cases failed : (step.status == .error) = true
    · have hD : disp = .error := by simp [disp, completedAs, failed]
      have hG : guard p step.state hooked prep.parent.client "error" (contextAt hooked prep.parent.context).control = endGuard := by
        simp [endGuard, hD]
      simp [fin, queueAfter, hD, hG, setItems, hBefore.jobs, hBefore.channels, hBefore.depth, hBefore.eventWaiters]
    · have hD : disp = .normal := by simp [disp, completedAs, failed]
      have hG : guard p step.state hooked prep.parent.client "end" (contextAt hooked prep.parent.context).control = endGuard := by
        simp [endGuard, hD]
      simp [fin, queueAfter, hD, hG, setItems, hBefore.jobs, hBefore.channels, hBefore.depth, hBefore.eventWaiters]
  have hTail : WorkStill fin (delegatedQueue p st data key prep metadata step) := by
    unfold delegatedQueue
    dsimp only
    change WorkStill fin (if !p.literalCaller then fin else
      flushNotices (if fin.capture && (clientAt step.state prep.parent.client).isNone then
        guard p st fin prep.parent.client (if disp == .error then "error" else "end")
          (contextAt fin prep.parent.context).control else fin))
    split
    · exact WorkStill.refl fin
    · apply WorkStill.trans _ (flushNotices_work _)
      split
      · exact guard_work ..
      · exact WorkStill.refl fin
  exact ⟨hTail.queues.trans hFinQ, hTail.jobs.trans hFinRest.1, hTail.channels.trans hFinRest.2.1,
    hTail.depth.trans hFinRest.2.2.1, hTail.eventWaiters.trans hFinRest.2.2.2⟩

theorem ordinaryNext_queues_gen (p : Params) (q : QState) (key : Option Nat)
    (prep : Prepared) (step : Step) (data : QueueData) (item : Item) (tail : List Item)
    (same : DelegateSame (begun p q prep.parent) data)
    (atHead : items q.queue key = item :: tail) :
    (ordinaryNext p q key prep step data).queue.queues =
        put q.queue.queues key (remainingAfter step prep.command tail) ∧
      (ordinaryNext p q key prep step data).queue.jobs = q.queue.jobs := by
  have hBW := (begun_work p q prep.parent).trans same.toWorkStill
  have hAt : items data key = item :: tail := by simpa [items, hBW.queues] using atHead
  have hW := delegatedQueue_work p q.state data key prep (p.metadata prep.command.name) step item tail hAt
  exact ⟨by simpa [ordinaryNext, hBW.queues] using hW.1, hW.2.1.trans hBW.jobs⟩

theorem ordinaryNext_work (p : Params) (q : QState) (key : Option Nat)
    (prep : Prepared) (step : Step) (item : Item) (tail : List Item)
    (data : QueueData) (same : DelegateSame (begun p q prep.parent) data)
    (queue : q.queue.queues = [(key, item :: tail)]) :
    (ordinaryNext p q key prep step data).queue.queues =
        [(key, remainingAfter step prep.command tail)] ∧
      (ordinaryNext p q key prep step data).queue.jobs = q.queue.jobs := by
  have atHead : items q.queue key = item :: tail := by simp [items_of_only queue]
  obtain ⟨hq, hj⟩ := ordinaryNext_queues_gen p q key prep step data item tail same atHead
  exact ⟨by simpa [queue, put] using hq, hj⟩

theorem ordinaryNext_number (p : Params) (q : QState) (key : Option Nat)
    (prep : Prepared) (step : Step) (data : QueueData)
    (same : DelegateSame (begun p q prep.parent) data) :
    (ordinaryNext p q key prep step data).queue.number = q.queue.number + 1 := by
  let recData := recordStep data q.state prep step
  have hRecN : recData.number = q.queue.number + 1 :=
    (record_number _ _ _ _).trans (same.number.trans (begun_number p q prep.parent))
  let ev := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
  have hEvN : ev.number = q.queue.number + 1 := by dsimp only [ev]; split <;> exact hRecN
  let hooked := emptyHookEffect p step.state ev prep (p.metadata prep.command.name) (completedAs step)
  have hHookN : hooked.number = q.queue.number + 1 := (emptyHookEffect_fields ..).2.1.trans hEvN
  let fin := queueAfter p step.state hooked key prep (completedAs step)
  have hFinN : fin.number = q.queue.number + 1 := by
    dsimp only [fin, queueAfter]
    cases completedAs step <;> simp [setItems, changePhase, guard_number, hHookN]
  change (delegatedQueue p q.state data key prep (p.metadata prep.command.name) step).number = _
  unfold delegatedQueue
  change (if !p.literalCaller then fin else
    flushNotices (if fin.capture && (clientAt step.state prep.parent.client).isNone then
      guard p q.state fin prep.parent.client (if completedAs step == .error then "error" else "end")
        (contextAt fin prep.parent.context).control else fin)).number = _
  split
  · exact hFinN
  · rw [flushNotices_number]
    split
    · rw [guard_number]; exact hFinN
    · exact hFinN

theorem ordinaryNext_capture (p : Params) (q : QState) (key : Option Nat)
    (prep : Prepared) (step : Step) (data : QueueData)
    (same : DelegateSame (begun p q prep.parent) data) :
    (ordinaryNext p q key prep step data).queue.capture = q.queue.capture := by
  let recData := recordStep data q.state prep step
  have hRecC : recData.capture = q.queue.capture :=
    (record_capture _ _ _ _).trans (same.capture.trans (begun_capture p q prep.parent))
  let ev := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
  have hEvC : ev.capture = q.queue.capture := by dsimp only [ev]; split <;> exact hRecC
  let hooked := emptyHookEffect p step.state ev prep (p.metadata prep.command.name) (completedAs step)
  have hHookC : hooked.capture = q.queue.capture := (emptyHookEffect_fields ..).2.2.1.trans hEvC
  let fin := queueAfter p step.state hooked key prep (completedAs step)
  have hFinC : fin.capture = q.queue.capture := by
    dsimp only [fin, queueAfter]
    cases completedAs step <;> simp [setItems, changePhase, guard_capture, hHookC]
  change (delegatedQueue p q.state data key prep (p.metadata prep.command.name) step).capture = _
  unfold delegatedQueue
  change (if !p.literalCaller then fin else
    flushNotices (if fin.capture && (clientAt step.state prep.parent.client).isNone then
      guard p q.state fin prep.parent.client (if completedAs step == .error then "error" else "end")
        (contextAt fin prep.parent.context).control else fin)).capture = _
  split
  · exact hFinC
  · rw [flushNotices_capture]
    split
    · rw [guard_capture]; exact hFinC
    · exact hFinC

theorem run_first (p : Params) (q next : QState) (fuel : Nat) (item : Item)
    (tail : List Item) (c : Client) (clients : q.state.clients = [c])
    (queue : q.queue.queues = [(some 0, item :: tail)]) (ready : item.phase ≠ .waiting)
    (f : p.fuel = fuel + 1) (fired : fireItem p q.state q.queue (some 0) item = .ok next) :
    ∃ scan, scan.keys = [some 0] ∧ run p q = drain p fuel next scan := by
  unfold run
  rw [f, drain_fires p fuel q next _ _ _ _ (action_singleClient clients queue ready) fired]
  exact ⟨_, rfl, rfl⟩

theorem drain_next (p : Params) (q next : QState) (fuel : Nat) (scan : Scan)
    (item : Item) (tail : List Item) (keys : scan.keys = [some 0])
    (queue : q.queue.queues = [(some 0, item :: tail)]) (ready : item.phase ≠ .waiting)
    (fired : fireItem p q.state q.queue (some 0) item = .ok next) :
    ∃ after, after.keys = [some 0] ∧ drain p (fuel + 1) q scan = drain p fuel next after := by
  have selected : action p q.queue scan = .fire (some 0) item [some 0] := by
    cases scan with
    | mk actual progressed =>
      change actual = [some 0] at keys
      subst actual
      exact action_first queue ready [] [] (by simp) progressed
  rw [drain_fires p fuel q next scan _ _ _ selected fired]
  exact ⟨_, rfl, rfl⟩

def stepOutput (id : Nat) (step : Step) : List Output :=
  step.lines.map (Output.mk (some id) .stdout) ++
    step.error.toList.map (Output.mk (some id) .stderr)

structure ClientOutputStep (id : Nat) (q : QState) (prep : Prepared) (c : Client) : Prop where
  recipient : prep.client = some id
  parentClient : prep.parent.client = some id
  client : clientAt q.state (some id) = some c
  visible : c.control = true ∨ c.session = none

theorem ordinaryNext_output (p : Params) (q : QState) (key : Option Nat) (id : Nat)
    (prep : Prepared) (step : Step) (c : Client)
    (data : QueueData) (same : DelegateSame (begun p q prep.parent) data)
    (ctxFresh : prep.parent.context ≠ q.queue.nextId)
    (out : ClientOutputStep id q prep c) :
    (ordinaryNext p q key prep step data).queue.output = q.queue.output ++
      stepOutputFor p id (q.queue.number + 1) c.control
        (endGuardControl p q.state step.state q.queue (some id))
        (contextAt q.queue prep.parent.context).control step := by
  have hBegunOut : (begun p q prep.parent).output = q.queue.output ++
      if c.control then
        [Output.mk (some id) .control (guardLine p (q.queue.number + 1) "begin" (contextAt q.queue prep.parent.context).control)]
      else [] := by
    unfold begun
    rw [out.parentClient, guard_output]
    simp [out.client, numbered, contextAt]
  have hDataOut : data.output = (begun p q prep.parent).output := same.output
  let recData := recordStep data q.state prep step
  have hRecOut : recData.output = data.output ++ bodyOutputFor id c.control step :=
    record_output_for data q.state prep step id c out.recipient out.client out.visible
  have hRecNum : recData.number = q.queue.number + 1 :=
    (record_number _ _ _ _).trans (same.number.trans (begun_number p q prep.parent))
  have hRecCap : recData.capture = q.queue.capture :=
    (record_capture _ _ _ _).trans (same.capture.trans (begun_capture p q prep.parent))
  have hRecNid : recData.nextId = q.queue.nextId :=
    (record_nextId _ _ _ _).trans (same.nextId.trans (begun_nextId p q prep.parent))
  have hRecCtrl : (contextAt recData prep.parent.context).control =
      (contextAt q.queue prep.parent.context).control := by
    rw [record_control, contextAt, same.contexts, begun_contexts]
    rfl
  let ev := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
  have hEvOut : ev.output = recData.output := by dsimp only [ev]; split <;> rfl
  have hEvNum : ev.number = q.queue.number + 1 := by dsimp only [ev]; split <;> exact hRecNum
  have hEvCap : ev.capture = q.queue.capture := by dsimp only [ev]; split <;> exact hRecCap
  have hEvNid : ev.nextId = q.queue.nextId := by dsimp only [ev]; split <;> exact hRecNid
  have hEvCtrl : (contextAt ev prep.parent.context).control = (contextAt q.queue prep.parent.context).control := by
    dsimp only [ev]; split <;> exact hRecCtrl
  let hooked := emptyHookEffect p step.state ev prep (p.metadata prep.command.name) (completedAs step)
  have hHF := emptyHookEffect_fields p step.state ev prep (p.metadata prep.command.name) (completedAs step)
  have hHookOut : hooked.output = ev.output := hHF.1
  have hHookNum : hooked.number = q.queue.number + 1 := hHF.2.1.trans hEvNum
  have hHookCap : hooked.capture = q.queue.capture := hHF.2.2.1.trans hEvCap
  have hHookCtrl : (contextAt hooked prep.parent.context).control = (contextAt q.queue prep.parent.context).control := by
    rw [emptyHookEffect_contextAt_ne _ _ _ _ _ _ _ (hEvNid.symm ▸ ctxFresh)]
    exact hEvCtrl
  let kind := if completedAs step == .error then "error" else "end"
  have hKind : kind = if step.status == .error then "error" else "end" := by
    dsimp only [kind, completedAs]
    by_cases hE : (step.status == .error) = true <;> simp [hE]
  let fin := queueAfter p step.state hooked key prep (completedAs step)
  have hFinOut : fin.output = ev.output ++
      if (clientAt step.state (some id)).any (·.control) then
        [Output.mk (some id) .control (guardLine p (q.queue.number + 1) kind (contextAt q.queue prep.parent.context).control)]
      else [] := by
    dsimp only [fin, queueAfter]
    rw [out.parentClient, hHookCtrl]
    have hG := guard_output p step.state hooked id kind (contextAt q.queue prep.parent.context).control
    rw [hHookOut, hHookNum] at hG
    cases hD : completedAs step with
    | wait =>
      have hK : kind = "end" := by simp [kind, hD]
      simp only [hD, beq_iff_eq, reduceCtorEq, ↓reduceIte, changePhase]
      simpa [hK] using hG
    | normal =>
      have hK : kind = "end" := by simp [kind, hD]
      simp only [hD, beq_iff_eq, reduceCtorEq, ↓reduceIte, setItems]
      simpa [hK] using hG
    | error =>
      have hK : kind = "error" := by simp [kind, hD]
      simp only [hD, beq_self_eq_true, ↓reduceIte, setItems]
      simpa [hK] using hG
  have hFinNum : fin.number = q.queue.number + 1 := by
    dsimp only [fin, queueAfter]
    cases completedAs step <;> simp [setItems, changePhase, guard_number, hHookNum]
  have hFinCap : fin.capture = q.queue.capture := by
    dsimp only [fin, queueAfter]
    cases completedAs step <;> simp [setItems, changePhase, guard_capture, hHookCap]
  have hFinCtrl : (contextAt fin prep.parent.context).control = (contextAt q.queue prep.parent.context).control := by
    dsimp only [fin, queueAfter]
    cases completedAs step <;> simp [setItems, changePhase, contextAt, guard_contexts] <;> exact hHookCtrl
  have hBase : ev.output = q.queue.output ++
      (if c.control then [Output.mk (some id) .control (guardLine p (q.queue.number + 1) "begin" (contextAt q.queue prep.parent.context).control)] else []) ++
      bodyOutputFor id c.control step := by
    rw [hEvOut, hRecOut, hDataOut, hBegunOut]
  change (delegatedQueue p q.state data key prep (p.metadata prep.command.name) step).output = _
  unfold delegatedQueue
  change (if !p.literalCaller then fin else
    flushNotices (if fin.capture && (clientAt step.state prep.parent.client).isNone then
      guard p q.state fin prep.parent.client kind (contextAt fin prep.parent.context).control else fin)).output = _
  cases hLit : p.literalCaller with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [hFinOut, hBase]
    simp [stepOutputFor, endGuardControl, hLit, hKind, List.append_assoc]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [flushNotices_output, out.parentClient]
    by_cases hDead : (fin.capture && (clientAt step.state (some id)).isNone) = true
    · simp only [hDead, ↓reduceIte]
      have hNone : (clientAt step.state (some id)).isNone = true := (Bool.and_eq_true _ _).mp hDead |>.2
      have hCap : q.queue.capture = true := by rw [← hFinCap]; exact (Bool.and_eq_true _ _).mp hDead |>.1
      have hNoAfter : (clientAt step.state (some id)).any (·.control) = false := by
        cases hC : clientAt step.state (some id) <;> simp_all
      rw [guard_output, hFinOut, hBase, hFinNum, hFinCtrl]
      simp [stepOutputFor, endGuardControl, hLit, hCap, hNone, hNoAfter, out.client, hKind, List.append_assoc]
    · simp only [hDead, Bool.false_eq_true, ↓reduceIte]
      have hNotDead : (q.queue.capture && (clientAt step.state (some id)).isNone) = false := by
        rw [← hFinCap]
        cases h : fin.capture && (clientAt step.state (some id)).isNone <;> simp_all
      rw [hFinOut, hBase]
      simp [stepOutputFor, endGuardControl, hLit, hNotDead, hKind, List.append_assoc]

theorem resolvedCurrent_save (st : State) (ctx : Context) (target : Find.FindState) :
    resolvedCurrent st { ctx with current := target, savedTarget := saveContextTarget st target } = target := by
  unfold saveContextTarget resolvedCurrent
  cases hSave : Sessions.saveTarget st target with
  | none => rfl
  | some saved =>
    simp only [Option.filter]
    by_cases hLive : Sessions.liveTarget st saved = some target <;> simp [hLive]

theorem ordinaryNext_current (p : Params) (q : QState) (key : Option Nat)
    (prep : Prepared) (step : Step) (next : Item) (current : Find.FindState)
    (data : QueueData) (same : DelegateSame (begun p q prep.parent) data)
    (ctxFresh : prep.parent.context ≠ q.queue.nextId)
    (shared : next.context = prep.parent.context) (written : step.current = some current)
    (valid : Find.validState (toFind p.given step.state) current = true) :
    (invocationFor p step.state (numbered (ordinaryNext p q key prep step data).queue) next).current = current := by
  let recData := recordStep data q.state prep step
  let ev := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
  have hRecNid : recData.nextId = q.queue.nextId :=
    (record_nextId _ _ _ _).trans (same.nextId.trans (begun_nextId p q prep.parent))
  have hEvNid : ev.nextId = q.queue.nextId := by dsimp only [ev]; split <;> exact hRecNid
  have hEvC : ev.contexts = recData.contexts := by dsimp only [ev]; split <;> rfl
  let hooked := emptyHookEffect p step.state ev prep (p.metadata prep.command.name) (completedAs step)
  have hHookCtx : contextAt hooked next.context = contextAt recData next.context := by
    rw [emptyHookEffect_contextAt_ne _ _ _ _ _ _ _ (by rw [shared, hEvNid]; exact ctxFresh)]
    simp [contextAt, hEvC]
  let fin := queueAfter p step.state hooked key prep (completedAs step)
  have hFinC : fin.contexts = hooked.contexts := by
    dsimp only [fin, queueAfter]
    cases completedAs step <;> simp [setItems, changePhase, guard_contexts]
  have hOutC : (ordinaryNext p q key prep step data).queue.contexts = hooked.contexts := by
    change (delegatedQueue p q.state data key prep (p.metadata prep.command.name) step).contexts = _
    unfold delegatedQueue
    change (if !p.literalCaller then fin else
      flushNotices (if fin.capture && (clientAt step.state prep.parent.client).isNone then
        guard p q.state fin prep.parent.client (if completedAs step == .error then "error" else "end")
          (contextAt fin prep.parent.context).control else fin)).contexts = _
    split
    · exact hFinC
    · rw [flushNotices_contexts]
      split
      · rw [guard_contexts]; exact hFinC
      · exact hFinC
  have hCtxAt : contextAt (numbered (ordinaryNext p q key prep step data).queue) next.context =
      contextAt recData next.context := by
    change contextAt (ordinaryNext p q key prep step data).queue next.context = _
    rw [contextAt, hOutC]
    exact hHookCtx
  have hRecCtx : recData.contexts =
      put data.contexts prep.parent.context
        { contextAt data prep.parent.context with
          current := current
          savedTarget := saveContextTarget step.state current } := by
    dsimp only [recData]
    rw [record_contexts, written]; rfl
  rw [invocationFor, currentOf, hCtxAt]
  simp [contextAt, hRecCtx, shared, get_put_same, resolvedCurrent_save, validCurrent, valid]

theorem runText_single (p : Params) (q : QState) (text : Bytes)
    (c : Client) (item : Item) (cmd : Command) (prep : Prepared) (step : Step)
    (data : QueueData)
    (submitted : QState) (submission : submitted = textInput p q (some 0) text)
    (clients : submitted.state.clients = [c])
    (queue : submitted.queue.queues = [(some 0, [item])]) (jobs : submitted.queue.jobs = [])
    (fuel : p.fuel = n + 2)
    (ordinary : OrdinaryStep p submitted (some 0) item cmd prep step data)
    (out : ClientOutputStep 0 submitted prep c) :
    ∃ next, runText p q (some 0) text = .done next ∧ next.state = step.state ∧
      next.queue.output = submitted.queue.output ++
        stepOutputFor p 0 (submitted.queue.number + 1) c.control
          (endGuardControl p submitted.state step.state submitted.queue (some 0))
          (contextAt submitted.queue prep.parent.context).control step := by
  let next := ordinaryNext p submitted (some 0) prep step data
  have same' : DelegateSame (begun p submitted prep.parent) data := by
    simpa [ordinary.parent] using ordinary.same
  have work := ordinaryNext_work p submitted (some 0) prep step item [] data same' queue
  have empty : next.queue.queues = [(some 0, [])] := by
    rw [work.1]
    simp [remainingAfter, prune]
  obtain ⟨scan, _, runHead⟩ := run_first p submitted next (n + 1) item [] c clients queue
    (by simp [ordinary.fresh]) fuel ordinary.fires
  refine ⟨next, ?_, rfl, ordinaryNext_output p submitted _ 0 _ _ c data same' ordinary.ctxFresh out⟩
  change run p (textInput p q (some 0) text) = .done next
  rw [← submission, runHead, drain_idle p n next scan (some 0) empty (work.2.trans jobs)]

theorem runText_sequence (p : Params) (q : QState) (text : Bytes)
    (c d : Client) (a b : Item) (cmdA cmdB : Command) (aPrep bPrep : Prepared) (first second : Step)
    (dataA dataB : QueueData)
    (submitted : QState) (submission : submitted = textInput p q (some 0) text)
    (middle : QState) (middleStep : middle = ordinaryNext p submitted (some 0) aPrep first dataA)
    (clients : submitted.state.clients = [c])
    (queue : submitted.queue.queues = [(some 0, [a, b])]) (jobs : submitted.queue.jobs = [])
    (fuel : p.fuel = n + 3)
    (firstRuns : OrdinaryStep p submitted (some 0) a cmdA aPrep first dataA)
    (secondRuns : OrdinaryStep p middle (some 0) b cmdB bPrep second dataB)
    (firstOk : first.status = .ok) (shared : b.context = aPrep.parent.context)
    (current : Find.FindState) (written : first.current = some current)
    (valid : Find.validState (toFind p.given first.state) current = true)
    (outA : ClientOutputStep 0 submitted aPrep c) (outB : ClientOutputStep 0 middle bPrep d) :
    (invocationFor p first.state (numbered middle.queue) b).current = current ∧
    ∃ next, runText p q (some 0) text = .done next ∧ next.state = second.state ∧
      next.queue.output = submitted.queue.output ++
        stepOutputFor p 0 (submitted.queue.number + 1) c.control
          (endGuardControl p submitted.state first.state submitted.queue (some 0))
          (contextAt submitted.queue aPrep.parent.context).control first ++
        stepOutputFor p 0 (submitted.queue.number + 2) d.control
          (endGuardControl p first.state second.state middle.queue (some 0))
          (contextAt middle.queue bPrep.parent.context).control second := by
  subst middle
  let middle := ordinaryNext p submitted (some 0) aPrep first dataA
  have sameA : DelegateSame (begun p submitted aPrep.parent) dataA := by
    simpa [firstRuns.parent] using firstRuns.same
  have sameB : DelegateSame (begun p middle bPrep.parent) dataB := by
    simpa [secondRuns.parent] using secondRuns.same
  have outputA := ordinaryNext_output p submitted (some 0) 0 aPrep first c dataA sameA firstRuns.ctxFresh outA
  have outputB := ordinaryNext_output p middle (some 0) 0 bPrep second d dataB sameB secondRuns.ctxFresh outB
  have numMid : middle.queue.number = submitted.queue.number + 1 :=
    ordinaryNext_number p submitted (some 0) aPrep first dataA sameA
  have workA := ordinaryNext_work p submitted (some 0) aPrep first a [b] dataA sameA queue
  have middleQueue : middle.queue.queues = [(some 0, [b])] := by
    rw [workA.1]
    have notError : (Status.ok == .error) = false := rfl
    simp [remainingAfter, firstOk, notError]
  let next := ordinaryNext p middle (some 0) bPrep second dataB
  have workB := ordinaryNext_work p middle (some 0) bPrep second b [] dataB sameB middleQueue
  have empty : next.queue.queues = [(some 0, [])] := by
    rw [workB.1]
    simp [remainingAfter, prune]
  obtain ⟨scan, keys, runHead⟩ := run_first p submitted middle (n + 2) a [b] c clients queue
    (by simp [firstRuns.fresh]) fuel firstRuns.fires
  obtain ⟨after, _, runTail⟩ := drain_next p middle next (n + 1) scan b [] keys
    middleQueue (by simp [secondRuns.fresh]) secondRuns.fires
  refine ⟨ordinaryNext_current p submitted _ _ _ b current dataA sameA firstRuns.ctxFresh shared written valid,
    next, ?_, rfl, outputB.trans ?_⟩
  · change run p (textInput p q (some 0) text) = .done next
    rw [← submission, runHead, runTail, drain_idle p n next after (some 0) empty (workB.2.trans (workA.2.trans jobs))]
  · rw [outputA, numMid]
    rfl

theorem runText_error_prunes_group (p : Params) (q : QState) (text : Bytes)
    (c : Client) (item : Item) (tail : List Item) (cmd : Command) (prep : Prepared) (step : Step)
    (data : QueueData)
    (submitted : QState) (submission : submitted = textInput p q (some 0) text)
    (middle : QState) (middleStep : middle = ordinaryNext p submitted (some 0) prep step data)
    (clients : submitted.state.clients = [c])
    (queue : submitted.queue.queues = [(some 0, item :: tail)])
    (fuel : p.fuel = n + 1)
    (ordinary : OrdinaryStep p submitted (some 0) item cmd prep step data)
    (failed : step.status = .error) (nonzero : cmd.group ≠ 0) :
    ∃ scan, scan.keys = [some 0] ∧ runText p q (some 0) text = drain p n middle scan ∧
      middle.state = step.state ∧
      middle.queue.queues = [(some 0, tail.filter (·.group != cmd.group))] := by
  subst middle
  let middle := ordinaryNext p submitted (some 0) prep step data
  have same' : DelegateSame (begun p submitted prep.parent) data := by
    simpa [ordinary.parent] using ordinary.same
  obtain ⟨scan, keys, runHead⟩ := run_first p submitted middle n item tail c clients queue
    (by simp [ordinary.fresh]) fuel ordinary.fires
  refine ⟨scan, keys, ?_, rfl, ?_⟩
  · change run p (textInput p q (some 0) text) = _
    rw [← submission, runHead]
  have checked : (Status.error == .error) = true := rfl
  simpa [remainingAfter, failed, checked, ordinary.command, prune, nonzero] using
    (ordinaryNext_work p submitted (some 0) prep step item tail data same' queue).1

theorem finish_normal_no_auto (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (prep : Prepared) (metadata : Metadata) (quiet : metadata.afterHook = false) :
    finish p st q key prep metadata .normal = .ok (queueAfter p st q key prep .normal) := by
  have different : (Disposition.normal == .error) = false := rfl
  have unchanged : applyHooks p st q prep metadata .normal = .ok q := by
    simp [applyHooks, quiet, different]
  unfold finish
  rw [unchanged]
  rfl

theorem ReadyCommand.completes {p : Params} {q : QState} {key : Option Nat}
    {item : Item} {cmd : Command} {prep : Prepared} (ready : ReadyCommand p q key item cmd prep)
    {data : QueueData} (choice : plan p q.state (begun p q item) prep = .ok (.complete data .normal))
    (quiet : (p.metadata cmd.name).afterHook = false) :
    fireItem p q.state q.queue key item =
      .ok ⟨q.state, queueAfter p q.state data key prep .normal⟩ := by
  rw [ready.fires choice]
  simp [enact, finish_normal_no_auto _ _ _ _ _ _ quiet, Except.map]

def branchAt (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (selected : Option Parse.Value) : QueueData :=
  match selected with
  | none => q
  | some value =>
    let (parsed, result) := parseBranch p st q prep value
    (insertAfter parsed prep.parent.id prep.client prep.parent.context
      (commandBodies (result.toOption.getD []))).1

theorem insert_selected_branch (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (selected : Option Parse.Value)
    (parses : ∀ value, selected = some value → ∃ commands,
      (parseBranch p st q prep value).2 = .ok commands) :
    insertBranch p st q prep selected none = (branchAt p st q prep selected, .normal) := by
  cases selected with
  | none => rfl
  | some value =>
    obtain ⟨commands, ok⟩ := parses value rfl
    cases parsed : parseBranch p st q prep value with
    | mk data result =>
      simp only [parsed, Prod.snd] at ok
      subst result
      simp [insertBranch, branchAt, parsed, Except.toOption]

theorem runText_if_format (p : Params) (q : QState) (text : Bytes) (submitted : QState)
    (submission : submitted = textInput p q (some 0) text)
    (item : Item) (cmd : Command) (prep : Prepared)
    (condition yes : Parse.Value) (rest : List Parse.Value) (expanded : Bytes)
    (ready : ReadyCommand p submitted (some 0) item cmd prep)
    (scheduler : action p submitted.queue (startScan submitted.state) = .fire (some 0) item [some 0])
    (fuel : p.fuel = n + 1)
    (name : String.fromUTF8! ⟨prep.command.name.toArray⟩ = "if-shell")
    (args : prep.command.args = condition :: yes :: rest) (flag : prep.command.has 'F' = true)
    (expansion : expand p submitted.state (begun p submitted item) prep (valueText condition) =
      .ok expanded) (quiet : (p.metadata cmd.name).afterHook = false)
    (parses : ∀ value,
      (if expanded.head?.any (fun byte => byte != 48 && byte != 0) then some yes else rest.head?) =
        some value →
      ∃ commands, (parseBranch p submitted.state (begun p submitted item) prep value).2 = .ok commands) :
    let chosen := if expanded.head?.any (fun byte => byte != 48 && byte != 0)
      then some yes else rest.head?
    let data := branchAt p submitted.state (begun p submitted item) prep chosen
    let next : QState := ⟨submitted.state, queueAfter p submitted.state data (some 0) prep .normal⟩
    ∃ scan, scan.keys = [some 0] ∧ runText p q (some 0) text = drain p n next scan := by
  dsimp only
  let selected := if expanded.head?.any (fun byte => byte != 48 && byte != 0)
    then some yes else rest.head?
  let data := branchAt p submitted.state (begun p submitted item) prep selected
  have inserted := insert_selected_branch p submitted.state (begun p submitted item) prep selected parses
  have result : ifShell p submitted.state (begun p submitted item) prep = .ok (data, .normal) := by
    simpa only [ifShell, args, expansion, flag, Bind.bind, Except.bind, ↓reduceIte,
      Pure.pure, Except.pure, formatBranch] using congrArg Except.ok inserted
  have chosen : plan p submitted.state (begun p submitted item) prep = .ok (.complete data .normal) := by
    simp [plan, name, result, Except.map]
  let next : QState := ⟨submitted.state, queueAfter p submitted.state data (some 0) prep .normal⟩
  let scan : Scan := ⟨[some 0], (startScan submitted.state).progressed ||
    (item.phase == .fresh && !((itemAt next.queue item.id).any (·.phase == .waiting)))⟩
  refine ⟨scan, rfl, ?_⟩
  change run p (textInput p q (some 0) text) = _
  rw [← submission]
  unfold run
  rw [fuel, drain_fires _ _ _ next _ _ _ _ scheduler (ready.completes chosen quiet)]

def waitData (q : QueueData) (name : Bytes) (result : ChannelResult) : QueueData :=
  continueItems (setChannel q name result.channel) result.resumed

structure ChannelCommand (cmd : Command) (name : Bytes) : Prop where
  command : String.fromUTF8! ⟨cmd.name.toArray⟩ = "wait-for"
  channel : (cmd.args.head?.map valueText |>.getD []) = name
  ordinary : cmd.has 'E' = false
  noList : cmd.has 'l' = false
  noNamed : cmd.flag 'w' = none

theorem step_wait_signal (st : State) (q : QueueData) (prep : Prepared) (name : Bytes)
    (cmd : ChannelCommand prep.command name) (signal : prep.command.has 'S' = true)
    (ch : Channel) (lookup : get q.channels name = some ch) (nonempty : ch.waiters ≠ []) :
    waitFor st q prep =
      .ok (waitData q name ⟨removeWoken { ch with waiters := [] }, ch.waiters, .normal, none⟩, .normal) := by
  have notEmpty : ch.waiters.isEmpty = false := by
    cases waiting : ch.waiters <;> simp_all
  simp [waitFor, cmd.channel, cmd.ordinary, cmd.noList, cmd.noNamed, signal, lookup,
    channelStep, notEmpty, waitData, pure, Except.pure]

theorem step_wait_unlock (st : State) (q : QueueData) (prep : Prepared) (name : Bytes)
    (cmd : ChannelCommand prep.command name)
    (signal : prep.command.has 'S' = false) (lock : prep.command.has 'L' = false)
    (unlock : prep.command.has 'U' = true) (ch : Channel) (lookup : get q.channels name = some ch)
    (held : ch.locked = true) (first : Nat) (rest : List Nat) (waiting : ch.lockers = first :: rest) :
    waitFor st q prep =
      .ok (waitData q name ⟨some { ch with lockers := rest }, [first], .normal, none⟩, .normal) := by
  simp [waitFor, cmd.channel, cmd.ordinary, cmd.noList, cmd.noNamed, signal, lock, unlock, lookup,
    channelStep, held, waiting, waitData, pure, Except.pure]

theorem guard_waitFields (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (kind : String) (control : Bool) :
    (guard p st q key kind control).wakeOrder = q.wakeOrder ∧
      (guard p st q key kind control).channels = q.channels := by
  cases key <;> by_cases capture : q.capture <;> simp [guard, capture, emit]
  all_goals split <;> simp

theorem finish_wait_fields (p : Params) (q : QState) (key : Option Nat) (item : Item) (prep : Prepared)
    (name : Bytes) (result : ChannelResult) :
    let next := queueAfter p q.state (waitData (begun p q item) name result) key prep .normal
    next.wakeOrder = q.queue.wakeOrder ++ result.resumed ∧
      next.channels = (setChannel q.queue name result.channel).channels := by
  have different : (Disposition.normal == .error) = false := rfl
  simp only [queueAfter, different, Bool.false_eq_true, ↓reduceIte, setItems]
  obtain ⟨wake, channel⟩ := guard_waitFields p q.state
    (waitData (begun p q item) name result) prep.parent.client "end"
    (contextAt (waitData (begun p q item) name result) prep.parent.context).control
  obtain ⟨bWake, bCh⟩ := guard_waitFields p q.state (numbered q.queue) item.client "begin"
    (contextAt (numbered q.queue) item.context).control
  refine ⟨wake.trans (by simp [waitData, continueItems, setChannel, begun, bWake]; rfl), channel.trans ?_⟩
  change (List.foldl (fun q id => changePhase q id .continued)
    (setChannel (begun p q item) name result.channel) result.resumed).channels = _
  have fold (ids : List Nat) (data : QueueData) :
      (ids.foldl (fun q id => changePhase q id .continued) data).channels = data.channels := by
    induction ids generalizing data with
    | nil => rfl
    | cons id rest ih => exact ih _
  rw [fold]
  simp [setChannel, begun, bCh]
  rfl

theorem waitFor_commandLine_of_nonerror {st : State} {q out : QueueData} {prep : Prepared}
    {disp : Disposition} (ran : waitFor st q prep = .ok (out, disp)) (ok : disp ≠ .error)
    (commandLine : Bool) : waitFor st q prep commandLine = .ok (out, disp) := by
  cases commandLine with
  | false => exact ran
  | true =>
    cases client : prep.client with
    | some _ =>
      simpa [waitFor, client] using ran
    | none =>
      unfold waitFor at ran ⊢
      dsimp only at ran ⊢
      split
      · rename_i hList
        simpa only [hList, ↓reduceIte] using ran
      · rename_i hList
        simp only [hList, Bool.false_eq_true, ↓reduceIte] at ran
        cases wake : prep.command.flag 'w' with
        | some _ => simpa only [wake] using ran
        | none =>
          simp only [wake, client, Option.isSome_none, Bool.false_or, Bool.true_or, Pure.pure, Except.pure] at ran ⊢
          by_cases signal : prep.command.has 'S' = true
          · simpa [signal, channelStep] using ran
          · by_cases lock : prep.command.has 'L' = true
            · simp [signal, lock, channelStep] at ran
              exact (ok ran.2.symm).elim
            · by_cases unlock : prep.command.has 'U' = true
              · simpa [signal, lock, unlock, channelStep] using ran
              · simp [signal, lock, unlock, channelStep] at ran
                exact (ok ran.2.symm).elim

theorem run_wait_operation (p : Params) (q : QState) (key : Option Nat) (item : Item) (cmd : Command)
    (prep : Prepared) (name : Bytes) (result : ChannelResult) (rest : List (Option Nat))
    (ready : ReadyCommand p q key item cmd prep) (waitCommand : ChannelCommand prep.command name)
    (scheduler : action p q.queue (startScan q.state) = .fire key item rest)
    (returns : waitFor q.state (begun p q item) prep =
      .ok (waitData (begun p q item) name result, .normal))
    (quiet : (p.metadata cmd.name).afterHook = false) (fuel : p.fuel = n + 1) :
    let next : QState := ⟨q.state, queueAfter p q.state (waitData (begun p q item) name result)
      key prep .normal⟩
    ∃ scan, scan.keys = rest ∧ run p q = drain p n next scan ∧
      next.queue.wakeOrder = q.queue.wakeOrder ++ result.resumed ∧
      next.queue.channels = (setChannel q.queue name result.channel).channels := by
  dsimp only
  have chosen : plan p q.state (begun p q item) prep =
      .ok (.complete (waitData (begun p q item) name result) .normal) := by
    have ran := waitFor_commandLine_of_nonerror returns (by decide)
      (contextAt (begun p q item) prep.parent.context).commandLine
    simp [plan, waitCommand.command, waitCommand.ordinary, ran, Except.map]
  let next : QState := ⟨q.state, queueAfter p q.state (waitData (begun p q item) name result)
    key prep .normal⟩
  let scan : Scan := ⟨rest, (startScan q.state).progressed ||
    (item.phase == .fresh && !((itemAt next.queue item.id).any (·.phase == .waiting)))⟩
  refine ⟨scan, rfl, ?_, finish_wait_fields p q key item prep name result⟩
  unfold run
  rw [fuel, drain_fires _ _ _ _ _ _ _ _ scheduler (ready.completes chosen quiet)]

def waitGuardOutput (p : Params) (st : State) (q : QueueData) (id : Nat) (item : Item) : List Output :=
  if (clientAt st (some id)).any (·.control) then
    let ctrl := (contextAt q item.context).control
    [Output.mk (some id) .control (guardLine p (q.number + 1) "begin" ctrl),
     Output.mk (some id) .control (guardLine p (q.number + 1) "end" ctrl)]
  else []

def sigGuardOutput (p : Params) (st : State) (q : QueueData) (sigKey : Option Nat) (item : Item) : List Output :=
  match sigKey with
  | none => []
  | some id => waitGuardOutput p st q id item

def scanSplitAfter (m : Nat) : Option Nat → List (Option Nat) × List (Option Nat)
  | none => ([], (List.range m).map some)
  | some s => (none :: ((List.range m).filter (· < s)).map some, ((List.range m).filter (· > s)).map some)

def signalDrainOrder (m : Nat) : Option Nat → List Nat
  | none => List.range m
  | some s => (List.range m).filter (· > s) ++ (List.range m).filter (· < s)

theorem zipIdx_snd_eq_range {α : Type} (xs : List α) (n : Nat) :
    (xs.zipIdx n).map Prod.snd = (List.range xs.length).map (· + n) := by
  induction xs generalizing n with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
      List.map_map, Function.comp_def, Nat.zero_add]
    congr 1
    rw [ih (n + 1)]
    apply List.map_congr_left
    intro x _
    omega

theorem startScan_keys_eq_range (st : State) :
    (startScan st).keys = none :: (List.range st.clients.length).map some := by
  unfold startScan
  dsimp only
  congr 1
  have hMap : ((st.clients.zipIdx 0).map (fun (_, id) => some id)) =
      ((st.clients.zipIdx 0).map Prod.snd).map some := by
    rw [List.map_map]
    rfl
  rw [hMap, zipIdx_snd_eq_range]
  simp

theorem range_split_filter (m s : Nat) (hLt : s < m) :
    List.range m = (List.range m).filter (· < s) ++ s :: (List.range m).filter (· > s) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, List.filter_cons, List.filter_nil,
      List.filter_cons, List.filter_nil]
    by_cases hEq : s = k
    · subst hEq
      have hLtAll : (List.range s).filter (· < s) = List.range s :=
        List.filter_eq_self.mpr (fun x hx => by simp [List.mem_range.mp hx])
      have hGtNone : (List.range s).filter (· > s) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by
          have := List.mem_range.mp hx
          simp; omega)
      simp [hLtAll, hGtNone]
    · have hSLt : s < k := by omega
      have hKLt : decide (k < s) = false := by simp; omega
      have hKGt : decide (k > s) = true := by simp; omega
      simp only [hKLt, hKGt, ↓reduceIte, Bool.false_eq_true, List.append_nil]
      calc List.range k ++ [k]
          = ((List.range k).filter (· < s) ++ s :: (List.range k).filter (· > s)) ++ [k] :=
            congrArg (· ++ [k]) (ih hSLt)
        _ = (List.range k).filter (· < s) ++ s :: ((List.range k).filter (· > s) ++ [k]) := by
            simp [List.append_assoc]

theorem scanSplitAfter_eq (m : Nat) (sigKey : Option Nat)
    (hValid : sigKey = none ∨ ∃ s < m, sigKey = some s) :
    none :: (List.range m).map some = (scanSplitAfter m sigKey).1 ++ sigKey :: (scanSplitAfter m sigKey).2 := by
  rcases hValid with rfl | ⟨s, hLt, rfl⟩
  · rfl
  · simp only [scanSplitAfter, List.cons_append]
    congr 1
    rw [← List.map_cons, ← List.map_append]
    exact congrArg (List.map some) (range_split_filter m s hLt)

theorem scanSplitAfter_filterMap (m : Nat) (sigKey : Option Nat) :
    (scanSplitAfter m sigKey).2.filterMap id ++ (scanSplitAfter m sigKey).1.filterMap id =
      signalDrainOrder m sigKey := by
  have hFM : ∀ xs : List Nat, (xs.map some).filterMap id = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  cases sigKey with
  | none => simp [scanSplitAfter, signalDrainOrder, hFM]
  | some s => simp [scanSplitAfter, signalDrainOrder, hFM]

theorem startScan_keys_nodup_range (st : State) : (startScan st).keys.Nodup := by
  have hMapNd : ∀ (xs : List Nat), xs.Nodup → (xs.map some).Nodup := by
    intro xs
    induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons a as ih =>
      intro hNd
      obtain ⟨hNot, hRest⟩ := List.nodup_cons.mp hNd
      refine List.nodup_cons.mpr ⟨fun hM => ?_, ih hRest⟩
      obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hM
      exact hNot (Option.some.inj hEq ▸ hb)
  rw [startScan_keys_eq_range]
  refine List.nodup_cons.mpr ⟨fun hMem => ?_, hMapNd _ List.nodup_range⟩
  obtain ⟨_, _, hEq⟩ := List.mem_map.mp hMem
  cases hEq

theorem items_changePhase (q : QueueData) (id : Nat) (ph : Phase) (k : Option Nat) :
    items (changePhase q id ph) k =
      (items q k).map (fun it => if it.id == id then { it with phase := ph } else it) := by
  unfold items changePhase
  dsimp only
  have hGet : ∀ (qs : List (Option Nat × List Item)),
      get (qs.map fun (k0, xs) => (k0, xs.map fun it => if it.id == id then { it with phase := ph } else it)) k =
      (get qs k).map (List.map fun it => if it.id == id then { it with phase := ph } else it) := by
    intro qs
    induction qs with
    | nil => rfl
    | cons r rs ih =>
      obtain ⟨k0, xs⟩ := r
      simp only [List.map_cons, get]
      by_cases hEq : (k0 == k) = true
      · simp [hEq]
      · have hF : (k0 == k) = false := by cases h : (k0 == k) <;> simp_all
        simp only [List.find?_cons, hF]
        exact ih
  rw [hGet]
  cases get q.queues k <;> rfl

theorem items_continueItems (q : QueueData) (ids : List Nat) (k : Option Nat) :
    items (continueItems q ids) k =
      (items q k).map (fun it => if ids.contains it.id then { it with phase := .continued } else it) := by
  have hFold : ∀ (l : List Nat) (d : QueueData),
      items (l.foldl (fun q id => changePhase q id .continued) d) k =
        (items d k).map (fun it => if l.contains it.id then { it with phase := .continued } else it) := by
    intro l
    induction l with
    | nil =>
      intro d
      simp
    | cons a as ih =>
      intro d
      simp only [List.foldl_cons, ih, items_changePhase, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro it _
      cases hA : (it.id == a) with
      | true =>
        have hEq : it.id = a := beq_iff_eq.mp hA
        have hCont : (a :: as).contains it.id = true := by simp [hEq]
        simp only [hCont, ↓reduceIte]
        cases as.contains it.id <;> rfl
      | false =>
        have hNe : it.id ≠ a := fun h => by rw [h, beq_self_eq_true] at hA; cases hA
        simp [hNe]
  unfold continueItems
  exact hFold ids q

theorem not_ready_of_idle {q : QueueData} {k : Option Nat}
    (hIdle : (items q k).head?.all (·.phase == .waiting) = true) :
    (!((items q k).head?.any (·.phase != .waiting))) = true := by
  cases hHd : (items q k).head? with
  | none => rfl
  | some it =>
    rw [hHd] at hIdle
    cases hPh : it.phase with
    | waiting => simp [hPh]
    | fresh => simp [hPh] at hIdle
    | continued => simp [hPh] at hIdle

theorem idle_of_not_ready {q : QueueData} {k : Option Nat}
    (hNot : (!((items q k).head?.any (·.phase != .waiting))) = true) :
    (items q k).head?.all (·.phase == .waiting) = true := by
  cases hHd : (items q k).head? with
  | none => rfl
  | some it =>
    rw [hHd] at hNot
    cases hPh : it.phase with
    | waiting => simp [hPh]
    | fresh => simp [hPh] at hNot
    | continued => simp [hPh] at hNot

theorem drain_skip_head (p : Params) (m : Nat) (q : QState) (k : Option Nat) (ks : List (Option Nat))
    (prog : Bool) (hIdle : (items q.queue k).head?.all (·.phase == .waiting) = true) :
    drain p m q ⟨k :: ks, prog⟩ = drain p m q ⟨ks, prog⟩ := by
  have hAct : action p q.queue ⟨k :: ks, prog⟩ = action p q.queue ⟨ks, prog⟩ := by
    unfold action
    simp only [List.dropWhile_cons, not_ready_of_idle hIdle, ↓reduceIte]
  have hAdv : ∀ act, advance p q act ⟨k :: ks, prog⟩ = advance p q act ⟨ks, prog⟩ := by
    intro act
    cases act <;> rfl
  cases m with
  | zero => simp [drain, hAct]
  | succ m' => simp [drain, hAct, hAdv]

theorem action_quiescent (p : Params) (q : QueueData) (scan : Scan)
    (idle : ∀ k ∈ scan.keys, (items q k).head?.all (·.phase == .waiting) = true)
    (jobs : q.jobs = []) :
    action p q scan = if scan.progressed then .rescan else .stop := by
  have hDrop : scan.keys.dropWhile (fun k => !((items q k).head?.any (·.phase != .waiting))) = [] := by
    have hAux : ∀ (ks : List (Option Nat)),
        (∀ k ∈ ks, (items q k).head?.all (·.phase == .waiting) = true) →
        ks.dropWhile (fun k => !((items q k).head?.any (·.phase != .waiting))) = [] := by
      intro ks
      induction ks with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hAll
        simp only [List.dropWhile_cons, not_ready_of_idle (hAll a (List.mem_cons_self ..)), ↓reduceIte]
        exact ih (fun x hx => hAll x (List.mem_cons_of_mem a hx))
    exact hAux scan.keys idle
  unfold action
  dsimp only
  rw [hDrop]
  cases scan.progressed <;> simp [jobs]

theorem drain_quiescent (p : Params) (fuel : Nat) (q : QState) (scan : Scan)
    (idleScan : ∀ k ∈ scan.keys, (items q.queue k).head?.all (·.phase == .waiting) = true)
    (idleStart : ∀ k ∈ (startScan q.state).keys, (items q.queue k).head?.all (·.phase == .waiting) = true)
    (jobs : q.queue.jobs = []) :
    drain p (fuel + 1) q scan = stopped q := by
  have hStartAct : action p q.queue (startScan q.state) = .stop := by
    simpa [startScan] using action_quiescent p q.queue (startScan q.state) idleStart jobs
  have hEnd : drain p fuel q (startScan q.state) = stopped q := by
    cases fuel <;> simp [drain, hStartAct, advance]
  have hAct := action_quiescent p q.queue scan idleScan jobs
  cases hP : scan.progressed <;> simp [drain, hAct, hP, advance, hEnd]

inductive FollowupChain (p : Params) (cid : Nat) :
    QState → QState → Nat → List Output → Prop where
  | stop {q : QState} (idle : (items q.queue (some cid)).head?.all (·.phase == .waiting) = true) :
      FollowupChain p cid q q 0 []
  | fire {q final : QState} {f : Item} {pending : List Item} {cmd : Command}
      {prep : Prepared} {step : Step} {data : QueueData} {cl : Client} {steps : Nat} {outs : List Output}
      (head : items q.queue (some cid) = f :: pending)
      (ord : OrdinaryStep p q (some cid) f cmd prep step data)
      (out : ClientOutputStep cid q prep cl)
      (tail : FollowupChain p cid (ordinaryNext p q (some cid) prep step data) final steps outs) :
      FollowupChain p cid q final (steps + 1)
        (stepOutputFor p cid (q.queue.number + 1) cl.control
          (endGuardControl p q.state step.state q.queue (some cid))
          (contextAt q.queue prep.parent.context).control step ++ outs)

theorem FollowupChain.drains {p : Params} {cid : Nat} {q final : QState} {steps : Nat}
    {outs : List Output} (chain : FollowupChain p cid q final steps outs)
    (rest : List (Option Nat)) (n : Nat) (prog : Bool) :
    ∃ prog', drain p (n + steps) q ⟨some cid :: rest, prog⟩ = drain p n final ⟨rest, prog'⟩ ∧
      (prog = true → prog' = true) := by
  induction chain generalizing prog with
  | stop idle => exact ⟨prog, drain_skip_head p n _ _ _ prog idle, id⟩
  | @fire q final f pending cmd prep step data cl steps outs head ord _ _ ih =>
    let next := ordinaryNext p q (some cid) prep step data
    have selected : action p q.queue ⟨some cid :: rest, prog⟩ = .fire (some cid) f (some cid :: rest) := by
      unfold action
      simp [head, ord.fresh]
    let prog1 := prog || (f.phase == .fresh && !((itemAt next.queue f.id).any (·.phase == .waiting)))
    obtain ⟨prog', ran, progressed⟩ := ih prog1
    refine ⟨prog', ?_, fun already => progressed (by simp [prog1, already])⟩
    rw [← Nat.add_assoc, drain_fires p (n + steps) q next _ _ _ _ selected ord.fires]
    exact ran

theorem FollowupChain.output_eq {p : Params} {cid : Nat} {q final : QState} {steps : Nat}
    {outs : List Output} (chain : FollowupChain p cid q final steps outs) :
    final.queue.output = q.queue.output ++ outs := by
  induction chain with
  | stop _ => simp
  | fire _ ord out _ ih =>
    have same := ord.same
    rw [← ord.parent] at same
    rw [ih, ordinaryNext_output _ _ _ _ _ _ _ _ same ord.ctxFresh out, List.append_assoc]

theorem FollowupChain.jobs_eq {p : Params} {cid : Nat} {q final : QState} {steps : Nat}
    {outs : List Output} (chain : FollowupChain p cid q final steps outs) :
    final.queue.jobs = q.queue.jobs := by
  induction chain with
  | stop _ => rfl
  | fire head ord _ _ ih =>
    have same := ord.same
    rw [← ord.parent] at same
    exact ih.trans (ordinaryNext_queues_gen _ _ _ _ _ _ _ _ same head).2

theorem FollowupChain.idle {p : Params} {cid : Nat} {q final : QState} {steps : Nat}
    {outs : List Output} (chain : FollowupChain p cid q final steps outs) :
    (items final.queue (some cid)).head?.all (·.phase == .waiting) = true := by
  induction chain with
  | stop idle => exact idle
  | fire _ _ _ _ ih => exact ih

inductive WaiterChain (p : Params) :
    List (Option Nat) → QState → QState → Nat → List Output → List Nat → Prop where
  | nil (q : QState) :
      WaiterChain p [] q q 0 [] []
  | skip {k : Option Nat} {rest : List (Option Nat)} {q qFinal : QState}
      {steps : Nat} {outs : List Output} {ran : List Nat}
      (idle : (items q.queue k).head?.all (·.phase == .waiting) = true)
      (tail : WaiterChain p rest q qFinal steps outs ran) :
      WaiterChain p (k :: rest) q qFinal steps outs ran
  | wakeEmpty {cid : Nat} {rest : List (Option Nat)} {q qFinal : QState}
      {w : Item} {steps : Nat} {outs : List Output} {ran : List Nat}
      (atQueue : items q.queue (some cid) = [{ w with phase := .continued }])
      (tail : WaiterChain p rest ⟨q.state, setItems q.queue (some cid) []⟩ qFinal steps outs ran) :
      WaiterChain p (some cid :: rest) q qFinal (steps + 1) outs (cid :: ran)
  | wake {cid : Nat} {rest : List (Option Nat)} {q qFinal : QState}
      {w f : Item} {cmd : Command} {prep : Prepared} {step : Step} {data : QueueData} {cl : Client}
      {steps : Nat} {restOuts : List Output} {restRan : List Nat}
      (atQueue : items q.queue (some cid) = [{ w with phase := .continued }, f])
      (ord : OrdinaryStep p ⟨q.state, setItems q.queue (some cid) [f]⟩ (some cid) f cmd prep step data)
      (out : ClientOutputStep cid ⟨q.state, setItems q.queue (some cid) [f]⟩ prep cl)
      (tail : WaiterChain p rest
        (ordinaryNext p ⟨q.state, setItems q.queue (some cid) [f]⟩ (some cid) prep step data)
        qFinal steps restOuts restRan) :
      WaiterChain p (some cid :: rest) q qFinal (steps + 2)
        (stepOutputFor p cid (q.queue.number + 1) cl.control
          (endGuardControl p q.state step.state (setItems q.queue (some cid) [f]) (some cid))
          (contextAt (setItems q.queue (some cid) [f]) prep.parent.context).control step ++ restOuts)
        (cid :: restRan)
  | wakeMany {cid : Nat} {rest : List (Option Nat)} {q middle final : QState}
      {w : Item} {followups : List Item} {steps restSteps : Nat} {outs restOuts : List Output}
      {ran : List Nat}
      (atQueue : items q.queue (some cid) = { w with phase := .continued } :: followups)
      (follow : FollowupChain p cid ⟨q.state, setItems q.queue (some cid) followups⟩ middle steps outs)
      (tail : WaiterChain p rest middle final restSteps restOuts ran) :
      WaiterChain p (some cid :: rest) q final (steps + 1 + restSteps) (outs ++ restOuts) (cid :: ran)

theorem drain_waiterChain {p : Params} {ks : List (Option Nat)} {q qFinal : QState}
    {steps : Nat} {outs : List Output} {ran : List Nat}
    (hc : WaiterChain p ks q qFinal steps outs ran) :
    ∀ (tail : List (Option Nat)) (n : Nat) (prog : Bool),
      ∃ prog',
        drain p (n + steps) q ⟨ks ++ tail, prog⟩ = drain p n qFinal ⟨tail, prog'⟩ ∧
        (prog = true → prog' = true) := by
  induction hc with
  | nil q =>
    intro tail n prog
    exact ⟨prog, rfl, id⟩
  | skip idle _ ih =>
    intro tail n prog
    obtain ⟨prog', hDrain, hProg⟩ := ih tail n prog
    refine ⟨prog', ?_, hProg⟩
    rw [List.cons_append, drain_skip_head p (n + _) _ _ _ prog idle]
    exact hDrain
  | @wakeEmpty cid rest q0 qF w stp outs0 ran0 atQueue _ ih =>
    intro tail n prog
    let q1 : QState := ⟨q0.state, setItems q0.queue (some cid) []⟩
    have hAct : action p q0.queue ⟨some cid :: (rest ++ tail), prog⟩ =
        .fire (some cid) { w with phase := .continued } (some cid :: (rest ++ tail)) := by
      unfold action; simp [atQueue]
    have hFire : fireItem p q0.state q0.queue (some cid) { w with phase := .continued } = .ok q1 := by
      unfold fireItem; dsimp only; rw [atQueue]; rfl
    have hFuel : n + (stp + 1) = (n + stp) + 1 := by omega
    have hEmpty1 : (items q1.queue (some cid)).head?.all (·.phase == .waiting) = true := by
      simp [q1, items, setItems, get_put_same]
    obtain ⟨prog', hDrain, hProg⟩ := ih tail n prog
    refine ⟨prog', ?_, hProg⟩
    rw [List.cons_append, hFuel, drain_fires p (n + stp) q0 q1 _ _ _ _ hAct hFire]
    have hF : (Phase.continued == Phase.fresh) = false := rfl
    simp only [hF, Bool.false_and, Bool.or_false]
    rw [drain_skip_head p (n + stp) q1 (some cid) (rest ++ tail) prog hEmpty1]
    exact hDrain
  | @wake cid rest q0 qF w f cmd prep step data cl stp restOuts restRan atQueue ord _ _ ih =>
    intro tail n prog
    let qForF : QState := ⟨q0.state, setItems q0.queue (some cid) [f]⟩
    let qAfter : QState := ordinaryNext p qForF (some cid) prep step data
    have hActW : action p q0.queue ⟨some cid :: (rest ++ tail), prog⟩ =
        .fire (some cid) { w with phase := .continued } (some cid :: (rest ++ tail)) := by
      unfold action; simp [atQueue]
    have hFireW : fireItem p q0.state q0.queue (some cid) { w with phase := .continued } = .ok qForF := by
      unfold fireItem; dsimp only; rw [atQueue]; rfl
    have hItemsF : items qForF.queue (some cid) = [f] := by
      simp [qForF, items, setItems, get_put_same]
    have hActF : action p qForF.queue ⟨some cid :: (rest ++ tail), prog⟩ =
        .fire (some cid) f (some cid :: (rest ++ tail)) := by
      unfold action; simp [hItemsF, ord.fresh]
    have hSame : DelegateSame (begun p qForF prep.parent) data := by
      simpa [ord.parent] using ord.same
    have hWork := ordinaryNext_queues_gen p qForF (some cid) prep step data f [] hSame hItemsF
    have hEmptyAfter : (items qAfter.queue (some cid)).head?.all (·.phase == .waiting) = true := by
      have hRem : remainingAfter step prep.command [] = [] := by simp [remainingAfter, prune]
      simp [qAfter, items, hWork.1, hRem, get_put_same]
    let prog1 := prog || (f.phase == .fresh && !((itemAt qAfter.queue f.id).any (·.phase == .waiting)))
    obtain ⟨prog', hDrain, hProg⟩ := ih tail n prog1
    refine ⟨prog', ?_, fun hP => hProg (by simp [prog1, hP])⟩
    have hFuel1 : n + (stp + 2) = (n + stp + 1) + 1 := by omega
    rw [List.cons_append, hFuel1, drain_fires p (n + stp + 1) q0 qForF _ _ _ _ hActW hFireW]
    have hF : (Phase.continued == Phase.fresh) = false := rfl
    simp only [hF, Bool.false_and, Bool.or_false]
    rw [drain_fires p (n + stp) qForF qAfter _ _ _ _ hActF ord.fires]
    change drain p (n + stp) qAfter ⟨some cid :: (rest ++ tail), prog1⟩ = _
    rw [drain_skip_head p (n + stp) qAfter (some cid) (rest ++ tail) prog1 hEmptyAfter]
    exact hDrain
  | @wakeMany cid rest q middle final w followups steps restSteps outs restOuts ran atQueue follow _ ih =>
    intro tail n prog
    let next : QState := ⟨q.state, setItems q.queue (some cid) followups⟩
    have selected : action p q.queue ⟨some cid :: (rest ++ tail), prog⟩ =
        .fire (some cid) { w with phase := .continued } (some cid :: (rest ++ tail)) := by
      unfold action
      simp [atQueue]
    have fired : fireItem p q.state q.queue (some cid) { w with phase := .continued } = .ok next := by
      unfold fireItem; dsimp only; rw [atQueue]; rfl
    obtain ⟨prog1, drained, kept⟩ := follow.drains (rest ++ tail) (n + restSteps) prog
    obtain ⟨prog', finished, preserved⟩ := ih tail n prog1
    have fuel : n + (steps + 1 + restSteps) = (n + restSteps + steps) + 1 := by omega
    refine ⟨prog', ?_, fun h => preserved (kept h)⟩
    rw [List.cons_append, fuel, drain_fires p (n + restSteps + steps) q next _ _ _ _ selected fired]
    have fresh : (Phase.continued == Phase.fresh) = false := rfl
    simp only [fresh, Bool.false_and, Bool.or_false]
    exact drained.trans finished

theorem WaiterChain.output_eq {p : Params} {ks : List (Option Nat)} {q qFinal : QState}
    {steps : Nat} {outs : List Output} {ran : List Nat}
    (hc : WaiterChain p ks q qFinal steps outs ran) :
    qFinal.queue.output = q.queue.output ++ outs := by
  induction hc with
  | nil q => simp
  | skip _ _ ih => exact ih
  | wakeEmpty _ _ ih => exact ih
  | @wake cid rest q0 qF w f cmd prep step data cl stp restOuts restRan atQueue ord out _ ih =>
    let qForF : QState := ⟨q0.state, setItems q0.queue (some cid) [f]⟩
    have hSame : DelegateSame (begun p qForF prep.parent) data := by
      simpa [ord.parent] using ord.same
    have hOut := ordinaryNext_output p qForF (some cid) cid prep step cl data hSame ord.ctxFresh out
    rw [ih, hOut]
    simp [qForF, setItems, List.append_assoc]
  | wakeMany _ follow _ ih => rw [ih, follow.output_eq, List.append_assoc]; rfl

theorem WaiterChain.jobs_eq {p : Params} {ks : List (Option Nat)} {q qFinal : QState}
    {steps : Nat} {outs : List Output} {ran : List Nat}
    (hc : WaiterChain p ks q qFinal steps outs ran) :
    qFinal.queue.jobs = q.queue.jobs := by
  induction hc with
  | nil _ => rfl
  | skip _ _ ih => exact ih
  | wakeEmpty _ _ ih => exact ih
  | @wake cid rest q0 qF w f cmd prep step data cl stp restOuts restRan _ ord _ _ ih =>
    let qForF : QState := ⟨q0.state, setItems q0.queue (some cid) [f]⟩
    have hSame : DelegateSame (begun p qForF prep.parent) data := by
      simpa [ord.parent] using ord.same
    have hItemsF : items qForF.queue (some cid) = [f] := by
      simp [qForF, items, setItems, get_put_same]
    have hW := ordinaryNext_queues_gen p qForF (some cid) prep step data f [] hSame hItemsF
    exact ih.trans hW.2
  | wakeMany _ follow _ ih => exact ih.trans follow.jobs_eq

theorem get_put_diff [BEq α] [LawfulBEq α] (xs : List (α × β)) (k k' : α) (v : β) (hne : k ≠ k') :
    get (put xs k v) k' = get xs k' := by
  induction xs with
  | nil => simp [get, put, hne]
  | cons x xs ih =>
    obtain ⟨kx, vx⟩ := x
    by_cases h1 : kx = k
    · subst h1; simp [get, put, hne]
    · by_cases h2 : kx = k'
      · subst h2; simp [get, put, Ne.symm hne]
      · have hB1 : (kx == k) = false := beq_false_of_ne h1
        have hB2 : (kx == k') = false := beq_false_of_ne h2
        simp only [get, put, hB1, hB2, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
        exact ih

theorem FollowupChain.other_items {p : Params} {cid : Nat} {q final : QState} {steps : Nat}
    {outs : List Output} (chain : FollowupChain p cid q final steps outs)
    (k : Option Nat) (different : some cid ≠ k) : items final.queue k = items q.queue k := by
  induction chain with
  | stop _ => rfl
  | fire head ord _ _ ih =>
    have same := ord.same
    rw [← ord.parent] at same
    rw [ih, items, (ordinaryNext_queues_gen _ _ _ _ _ _ _ _ same head).1, get_put_diff _ _ _ _ different]
    rfl

theorem FollowupChain.other_woken_items {p : Params} {cid : Nat} {q middle : QState}
    {steps : Nat} {outs : List Output} {followups : List Item}
    (chain : FollowupChain p cid ⟨q.state, setItems q.queue (some cid) followups⟩ middle steps outs)
    (k : Option Nat) (different : some cid ≠ k) : items middle.queue k = items q.queue k := by
  rw [chain.other_items k different]
  unfold items setItems
  rw [get_put_diff _ _ _ _ different]

theorem WaiterChain.other_items {p : Params} {ks : List (Option Nat)} {q qFinal : QState}
    {steps : Nat} {outs : List Output} {ran : List Nat}
    (hc : WaiterChain p ks q qFinal steps outs ran) :
    ∀ k, k ∉ ks → items qFinal.queue k = items q.queue k := by
  induction hc with
  | nil _ => intro _ _; rfl
  | skip _ _ ih =>
    intro k hk
    exact ih k (fun h => hk (List.mem_cons_of_mem _ h))
  | @wakeEmpty cid rest q0 qF w stp outs0 ran0 _ _ ih =>
    intro k hk
    have hNe : some cid ≠ k := fun h => hk (h ▸ List.mem_cons_self ..)
    have hNotRest : k ∉ rest := fun h => hk (List.mem_cons_of_mem _ h)
    rw [ih k hNotRest]
    unfold items setItems
    rw [get_put_diff q0.queue.queues (some cid) k [] hNe]
  | @wake cid rest q0 qF w f cmd prep step data cl stp restOuts restRan _ ord _ _ ih =>
    intro k hk
    have hNe : some cid ≠ k := fun h => hk (h ▸ List.mem_cons_self ..)
    have hNotRest : k ∉ rest := fun h => hk (List.mem_cons_of_mem _ h)
    let qForF : QState := ⟨q0.state, setItems q0.queue (some cid) [f]⟩
    have hSame : DelegateSame (begun p qForF prep.parent) data := by
      simpa [ord.parent] using ord.same
    have hItemsF : items qForF.queue (some cid) = [f] := by
      simp [qForF, items, setItems, get_put_same]
    have hW := ordinaryNext_queues_gen p qForF (some cid) prep step data f [] hSame hItemsF
    rw [ih k hNotRest]
    unfold items
    rw [hW.1, get_put_diff _ (some cid) k _ hNe]
    unfold qForF setItems
    dsimp only
    rw [get_put_diff q0.queue.queues (some cid) k [f] hNe]
  | wakeMany _ follow _ ih =>
    intro k hk
    have different : some _ ≠ k := fun same => hk (same ▸ List.mem_cons_self ..)
    exact (ih k (fun h => hk (List.mem_cons_of_mem _ h))).trans (follow.other_woken_items k different)

theorem WaiterChain.idle_ks {p : Params} {ks : List (Option Nat)} {q qFinal : QState}
    {steps : Nat} {outs : List Output} {ran : List Nat}
    (hc : WaiterChain p ks q qFinal steps outs ran) (hNd : ks.Nodup) :
    ∀ k ∈ ks, (items qFinal.queue k).head?.all (·.phase == .waiting) = true := by
  induction hc with
  | nil _ => intro _ h; cases h
  | skip idle hTail ih =>
    obtain ⟨hNot, hNdR⟩ := List.nodup_cons.mp hNd
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hIn
    · rw [hTail.other_items k hNot]; exact idle
    · exact ih hNdR k hIn
  | @wakeEmpty cid rest q0 qF w stp outs0 ran0 _ hTail ih =>
    obtain ⟨hNot, hNdR⟩ := List.nodup_cons.mp hNd
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hIn
    · rw [hTail.other_items (some cid) hNot]
      simp [items, setItems, get_put_same]
    · exact ih hNdR k hIn
  | @wake cid rest q0 qF w f cmd prep step data cl stp restOuts restRan _ ord _ hTail ih =>
    obtain ⟨hNot, hNdR⟩ := List.nodup_cons.mp hNd
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hIn
    · rw [hTail.other_items (some cid) hNot]
      let qForF : QState := ⟨q0.state, setItems q0.queue (some cid) [f]⟩
      have hSame : DelegateSame (begun p qForF prep.parent) data := by
        simpa [ord.parent] using ord.same
      have hItemsF : items qForF.queue (some cid) = [f] := by
        simp [qForF, items, setItems, get_put_same]
      have hW := ordinaryNext_queues_gen p qForF (some cid) prep step data f [] hSame hItemsF
      have hRem : remainingAfter step prep.command [] = [] := by simp [remainingAfter, prune]
      change (items (ordinaryNext p qForF (some cid) prep step data).queue (some cid)).head?.all (·.phase == .waiting) = true
      simp [items, hW.1, hRem, get_put_same]
    · exact ih hNdR k hIn
  | wakeMany _ follow tail ih =>
    obtain ⟨notIn, nodup⟩ := List.nodup_cons.mp hNd
    intro k member
    rcases List.mem_cons.mp member with rfl | inRest
    · rw [tail.other_items _ notIn]; exact follow.idle
    · exact ih nodup k inRest

theorem WaiterChain.ran_eq {p : Params} {ks : List (Option Nat)} {q qFinal : QState}
    {steps : Nat} {outs : List Output} {ran : List Nat}
    (hc : WaiterChain p ks q qFinal steps outs ran) (hNd : ks.Nodup) :
    ran = (ks.filterMap id).filter (fun cid => (items q.queue (some cid)).head?.any (·.phase != .waiting)) := by
  induction hc with
  | nil _ => rfl
  | @skip k rest q0 qF stp outs0 ran0 idle _ ih =>
    obtain ⟨_, hNdR⟩ := List.nodup_cons.mp hNd
    cases k with
    | none => simpa [List.filterMap_cons] using ih hNdR
    | some cid =>
      have hF : ((items q0.queue (some cid)).head?.any (·.phase != .waiting)) = false := by
        have h := not_ready_of_idle idle
        cases hA : (items q0.queue (some cid)).head?.any (·.phase != .waiting) <;> simp_all
      simpa [List.filterMap_cons, List.filter_cons, hF] using ih hNdR
  | @wakeEmpty cid rest q0 qF w stp outs0 ran0 atQueue _ ih =>
    obtain ⟨hNot, hNdR⟩ := List.nodup_cons.mp hNd
    have hReady : ((items q0.queue (some cid)).head?.any (·.phase != .waiting)) = true := by
      simp [atQueue]
    simp only [List.filterMap_cons, id_eq, List.filter_cons, hReady, ↓reduceIte]
    congr 1
    rw [ih hNdR]
    apply List.filter_congr
    intro c hc
    have hSomeIn : some c ∈ rest := by
      obtain ⟨o, ho, hEq⟩ := List.mem_filterMap.mp hc
      cases o with
      | none => cases hEq
      | some c' => cases Option.some.inj hEq; exact ho
    have hNe : some cid ≠ some c := fun h => hNot (h ▸ hSomeIn)
    unfold items setItems
    dsimp only
    rw [get_put_diff q0.queue.queues (some cid) (some c) [] hNe]
  | @wake cid rest q0 qF w f cmd prep step data cl stp restOuts restRan atQueue ord _ _ ih =>
    obtain ⟨hNot, hNdR⟩ := List.nodup_cons.mp hNd
    have hReady : ((items q0.queue (some cid)).head?.any (·.phase != .waiting)) = true := by
      simp [atQueue]
    simp only [List.filterMap_cons, id_eq, List.filter_cons, hReady, ↓reduceIte]
    congr 1
    rw [ih hNdR]
    let qForF : QState := ⟨q0.state, setItems q0.queue (some cid) [f]⟩
    have hSame : DelegateSame (begun p qForF prep.parent) data := by
      simpa [ord.parent] using ord.same
    have hItemsF : items qForF.queue (some cid) = [f] := by
      simp [qForF, items, setItems, get_put_same]
    have hW := ordinaryNext_queues_gen p qForF (some cid) prep step data f [] hSame hItemsF
    apply List.filter_congr
    intro c hc
    have hSomeIn : some c ∈ rest := by
      obtain ⟨o, ho, hEq⟩ := List.mem_filterMap.mp hc
      cases o with
      | none => cases hEq
      | some c' => cases Option.some.inj hEq; exact ho
    have hNe : some cid ≠ some c := fun h => hNot (h ▸ hSomeIn)
    unfold items
    rw [hW.1, get_put_diff _ (some cid) (some c) _ hNe]
    unfold qForF setItems
    dsimp only
    rw [get_put_diff q0.queue.queues (some cid) (some c) [f] hNe]
  | @wakeMany cid rest q middle final w followups steps restSteps outs restOuts ran atQueue follow _ ih =>
    obtain ⟨notIn, nodup⟩ := List.nodup_cons.mp hNd
    have ready : ((items q.queue (some cid)).head?.any (·.phase != .waiting)) = true := by simp [atQueue]
    simp only [List.filterMap_cons, id_eq, List.filter_cons, ready, ↓reduceIte]
    congr 1
    rw [ih nodup]
    apply List.filter_congr
    intro c member
    have inRest : some c ∈ rest := by
      obtain ⟨o, ho, equal⟩ := List.mem_filterMap.mp member
      cases o with
      | none => cases equal
      | some c' => cases Option.some.inj equal; exact ho
    rw [follow.other_woken_items (some c) (fun same => notIn (same ▸ inRest))]

structure SignalHead (p : Params) (q : QState) (sigKey : Option Nat)
    (sig : Item) (sigCmd : Command) (sigPrep : Prepared) (name : Bytes) (ch : Channel) : Prop where
  validKey : sigKey = none ∨ ∃ s < q.state.clients.length, sigKey = some s
  signalQueue : items q.queue sigKey = [sig]
  uniqueKeys : (q.queue.queues.map Prod.fst).Nodup
  uniqueSignal : ∀ e ∈ q.queue.queues, e.1 ≠ sigKey → ∀ it ∈ e.2, it.id ≠ sig.id
  idleOthers : ∀ k, k ≠ sigKey → (items q.queue k).head?.all (·.phase == .waiting) = true
  noJobs : q.queue.jobs = []
  lookup : get q.queue.channels name = some ch
  hasWaiters : ch.waiters ≠ []
  ready : ReadyCommand p q sigKey sig sigCmd sigPrep
  signalClient : sig.client = sigKey
  channelCommand : ChannelCommand sigPrep.command name
  signal : sigPrep.command.has 'S' = true
  noAfterHook : (p.metadata sigCmd.name).afterHook = false

def signalAfter (p : Params) (q : QState) (sigKey : Option Nat) (sig : Item)
    (sigPrep : Prepared) (name : Bytes) (ch : Channel) : QState :=
  let result : ChannelResult := ⟨removeWoken { ch with waiters := [] }, ch.waiters, .normal, none⟩
  ⟨q.state, queueAfter p q.state (waitData (begun p q sig) name result) sigKey sigPrep .normal⟩

theorem signal_step_from_heads (p : Params) (q : QState) (sigKey : Option Nat)
    (sig : Item) (sigCmd : Command) (sigPrep : Prepared) (name : Bytes) (ch : Channel)
    (head : SignalHead p q sigKey sig sigCmd sigPrep name ch) :
    let split := scanSplitAfter q.state.clients.length sigKey
    let next := signalAfter p q sigKey sig sigPrep name ch
    action p q.queue (startScan q.state) = .fire sigKey sig (sigKey :: split.2) ∧
    fireItem p q.state q.queue sigKey sig = .ok next ∧
    items next.queue sigKey = [] ∧
    (∀ k, k ≠ sigKey → items next.queue k =
      (items q.queue k).map (fun it =>
        if ch.waiters.contains it.id then { it with phase := .continued } else it)) ∧
    itemAt next.queue sig.id = none ∧
    next.queue.jobs = [] ∧
    next.queue.output = q.queue.output ++ sigGuardOutput p q.state q.queue sigKey sig := by
  dsimp only
  obtain ⟨hSigKey, hSigItems, hQueueKeys, hSigUnique, hIdleOthers, jobs, lookup, nonempty,
    sigReady, sigClient, waitCmd, signal, quiet⟩ := head
  let split := scanSplitAfter q.state.clients.length sigKey
  let res : ChannelResult := ⟨removeWoken { ch with waiters := [] }, ch.waiters, .normal, none⟩
  let qAfterSig : QState := ⟨q.state, queueAfter p q.state (waitData (begun p q sig) name res) sigKey sigPrep .normal⟩
  have hStartEq : (startScan q.state).keys = split.1 ++ sigKey :: split.2 :=
    (startScan_keys_eq_range q.state).trans (scanSplitAfter_eq q.state.clients.length sigKey hSigKey)
  have hStartNd : (split.1 ++ sigKey :: split.2).Nodup := hStartEq ▸ startScan_keys_nodup_range q.state
  have hSplitNd := List.nodup_append.mp hStartNd
  have hSigNotBefore : sigKey ∉ split.1 := fun h => hSplitNd.2.2 sigKey h sigKey (List.mem_cons_self ..) rfl
  have hActSig : action p q.queue (startScan q.state) = .fire sigKey sig (sigKey :: split.2) := by
    have hDropBefore : ∀ (ks : List (Option Nat)),
        (∀ k ∈ ks, k ≠ sigKey) →
        (ks ++ sigKey :: split.2).dropWhile (fun k => !((items q.queue k).head?.any (·.phase != .waiting))) =
          sigKey :: split.2 := by
      intro ks
      induction ks with
      | nil =>
        intro _
        simp [hSigItems, sigReady.fresh]
      | cons a as ih =>
        intro hNe
        have hIdleA := hIdleOthers a (hNe a (List.mem_cons_self ..))
        simp only [List.cons_append, List.dropWhile_cons, not_ready_of_idle hIdleA, ↓reduceIte]
        exact ih (fun x hx => hNe x (List.mem_cons_of_mem a hx))
    unfold action
    dsimp only
    rw [hStartEq, hDropBefore split.1 (fun k hk hEq => hSigNotBefore (hEq ▸ hk))]
    simp [hSigItems]
  have hLookupBeg : get (begun p q sig).channels name = some ch := by
    rw [(begun_work p q sig).channels]; exact lookup
  have hWaitRet : waitFor q.state (begun p q sig) sigPrep =
      .ok (waitData (begun p q sig) name res, .normal) :=
    step_wait_signal q.state (begun p q sig) sigPrep name waitCmd signal ch hLookupBeg nonempty
  have hPlanSig : plan p q.state (begun p q sig) sigPrep =
      .ok (.complete (waitData (begun p q sig) name res) .normal) := by
    have ran := waitFor_commandLine_of_nonerror hWaitRet (by decide)
      (contextAt (begun p q sig) sigPrep.parent.context).commandLine
    simp [plan, waitCmd.command, waitCmd.ordinary, ran, Except.map]
  have hFireSig : fireItem p q.state q.queue sigKey sig = .ok qAfterSig :=
    sigReady.completes hPlanSig quiet
  have hDiff : (Disposition.normal == .error) = false := rfl
  have hWaitItems : ∀ k, items (waitData (begun p q sig) name res) k =
      (items q.queue k).map (fun it => if ch.waiters.contains it.id then { it with phase := .continued } else it) := by
    intro k
    unfold waitData
    rw [items_continueItems]
    have hQ : (setChannel (begun p q sig) name res.channel).queues = q.queue.queues :=
      (begun_work p q sig).queues
    simp [items, hQ, res]
  have hGW := guard_work p q.state (waitData (begun p q sig) name res) sigPrep.parent.client "end"
    (contextAt (waitData (begun p q sig) name res) sigPrep.parent.context).control
  have hAfterSigItemsSig : items qAfterSig.queue sigKey = [] := by
    dsimp only [qAfterSig, queueAfter]
    simp only [hDiff, Bool.false_eq_true, ↓reduceIte, items, setItems, get_put_same, Option.getD_some]
    have hI : items (guard p q.state (waitData (begun p q sig) name res) sigPrep.parent.client "end"
        (contextAt (waitData (begun p q sig) name res) sigPrep.parent.context).control) sigKey =
        (items q.queue sigKey).map (fun it => if ch.waiters.contains it.id then { it with phase := .continued } else it) := by
      unfold items; rw [hGW.queues]; exact hWaitItems sigKey
    simp only [items] at hI hSigItems
    rw [hI, hSigItems]
    rfl
  have hAfterSigItemsOther : ∀ k, k ≠ sigKey → items qAfterSig.queue k =
      (items q.queue k).map (fun it => if ch.waiters.contains it.id then { it with phase := .continued } else it) := by
    intro k hNe
    dsimp only [qAfterSig, queueAfter]
    simp only [hDiff, Bool.false_eq_true, ↓reduceIte, items, setItems]
    rw [get_put_diff _ sigKey k _ hNe.symm]
    change items (guard p q.state (waitData (begun p q sig) name res) sigPrep.parent.client "end"
      (contextAt (waitData (begun p q sig) name res) sigPrep.parent.context).control) k = _
    unfold items; rw [hGW.queues]; exact hWaitItems k
  have hWQueues : (waitData (begun p q sig) name res).queues =
      q.queue.queues.map (fun (k, xs) => (k, xs.map fun it => if ch.waiters.contains it.id then { it with phase := .continued } else it)) := by
    have hFoldQ : ∀ (l : List Nat) (d : QueueData),
        (l.foldl (fun q id => changePhase q id .continued) d).queues =
          d.queues.map (fun (k, xs) => (k, xs.map fun it => if l.contains it.id then { it with phase := .continued } else it)) := by
      intro l
      induction l with
      | nil => intro d; simp
      | cons a as ih =>
        intro d
        simp only [List.foldl_cons]
        rw [ih]
        simp only [changePhase, List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro ⟨k0, xs⟩ _
        congr 1
        apply List.map_congr_left
        intro it _
        cases hA : (it.id == a) with
        | true =>
          have hEq : it.id = a := beq_iff_eq.mp hA
          have hCont : (a :: as).contains it.id = true := by simp [hEq]
          simp only [hCont, ↓reduceIte]
          cases as.contains it.id <;> rfl
        | false =>
          have hNe : it.id ≠ a := fun h => by rw [h, beq_self_eq_true] at hA; cases hA
          simp [hNe]
    unfold waitData continueItems
    rw [hFoldQ]
    have hQ0 : (setChannel (begun p q sig) name res.channel).queues = q.queue.queues :=
      (begun_work p q sig).queues
    rw [hQ0]
  have hWKeysNd : ((waitData (begun p q sig) name res).queues.map Prod.fst).Nodup := by
    rw [hWQueues, List.map_map]
    exact hQueueKeys
  have hPutMemNodup : ∀ {α β : Type} [BEq α] [LawfulBEq α] (xs : List (α × β)),
      (xs.map Prod.fst).Nodup → ∀ (k : α) (v : β) (r : α × β),
      r ∈ put xs k v → r = (k, v) ∨ (r ∈ xs ∧ r.1 ≠ k) := by
    intro α β _ _ xs
    induction xs with
    | nil => intro _ k v r hr; simp [put] at hr; exact Or.inl hr
    | cons a as ih =>
      obtain ⟨ak, av⟩ := a
      intro hNd k v r hr
      obtain ⟨hNotIn, hNdAs⟩ := List.nodup_cons.mp hNd
      by_cases hAk : ak = k
      · subst hAk
        simp only [put, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hr
        rcases hr with rfl | hIn
        · exact Or.inl rfl
        · exact Or.inr ⟨List.mem_cons_of_mem _ hIn, fun hEq => hNotIn (hEq ▸ List.mem_map.mpr ⟨r, hIn, rfl⟩)⟩
      · have hBF : (ak == k) = false := beq_false_of_ne hAk
        simp only [put, hBF, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hr
        rcases hr with rfl | hIn
        · exact Or.inr ⟨List.mem_cons_self .., hAk⟩
        · rcases ih hNdAs k v r hIn with rfl | ⟨hM, hNe⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨List.mem_cons_of_mem _ hM, hNe⟩
  have hNoSig : itemAt qAfterSig.queue sig.id = none := by
    unfold itemAt
    cases hF : qAfterSig.queue.queues.findSome? (fun entry => entry.2.find? (·.id == sig.id)) with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨e, hE, hFx⟩ := List.exists_of_findSome?_eq_some hF
      have hXMem := List.mem_of_find?_eq_some hFx
      have hXIdB : (x.id == sig.id) = true := @List.find?_some _ (fun y : Item => y.id == sig.id) _ _ hFx
      have hXId : x.id = sig.id := beq_iff_eq.mp hXIdB
      have hQEq : qAfterSig.queue.queues = put (waitData (begun p q sig) name res).queues sigKey [] := by
        dsimp only [qAfterSig, queueAfter]
        simp only [hDiff, Bool.false_eq_true, ↓reduceIte, setItems]
        rw [hGW.queues]
        congr 1
        have hI : items (guard p q.state (waitData (begun p q sig) name res) sigPrep.parent.client "end"
            (contextAt (waitData (begun p q sig) name res) sigPrep.parent.context).control) sigKey =
            (items q.queue sigKey).map (fun it => if ch.waiters.contains it.id then { it with phase := .continued } else it) := by
          unfold items; rw [hGW.queues]; exact hWaitItems sigKey
        rw [hI, hSigItems]; rfl
      rw [hQEq] at hE
      rcases hPutMemNodup _ hWKeysNd sigKey [] e hE with rfl | ⟨hInW, hNeK⟩
      · cases hXMem
      · rw [hWQueues] at hInW
        obtain ⟨⟨ek, exs⟩, hOrigMem, rfl⟩ := List.mem_map.mp hInW
        obtain ⟨o, hOIn, hOEq⟩ := List.mem_map.mp hXMem
        have hOId : o.id = sig.id := by
          have : o.id = x.id := by
            cases hC : ch.waiters.contains o.id <;> (simp only [hC, Bool.false_eq_true, ↓reduceIte] at hOEq; rw [← hOEq])
          exact this.trans hXId
        exact hSigUnique (ek, exs) hOrigMem hNeK o hOIn hOId
  have hQAfterSigJobs : qAfterSig.queue.jobs = [] := by
    have hWJ : (waitData (begun p q sig) name res).jobs = q.queue.jobs := by
      have hFoldJ : ∀ (l : List Nat) (d : QueueData),
          (l.foldl (fun q id => changePhase q id .continued) d).jobs = d.jobs := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons _ _ ih => intro _; exact ih _
      unfold waitData continueItems
      exact (hFoldJ _ _).trans (begun_work p q sig).jobs
    dsimp only [qAfterSig, queueAfter]
    simp only [hDiff, Bool.false_eq_true, ↓reduceIte, setItems, hGW.jobs, hWJ, jobs]
  have hQAfterSigOut : qAfterSig.queue.output = q.queue.output ++ sigGuardOutput p q.state q.queue sigKey sig := by
    have hParCl : sigPrep.parent.client = sigKey := sigReady.parent.symm ▸ sigClient
    have hWOut : (waitData (begun p q sig) name res).output = (begun p q sig).output := by
      have hFoldO : ∀ (l : List Nat) (d : QueueData),
          (l.foldl (fun q id => changePhase q id .continued) d).output = d.output := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons _ _ ih => intro _; exact ih _
      unfold waitData continueItems
      exact hFoldO _ _
    have hWNum : (waitData (begun p q sig) name res).number = q.queue.number + 1 := by
      have hFoldN : ∀ (l : List Nat) (d : QueueData),
          (l.foldl (fun q id => changePhase q id .continued) d).number = d.number := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons _ _ ih => intro _; exact ih _
      unfold waitData continueItems
      exact (hFoldN _ _).trans (begun_number p q sig)
    have hWCtx : (waitData (begun p q sig) name res).contexts = q.queue.contexts := by
      have hFoldC : ∀ (l : List Nat) (d : QueueData),
          (l.foldl (fun q id => changePhase q id .continued) d).contexts = d.contexts := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons _ _ ih => intro _; exact ih _
      unfold waitData continueItems
      exact (hFoldC _ _).trans (begun_contexts p q sig)
    have hCtxSig : contextAt (waitData (begun p q sig) name res) sigPrep.parent.context = contextAt q.queue sig.context := by
      simp [contextAt, hWCtx, sigReady.parent]
    dsimp only [qAfterSig, queueAfter]
    simp only [hDiff, Bool.false_eq_true, ↓reduceIte, setItems, hParCl]
    cases sigKey with
    | none =>
      change (guard p q.state (waitData (begun p q sig) name res) none "end"
        (contextAt (waitData (begun p q sig) name res) sigPrep.parent.context).control).output = _
      simp only [guard, hWOut, sigGuardOutput, List.append_nil]
      unfold begun; rw [sigClient]; rfl
    | some id =>
      have hBegOut : (begun p q sig).output = q.queue.output ++
          if (clientAt q.state (some id)).any (·.control) then
            [Output.mk (some id) .control (guardLine p (q.queue.number + 1) "begin" (contextAt q.queue sig.context).control)]
          else [] := by
        unfold begun; rw [sigClient, guard_output]; rfl
      have hGOut := guard_output p q.state (waitData (begun p q sig) name res) id "end"
        (contextAt (waitData (begun p q sig) name res) sigPrep.parent.context).control
      rw [hWOut, hWNum, hCtxSig] at hGOut
      change (guard p q.state (waitData (begun p q sig) name res) (some id) "end"
        (contextAt (waitData (begun p q sig) name res) sigPrep.parent.context).control).output = _
      rw [hCtxSig, hGOut, hBegOut]
      by_cases hC : (clientAt q.state (some id)).any (·.control) = true <;>
        simp [sigGuardOutput, waitGuardOutput, hC, List.append_assoc]
  exact ⟨hActSig, hFireSig, hAfterSigItemsSig, hAfterSigItemsOther, hNoSig, hQAfterSigJobs, hQAfterSigOut⟩

theorem wait_for_signal_order (p : Params) (q : QState) (sigKey : Option Nat)
    (sig : Item) (sigCmd : Command) (sigPrep : Prepared)
    (name : Bytes) (ch : Channel)
    (qMid qFinal : QState) (stepsAfter stepsBefore n : Nat)
    (outsAfter outsBefore : List Output) (ranAfter ranBefore : List Nat)
    (hSigKey : sigKey = none ∨ ∃ s < q.state.clients.length, sigKey = some s)
    (hSigItems : items q.queue sigKey = [sig])
    (hQueueKeys : (q.queue.queues.map Prod.fst).Nodup)
    (hSigUnique : ∀ e ∈ q.queue.queues, e.1 ≠ sigKey → ∀ it ∈ e.2, it.id ≠ sig.id)
    (hIdleOthers : ∀ k, k ≠ sigKey → (items q.queue k).head?.all (·.phase == .waiting) = true)
    (hOutOfScan : ∀ k, k ∉ (startScan q.state).keys → items q.queue k = [])
    (jobs : q.queue.jobs = [])
    (lookup : get q.queue.channels name = some ch)
    (nonempty : ch.waiters ≠ [])
    (sigReady : ReadyCommand p q sigKey sig sigCmd sigPrep)
    (sigClient : sig.client = sigKey)
    (waitCmd : ChannelCommand sigPrep.command name)
    (signal : sigPrep.command.has 'S' = true)
    (quiet : (p.metadata sigCmd.name).afterHook = false)
    (fuel : p.fuel = n + 3 + stepsAfter + stepsBefore) :
    let split := scanSplitAfter q.state.clients.length sigKey
    let res : ChannelResult := ⟨removeWoken { ch with waiters := [] }, ch.waiters, .normal, none⟩
    let qAfterSig : QState := ⟨q.state, queueAfter p q.state (waitData (begun p q sig) name res) sigKey sigPrep .normal⟩
    WaiterChain p split.2 qAfterSig qMid stepsAfter outsAfter ranAfter →
    qMid.state.clients.length = q.state.clients.length →
    WaiterChain p split.1 qMid qFinal stepsBefore outsBefore ranBefore →
    run p q = stopped qFinal ∧
      qFinal.queue.output =
        q.queue.output ++ sigGuardOutput p q.state q.queue sigKey sig ++ outsAfter ++ outsBefore ∧
      ranAfter ++ ranBefore =
        (signalDrainOrder q.state.clients.length sigKey).filter (fun cid =>
          (items q.queue (some cid)).head?.any (fun it => it.phase == .waiting && ch.waiters.contains it.id)) ∧
      (∀ k, (items qFinal.queue k).head?.all (·.phase == .waiting) = true) := by
  dsimp only
  intro hAfter hMidLen hBefore
  let split := scanSplitAfter q.state.clients.length sigKey
  let res : ChannelResult := ⟨removeWoken { ch with waiters := [] }, ch.waiters, .normal, none⟩
  let qAfterSig : QState := ⟨q.state, queueAfter p q.state (waitData (begun p q sig) name res) sigKey sigPrep .normal⟩
  have hStartEq : (startScan q.state).keys = split.1 ++ sigKey :: split.2 :=
    (startScan_keys_eq_range q.state).trans (scanSplitAfter_eq q.state.clients.length sigKey hSigKey)
  have hStartNd : (split.1 ++ sigKey :: split.2).Nodup := hStartEq ▸ startScan_keys_nodup_range q.state
  have hSplitNd := List.nodup_append.mp hStartNd
  have hBeforeNd : split.1.Nodup := hSplitNd.1
  have hSigAfterNd := List.nodup_cons.mp hSplitNd.2.1
  have hSigNotAfter : sigKey ∉ split.2 := hSigAfterNd.1
  have hAfterNd : split.2.Nodup := hSigAfterNd.2
  have hSigNotBefore : sigKey ∉ split.1 := fun h => hSplitNd.2.2 sigKey h sigKey (List.mem_cons_self ..) rfl
  have hDisjBeforeAfter : ∀ k ∈ split.1, k ∉ split.2 :=
    fun k hk hIn => hSplitNd.2.2 k hk k (List.mem_cons_of_mem sigKey hIn) rfl
  have dispatched :
      action p q.queue (startScan q.state) = .fire sigKey sig (sigKey :: split.2) ∧
      fireItem p q.state q.queue sigKey sig = .ok qAfterSig ∧
      items qAfterSig.queue sigKey = [] ∧
      (∀ k, k ≠ sigKey → items qAfterSig.queue k =
        (items q.queue k).map (fun it => if ch.waiters.contains it.id then { it with phase := .continued } else it)) ∧
      itemAt qAfterSig.queue sig.id = none ∧
      qAfterSig.queue.jobs = [] ∧
      qAfterSig.queue.output = q.queue.output ++ sigGuardOutput p q.state q.queue sigKey sig :=
    signal_step_from_heads p q sigKey sig sigCmd sigPrep name ch
      ⟨hSigKey, hSigItems, hQueueKeys, hSigUnique, hIdleOthers, jobs, lookup, nonempty,
        sigReady, sigClient, waitCmd, signal, quiet⟩
  obtain ⟨hActSig, hFireSig, hAfterSigItemsSig, hAfterSigItemsOther, hNoSig, hQAfterSigJobs, hQAfterSigOut⟩ := dispatched
  have hStep1 : run p q = drain p (n + 2 + stepsAfter + stepsBefore) qAfterSig ⟨split.2, true⟩ := by
    unfold run
    have hF1 : n + 3 + stepsAfter + stepsBefore = (n + 2 + stepsAfter + stepsBefore) + 1 := by omega
    rw [fuel, hF1, drain_fires p (n + 2 + stepsAfter + stepsBefore) q qAfterSig _ _ _ _ hActSig hFireSig]
    simp only [hNoSig, sigReady.fresh, beq_self_eq_true, Option.any_none, Bool.not_false, Bool.and_true, Bool.or_true]
    exact drain_skip_head p _ qAfterSig sigKey split.2 true (by simp [hAfterSigItemsSig])
  obtain ⟨prog1, hChainAfter, hProg1⟩ := drain_waiterChain hAfter [] (n + 2 + stepsBefore) true
  have hProg1True : prog1 = true := hProg1 rfl
  subst hProg1True
  have hStep2 : drain p (n + 2 + stepsAfter + stepsBefore) qAfterSig ⟨split.2, true⟩ =
      drain p (n + 2 + stepsBefore) qMid ⟨[], true⟩ := by
    have hF2 : n + 2 + stepsAfter + stepsBefore = (n + 2 + stepsBefore) + stepsAfter := by omega
    rw [hF2]
    simpa [List.append_nil] using hChainAfter
  have hMidStart : (startScan qMid.state).keys = split.1 ++ sigKey :: split.2 := by
    rw [startScan_keys_eq_range, hMidLen]
    exact scanSplitAfter_eq q.state.clients.length sigKey hSigKey
  have hStep3 : drain p (n + 2 + stepsBefore) qMid ⟨[], true⟩ =
      drain p (n + 1 + stepsBefore) qMid ⟨split.1 ++ sigKey :: split.2, false⟩ := by
    have hF3 : n + 2 + stepsBefore = (n + 1 + stepsBefore) + 1 := by omega
    have hActR : action p qMid.queue ⟨[], true⟩ = .rescan := by unfold action; rfl
    rw [hF3]
    simp only [drain, hActR, advance]
    have hStSc : startScan qMid.state = ⟨split.1 ++ sigKey :: split.2, false⟩ := by
      cases hS : startScan qMid.state with
      | mk ks pr =>
        have hK : ks = split.1 ++ sigKey :: split.2 := by rw [← hMidStart, hS]
        have hP : pr = false := by have : (startScan qMid.state).progressed = false := rfl; rw [hS] at this; exact this
        rw [hK, hP]
    rw [hStSc]
  obtain ⟨prog2, hChainBefore, _⟩ := drain_waiterChain hBefore (sigKey :: split.2) (n + 1) false
  have hStep4 : drain p (n + 1 + stepsBefore) qMid ⟨split.1 ++ sigKey :: split.2, false⟩ =
      drain p (n + 1) qFinal ⟨sigKey :: split.2, prog2⟩ := hChainBefore
  have hIdleAll : ∀ k, (items qFinal.queue k).head?.all (·.phase == .waiting) = true := by
    intro k
    by_cases hInB : k ∈ split.1
    · exact hBefore.idle_ks hBeforeNd k hInB
    · rw [hBefore.other_items k hInB]
      by_cases hInA : k ∈ split.2
      · exact hAfter.idle_ks hAfterNd k hInA
      · rw [hAfter.other_items k hInA]
        by_cases hEqS : k = sigKey
        · subst hEqS
          change (items qAfterSig.queue k).head?.all (·.phase == .waiting) = true
          rw [hAfterSigItemsSig]; rfl
        · have hNotStart : k ∉ (startScan q.state).keys := by
            rw [hStartEq]
            intro hM
            rcases List.mem_append.mp hM with h1 | h2
            · exact hInB h1
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hEqS rfl
              · exact hInA h3
          change (items qAfterSig.queue k).head?.all (·.phase == .waiting) = true
          rw [hAfterSigItemsOther k hEqS, hOutOfScan k hNotStart]
          rfl
  have hFinalJobs : qFinal.queue.jobs = [] := hBefore.jobs_eq.trans (hAfter.jobs_eq.trans hQAfterSigJobs)
  have hRanMatch : ∀ cid, some cid ≠ sigKey →
      ((items qAfterSig.queue (some cid)).head?.any (·.phase != .waiting)) =
      ((items q.queue (some cid)).head?.any (fun it => it.phase == .waiting && ch.waiters.contains it.id)) := by
    intro cid hNe
    rw [hAfterSigItemsOther (some cid) hNe]
    cases hL : items q.queue (some cid) with
    | nil => rfl
    | cons w tl =>
      have hIdleW := hIdleOthers (some cid) hNe
      rw [hL] at hIdleW
      have hWWait : w.phase = .waiting := by
        cases hPh : w.phase <;> simp [hPh] at hIdleW ⊢
      simp only [List.map_cons, List.head?_cons, Option.any_some, hWWait, beq_self_eq_true, Bool.true_and]
      cases ch.waiters.contains w.id <;> simp [hWWait]
  refine ⟨?_, ?_, ?_, hIdleAll⟩
  · rw [hStep1, hStep2, hStep3, hStep4]
    exact drain_quiescent p n qFinal ⟨sigKey :: split.2, prog2⟩
      (fun k _ => hIdleAll k) (fun k _ => hIdleAll k) hFinalJobs
  · rw [hBefore.output_eq, hAfter.output_eq, hQAfterSigOut, List.append_assoc]
  · rw [hAfter.ran_eq hAfterNd, hBefore.ran_eq hBeforeNd]
    have hF1 : (split.2.filterMap id).filter (fun cid => (items qAfterSig.queue (some cid)).head?.any (·.phase != .waiting)) =
        (split.2.filterMap id).filter (fun cid =>
          (items q.queue (some cid)).head?.any (fun it => it.phase == .waiting && ch.waiters.contains it.id)) := by
      apply List.filter_congr
      intro cid hIn
      obtain ⟨o, ho, hEq⟩ := List.mem_filterMap.mp hIn
      cases o with
      | none => cases hEq
      | some c' =>
        cases Option.some.inj hEq
        exact hRanMatch cid (fun h => hSigNotAfter (h ▸ ho))
    have hF2 : (split.1.filterMap id).filter (fun cid => (items qMid.queue (some cid)).head?.any (·.phase != .waiting)) =
        (split.1.filterMap id).filter (fun cid =>
          (items q.queue (some cid)).head?.any (fun it => it.phase == .waiting && ch.waiters.contains it.id)) := by
      apply List.filter_congr
      intro cid hIn
      obtain ⟨o, ho, hEq⟩ := List.mem_filterMap.mp hIn
      cases o with
      | none => cases hEq
      | some c' =>
        cases Option.some.inj hEq
        rw [hAfter.other_items (some cid) (hDisjBeforeAfter (some cid) ho)]
        exact hRanMatch cid (fun h => hSigNotBefore (h ▸ ho))
    rw [hF1, hF2, ← List.filter_append, scanSplitAfter_filterMap]

theorem wait_for_signal_ascending (p : Params) (q : QState) (sigKey : Option Nat)
    (sig : Item) (sigCmd : Command) (sigPrep : Prepared)
    (name : Bytes) (ch : Channel)
    (qMid qFinal : QState) (stepsAfter stepsBefore n : Nat)
    (outsAfter outsBefore : List Output) (ranAfter ranBefore : List Nat)
    (hSigKey : sigKey = none ∨ ∃ s < q.state.clients.length, sigKey = some s)
    (hSigItems : items q.queue sigKey = [sig])
    (hQueueKeys : (q.queue.queues.map Prod.fst).Nodup)
    (hSigUnique : ∀ e ∈ q.queue.queues, e.1 ≠ sigKey → ∀ it ∈ e.2, it.id ≠ sig.id)
    (hIdleOthers : ∀ k, k ≠ sigKey → (items q.queue k).head?.all (·.phase == .waiting) = true)
    (hOutOfScan : ∀ k, k ∉ (startScan q.state).keys → items q.queue k = [])
    (jobs : q.queue.jobs = [])
    (lookup : get q.queue.channels name = some ch)
    (nonempty : ch.waiters ≠ [])
    (sigReady : ReadyCommand p q sigKey sig sigCmd sigPrep)
    (sigClient : sig.client = sigKey)
    (waitCmd : ChannelCommand sigPrep.command name)
    (signal : sigPrep.command.has 'S' = true)
    (quiet : (p.metadata sigCmd.name).afterHook = false)
    (hAllBefore : ∀ cid,
      (items q.queue (some cid)).head?.any (fun it => it.phase == .waiting && ch.waiters.contains it.id) = true →
      sigKey.all (cid < ·) = true)
    (fuel : p.fuel = n + 3 + stepsAfter + stepsBefore) :
    let split := scanSplitAfter q.state.clients.length sigKey
    let res : ChannelResult := ⟨removeWoken { ch with waiters := [] }, ch.waiters, .normal, none⟩
    let qAfterSig : QState := ⟨q.state, queueAfter p q.state (waitData (begun p q sig) name res) sigKey sigPrep .normal⟩
    WaiterChain p split.2 qAfterSig qMid stepsAfter outsAfter ranAfter →
    qMid.state.clients.length = q.state.clients.length →
    WaiterChain p split.1 qMid qFinal stepsBefore outsBefore ranBefore →
    run p q = stopped qFinal ∧
      qFinal.queue.output =
        q.queue.output ++ sigGuardOutput p q.state q.queue sigKey sig ++ outsAfter ++ outsBefore ∧
      ranAfter ++ ranBefore =
        (List.range q.state.clients.length).filter (fun cid =>
          (items q.queue (some cid)).head?.any (fun it => it.phase == .waiting && ch.waiters.contains it.id)) ∧
      (∀ k, (items qFinal.queue k).head?.all (·.phase == .waiting) = true) := by
  dsimp only
  intro hAfter hMidLen hBefore
  obtain ⟨hRun, hOut, hRan, hIdle⟩ := wait_for_signal_order p q sigKey sig sigCmd sigPrep name ch
    qMid qFinal stepsAfter stepsBefore n outsAfter outsBefore ranAfter ranBefore
    hSigKey hSigItems hQueueKeys hSigUnique hIdleOthers hOutOfScan jobs lookup nonempty
    sigReady sigClient waitCmd signal quiet fuel hAfter hMidLen hBefore
  refine ⟨hRun, hOut, ?_, hIdle⟩
  rw [hRan]
  let pred : Nat → Bool := fun cid =>
    (items q.queue (some cid)).head?.any (fun it => it.phase == .waiting && ch.waiters.contains it.id)
  rcases hSigKey with rfl | ⟨s, hLt, rfl⟩
  · rfl
  · unfold signalDrainOrder
    rw [List.filter_append]
    have hGtNil : ((List.range q.state.clients.length).filter (· > s)).filter pred = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro cid hc
      have hGt : cid > s := by simpa using (List.mem_filter.mp hc).2
      intro hP
      have hLtS : cid < s := by simpa using hAllBefore cid hP
      omega
    have hLtEq : ((List.range q.state.clients.length).filter (· < s)).filter pred =
        (List.range q.state.clients.length).filter pred := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro cid _
      cases hP : pred cid with
      | false => simp
      | true =>
        have hLtS : cid < s := by simpa using hAllBefore cid hP
        simp [hLtS]
    rw [hGtNil, List.nil_append, hLtEq]

theorem wait_for_scan_order (p : Params) (q : QState) (c0 c1 c2 c1' : Client)
    (w0 f0 w1 f1 sig : Item) (sigCmd cmd0 cmd1 : Command)
    (sigPrep prep0 prep1 : Prepared) (step0 step1 : Step) (data0 data1 : QueueData)
    (name : Bytes) (ch : Channel)
    (clients : q.state.clients = [c0, c1, c2])
    (queues : q.queue.queues = [(some 0, [w0, f0]), (some 1, [w1, f1]), (some 2, [sig])])
    (jobs : q.queue.jobs = [])
    (w0Wait : w0.phase = .waiting) (w1Wait : w1.phase = .waiting)
    (distinct : [w0.id, f0.id, w1.id, f1.id, sig.id].Nodup)
    (lookup : get q.queue.channels name = some ch)
    (waitersOrder : ch.waiters = [w1.id, w0.id])
    (sigReady : ReadyCommand p q (some 2) sig sigCmd sigPrep)
    (sigClient : sig.client = some 2)
    (waitCmd : ChannelCommand sigPrep.command name)
    (signal : sigPrep.command.has 'S' = true)
    (quiet : (p.metadata sigCmd.name).afterHook = false)
    (fuel : p.fuel = n + 7) :
    let res : ChannelResult := ⟨removeWoken { ch with waiters := [] }, [w1.id, w0.id], .normal, none⟩
    let qAfterSig : QState := ⟨q.state, queueAfter p q.state (waitData (begun p q sig) name res) (some 2) sigPrep .normal⟩
    let qForF0 : QState := ⟨q.state, setItems qAfterSig.queue (some 0) [f0]⟩
    let qAfterF0 : QState := ordinaryNext p qForF0 (some 0) prep0 step0 data0
    let qForF1 : QState := ⟨step0.state, setItems qAfterF0.queue (some 1) [f1]⟩
    OrdinaryStep p qForF0 (some 0) f0 cmd0 prep0 step0 data0 →
    ClientOutputStep 0 qForF0 prep0 c0 →
    OrdinaryStep p qForF1 (some 1) f1 cmd1 prep1 step1 data1 →
    ClientOutputStep 1 qForF1 prep1 c1' →
    ∃ final, run p q = .done final ∧
      final.state = step1.state ∧
      (∀ entry ∈ final.queue.queues, entry.2 = []) ∧
      final.queue.output = q.queue.output ++
        waitGuardOutput p q.state q.queue 2 sig ++
        stepOutputFor p 0 (q.queue.number + 2) c0.control
          (endGuardControl p q.state step0.state qForF0.queue (some 0))
          (contextAt qForF0.queue prep0.parent.context).control step0 ++
        stepOutputFor p 1 (q.queue.number + 3) c1'.control
          (endGuardControl p step0.state step1.state qForF1.queue (some 1))
          (contextAt qForF1.queue prep1.parent.context).control step1 := by
  dsimp only
  intro ord0 out0 ord1 out1
  have hD : w0.id ≠ f0.id ∧ w0.id ≠ w1.id ∧ w0.id ≠ f1.id ∧ w0.id ≠ sig.id ∧
      f0.id ≠ w1.id ∧ f0.id ≠ f1.id ∧ f0.id ≠ sig.id ∧
      w1.id ≠ f1.id ∧ w1.id ≠ sig.id ∧ f1.id ≠ sig.id := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
    exact ⟨distinct.1.1, distinct.1.2.1, distinct.1.2.2.1, distinct.1.2.2.2,
      distinct.2.1.1, distinct.2.1.2.1, distinct.2.1.2.2,
      distinct.2.2.1.1, distinct.2.2.1.2, distinct.2.2.2.1⟩
  have hLen : q.state.clients.length = 3 := by simp [clients]
  have hSplit : scanSplitAfter q.state.clients.length (some 2) = ([none, some 0, some 1], []) := by
    rw [hLen]; decide +kernel
  let res : ChannelResult := ⟨removeWoken { ch with waiters := [] }, ch.waiters, .normal, none⟩
  let qAfterSig : QState := ⟨q.state, queueAfter p q.state (waitData (begun p q sig) name res) (some 2) sigPrep .normal⟩
  have hResEq : res = ⟨removeWoken { ch with waiters := [] }, [w1.id, w0.id], .normal, none⟩ := by
    simp [res, waitersOrder]
  have hBegQ : (begun p q sig).queues = [(some 0, [w0, f0]), (some 1, [w1, f1]), (some 2, [sig])] :=
    (begun_work p q sig).queues.trans queues
  have hWaitQ : (waitData (begun p q sig) name res).queues =
      [(some 0, [{ w0 with phase := .continued }, f0]),
       (some 1, [{ w1 with phase := .continued }, f1]), (some 2, [sig])] := by
    simp [waitData, hResEq, continueItems, changePhase, setChannel, hBegQ,
      Ne.symm hD.1, hD.2.1, Ne.symm hD.2.1, Ne.symm hD.2.2.1,
      Ne.symm hD.2.2.2.1, hD.2.2.2.2.1, Ne.symm hD.2.2.2.2.2.2.2.1,
      Ne.symm hD.2.2.2.2.2.2.2.2.1]
  have hQ1Queues : qAfterSig.queue.queues =
      [(some 0, [{ w0 with phase := .continued }, f0]),
       (some 1, [{ w1 with phase := .continued }, f1]), (some 2, [])] := by
    have hGW := (guard_work p q.state (waitData (begun p q sig) name res) sigPrep.parent.client "end"
      (contextAt (waitData (begun p q sig) name res) sigPrep.parent.context).control).queues
    have hDiff : (Disposition.normal == .error) = false := rfl
    simp [qAfterSig, queueAfter, hDiff, setItems, items, hGW, hWaitQ, get, put]
  have hQ1Num : qAfterSig.queue.number = q.queue.number + 1 := by
    have hDiff : (Disposition.normal == .error) = false := rfl
    have hWN : (waitData (begun p q sig) name res).number = q.queue.number + 1 := by
      simpa [waitData, hResEq, continueItems, changePhase, setChannel] using begun_number p q sig
    simp [qAfterSig, queueAfter, hDiff, setItems, guard_number, hWN]
  let qForF0 : QState := ⟨q.state, setItems qAfterSig.queue (some 0) [f0]⟩
  let qAfterF0 : QState := ordinaryNext p qForF0 (some 0) prep0 step0 data0
  let qForF1 : QState := ⟨step0.state, setItems qAfterF0.queue (some 1) [f1]⟩
  let qFinal : QState := ordinaryNext p qForF1 (some 1) prep1 step1 data1
  have hOrd0 : OrdinaryStep p qForF0 (some 0) f0 cmd0 prep0 step0 data0 := by simpa [qForF0, qAfterSig, hResEq] using ord0
  have hOut0 : ClientOutputStep 0 qForF0 prep0 c0 := by simpa [qForF0, qAfterSig, hResEq] using out0
  have hOrd1 : OrdinaryStep p qForF1 (some 1) f1 cmd1 prep1 step1 data1 := by simpa [qForF1, qAfterF0, qForF0, qAfterSig, hResEq] using ord1
  have hOut1 : ClientOutputStep 1 qForF1 prep1 c1' := by simpa [qForF1, qAfterF0, qForF0, qAfterSig, hResEq] using out1
  have hSame0 : DelegateSame (begun p qForF0 prep0.parent) data0 := by simpa [hOrd0.parent] using hOrd0.same
  have hQForF0Queues : qForF0.queue.queues =
      [(some 0, [f0]), (some 1, [{ w1 with phase := .continued }, f1]), (some 2, [])] := by
    simp [qForF0, setItems, hQ1Queues, put]
  have hWork0 := ordinaryNext_queues_gen p qForF0 (some 0) prep0 step0 data0 f0 [] hSame0
    (by simp [items, hQForF0Queues, get])
  have hQAfterF0Queues : qAfterF0.queue.queues =
      [(some 0, []), (some 1, [{ w1 with phase := .continued }, f1]), (some 2, [])] := by
    have hRem : remainingAfter step0 prep0.command [] = [] := by simp [remainingAfter, prune]
    simpa [hQForF0Queues, put, hRem] using hWork0.1
  have hQAfterF0Num : qAfterF0.queue.number = q.queue.number + 2 := by
    rw [ordinaryNext_number p qForF0 (some 0) prep0 step0 data0 hSame0]
    exact congrArg (· + 1) hQ1Num
  have hSame1 : DelegateSame (begun p qForF1 prep1.parent) data1 := by simpa [hOrd1.parent] using hOrd1.same
  have hQForF1Queues : qForF1.queue.queues = [(some 0, []), (some 1, [f1]), (some 2, [])] := by
    simp [qForF1, setItems, hQAfterF0Queues, put]
  have hWork1 := ordinaryNext_queues_gen p qForF1 (some 1) prep1 step1 data1 f1 [] hSame1
    (by simp [items, hQForF1Queues, get])
  have hQFinalQueues : qFinal.queue.queues = [(some 0, []), (some 1, []), (some 2, [])] := by
    have hRem : remainingAfter step1 prep1.command [] = [] := by simp [remainingAfter, prune]
    simpa [hQForF1Queues, put, hRem] using hWork1.1
  let outsBefore : List Output :=
    stepOutputFor p 0 (qAfterSig.queue.number + 1) c0.control
      (endGuardControl p q.state step0.state (setItems qAfterSig.queue (some 0) [f0]) (some 0))
      (contextAt (setItems qAfterSig.queue (some 0) [f0]) prep0.parent.context).control step0 ++
    (stepOutputFor p 1 (qAfterF0.queue.number + 1) c1'.control
      (endGuardControl p step0.state step1.state (setItems qAfterF0.queue (some 1) [f1]) (some 1))
      (contextAt (setItems qAfterF0.queue (some 1) [f1]) prep1.parent.context).control step1 ++ [])
  have hChainBefore : WaiterChain p [none, some 0, some 1] qAfterSig qFinal 4 outsBefore [0, 1] :=
    WaiterChain.skip (by simp [items, hQ1Queues, get])
      (WaiterChain.wake (w := w0) (by simp [items, hQ1Queues, get]) hOrd0 hOut0
        (WaiterChain.wake (w := w1)
          (by change items qAfterF0.queue (some 1) = _; simp [items, hQAfterF0Queues, get])
          hOrd1 hOut1
          (WaiterChain.nil qFinal)))
  have hAfterC : WaiterChain p (scanSplitAfter q.state.clients.length (some 2)).2 qAfterSig qAfterSig 0 [] [] := by
    rw [hSplit]; exact WaiterChain.nil qAfterSig
  have hBeforeC : WaiterChain p (scanSplitAfter q.state.clients.length (some 2)).1 qAfterSig qFinal 4 outsBefore [0, 1] := by
    rw [hSplit]; exact hChainBefore
  have hIdleO : ∀ k, k ≠ some 2 → (items q.queue k).head?.all (·.phase == .waiting) = true := by
    intro k hNe
    cases k with
    | none => simp [items, queues, get]
    | some cid =>
      match cid with
      | 0 => simp [items, queues, get, w0Wait]
      | 1 => simp [items, queues, get, w1Wait]
      | 2 => exact (hNe rfl).elim
      | cid' + 3 => simp [items, queues, get]
  have hOutOfScan : ∀ k, k ∉ (startScan q.state).keys → items q.queue k = [] := by
    intro k hNot
    have hStart : (startScan q.state).keys = [none, some 0, some 1, some 2] := by simp [startScan, clients]
    rw [hStart] at hNot
    cases k with
    | none => exact (hNot (by simp)).elim
    | some cid =>
      match cid with
      | 0 => exact (hNot (by simp)).elim
      | 1 => exact (hNot (by simp)).elim
      | 2 => exact (hNot (by simp)).elim
      | cid' + 3 => simp [items, queues, get]
  have hSigU : ∀ e ∈ q.queue.queues, e.1 ≠ some 2 → ∀ it ∈ e.2, it.id ≠ sig.id := by
    intro e hE hNe it hIt
    rw [queues] at hE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hIt
      rcases hIt with rfl | rfl
      · exact hD.2.2.2.1
      · exact hD.2.2.2.2.2.2.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hIt
      rcases hIt with rfl | rfl
      · exact hD.2.2.2.2.2.2.2.2.1
      · exact hD.2.2.2.2.2.2.2.2.2
    · exact (hNe rfl).elim
  obtain ⟨hRun, hOut, _, _⟩ := wait_for_signal_order p q (some 2) sig sigCmd sigPrep name ch
    qAfterSig qFinal 0 4 n [] outsBefore [] [0, 1]
    (Or.inr ⟨2, by rw [hLen]; omega, rfl⟩)
    (by simp [items, queues, get])
    (by rw [queues]; simp)
    hSigU hIdleO hOutOfScan jobs lookup (by rw [waitersOrder]; simp)
    sigReady sigClient waitCmd signal quiet fuel hAfterC rfl hBeforeC
  have hQFinalEmpty : ∀ entry ∈ qFinal.queue.queues, entry.2 = [] := by
    intro entry hMem
    rw [hQFinalQueues] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl <;> rfl
  have hStopped : stopped qFinal = .done qFinal := by
    simp [stopped, hQFinalQueues]
  refine ⟨qFinal, hRun.trans hStopped, rfl, hQFinalEmpty, ?_⟩
  rw [hOut]
  dsimp only [outsBefore]
  rw [hQ1Num, hQAfterF0Num]
  simp only [sigGuardOutput, List.append_nil, qForF0, qAfterF0, qAfterSig, hResEq, List.append_assoc]

theorem wait_lock_mutex (p : Params) (q : QState) (key : Option Nat) (item : Item) (cmd : Command)
    (prep : Prepared) (name : Bytes) (ch : Channel) (rest : List (Option Nat))
    (ready : ReadyCommand p q key item cmd prep) (waitCommand : ChannelCommand prep.command name)
    (scheduler : action p q.queue (startScan q.state) = .fire key item rest)
    (signal : prep.command.has 'S' = false) (lock : prep.command.has 'L' = false)
    (unlock : prep.command.has 'U' = true) (lookup : get q.queue.channels name = some ch)
    (held : ch.locked = true) (first : Nat) (later : List Nat) (waiting : ch.lockers = first :: later)
    (quiet : (p.metadata cmd.name).afterHook = false) (fuel : p.fuel = n + 1) :
    let result : ChannelResult := ⟨some { ch with lockers := later }, [first], .normal, none⟩
    let next : QState := ⟨q.state, queueAfter p q.state (waitData (begun p q item) name result)
      key prep .normal⟩
    ∃ scan, scan.keys = rest ∧ run p q = drain p n next scan ∧
      next.queue.wakeOrder = q.queue.wakeOrder ++ [first] ∧
      get next.queue.channels name = some { ch with lockers := later } := by
  have hLookupBeg : get (begun p q item).channels name = some ch := by
    rw [(begun_work p q item).channels]; exact lookup
  have returns := step_wait_unlock q.state (begun p q item) prep name waitCommand signal lock unlock
    ch hLookupBeg held first later waiting
  obtain ⟨scan, keys, ran, woke, channel⟩ :=
    run_wait_operation p q key item cmd prep name _ rest ready waitCommand scheduler returns quiet fuel
  refine ⟨scan, keys, ran, woke, ?_⟩
  rw [channel]
  exact get_put_same _ _ _

theorem run_waiter_client_gone (p : Params) (q : QState) (id : Nat) (head : Item) (tail : List Item)
    (gone : q.state.clients = [])
    (queue : q.queue.queues = [(some id, head :: tail)]) (jobs : q.queue.jobs = []) :
    run p q = .blocked q := by
  have global : items q.queue none = [] := by simp [items_of_only queue]
  have noAction : action p q.queue (startScan q.state) = .stop := by
    simp [action, startScan, gone, global, jobs]
  unfold run
  cases p.fuel <;> simp [drain, noAction, advance, stopped, queue]

theorem span_anchor (before : List Item) (anchor : Item) (tail : List Item)
    (distinct : ∀ item ∈ before, item.id ≠ anchor.id) :
    (before ++ anchor :: tail).span (·.id != anchor.id) = (before, anchor :: tail) := by
  have splitAt (acc : List Item) (before : List Item)
      (distinct : ∀ item ∈ before, item.id ≠ anchor.id) :
      List.span.loop (·.id != anchor.id) (before ++ anchor :: tail) acc =
        (acc.reverse ++ before, anchor :: tail) := by
    induction before generalizing acc with
    | nil => simp [List.span.loop]
    | cons item rest ih =>
      have different := distinct item (by simp)
      have earlier : ∀ other ∈ rest, other.id ≠ anchor.id :=
        fun other member => distinct other (List.mem_cons_of_mem _ member)
      have test : (item.id != anchor.id) = true := by simpa using different
      simp [List.span.loop, test, ih _ earlier, List.append_assoc]
  exact splitAt [] before distinct

theorem splice_after_anchor (q : QueueData) (key client : Option Nat) (ctx : Nat)
    (before : List Item) (anchor : Item) (tail : List Item) (bodies : List Body)
    (queue : q.queues = [(key, before ++ anchor :: tail)])
    (distinct : ∀ item ∈ before, item.id ≠ anchor.id) :
    let (data, added) := mkItems q client ctx bodies
    insertAfter q anchor.id client ctx bodies =
      (setItems data key (before ++ anchor :: added ++ tail), (added.getLast?).map (·.id) |>.getD anchor.id) := by
  have found : q.queues.find? (fun entry => entry.2.any (·.id == anchor.id)) =
      some (key, before ++ anchor :: tail) := by simp [queue, List.any_append]
  simp [insertAfter, found, span_anchor before anchor tail distinct]

abbrev HookEntry := Options.Key × Options.Scalar

def loadHookEntry (p : Params) (st : State) (owner : Options.Node) (name : Bytes)
    (client : Option Nat) (context : Nat) (parseCtx : Parse.Ctx)
    (cursor : QueueData × Nat) (entry : HookEntry) : Except Bytes (QueueData × Nat) := do
  let (q, tail) := cursor
  let (.index index, .command text) := entry | return ← .error (bytes "invalid hook option value")
  if let some cmds := p.hookCommands st owner name index text then
    return insertAfter q tail client context (commandBodies cmds)
  let (q, result, _) := parseInto p parseCtx q false text
  match result with
  | .error _ => .error (bytes "stored hook command list unavailable")
  | .ok cmds => .ok (insertAfter q tail client context (commandBodies cmds))

def hookParseContext (p : Params) (st : State) (client : Option Nat) (current : Find.FindState) :
    Parse.Ctx :=
  { p.parseContext st { client := client, current := current } current with
    flags := { oneGroup := true, noAlias := true, parseOnly := true } }

def hookEntries (entry : Options.Entry) : List HookEntry :=
  let key := fun (pair : HookEntry) => match pair.1 with
      | .index n => n
      | .text _ => 0
  (Options.options_array_items entry).mergeSort (fun a b => key a ≤ key b)

inductive LoadsHooks (p : Params) (st : State) (owner : Options.Node) (name : Bytes)
    (key client : Option Nat) (ctx : Nat) (parseCtx : Parse.Ctx) (tail : List Item) :
    List HookEntry → QueueData → List Item → Nat → QueueData → List Item → Prop where
  | nil (q : QueueData) (loadedItems : List Item) (last : Nat) :
      LoadsHooks p st owner name key client ctx parseCtx tail [] q loadedItems last q loadedItems
  | cons (q parsed : QueueData) (before : List Item) (anchor : Item)
      (index : Nat) (text : Bytes) (commands : List Command) (verbose : List Bytes)
      (remaining : List HookEntry) (out : QueueData) (finalPrefix : List Item)
      (absent : p.hookCommands st owner name index text = none)
      (parses : parseInto p parseCtx q false text = (parsed, .ok commands, verbose))
      (distinct : ∀ item ∈ before, item.id ≠ anchor.id)
      (later :
        let (data, added) := mkItems parsed client ctx (commandBodies commands)
        LoadsHooks p st owner name key client ctx parseCtx tail remaining
          (setItems data key (before ++ anchor :: added ++ tail)) (before ++ anchor :: added)
          ((added.getLast?).map (·.id) |>.getD anchor.id) out finalPrefix) :
      LoadsHooks p st owner name key client ctx parseCtx tail
        ((.index index, .command text) :: remaining) q (before ++ [anchor]) anchor.id out finalPrefix

theorem LoadsHooks.evaluate {p : Params} {st : State} {owner : Options.Node} {name : Bytes}
    {key client : Option Nat} {ctx : Nat} {parseCtx : Parse.Ctx} {tail : List Item}
    {entries : List HookEntry} {q : QueueData} {loadedItems : List Item} {anchor : Nat}
    {out : QueueData} {finalPrefix : List Item}
    (loads : LoadsHooks p st owner name key client ctx parseCtx tail entries q loadedItems anchor out finalPrefix)
    (queue : q.queues = [(key, loadedItems ++ tail)]) :
    ∃ last extra, entries.foldlM (loadHookEntry p st owner name client ctx parseCtx) (q, anchor) =
      .ok (out, last) ∧ out.queues = [(key, finalPrefix ++ tail)] ∧
      finalPrefix = loadedItems ++ extra ∧ out.contexts = q.contexts ∧
      out.output = q.output ∧ out.number = q.number ∧ out.capture = q.capture ∧
      out.eventWaiters = q.eventWaiters ∧ out.pendingNotices = q.pendingNotices := by
  induction loads with
  | nil q loadedItems last =>
    exact ⟨last, [], rfl, queue, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons q parsed before anchor index text commands verbose remaining out finalPrefix absent parses distinct later ih =>
    let data := (mkItems parsed client ctx (commandBodies commands)).1
    let added := (mkItems parsed client ctx (commandBodies commands)).2
    let next := setItems data key (before ++ anchor :: added ++ tail)
    have sameQueues : parsed.queues = q.queues :=
      congrArg (fun (x : QueueData × Except Bytes (List Command) × List Bytes) => x.1.queues) parses |>.symm
    have sameContexts : parsed.contexts = q.contexts :=
      congrArg (fun (x : QueueData × Except Bytes (List Command) × List Bytes) => x.1.contexts) parses |>.symm
    have sameOutput : parsed.output = q.output :=
      congrArg (fun (x : QueueData × Except Bytes (List Command) × List Bytes) => x.1.output) parses |>.symm
    have sameNumber : parsed.number = q.number :=
      congrArg (fun (x : QueueData × Except Bytes (List Command) × List Bytes) => x.1.number) parses |>.symm
    have sameCapture : parsed.capture = q.capture :=
      congrArg (fun (x : QueueData × Except Bytes (List Command) × List Bytes) => x.1.capture) parses |>.symm
    have sameWaiters : parsed.eventWaiters = q.eventWaiters :=
      congrArg (fun (x : QueueData × Except Bytes (List Command) × List Bytes) => x.1.eventWaiters) parses |>.symm
    have samePending : parsed.pendingNotices = q.pendingNotices :=
      congrArg (fun (x : QueueData × Except Bytes (List Command) × List Bytes) => x.1.pendingNotices) parses |>.symm
    have parsedQueue : parsed.queues = [(key, before ++ anchor :: tail)] := by
      simpa [List.append_assoc] using sameQueues.trans queue
    have dataQueue : data.queues = [(key, before ++ anchor :: tail)] := parsedQueue
    have nextQueue : next.queues = [(key, (before ++ anchor :: added) ++ tail)] := by
      simp [next, setItems, dataQueue, put, List.append_assoc]
    obtain ⟨last, extra, folded, final, grows, sameCtx, sameOut, sameNum, sameCap, sameW, sameP⟩ := ih nextQueue
    refine ⟨last, added ++ extra, ?_, final, ?_, sameCtx.trans sameContexts, sameOut.trans sameOutput,
      sameNum.trans sameNumber, sameCap.trans sameCapture, sameW.trans sameWaiters, sameP.trans samePending⟩
    · have first :
          loadHookEntry p st owner name client ctx parseCtx (q, anchor.id) (.index index, .command text) =
            .ok (next, (added.getLast?).map (·.id) |>.getD anchor.id) := by
        have splice : insertAfter parsed anchor.id client ctx (commandBodies commands) =
            (next, (added.getLast?).map (·.id) |>.getD anchor.id) :=
          splice_after_anchor parsed key client ctx before anchor tail (commandBodies commands)
            parsedQueue distinct
        unfold loadHookEntry
        dsimp only
        simp only [absent, parses, splice, Pure.pure, Except.pure]
      simp only [List.foldlM_cons, first, Bind.bind, Except.bind]
      exact folded
    · rw [grows]
      simp [added, mkItems, List.append_assoc]

theorem automatic_hook_loaded (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (metadata : Metadata) (key : Option Nat) (tail : List Item)
    (owner : Options.Node) (entry : Options.Entry) (out : QueueData) (loadedItems : List Item)
    (flag : metadata.afterHook = true) (valid : Find.validState (toFind p.given st) prep.target = true)
    (noWaiters : q.eventWaiters = [])
    (enabled : (contextAt q prep.parent.context).noHooks = false)
    (configured : hookOption st prep.target (bytes "after-" ++ prep.command.name) = some (owner, entry))
    (queue : q.queues = [(key, prep.parent :: tail)])
    (loads :
      let name := bytes "after-" ++ prep.command.name
      let (first, ctx) := freshContext (trackHook p q owner name)
        { current := prep.target
          savedTarget := if p.literalCaller then saveContextTarget st prep.target else none
          noHooks := true
          formats := hookFormats name prep.command
          commandLine := (contextAt q prep.parent.context).commandLine }
      LoadsHooks p st owner name key prep.client ctx (hookParseContext p st prep.client prep.target) tail
        (hookEntries entry) first [prep.parent] prep.parent.id out loadedItems) :
    applyHooks p st q prep metadata .normal = .ok out ∧
    (∃ added, loadedItems = prep.parent :: added ∧ out.queues = [(key, prep.parent :: added ++ tail)]) ∧
    (contextAt out q.nextId).noHooks = true ∧
    out.output = q.output ∧ out.number = q.number ∧ out.capture = q.capture ∧
    (prep.parent.context ≠ q.nextId → (contextAt out prep.parent.context).control = (contextAt q prep.parent.context).control) := by
  have trackedQueues : (trackHook p q owner (bytes "after-" ++ prep.command.name)).queues = q.queues := by
    unfold trackHook; split <;> rfl
  have trackedId : (trackHook p q owner (bytes "after-" ++ prep.command.name)).nextId = q.nextId := by
    unfold trackHook; split <;> rfl
  have trackedContexts : (trackHook p q owner (bytes "after-" ++ prep.command.name)).contexts = q.contexts := by
    unfold trackHook; split <;> rfl
  have trackedOutput : (trackHook p q owner (bytes "after-" ++ prep.command.name)).output = q.output := by
    unfold trackHook; split <;> rfl
  have trackedNumber : (trackHook p q owner (bytes "after-" ++ prep.command.name)).number = q.number := by
    unfold trackHook; split <;> rfl
  have trackedCapture : (trackHook p q owner (bytes "after-" ++ prep.command.name)).capture = q.capture := by
    unfold trackHook; split <;> rfl
  have trackedWaiters : (trackHook p q owner (bytes "after-" ++ prep.command.name)).eventWaiters = q.eventWaiters := by
    unfold trackHook; split <;> rfl
  obtain ⟨last, added, evaluated, ordered, starts, contexts, sameOut, sameNum, sameCap, sameW, _⟩ :=
    loads.evaluate (by simpa [freshContext, trackedQueues] using queue)
  have hOutWaiters : out.eventWaiters = [] := sameW.trans (by simpa [freshContext, trackedWaiters] using noWaiters)
  have hInsert : insertHook p st q prep (bytes "after-" ++ prep.command.name) (some prep.target) prep.client = .ok out := by
    simp only [insertHook, enabled, Bool.false_eq_true, ↓reduceIte, Option.orElse, Option.getD_some,
      configured, validCurrent, valid, Bind.bind, Except.bind, Pure.pure, Except.pure]
    change (do
      let (out, _) ← (hookEntries entry).foldlM
        (loadHookEntry p st owner (bytes "after-" ++ prep.command.name) prep.client (trackHook p q owner (bytes "after-" ++ prep.command.name)).nextId
          (hookParseContext p st prep.client prep.target))
        ((freshContext (trackHook p q owner (bytes "after-" ++ prep.command.name)) {
          current := prep.target
          savedTarget := if p.literalCaller then saveContextTarget st prep.target else none
          noHooks := true
          formats := hookFormats (bytes "after-" ++ prep.command.name) prep.command
          commandLine := (contextAt q prep.parent.context).commandLine }).1, prep.parent.id)
      pure out : Except Bytes QueueData) = .ok out
    have loaded :
        (hookEntries entry).foldlM
          (loadHookEntry p st owner (bytes "after-" ++ prep.command.name) prep.client (trackHook p q owner (bytes "after-" ++ prep.command.name)).nextId
            (hookParseContext p st prep.client prep.target))
          ((freshContext (trackHook p q owner (bytes "after-" ++ prep.command.name)) {
            current := prep.target
            savedTarget := if p.literalCaller then saveContextTarget st prep.target else none
            noHooks := true
            formats := hookFormats (bytes "after-" ++ prep.command.name) prep.command
            commandLine := (contextAt q prep.parent.context).commandLine }).1,
            prep.parent.id) = .ok (out, last) := evaluated
    rw [loaded]
    rfl
  have different : (Disposition.normal == .error) = false := rfl
  have hFireHook : fireCommandHook p st q prep (bytes "after-" ++ prep.command.name) (some prep.target) prep.client = .ok out := by
    unfold fireCommandHook
    rw [hInsert]
    simp only [Bind.bind, Except.bind]
    split
    · rfl
    · exact notifyEventWaiters_empty p st out _ hOutWaiters
  have hPutNe : ∀ (xs : List (Nat × Context)) (k k' : Nat) (v : Context), k ≠ k' →
      get (put xs k v) k' = get xs k' := by
    intro xs k k' v hne
    induction xs with
    | nil => simp [get, put, hne]
    | cons pair rest ih =>
      obtain ⟨a, b⟩ := pair
      by_cases ha : a = k
      · subst ha; simp [get, put, hne]
      · by_cases ha' : a = k'
        · subst ha'; simp [get, put, ha]
        · simpa [get, put, ha, ha'] using ih
  have hCtrlEq : prep.parent.context ≠ q.nextId →
      (contextAt out prep.parent.context).control = (contextAt q prep.parent.context).control := by
    intro hNe
    simp only [contextAt, contexts, trackedId, trackedContexts]
    rw [hPutNe q.contexts q.nextId prep.parent.context _ (Ne.symm hNe)]
  refine ⟨?_, ⟨added, starts, ?_⟩, ?_, sameOut.trans (by simpa [freshContext] using trackedOutput),
    sameNum.trans (by simpa [freshContext] using trackedNumber),
    sameCap.trans (by simpa [freshContext] using trackedCapture), hCtrlEq⟩
  · simp [applyHooks, different, flag, valid, hFireHook]
  · simpa [starts] using ordered
  · simp [contextAt, contexts, trackedId, trackedContexts, get_put_same]

theorem runText_inserts_hook_before_tail (p : Params) (q : QState) (text : Bytes) (submitted : QState)
    (submission : submitted = textInput p q (some 0) text)
    (c : Client) (item : Item) (cmd : Command) (prep : Prepared) (step : Step)
    (data : QueueData) (tail : List Item)
    (owner : Options.Node) (entry : Options.Entry) (out : QueueData) (loadedItems : List Item)
    (ready : ReadyCommand p submitted (some 0) item cmd prep)
    (scheduler : action p submitted.queue (startScan submitted.state) = .fire (some 0) item [some 0])
    (fuel : p.fuel = n + 1)
    (choice : plan p submitted.state (begun p submitted item) prep = .ok .delegate)
    (noDone : takeCommandDone p (begun p submitted item) (some 0) = (begun p submitted item, none))
    (exec : delegated p submitted.state (begun p submitted item) prep
      (invocationFor p submitted.state (begun p submitted item) item) = some (step, data))
    (same : DelegateSame (begun p submitted item) data)
    (success : step.status = .ok) (events : step.events = [])
    (noSplitWait : splitWaitPane submitted.state prep step = none)
    (noWaiters : submitted.queue.eventWaiters = [])
    (noLifecycle : p.literalCaller = true →
      !eventHooksSuppressed p (recordStep data submitted.state prep step) prep.parent = true →
      ∀ ev ∈ delegatedEventsList p submitted.state (recordStep data submitted.state prep step) prep step,
        Hooks.registered p.given.catalog (ev.snapshot.getD step.state) ev.name = false)
    (flag : (p.metadata cmd.name).afterHook = true)
    (valid : Find.validState (toFind p.given step.state) prep.target = true)
    (configured : hookOption step.state prep.target (bytes "after-" ++ prep.command.name) = some (owner, entry))
    (queue : submitted.queue.queues = [(some 0, item :: tail)])
    (ctxFresh : prep.parent.context ≠ submitted.queue.nextId)
    (outStep : ClientOutputStep 0 submitted prep c) :
    let recData := recordStep data submitted.state prep step
    let recorded := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
    let name := bytes "after-" ++ prep.command.name
    let (first, ctx) := freshContext (trackHook p recorded owner name)
      { current := prep.target
        savedTarget := if p.literalCaller then saveContextTarget step.state prep.target else none
        noHooks := true
        formats := hookFormats name prep.command
        commandLine := (contextAt recorded prep.parent.context).commandLine }
    (contextAt recorded prep.parent.context).noHooks = false →
    LoadsHooks p step.state owner name (some 0) prep.client ctx (hookParseContext p step.state prep.client prep.target)
        tail (hookEntries entry) first [prep.parent] prep.parent.id out loadedItems →
    ∃ next scan added, runText p q (some 0) text = drain p n next scan ∧
      scan.keys = [some 0] ∧ next.state = step.state ∧
      loadedItems = prep.parent :: added ∧
      next.queue.queues = [(some 0, added ++ tail)] ∧
      next.queue.output = submitted.queue.output ++
        stepOutputFor p 0 (submitted.queue.number + 1) c.control
          (endGuardControl p submitted.state step.state submitted.queue (some 0))
          (contextAt submitted.queue prep.parent.context).control step ∧
      (contextAt next.queue ctx).noHooks = true ∧
      (∀ inner event target client, inner.parent.context = ctx →
        insertHook p next.state next.queue inner event target client = .ok next.queue ∧
        fireCommandHook p next.state next.queue inner event target client = .ok next.queue) := by
  dsimp only
  intro enabled loads
  let recData := recordStep data submitted.state prep step
  let recorded := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
  have hRecWork : WorkStill submitted.queue recData :=
    ((begun_work p submitted item).trans same.toWorkStill).trans (record_work data submitted.state prep step)
  have hEvWork : WorkStill recData recorded := by dsimp only [recorded]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hRecWaiters : recData.eventWaiters = [] := hRecWork.eventWaiters.trans noWaiters
  have hRecordedWaiters : recorded.eventWaiters = [] := hEvWork.eventWaiters.trans hRecWaiters
  have markedQueue : recorded.queues = [(some 0, prep.parent :: tail)] := by
    rw [(hRecWork.trans hEvWork).queues, ready.parent, queue]
  have hRecNextId : recorded.nextId = submitted.queue.nextId := by
    have replyId (d : QueueData) (cl : Option Nat) (line : Except (Option Bytes) Bytes) :
        (reply d cl line).nextId = d.nextId := by
      cases cl <;> by_cases cap : d.capture <;> simp [reply, cap]
      all_goals split <;> rfl
    have printId (d : QueueData) (line : Bytes) :
        (print submitted.state d prep.client line).nextId = d.nextId := by
      unfold print; split <;> simp [emit, replyId]
    have foldId (lines : List Bytes) (d : QueueData) :
        (lines.foldl (fun acc line => print submitted.state acc prep.client line) d).nextId = d.nextId := by
      induction lines generalizing d with
      | nil => rfl
      | cons l ls ih => rw [List.foldl_cons, ih, printId]
    have errId (d : QueueData) (msg : Bytes) :
        (error submitted.state d prep.client (some prep.command) msg).nextId = d.nextId := by
      unfold error; dsimp only; split <;> (try dsimp only) <;> split <;> simp [emit, setRetval, replyId]
    have hwc : (writeCurrent data prep.parent.context step.current
        (step.current.bind (saveContextTarget step.state))).nextId = data.nextId := by
      cases step.current <;> rfl
    have hRecN : recData.nextId = data.nextId := by
      unfold recData recordStep
      cases step.error with
      | none => simp only [Option.elim]; split <;> simp [replyId, foldId, hwc]
      | some msg => simp only [Option.elim, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rw [errId, foldId, hwc]
    have hEvN : recorded.nextId = recData.nextId := by dsimp only [recorded]; split <;> rfl
    exact hEvN.trans (hRecN.trans (same.nextId.trans (begun_nextId p submitted item)))
  obtain ⟨installed, ⟨added, loaded, inOrder⟩, suppressed, hOutEq, hNumEq, hCapEq, hOutCtrl⟩ :=
    automatic_hook_loaded p step.state recorded prep (p.metadata cmd.name) (some 0) tail
      owner entry out loadedItems flag valid hRecordedWaiters enabled configured markedQueue loads
  let guarded := guard p step.state out prep.parent.client "end" (contextAt recorded prep.parent.context).control
  let baseQ : QueueData := setItems guarded (some 0) (added ++ tail)
  let finalQ : QueueData :=
    if !p.literalCaller then baseQ
    else
      let fin := if baseQ.capture && (clientAt step.state prep.parent.client).isNone then
        guard p submitted.state baseQ prep.parent.client "end" (contextAt baseQ prep.parent.context).control
      else baseQ
      flushNotices fin
  let next : QState := ⟨step.state, finalQ⟩
  have guardedQueue : guarded.queues = [(some 0, prep.parent :: added ++ tail)] :=
    (guard_work _ _ _ _ _ _).queues.trans inOrder
  have baseQueues : baseQ.queues = [(some 0, added ++ tail)] := by
    simp [baseQ, setItems, put, guardedQueue]
  have hFinalWork : WorkStill baseQ finalQ := by
    dsimp only [finalQ]
    split
    · exact WorkStill.refl _
    · apply (WorkStill.trans _ (flushNotices_work _))
      split
      · exact guard_work _ _ _ _ _ _
      · exact WorkStill.refl _
  have nextQueues : next.queue.queues = [(some 0, added ++ tail)] :=
    hFinalWork.queues.trans baseQueues
  have endGuard : (Disposition.normal == .error) = false := rfl
  have finished : finish p step.state recorded (some 0) prep (p.metadata cmd.name) .normal = .ok baseQ := by
    simp [finish, installed, endGuard, bind, Except.bind, pure, Except.pure,
      baseQ, guarded, items_of_only guardedQueue]
  have hDel := delegatedEvents_silent p submitted.state recData prep step hRecWaiters noLifecycle
  have fired : fireItem p submitted.state submitted.queue (some 0) item = .ok next := by
    rw [ready.fires choice]
    simp only [enact, runDelegated, noDone, exec, Option.elim_none, finishDelegated, success, events, noSplitWait, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, registerPaneWait_none,
      List.filter_nil, ite_self, List.foldlM_nil, Bind.bind, Except.bind, Pure.pure, Except.pure]
    dsimp only [recData] at hDel
    rw [hDel]
    dsimp only
    dsimp only [recorded, recData] at finished
    rw [finished]
    simp only [endGuard, Bool.false_eq_true, ↓reduceIte]
    cases hLit : p.literalCaller <;> simp [next, finalQ, hLit, flushNotices]
  have hBegunOut : (begun p submitted item).output = submitted.queue.output ++
      if c.control then
        [Output.mk (some 0) .control (guardLine p (submitted.queue.number + 1) "begin" (contextAt submitted.queue prep.parent.context).control)]
      else [] := by
    unfold begun
    have hItCl : item.client = some 0 := ready.parent ▸ outStep.parentClient
    rw [hItCl, guard_output, ready.parent]
    simp [outStep.client, numbered, contextAt]
  have hRecOut : recData.output = (begun p submitted item).output ++ bodyOutputFor 0 c.control step := by
    rw [← same.output]
    exact record_output_for data submitted.state prep step 0 c outStep.recipient outStep.client outStep.visible
  have hRecordedOut : recorded.output = recData.output := by dsimp only [recorded]; split <;> rfl
  have hRecordedNum : recorded.number = submitted.queue.number + 1 := by
    have hRN : recData.number = submitted.queue.number + 1 :=
      (record_number _ _ _ _).trans (same.number.trans (begun_number p submitted item))
    dsimp only [recorded]; split <;> exact hRN
  have hRecordedCap : recorded.capture = submitted.queue.capture := by
    have hRC : recData.capture = submitted.queue.capture :=
      (record_capture _ _ _ _).trans (same.capture.trans (begun_capture p submitted item))
    dsimp only [recorded]; split <;> exact hRC
  have hRecordedCtrl : (contextAt recorded prep.parent.context).control = (contextAt submitted.queue prep.parent.context).control := by
    have hRC : (contextAt recData prep.parent.context).control = (contextAt submitted.queue prep.parent.context).control := by
      rw [record_control, contextAt, same.contexts, begun_contexts]; rfl
    dsimp only [recorded]; split <;> exact hRC
  have hBaseOut : baseQ.output = recorded.output ++
      if (clientAt step.state (some 0)).any (·.control) then
        [Output.mk (some 0) .control (guardLine p (submitted.queue.number + 1) "end" (contextAt submitted.queue prep.parent.context).control)]
      else [] := by
    dsimp only [baseQ, setItems, guarded]
    rw [outStep.parentClient, guard_output, hOutEq, hNumEq, hRecordedNum, hRecordedCtrl]
  have hBaseNum : baseQ.number = submitted.queue.number + 1 := by
    dsimp only [baseQ, setItems, guarded]
    rw [guard_number, hNumEq, hRecordedNum]
  have hBaseCap : baseQ.capture = submitted.queue.capture := by
    dsimp only [baseQ, setItems, guarded]
    rw [guard_capture, hCapEq, hRecordedCap]
  have hBaseCtrl : (contextAt baseQ prep.parent.context).control = (contextAt submitted.queue prep.parent.context).control := by
    dsimp only [baseQ, setItems, guarded]
    rw [contextAt, guard_contexts]
    exact (hOutCtrl (hRecNextId.symm ▸ ctxFresh)).trans hRecordedCtrl
  have hNextOut : next.queue.output = submitted.queue.output ++
      stepOutputFor p 0 (submitted.queue.number + 1) c.control
        (endGuardControl p submitted.state step.state submitted.queue (some 0))
        (contextAt submitted.queue prep.parent.context).control step := by
    have hNotErr : (step.status == .error) = false := by simp [success]
    have hComb : recorded.output = submitted.queue.output ++
        (if c.control then [Output.mk (some 0) .control (guardLine p (submitted.queue.number + 1) "begin" (contextAt submitted.queue prep.parent.context).control)] else []) ++
        bodyOutputFor 0 c.control step := by
      rw [hRecordedOut, hRecOut, hBegunOut]
    dsimp only [next, finalQ]
    cases hLit : p.literalCaller with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [hBaseOut, hComb]
      simp [stepOutputFor, endGuardControl, hLit, hNotErr, List.append_assoc]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [flushNotices_output, outStep.parentClient]
      by_cases hDead : (baseQ.capture && (clientAt step.state (some 0)).isNone) = true
      · simp only [hDead, ↓reduceIte]
        have hNone : (clientAt step.state (some 0)).isNone = true := (Bool.and_eq_true _ _).mp hDead |>.2
        have hCap : submitted.queue.capture = true := by rw [← hBaseCap]; exact (Bool.and_eq_true _ _).mp hDead |>.1
        have hNoAfter : (clientAt step.state (some 0)).any (·.control) = false := by
          cases hC : clientAt step.state (some 0) <;> simp_all
        rw [guard_output, hBaseOut, hComb, hBaseNum, hBaseCtrl]
        simp [stepOutputFor, endGuardControl, hLit, hCap, hNone, hNoAfter, outStep.client, hNotErr, List.append_assoc]
      · simp only [hDead, Bool.false_eq_true, ↓reduceIte]
        have hNotDead : (submitted.queue.capture && (clientAt step.state (some 0)).isNone) = false := by
          rw [← hBaseCap]
          cases h : baseQ.capture && (clientAt step.state (some 0)).isNone <;> simp_all
        rw [hBaseOut, hComb]
        simp [stepOutputFor, endGuardControl, hLit, hNotDead, hNotErr, List.append_assoc]
  have hFinalCtx : next.queue.contexts = out.contexts := by
    have hBaseCtx : baseQ.contexts = out.contexts := by
      dsimp only [baseQ, setItems, guarded]; exact guard_contexts _ _ _ _ _ _
    dsimp only [next, finalQ]
    split
    · exact hBaseCtx
    · rw [flushNotices_contexts]
      split
      · rw [guard_contexts]; exact hBaseCtx
      · exact hBaseCtx
  have trackedId : (trackHook p recorded owner (bytes "after-" ++ prep.command.name)).nextId = recorded.nextId := by
    unfold trackHook; split <;> rfl
  let scan : Scan := ⟨[some 0], (startScan submitted.state).progressed ||
    (item.phase == .fresh && !((itemAt next.queue item.id).any (·.phase == .waiting)))⟩
  refine ⟨next, scan, added, ?_, rfl, rfl, loaded, nextQueues, hNextOut, ?_⟩
  · change run p (textInput p q (some 0) text) = _
    rw [← submission]
    unfold run
    rw [fuel, drain_fires _ _ _ next _ _ _ _ scheduler fired]
  · have noHooks : (contextAt next.queue (trackHook p recorded owner (bytes "after-" ++ prep.command.name)).nextId).noHooks = true := by
      simpa [contextAt, hFinalCtx, trackedId] using suppressed
    refine ⟨noHooks, ?_⟩
    intro inner event target client context
    exact ⟨insertHook_suppressed _ _ _ _ _ _ _ (context.symm ▸ noHooks),
      fireCommandHook_suppressed _ _ _ _ _ _ _ (context.symm ▸ noHooks)⟩

def QueueData.allItems (q : QueueData) : List Item :=
  q.queues.flatMap Prod.snd

def sourceJobFor (key : Option Nat) (job : Job) : Bool :=
  match job.work with
  | .source _ => job.prepared.client == key
  | _ => false

def sourceCallbackFor (key : Option Nat) (item : Item) : Bool :=
  match item.body with
  | .callback (.sourceComplete owner) => owner == key
  | _ => false

def QueueData.openSources (q : QueueData) (key : Option Nat) : Nat :=
  q.jobs.countP (sourceJobFor key) + q.allItems.countP (sourceCallbackFor key)

def QueueData.waitRefs (q : QueueData) : List Nat :=
  q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers) ++
    (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
    q.eventWaiters.map EventWaiter.item

def QueueSafe (p : Params) : Prop :=
  ∀ exec, p.execQueued = some exec →
    ∀ st q prep inv step data, exec st q prep inv = some (step, data) →
      WorkStill q data ∧ data.contexts = q.contexts ∧
        data.nextId = q.nextId ∧ data.cfgFinished = q.cfgFinished

structure QueueData.WellFormed (q : QueueData) (surplus : Option Nat → Nat := fun _ => 0) : Prop where
  distinct : (q.allItems.map Item.id).Nodup
  contexts : ∀ item ∈ q.allItems, ∀ cmd, item.body = .command cmd →
    (get q.contexts item.context).isSome = true
  waiters : ∀ name ch, get q.channels name = some ch →
    ∀ id ∈ ch.waiters ++ ch.lockers, ∃ item, itemAt q id = some item ∧ item.phase = .waiting
  foreground : ∀ job ∈ q.jobs, job.background = false →
    ∃ item, itemAt q job.prepared.parent.id = some item ∧ item.phase = .waiting
  sourceDepth : ∀ key, (get q.sourceDepth key).getD 0 = q.openSources key + surplus key
  events : ∀ waiter ∈ q.eventWaiters, ∃ item, itemAt q waiter.item = some item ∧ item.phase = .waiting
  queueKeys : (q.queues.map Prod.fst).Nodup
  channelKeys : (q.channels.map Prod.fst).Nodup
  idBound : ∀ item ∈ q.allItems, item.id < q.nextId
  jobIds : (q.jobs.map Job.id).Nodup
  jobBound : ∀ job ∈ q.jobs, job.id < q.nextId
  jobContexts : ∀ job ∈ q.jobs, job.background = false →
    (get q.contexts job.prepared.parent.context).isSome = true
  tailFresh : ∀ entry ∈ q.queues, ∀ item ∈ entry.2.drop 1, item.phase = .fresh
  nonFreshCommand : ∀ item ∈ q.allItems, item.phase ≠ .fresh → ∃ cmd, item.body = .command cmd
  uniqueWaits : q.waitRefs.Nodup
  sourceJobs : ∀ job ∈ q.jobs, ∀ batch, job.work = .source batch →
    job.background = false ∧
    ∃ entry ∈ q.queues, (∃ item ∈ entry.2, item.id = job.prepared.parent.id) ∧
      (∃ item ∈ entry.2, item.id = batch.tail)

theorem get_put_some [BEq α] [LawfulBEq α] (entries : List (α × β)) (key key' : α)
    (value : β) (known : (get entries key').isSome = true) :
    (get (put entries key value) key').isSome = true := by
  by_cases same : key = key'
  · subst key'
    simp [get_put_same]
  · induction entries with
    | nil => simp [get] at known
    | cons pair rest ih =>
      obtain ⟨old, before⟩ := pair
      by_cases found : old = key
      · subst old
        simpa [get, put, same] using known
      · by_cases keep : old = key'
        · subst old
          simp [get, put, found]
        · have left : (get rest key').isSome = true := by
            simpa [get, keep] using known
          simpa [get, put, keep, found] using ih left

theorem emptyHookStep_contexts_some (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (id : Nat)
    (known : (get q.contexts id).isSome = true) :
    (get (emptyHookStep p st q prep name target).contexts id).isSome = true := by
  unfold emptyHookStep
  dsimp only
  split
  · exact known
  · split
    · exact known
    · unfold freshContext trackHook
      split
      · exact get_put_some q.contexts q.nextId id _ known
      · exact get_put_some q.contexts q.nextId id _ known

theorem emptyHookEffect_contexts_some (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (metadata : Metadata) (result : Disposition) (id : Nat)
    (known : (get q.contexts id).isSome = true) :
    (get (emptyHookEffect p st q prep metadata result).contexts id).isSome = true := by
  unfold emptyHookEffect
  dsimp only
  split
  · exact emptyHookStep_contexts_some _ _ _ _ _ _ id known
  · split
    · exact emptyHookStep_contexts_some _ _ _ _ _ _ id known
    · exact known

theorem ordinaryNext_context (p : Params) (q : QState) (key : Option Nat)
    (prep : Prepared) (step : Step) (id : Nat)
    (data : QueueData) (same : DelegateSame (begun p q prep.parent) data)
    (known : (get q.queue.contexts id).isSome = true) :
    (get (ordinaryNext p q key prep step data).queue.contexts id).isSome = true := by
  have hDataCtx : data.contexts = q.queue.contexts := same.contexts.trans (begun_contexts p q prep.parent)
  let recData := recordStep data q.state prep step
  have hRecSome : (get recData.contexts id).isSome = true := by
    rw [record_contexts]
    cases step.current with
    | none => simpa [writeCurrent, hDataCtx] using known
    | some _ => simpa [writeCurrent, hDataCtx] using get_put_some q.queue.contexts prep.parent.context id _ known
  let ev := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
  have hEvSome : (get ev.contexts id).isSome = true := by dsimp only [ev]; split <;> exact hRecSome
  let hooked := emptyHookEffect p step.state ev prep (p.metadata prep.command.name) (completedAs step)
  have hHookSome : (get hooked.contexts id).isSome = true := emptyHookEffect_contexts_some _ _ _ _ _ _ id hEvSome
  let fin := queueAfter p step.state hooked key prep (completedAs step)
  have hFinC : fin.contexts = hooked.contexts := by
    dsimp only [fin, queueAfter]
    cases completedAs step <;> simp [setItems, changePhase, guard_contexts]
  change (get (delegatedQueue p q.state data key prep (p.metadata prep.command.name) step).contexts id).isSome = true
  unfold delegatedQueue
  change (get (if !p.literalCaller then fin else
    flushNotices (if fin.capture && (clientAt step.state prep.parent.client).isNone then
      guard p q.state fin prep.parent.client (if completedAs step == .error then "error" else "end")
        (contextAt fin prep.parent.context).control else fin)).contexts id).isSome = true
  split
  · rw [hFinC]; exact hHookSome
  · rw [flushNotices_contexts]
    split
    · rw [guard_contexts, hFinC]; exact hHookSome
    · rw [hFinC]; exact hHookSome

theorem ordinaryNext_admin (p : Params) (q : QState) (key : Option Nat)
    (prep : Prepared) (step : Step) (item : Item) (tail : List Item)
    (data : QueueData) (same : DelegateSame (begun p q prep.parent) data)
    (atHead : items q.queue key = item :: tail) :
    (ordinaryNext p q key prep step data).queue.channels = q.queue.channels ∧
      (ordinaryNext p q key prep step data).queue.sourceDepth = q.queue.sourceDepth ∧
      (ordinaryNext p q key prep step data).queue.eventWaiters = q.queue.eventWaiters := by
  have hBW := (begun_work p q prep.parent).trans same.toWorkStill
  have hAt : items data key = item :: tail := by simpa [items, hBW.queues] using atHead
  have hW := delegatedQueue_work p q.state data key prep (p.metadata prep.command.name) step item tail hAt
  exact ⟨hW.2.2.1.trans hBW.channels, hW.2.2.2.1.trans hBW.depth, hW.2.2.2.2.trans hBW.eventWaiters⟩

theorem ordinaryNext_nextId_le (p : Params) (q : QState) (key : Option Nat)
    (prep : Prepared) (step : Step)
    (data : QueueData) (same : DelegateSame (begun p q prep.parent) data) :
    q.queue.nextId ≤ (ordinaryNext p q key prep step data).queue.nextId := by
  let recData := recordStep data q.state prep step
  have hRecId : recData.nextId = q.queue.nextId :=
    (record_nextId _ _ _ _).trans (same.nextId.trans (begun_nextId p q prep.parent))
  let ev := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
  have hEvId : ev.nextId = q.queue.nextId := by dsimp only [ev]; split <;> exact hRecId
  let hooked := emptyHookEffect p step.state ev prep (p.metadata prep.command.name) (completedAs step)
  have hHookId : q.queue.nextId ≤ hooked.nextId := hEvId ▸ (emptyHookEffect_fields ..).2.2.2.2.2
  let fin := queueAfter p step.state hooked key prep (completedAs step)
  have hFinId : fin.nextId = hooked.nextId := by
    dsimp only [fin, queueAfter]
    cases completedAs step <;> simp [setItems, changePhase, guard_nextId]
  change q.queue.nextId ≤ (delegatedQueue p q.state data key prep (p.metadata prep.command.name) step).nextId
  unfold delegatedQueue
  change q.queue.nextId ≤ (if !p.literalCaller then fin else
    flushNotices (if fin.capture && (clientAt step.state prep.parent.client).isNone then
      guard p q.state fin prep.parent.client (if completedAs step == .error then "error" else "end")
        (contextAt fin prep.parent.context).control else fin)).nextId
  split
  · rw [hFinId]; exact hHookId
  · rw [flushNotices_nextId]
    split
    · rw [guard_nextId, hFinId]; exact hHookId
    · rw [hFinId]; exact hHookId

theorem advance_ordinary_wellFormed (p : Params) (q : QState) (key : Option Nat)
    (item : Item) (tail : List Item) (rest : List (Option Nat)) (scan : Scan)
    (cmd : Command) (prep : Prepared) (step : Step) (data : QueueData)
    (initial : q.queue.WellFormed) (queue : q.queue.queues = [(key, item :: tail)])
    (quiet : q.queue.channels = []) (jobs : q.queue.jobs = [])
    (commands : ∀ x ∈ item :: tail, ∃ c, x.body = .command c)
    (ordinary : OrdinaryStep p q key item cmd prep step data) :
    ∃ next after, advance p q (.fire key item rest) scan = .ok (next, after) ∧
      next.queue.WellFormed := by
  let next := ordinaryNext p q key prep step data
  have same' : DelegateSame (begun p q prep.parent) data := by
    simpa [ordinary.parent] using ordinary.same
  let after : Scan := ⟨rest, scan.progressed ||
    (item.phase == .fresh && !((itemAt next.queue item.id).any (·.phase == .waiting)))⟩
  refine ⟨next, after, ?_, ?_⟩
  · simp [advance, ordinary.fires, next, after]
  have work := ordinaryNext_work p q key prep step item tail data same' queue
  obtain ⟨sameChannels, sameDepth, sameEvents⟩ := ordinaryNext_admin p q key prep step item tail data same'
    (by simp [items_of_only queue])
  have before : q.queue.allItems = item :: tail := by simp [QueueData.allItems, queue]
  have pending : next.queue.allItems = remainingAfter step prep.command tail := by
    change (ordinaryNext p q key prep step data).queue.allItems = _
    unfold QueueData.allItems
    rw [work.1]
    simp
  have remaining : (remainingAfter step prep.command tail).Sublist (item :: tail) := by
    have sub : (remainingAfter step prep.command tail).Sublist tail := by
      unfold remainingAfter
      split
      · unfold prune
        split
        · exact List.Sublist.refl _
        · exact List.filter_sublist
      · exact List.Sublist.refl _
    exact sub.cons _
  have noCallback (owner : Option Nat) (items : List Item)
      (commands : ∀ x ∈ items, ∃ c, x.body = .command c) :
      items.countP (sourceCallbackFor owner) = 0 := by
    induction items with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨c, h⟩ := commands x (by simp)
      simp [sourceCallbackFor, h, ih (fun x hx => commands x (by simp [hx]))]
  have nextIdLe : q.queue.nextId ≤ next.queue.nextId := ordinaryNext_nextId_le p q key prep step data same'
  have tailSub : (remainingAfter step prep.command tail).Sublist tail := by
    unfold remainingAfter
    split
    · unfold prune
      split
      · exact List.Sublist.refl _
      · exact List.filter_sublist
    · exact List.Sublist.refl _
  have nonePending : next.queue.jobs = [] := work.2.trans jobs
  have noChannels : next.queue.channels = [] := sameChannels.trans quiet
  have noEvents : next.queue.eventWaiters = [] := sameEvents.trans ordinary.noWaiters
  constructor
  · rw [pending]
    exact (remaining.map Item.id).nodup (before ▸ initial.distinct)
  · intro x member c body
    rw [pending] at member
    apply ordinaryNext_context p q key prep step x.context data same'
    exact initial.contexts x (before.symm ▸ remaining.subset member) c body
  · intro name ch present
    rw [noChannels] at present
    simp [get] at present
  · intro job member
    rw [nonePending] at member
    simp at member
  · intro owner
    have was : q.queue.openSources owner = 0 := by
      simp [QueueData.openSources, jobs, before, noCallback owner _ commands]
    have now : next.queue.openSources owner = 0 := by
      unfold QueueData.openSources
      rw [nonePending, pending,
        noCallback owner _ (fun x hx => commands x (remaining.subset hx))]
      rfl
    rw [sameDepth, initial.sourceDepth, was, now]
  · intro waiter present
    rw [noEvents] at present
    simp at present
  · rw [work.1]
    simp
  · rw [noChannels]
    simp
  · intro x member
    rw [pending] at member
    exact Nat.lt_of_lt_of_le (initial.idBound x (before.symm ▸ remaining.subset member)) nextIdLe
  · rw [nonePending]
    simp
  · intro job member
    rw [nonePending] at member
    simp at member
  · intro job member
    rw [nonePending] at member
    simp at member
  · intro entry member x hx
    rw [work.1] at member
    simp only [List.mem_singleton] at member
    subst entry
    have hIn : x ∈ remainingAfter step prep.command tail := List.mem_of_mem_drop hx
    exact initial.tailFresh (key, item :: tail) (by simp [queue]) x (by simpa using tailSub.subset hIn)
  · intro x member _
    rw [pending] at member
    exact commands x (remaining.subset member)
  · unfold QueueData.waitRefs
    rw [noChannels, nonePending, noEvents]
    simp
  · intro job member
    rw [nonePending] at member
    simp at member

theorem run_after_clientLost (p : Params) (q : QState) (id : Nat) (name : Bytes) (waiter : Item)
    (gone : q.state.clients = []) (queue : q.queue.queues = [(some id, [waiter])])
    (jobs : q.queue.jobs = []) (client : waiter.client = some id)
    (channel : q.queue.channels = [(name, { waiters := [waiter.id] })])
    (events : q.queue.eventWaiters = []) :
    let cleaned := clientLost q.queue id
    run p ⟨q.state, cleaned⟩ = .blocked ⟨q.state, cleaned⟩ ∧
      cleaned.queues = [(some id, [{ waiter with phase := .continued }])] ∧
      cleaned.wakeOrder = q.queue.wakeOrder ++ [waiter.id] ∧
      cleaned.channels = [] := by
  let cleaned := clientLost q.queue id
  have found : itemAt q.queue waiter.id = some waiter := by simp [itemAt, queue]
  have prior : clientLostEvents q.queue id = q.queue := by
    unfold clientLostEvents
    rw [events]
    change { q.queue with eventWaiters := [], wakeOrder := q.queue.wakeOrder ++ [] } = q.queue
    rw [List.append_nil, ← events]
  have belongs : waiterBelongs q.queue id waiter.id = true := by
    simp [waiterBelongs, found, client]
  have cleanup : cleaned = continueItems (setChannel q.queue name none) [waiter.id] := by
    unfold cleaned clientLost
    rw [prior]
    simp [clientLostChannels, Channel.dropClient, channel, belongs, emptyChannel, setChannel]
  have keys : cleaned.queues = [(some id, [{ waiter with phase := .continued }])] := by
    rw [cleanup]
    simp [continueItems, setChannel, changePhase, queue]
  have nonePending : cleaned.jobs = [] := by
    rw [cleanup]
    simpa [continueItems, setChannel, changePhase] using jobs
  refine ⟨run_waiter_client_gone p ⟨q.state, cleaned⟩ id _ [] gone keys nonePending,
    keys, ?_, ?_⟩
  · change cleaned.wakeOrder = _
    rw [cleanup]
    rfl
  · change cleaned.channels = _
    rw [cleanup]
    simp [continueItems, changePhase, setChannel, channel]

theorem run_source_completion (p : Params) (q : QState) (c : Client) (item : Item) (owner : Option Nat)
    (clients : q.state.clients = [c]) (queue : q.queue.queues = [(some 0, [item])])
    (jobs : q.queue.jobs = []) (fresh : item.phase = .fresh)
    (alive : (item.client.isSome && (clientAt q.state item.client).isNone) = false)
    (callback : item.body = .callback (.sourceComplete owner)) (fuel : p.fuel = n + 2) :
    ∃ next, run p q = .done next ∧
      (get next.queue.sourceDepth owner).getD 0 =
        (get q.queue.sourceDepth owner).getD 0 - 1 := by
  let printCause := fun (data : QueueData) cause =>
    if (clientAt q.state item.client).any (·.control) then
      controlLine data item.client (bytes "%config-error " ++ cause)
    else print q.state data item.client cause
  let printed := q.queue.causes.foldl printCause (numbered q.queue)
  have prints (causes : List Bytes) (data : QueueData) :
      WorkStill data (causes.foldl printCause data) := by
    induction causes generalizing data with
    | nil => exact WorkStill.refl _
    | cons cause more ih =>
      have same : WorkStill data (printCause data cause) := by
        unfold printCause
        split
        · cases item.client with
          | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          | some id =>
            simp only [controlLine]
            split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · apply print_work
      exact same.trans (ih _)
  have work : WorkStill q.queue printed :=
    (show WorkStill q.queue (numbered q.queue) from ⟨rfl, rfl, rfl, rfl, rfl⟩).trans (prints _ _)
  let cleared : QueueData := { printed with
    causes := []
    sourceDepth := put printed.sourceDepth owner ((get printed.sourceDepth owner).getD 0 - 1) }
  have sameQueue : cleared.queues = [(some 0, [item])] := work.queues.trans queue
  have old : items cleared (some 0) = [item] := by simp [items_of_only sameQueue]
  let next : QState := ⟨q.state, setItems cleared (some 0) []⟩
  have _ := alive
  have fires : fireItem p q.state q.queue (some 0) item = .ok next := by
    simp only [fireItem, fresh, callback]
    change (runCallback p q.state (numbered q.queue) item (.sourceComplete owner)).map _ = .ok next
    have completes : runCallback p q.state (numbered q.queue) item (.sourceComplete owner) =
        .ok cleared := rfl
    simp [completes, Except.map, old, next]
  obtain ⟨scan, _, ran⟩ := run_first p q next (n + 1) item [] c clients queue (by simp [fresh]) fuel fires
  have empty : next.queue.queues = [(some 0, [])] := by simp [next, setItems, sameQueue, put]
  have noJobs : next.queue.jobs = [] := work.jobs.trans jobs
  refine ⟨next, ran.trans (drain_idle p n next scan (some 0) empty noJobs), ?_⟩
  change (get (put printed.sourceDepth owner ((get printed.sourceDepth owner).getD 0 - 1)) owner).getD 0 = _
  simp [get_put_same, work.depth]

namespace Cases

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def given : Given where
  find := ⟨(· == ·), Find.position, Find.neighbor⟩
  convert := ⟨fun _ => none, fun _ => [], fun _ => none, fun _ => [],
    fun _ => true, (· == ·), fun _ => true, id, fun _ => .ok⟩
  catalog := ⟨#[], []⟩
  expand := fun _ _ _ => some
  defaultCommand := []
  paneTty := fun _ => []
  panePid := fun _ => 0

def client (name : String) (session : Option Nat := none) : Client :=
  { name := bytes name, control := false, session }

def target (pane : Nat) : Find.FindState :=
  { session := some 0, window := some 0, link := some ⟨0, 0⟩, pane := some pane }

def state : State :=
  let layout : Tmuxspec.Layout :=
    ⟨.node .lr 80 24 [.pane 0 39 24, .pane 1 40 24], 2, none, none, none, {}⟩
  { (initial given ⟨[], none⟩) with
    clients := [client "X", client "Y", client "Z", client "T" (some 0)]
    sessions := [{ id := 0, name := bytes "s", links := [⟨0, 0⟩], current := 0, cwd := bytes "/" }]
    windows := [({ id := 0, name := bytes "w", layout := layout, focus := Tmuxspec.Focus.init layout, panes := [⟨0, [], [], [], [], 0, 0, false, false⟩, ⟨1, [], [], [], [], 0, 0, false, false⟩] } : Window)]
    nextPane := 2, nextSession := 1, nextWindow := 1 }

def testExec (st : State) (inv : Invocation) (argv : List Bytes) : Option Step :=
  let name := argv.head?.getD []
  let st := { st with clock := st.clock + 1 }
  if name == bytes "display-message" then
    let msg := argv.getLast?.getD []
    let line := if msg == bytes "show" then
        bytes (toString (inv.current.pane.getD 0))
      else msg
    some { state := st, lines := [line] }
  else if name == bytes "kill-pane" || name == bytes "last-pane" then
    let message := if name == bytes "kill-pane" then "-f only valid with -a" else "no last pane"
    some { state := st, status := .error, error := some (bytes message) }
  else if name == bytes "split-window" || name == bytes "new-window" then
    some { state := st, current := if argv.contains (bytes "-d") then none else some (target 1) }
  else if name == bytes "list-panes" then
    some { state := st, lines := [bytes "panes"] }
  else if name == bytes "swap-pane" || name == bytes "detach-client" then
    some { state := st }
  else none

mutual
  def buildCommands (ctx : Parse.Ctx) (env : Parse.Env) :
      Nat → Nat → Option Parse.Build.Group → List Parse.RawCommand →
        Parse.Build.Result (List Parse.Cmd × Nat)
    | 0, _, _, _ => .error (⟨0, bytes "fixture builder exhausted"⟩, env)
    | _ + 1, next, group, [] => .ok ([], if group.isSome then next + 1 else next)
    | fuel + 1, next, previous, (line, args) :: rest => do
      let (group, next) :=
        match previous with
        | none => (Parse.Build.Group.mk line next, next + 1)
        | some group =>
          if ctx.flags.oneGroup || group.line == line then (group, next)
          else (Parse.Build.Group.mk line (next + 1), next + 2)
      let (values, next) ← buildArgs ctx env fuel next args
      let cmd ← (Parse.parseCmd Parse.table line group.id values).mapError fun message =>
        (Parse.Build.atLine ctx line message, env)
      let (rest, next) ← buildCommands ctx env fuel (next + 1) (some group) rest
      return (cmd :: rest, next)

  def buildArgs (ctx : Parse.Ctx) (env : Parse.Env) :
      Nat → Nat → List Parse.RawArg → Parse.Build.Result (List Parse.Value × Nat)
    | 0, _, _ => .error (⟨0, bytes "fixture builder exhausted"⟩, env)
    | _ + 1, next, [] => .ok ([], next)
    | fuel + 1, next, arg :: rest => do
      let (value, next) ← match arg with
        | .text text => .ok (.text text, next)
        | .block commands =>
          (buildCommands ctx env fuel (next + 1) none commands).map
            (fun (commands, next) => (Parse.Value.block commands, next))
      let (rest, next) ← buildArgs ctx env fuel next rest
      return (value :: rest, next)
end

def fixtureBuilder : Builder := fun ctx env group commands =>
  (buildCommands ctx env 32 group none commands).map fun (cmds, next) =>
    (cmds, ⟨env, ctx.firstLine, next⟩)

def params : Params where
  exec := testExec
  build := fixtureBuilder
  fuel := 40
  given := given
  cwd := fun _ _ => some (bytes "/work")
  shell := fun cmd =>
    if cmd == bytes "true" then some (0, [])
    else if cmd == bytes "false" then some (1, [bytes "ignored"])
    else if cmd == bytes "out" then some (7, [bytes "one", bytes "two"])
    else none
  shellSignal := fun cmd => if cmd == bytes "term" then some (15, []) else none
  file := fun path =>
    if path == bytes "/groups" then some (bytes "display-message -p before; kill-pane -f 1; display-message -p skipped\ndisplay-message -p later")
    else if path == bytes "/broken" then some (bytes "split-window -E\nno-such-tmux-subcommand")
    else if path == bytes "/current" then some (bytes "split-window -E; display-message -p show")
    else if path == bytes "/parse" then some (bytes "X=changed\nsplit-window -E")
    else if path == bytes "/nested" then some (bytes "source-file /nested")
    else none

def initialQ : QState := ⟨state, {}⟩

def go (text : String) (q : QState := initialQ) (id : Nat := 0) : Result :=
  runText params q (some id) (bytes text)

def queueOf : Result → QueueData
  | .done q | .blocked q => q.queue
  | _ => {}

def isBlocked : Result → Bool
  | .blocked _ => true
  | _ => false

def isOutside : Result → Bool
  | .outside _ => true
  | _ => false

def isExhausted : Result → Bool
  | .exhausted => true
  | _ => false

def view (result : Result) : List Bytes := (queueOf result).output.map (·.line)

def clock : Result → Nat
  | .done q | .blocked q => q.state.clock
  | _ => 0

def status (r : Result) (id : Nat := 0) : Nat := (get (queueOf r).retval id).getD 0

def thenRun (result : Result) (client : Option Nat) (text : String) : Result :=
  match result with
  | .done q | .blocked q => runText params q client (bytes text)
  | other => other

def named (result : Result) (name : String := "n") : Option Channel :=
  get (queueOf result).channels (bytes name)

def seed (text : String) (current : Find.FindState := target 0) : QState :=
  submit params initialQ (some 0) (bytes text) { current }

def withHooks (hooks : List (String × String)) : QState :=
  let options := hooks.foldl (fun w (name, value) =>
    Options.options_replace w .globalSession ⟨bytes name, .array [(.index 0, .command (bytes value))]⟩)
    state.options
  ⟨{ state with options }, {}⟩

example : view (go "display-message -p before; kill-pane -f 1; display-message -p after") =
    ["before", "-f only valid with -a"].map bytes := by decide +kernel

example : clock (go "display-message -p before; kill-pane -f 1; display-message -p after") = 2 := by
  decide +kernel

example : view (go "source-file /groups; display-message -p outer") =
    ["before", "-f only valid with -a", "later", "outer"].map bytes := by decide +kernel

example : view (go "display-message -p before; kill-pane -f 1; display-message -p after\ndisplay-message -p later") =
    ["before", "-f only valid with -a"].map bytes := by decide +kernel

example : (view (go "source-file /broken; display-message -p later")).getLast? =
    some (bytes "later") ∧ clock (go "source-file /broken; display-message -p later") = 1 := by
  decide +kernel

def grouped : QState :=
  let first := seed "kill-pane -f 1; display-message -p pruned"
  let key := some 0
  let pending := items first.queue key
  let after := (submit params first key (bytes "display-message -p later; display-message -p last")).queue
  let after := append after key 0 [.callback (.print (bytes "callback"))]
  let other := (items after key).drop 2
  let reordered := pending.take 1 ++ other.drop 2 ++ other.take 1 ++ pending.drop 1 ++ (other.drop 1).take 1
  { first with queue := setItems after key reordered }

example : view (run params grouped) = ["-f only valid with -a", "callback", "later", "last"].map bytes := by
  decide +kernel

example : view (go "split-window -E; display-message -p show") = [bytes "1"] := by decide +kernel

example : view (go "split-window -dE; display-message -p show") = [bytes "0"] := by decide +kernel

example : view (thenRun (go "split-window -E") (some 0) "display-message -p show") =
    [bytes "0"] := by decide +kernel

example : view (go "new-window; split-window -E; display-message -p show") = [bytes "1"] := by
  decide +kernel

def swapFixture : Params :=
  { params with metadata := fun name =>
      if name == bytes "swap-pane" then {} else pinnedMetadata name }

example : view (run swapFixture (seed "swap-pane; display-message -p show" (target 1))) =
    [bytes "1"] := by decide +kernel

example : view (go "detach-client -t T; display-message -p later") = [bytes "later"] := by decide +kernel

example : view (go "if-shell -Fb 01 { display-message -p then } { display-message -p else }; display-message -p outer") =
    ["else", "outer"].map bytes := by decide +kernel

example : view (go "if-shell -F '' { display-message -p then }; display-message -p outer") =
    [bytes "outer"] := by decide +kernel

example : view (go "if-shell -F 1 { kill-pane -f 1; display-message -p branch-tail }; display-message -p outer") =
    ["-f only valid with -a", "outer"].map bytes := by decide +kernel

example : view (go "if-shell -F 1 no-such-tmux-subcommand; display-message -p outer") =
    [bytes "unknown command: no-such-tmux-subcommand"] := by decide +kernel

example : view (go "if-shell true no-such-tmux-subcommand; display-message -p outer") =
    ["unknown command: no-such-tmux-subcommand", "outer"].map bytes := by decide +kernel

example : view (go "if-shell false { display-message -p then } { display-message -p else }; display-message -p outer") =
    ["else", "outer"].map bytes := by decide +kernel

example : view (go "if-shell -F 1 { split-window -E }; display-message -p show") =
    [bytes "1"] := by decide +kernel

example : view (go "run-shell -C { split-window -E }; display-message -p show") =
    [bytes "1"] := by decide +kernel

example : view (go "run-shell -bC { display-message -p inner }; display-message -p outer" initialQ 3) =
    ["outer", "inner"].map bytes := by decide +kernel

example : view (go "run-shell term; display-message -p later") =
    ["'term' terminated by signal 15", "later"].map bytes ∧
    status (go "run-shell term; display-message -p later") = 143 := by decide +kernel

example : view (go "run-shell out; display-message -p later") =
    ["one", "two", "'out' returned 7", "later"].map bytes := by decide +kernel

example : status (go "source-file /groups; run-shell true") = 0 := by decide +kernel

example : view (go "source-file -nv /parse; display-message -p outer") =
    ["/parse:2: split-window -E", "outer"].map bytes := by decide +kernel

example : Parse.Env.get (queueOf (go "source-file -nv /parse")).env (bytes "X") = none := by
  decide +kernel

example : view (go "source-file -q /missing; display-message -p outer") = [bytes "outer"] := by
  decide +kernel

example : isOutside (go "source-file -q /mis*; display-message -p outer") = true := by decide +kernel

example : status (go "source-file /broken; display-message -p outer") = 1 := by decide +kernel

example : view (run params (seed "source-file /current; display-message -p show")) =
    ["1", "0"].map bytes := by decide +kernel

def nearDepthLimit : QState :=
  { initialQ with queue := { sourceDepth := [(some 0, 49)] } }

example : (view (go "source-file /nested" nearDepthLimit)).getLast? = some (bytes "too many nested files") ∧
    get (queueOf (go "source-file /nested" nearDepthLimit)).sourceDepth (some 0) = some 49 := by
  decide +kernel

example : isOutside (go "confirm-before { display-message -p accepted }" initialQ 3) = true := by
  decide +kernel

example : isOutside (go "command-prompt 'display-message -p %1'" initialQ 3) = true := by decide +kernel

example : isBlocked (go "wait-for n; wait-for -S n") = true := by decide +kernel

example : isBlocked (thenRun (go "wait-for -S n") (some 1) "wait-for n") = false := by decide +kernel

example : isBlocked (thenRun (thenRun (go "wait-for -S n") (some 1) "wait-for n") (some 2)
    "wait-for n") = true := by decide +kernel

example : isBlocked (go "wait-for -S n; wait-for -S n; wait-for n") = true := by decide +kernel

def ordinaryWaiters : Result :=
  thenRun (go "wait-for n; display-message -p X") (some 1) "wait-for n; display-message -p Y"

example : view (thenRun ordinaryWaiters (some 2) "wait-for -S n") = ["X", "Y"].map bytes := by
  decide +kernel

example : named (thenRun ordinaryWaiters (some 2) "wait-for -S n") = some {} := by decide +kernel

def lockers : Result :=
  thenRun (thenRun (go "wait-for -L n") (some 1) "wait-for -L n; display-message -p Y") (some 2)
    "wait-for -L n; display-message -p Z"

example : view (thenRun (thenRun lockers (some 0) "wait-for -U n") (some 0) "wait-for -U n") =
    ["Y", "Z"].map bytes := by decide +kernel

example : (named (thenRun lockers (some 0) "wait-for -U n")).any (·.locked) = true := by
  decide +kernel

example : named (go "wait-for -L n; wait-for -S n; wait-for n; wait-for n; wait-for -U n") = none := by
  decide +kernel

def mixed : Result :=
  thenRun (thenRun (go "wait-for -L n") (some 1) "wait-for n; display-message -p Y") (some 2)
    "wait-for -L n; display-message -p Z"

example : view (thenRun mixed (some 0) "wait-for -S n") = [bytes "Y"] ∧
    isBlocked (thenRun mixed (some 0) "wait-for -S n") = true := by decide +kernel

example : view (thenRun mixed (some 0) "wait-for -w Z n; wait-for -l n") = ["Y", "Z"].map bytes := by
  decide +kernel

example : let r := thenRun (go "wait-for -L n") (some 1) "wait-for n; display-message -p Y"
    let unlocked := thenRun r (some 0) "wait-for -U n"
    isBlocked unlocked = true ∧ view (thenRun unlocked (some 0) "wait-for -S n") =
      [bytes "Y"] := by decide +kernel

example : view (go "wait-for -U n; display-message -p after") = [bytes "channel n not locked"] := by
  decide +kernel

example : named (go "wait-for -S -L -U n") = some { woken := true } := by decide +kernel

example : let q : QState := ⟨{ state with clients := [] }, {}⟩
    let r := runText params q none (bytes "wait-for -L n")
    view r = [bytes "message: not able to lock"] ∧
      named (thenRun r none "wait-for -S n") = some { woken := true } := by decide +kernel

def lockSurvivesDisconnect : Bool :=
  match go "wait-for -L n" with
  | .done q => isBlocked (go "wait-for -L n" { q with queue := clientLost q.queue 0 } 1)
  | _ => false

example : lockSurvivesDisconnect = true := by decide +kernel

example : view (go "last-pane; display-message -p pruned"
    (withHooks [("command-error", "display-message -p hook")])) =
    ["no last pane", "hook"].map bytes := by decide +kernel

example : view (go "list-panes; display-message -p outer"
    (withHooks [("after-list-panes", "kill-pane -f 1; display-message -p branch-tail"),
      ("command-error", "display-message -p error-hook")])) =
    ["panes", "-f only valid with -a", "outer"].map bytes := by decide +kernel

example : view (go "list-panes; display-message -p outer"
    (withHooks [("after-list-panes", "list-panes; display-message -p hook")])) =
    ["panes", "panes", "hook", "outer"].map bytes := by decide +kernel

example : view (thenRun (go "wait-for n; display-message -p resumed") (some 1)
    "wait-for -w X n") = [bytes "resumed"] := by decide +kernel

example : (queueOf (thenRun ordinaryWaiters (some 2) "wait-for -S n")).wakeOrder =
    ((named ordinaryWaiters).getD {}).waiters := by decide +kernel

def controlFixture : QState :=
  let x := { client "X" with control := true }
  ⟨{ state with clients := x :: state.clients.drop 1 }, {}⟩

example : view (go "display-message -p line" controlFixture) =
    ["%begin 0 1 1", "line", "%end 0 1 1"].map bytes := by decide +kernel

example : view (go "no-such-tmux-subcommand" controlFixture) =
    ["%begin 0 1 1", "parse error: unknown command: no-such-tmux-subcommand",
      "%error 0 1 1"].map bytes := by decide +kernel

def auditedControl : QState :=
  let c := { client "A" (some 0) with control := true }
  ⟨{ state with clients := c :: state.clients.drop 1 }, { capture := true, caller := some 0 }⟩

def auditFile (path : Bytes) : Option Bytes :=
  if path == bytes "/bad" then some (bytes "bogus\n")
  else if path == bytes "/conditional" then
    some (bytes "%if \"#{==:1,2}\"\ndisplay-message -p yes\n%else\ndisplay-message -p no\n%endif\n")
  else none

def auditExec (st : State) (inv : Invocation) (argv : List Bytes) : Option Step :=
  if argv.head? == some (bytes "list-sessions") then some { state := st, lines := [bytes "s"] }
  else testExec st inv argv

def auditedParams : Params :=
  { params with
    literalCaller := true
    time := fun _ => 1800000000
    file := auditFile
    exec := auditExec }

def controlNotes (r : Result) : List Bytes :=
  (queueOf r).notices.map Prod.snd

def parseErrorNotes (name : String) : List Bytes :=
  controlNotes (runText auditedParams auditedControl (some 0) (bytes name))

example : parseErrorNotes "bogus" =
    ["%begin 1800000000 1 1", "parse error: unknown command: bogus",
      "%error 1800000000 1 1"].map bytes := by decide +kernel

example : parseErrorNotes "no-such-command" =
    ["%begin 1800000000 1 1", "parse error: unknown command: no-such-command",
      "%error 1800000000 1 1"].map bytes := by decide +kernel

example : controlNotes (runText auditedParams auditedControl (some 0) (bytes "source-file -n /bad")) =
    ["%begin 1800000000 1 1", "%end 1800000000 1 1",
      "%config-error /bad:1: unknown command: bogus"].map bytes := by decide +kernel

def auditedCLI : QState :=
  { initialQ with queue := { capture := true } }

def auditReplies (r : Result) : List (Option Nat × Bool × Option Bytes) :=
  (queueOf r).replies.map fun
    | (owner, .ok line) => (owner, true, some line)
    | (owner, .error message) => (owner, false, message)

def badSourceReplies (argv : List String) : List (Option Nat × Bool × Option Bytes) :=
  auditReplies (runArgv auditedParams auditedCLI none (argv.map bytes))

example : badSourceReplies ["source-file", "-n", "/bad"] =
    [(none, true, some (bytes "/bad:1: unknown command: bogus")), (none, false, some [])] ∧
    badSourceReplies ["source-file", "/bad"] =
    [(none, true, some (bytes "/bad:1: unknown command: bogus")), (none, false, some [])] := by
  decide +kernel

def auditCommandFormat (formats : List (Bytes × Bytes)) (text : Bytes) : Option Bytes :=
  if text == bytes "display-message -p X#{command}X" then do
    let name ← get formats (bytes "command")
    some (bytes "display-message -p X" ++ name ++ bytes "X")
  else some text

def commandFormatParams : Params :=
  { auditedParams with expand := fun _ _ _ _ _ => auditCommandFormat }

example : auditReplies (runText commandFormatParams auditedControl (some 0)
    (bytes "run-shell -C 'display-message -p X#{command}X'")) =
    [(some 0, true, some (bytes "Xrun-shellX"))] ∧
    auditReplies (runArgv commandFormatParams auditedCLI none
      (["run-shell", "-C", "display-message -p X#{command}X"].map bytes)) =
    [(none, true, some (bytes "Xrun-shellX"))] := by decide +kernel

def continuedGuards : List Bytes := Id.run do
  let words := ["ls", "-F", "#{session_name}"].map bytes
  let line := bytes "ls -F '#{session_name}'"
  let .done first := runText auditedParams auditedControl (some 0) line | return []
  let .done middle := runArgv auditedParams { first with queue := { first.queue with caller := none } }
      none words | return []
  return controlNotes (runText auditedParams { middle with queue := { middle.queue with caller := some 0 } }
    (some 0) line)

example : continuedGuards =
    ["%begin 1800000000 1 1", "%end 1800000000 1 1",
      "%begin 1800000000 4 1", "%end 1800000000 4 1"].map bytes := by decide +kernel

def auditDetach (st : State) (data : QueueData) (prep : Prepared) (_ : Invocation) :
    Option (Step × QueueData) :=
  let ids := (items data none).map Item.id
  if ids == [prep.parent.id] then
    some ({ state := { st with clients := [] } }, data)
  else none

example :
    let p := { auditedParams with execQueued := some auditDetach }
    let result := runArgv p auditedControl none (["detach-client", "-t", "A"].map bytes)
    (match result with
      | .done q => q.state.clients.isEmpty && q.queue.number == 2
      | _ => false) = true := by decide +kernel

def detachedHookExec (st : State) (inv : Invocation) (argv : List Bytes) : Option Step :=
  if argv.head? == some (bytes "new-window") then do
    let session ← st.sessions.head?
    let window ← st.windows.head?
    let id := st.nextWindow
    let session := { session with links := session.links ++ [⟨1, id⟩] }
    let layout : Tmuxspec.Layout :=
      ⟨.pane st.nextPane 80 24, st.nextPane + 1, none, none, none, {}⟩
    let pane : Pane := ⟨st.nextPane, [], [], [], [], 0, 0, false, false⟩
    let window := { window with id, layout, focus := Tmuxspec.Focus.init layout, panes := [pane], tiledZOrder := none, tiledOrderValid := by simp }
    let spawned := { st with
      nextWindow := id + 1
      nextPane := st.nextPane + 1
      sessions := session :: st.sessions.drop 1
      windows := st.windows ++ [window] }
    some { state := spawned, events := [bytes "after-new-window"] }
  else if argv.getLast? == some (bytes "#{window_id}") then
    some { state := st, lines := [bytes s!"@{inv.current.window.getD 0}"] }
  else testExec st inv argv

example : let q := withHooks [("after-new-window", "display -p \"#{window_id}\"")]
    let q := { auditedControl with state := { auditedControl.state with options := q.state.options } }
    auditReplies (runText { auditedParams with exec := detachedHookExec } q (some 0)
      (bytes "neww -d cat -")) = [(some 0, true, some (bytes "@1"))] := by decide +kernel

def conditionalParams : Params :=
  { auditedParams with
    expand := fun _ _ _ _ _ _ => some
    parseFormat := some fun _ _ _ _ formats text =>
      let command := get formats (bytes "command")
      let supported := [none, some (bytes "source-file"), some (bytes "run-shell")].contains command
      if supported && text == bytes "#{==:1,2}" then bytes "0" else text }

example : view (runText conditionalParams initialQ (some 0) (bytes "source-file /conditional")) =
    [bytes "no"] ∧
    view (runText conditionalParams initialQ (some 0) (bytes
      "if-shell -F 1 '%if \"#{==:1,2}\"\ndisplay-message -p yes\n%else\ndisplay-message -p no\n%endif'")) =
    [bytes "no"] ∧
    view (runText conditionalParams initialQ (some 0) (bytes
      "run-shell -C '%if \"#{==:1,2}\"\ndisplay-message -p yes\n%else\ndisplay-message -p no\n%endif'")) =
    [bytes "no"] := by decide +kernel

example : isExhausted (runText { params with fuel := 0 } initialQ (some 0)
    (bytes "display-message -p skipped")) = true := by decide +kernel

def aliasWrite : Bytes := bytes "QUEUE_VALUE=after"

def aliasRead : Bytes := bytes "display-message -p \"$QUEUE_VALUE\""

def aliasContext : Parse.Ctx :=
  { aliases := [(bytes "write-env", aliasWrite), (bytes "read-env", aliasRead)]
    firstLine := 0
    flags := { oneGroup := true } }

def aliasParams : Params :=
  { params with build := buildParsed, parseContext := fun _ _ _ => aliasContext }

def aliasEnv : Parse.Env := Parse.Env.empty.put (bytes "QUEUE_VALUE") (bytes "after")

def rawTextArg : Parse.RawArg → Option Bytes
  | .text text => some text
  | .block _ => none

theorem rawTextArgs {args : List Parse.RawArg} {words : List Bytes}
    (checked : args.map rawTextArg = words.map some) : args = words.map Parse.RawArg.text := by
  induction words generalizing args with
  | nil => simpa using checked
  | cons word rest ih =>
    cases args with
    | nil => simp at checked
    | cons arg args =>
      obtain ⟨head, tail⟩ := List.cons.inj checked
      cases arg with
      | text value => simp [Option.some.inj head, ih tail]
      | block _ => simp [rawTextArg] at head

def rawText (words : List (Nat × List Bytes)) : List Parse.RawCommand :=
  words.map fun (line, args) => (line, args.map Parse.RawArg.text)

theorem rawTextCommands {raw : List Parse.RawCommand} {words : List (Nat × List Bytes)}
    (checked : (raw.map fun (line, args) => (line, args.map rawTextArg)) =
      (words.map fun (line, args) => (line, args.map some))) :
    raw = rawText words := by
  induction words generalizing raw with
  | nil => simpa [rawText] using checked
  | cons word rest ih =>
    cases raw with
    | nil => simp at checked
    | cons head tail =>
      obtain ⟨line, args⟩ := head
      obtain ⟨expected, values⟩ := word
      obtain ⟨sameHead, sameTail⟩ := List.cons.inj checked
      obtain ⟨rfl, sameArgs⟩ := Prod.mk.inj sameHead
      simp [rawText, rawTextArgs sameArgs, ih sameTail]

theorem parsedRawText {parsed : Parse.Parsed} {env : Parse.Env}
    (words : List (Nat × List Bytes))
    (checked : (parsed.commands.map fun (line, args) => (line, args.map rawTextArg)) =
      (words.map fun (line, args) => (line, args.map some)) ∧
      parsed.env = env ∧ parsed.error = none) :
    parsed = ⟨rawText words, env, none⟩ := by
  obtain ⟨raw, actual, error⟩ := parsed
  obtain ⟨commands, rfl, rfl⟩ := checked
  have same : raw = rawText words := rawTextCommands commands
  rw [same]

theorem aliasWriteParsed : Parse.parseText aliasContext Parse.Env.empty aliasWrite =
    ⟨[], aliasEnv, none⟩ :=
  parsedRawText [] (by decide +kernel)

theorem aliasReadParsed : Parse.parseText aliasContext aliasEnv aliasRead =
    ⟨[(0, [.text (bytes "display-message"), .text (bytes "-p"), .text (bytes "after")])],
      aliasEnv, none⟩ :=
  parsedRawText [(0, ["display-message", "-p", "after"].map bytes)] (by decide +kernel)

def aliasSuccess : Bytes := bytes "write-env; read-env"

def aliasFailure : Bytes := bytes "write-env; read-env; no-such-tmux-subcommand"

def aliasSuccessWords : List (Nat × List Bytes) :=
  [(0, [bytes "write-env"]), (0, [bytes "read-env"])]

def aliasFailureWords : List (Nat × List Bytes) :=
  aliasSuccessWords ++ [(0, [bytes "no-such-tmux-subcommand"])]

theorem aliasSuccessParsed : Parse.parseText aliasContext Parse.Env.empty (Parse.Lex.cString aliasSuccess) =
    ⟨rawText aliasSuccessWords, Parse.Env.empty, none⟩ :=
  parsedRawText aliasSuccessWords (by decide +kernel)

theorem aliasFailureParsed : Parse.parseText aliasContext Parse.Env.empty (Parse.Lex.cString aliasFailure) =
    ⟨rawText aliasFailureWords, Parse.Env.empty, none⟩ :=
  parsedRawText aliasFailureWords (by decide +kernel)

theorem aliasForWrite : Parse.Build.aliasFor aliasContext (bytes "write-env") = some aliasWrite :=
  by decide +kernel

theorem aliasForRead : Parse.Build.aliasFor aliasContext (bytes "read-env") = some aliasRead :=
  by decide +kernel

theorem aliasForMissing : Parse.Build.aliasFor aliasContext (bytes "no-such-tmux-subcommand") = none :=
  by decide +kernel

def displayAliasCmd (group : Nat) : Parse.Cmd :=
  .mk 17 0 group [(112, ⟨1, false, []⟩)] [.text (bytes "after")]

structure AliasCommandShape where
  entry : Nat
  line : Nat
  group : Nat
  flags : Parse.Args.Flags
  text : Bytes
deriving DecidableEq

def aliasCommandShape : Except Bytes Parse.Cmd → Option AliasCommandShape
  | .ok (.mk entry line group flags [.text text]) => some ⟨entry, line, group, flags, text⟩
  | _ => none

theorem aliasCommandShape_eq {result : Except Bytes Parse.Cmd} {group : Nat}
    (checked : aliasCommandShape result = some ⟨17, 0, group, [(112, ⟨1, false, []⟩)], bytes "after"⟩) :
    result = .ok (displayAliasCmd group) := by
  cases result with
  | error => simp [aliasCommandShape] at checked
  | ok cmd =>
    obtain ⟨entry, line, id, flags, args⟩ := cmd
    cases args with
    | nil => simp [aliasCommandShape] at checked
    | cons arg rest =>
      cases rest <;> cases arg <;> simp_all [aliasCommandShape, displayAliasCmd]

theorem displayAliasBuilt :
    Parse.parseCmd Parse.table 0 4
      [.text (bytes "display-message"), .text (bytes "-p"), .text (bytes "after")] =
      .ok (displayAliasCmd 4) :=
  aliasCommandShape_eq (by decide +kernel)

def aliasError : Bytes := bytes "unknown command: no-such-tmux-subcommand"

theorem missingAliasBuilt :
    Parse.parseCmd Parse.table 0 1 [.text (bytes "no-such-tmux-subcommand")] =
      .error aliasError := by
  have checked : (match Parse.parseCmd Parse.table 0 1 [.text (bytes "no-such-tmux-subcommand")] with
      | .error message => some message
      | .ok _ => none) = some aliasError := by decide +kernel
  generalize Parse.parseCmd Parse.table 0 1 [.text (bytes "no-such-tmux-subcommand")] = result at checked ⊢
  cases result <;> simp_all

theorem aliasBuildSuccess :
    buildParsed aliasContext Parse.Env.empty 1 (rawText aliasSuccessWords) =
      .ok ([displayAliasCmd 1], ⟨aliasEnv, 0, 8⟩) := by
  simp [buildParsed, rawText, aliasSuccessWords, show aliasContext.flags.noAlias = false from rfl,
    Parse.Build.commands, Parse.Build.command, Parse.Build.arguments,
    Parse.Build.allocate, Parse.Build.appendSuffix, Parse.Build.rebaseCommands,
    Parse.Build.rebaseArgs, Parse.Build.aliasLine, Parse.buildOps, aliasWriteParsed,
    aliasReadParsed, aliasForWrite, aliasForRead, displayAliasBuilt, displayAliasCmd,
    Parse.Build.setGroup, bind, Except.bind, pure, Except.pure]

theorem aliasBuildFailure :
    buildParsed aliasContext Parse.Env.empty 1 (rawText aliasFailureWords) =
      .error (⟨0, aliasError⟩, aliasEnv) := by
  simp [buildParsed, rawText, aliasFailureWords, aliasSuccessWords, show aliasContext.flags.noAlias = false from rfl,
    Parse.Build.commands, Parse.Build.command, Parse.Build.arguments,
    Parse.Build.allocate, Parse.Build.appendSuffix, Parse.Build.rebaseCommands,
    Parse.Build.rebaseArgs, Parse.Build.aliasLine, Parse.buildOps, aliasWriteParsed,
    aliasReadParsed, aliasForWrite, aliasForRead, aliasForMissing, displayAliasBuilt,
    missingAliasBuilt, Parse.Build.atLine, show aliasContext.file = none from rfl, bind, Except.bind, pure, Except.pure]

example :
    let result := runText aliasParams initialQ (some 0) aliasSuccess
    view result = [bytes "after"] ∧ (queueOf result).env = aliasEnv := by
  have parsed : parseText aliasContext Parse.Env.empty 1 false aliasSuccess buildParsed =
      ⟨.ok [commandOf none false (displayAliasCmd 1)], aliasEnv, 8, []⟩ := by
    simp [parseText, show aliasContext.flags.oneGroup = true from rfl,
      aliasSuccessParsed, aliasBuildSuccess, show aliasContext.file = none from rfl]
  simp only [runText, submit, parseInto]
  simp only [show aliasParams.build = buildParsed from rfl,
    show ∀ st inv t, aliasParams.parseContext st inv t = aliasContext from fun _ _ _ => rfl]
  rw [show parseText
    { aliasContext with
      file := none
      firstLine := 0
      flags := { aliasContext.flags with oneGroup := true } }
    initialQ.queue.env initialQ.queue.nextGroup false aliasSuccess buildParsed = _ from parsed]
  decide +kernel

example :
    let result := runText aliasParams initialQ (some 0) aliasFailure
    view result = [aliasError] ∧ (queueOf result).env = aliasEnv ∧ clock result = 0 := by
  have parsed : parseText aliasContext Parse.Env.empty 1 false aliasFailure buildParsed =
      ⟨.error aliasError, aliasEnv, 1, []⟩ := by
    simp [parseText, show aliasContext.flags.oneGroup = true from rfl, aliasFailureParsed, aliasBuildFailure]
  simp only [runText, submit, parseInto]
  simp only [show aliasParams.build = buildParsed from rfl,
    show ∀ st inv t, aliasParams.parseContext st inv t = aliasContext from fun _ _ _ => rfl]
  rw [show parseText
    { aliasContext with
      file := none
      firstLine := 0
      flags := { aliasContext.flags with oneGroup := true } }
    initialQ.queue.env initialQ.queue.nextGroup false aliasFailure buildParsed = _ from parsed]
  decide +kernel

def solo : QState := ⟨{ state with clients := [client "X"] }, {}⟩

def framedParams : Params :=
  { params with
    metadata := fun _ => {}
    execQueued := some fun st data prep inv =>
      (testExec st inv prep.command.argv).map fun step =>
        let step := if prep.command.name == bytes "split-window" then
          { step with lines := [bytes "split"] }
          else step
        (step, data) }

theorem framedPreserves : PreservesAll framedParams (fun _ => True) :=
  ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩

example :
    clock (run framedParams (textInput framedParams solo (some 0) (bytes "display-message -p x"))) = 1 ∧
    view (runText framedParams solo (some 0) (bytes "display-message -p x")) = [bytes "x"] ∧
    view (runArgv framedParams solo (some 0) (["display-message", "-p", "x"].map bytes)) = [bytes "x"] := by
  decide +kernel

example :
    let result := runText framedParams solo (some 0) (bytes "kill-pane -f 1")
    (queueOf result).output = [⟨some 0, .stderr, bytes "-f only valid with -a"⟩] ∧
      clock result = 1 := by decide +kernel

example :
    let result := runText framedParams solo (some 0)
      (bytes "split-window -E; display-message -p show")
    view result = ["split", "1"].map bytes ∧ clock result = 2 := by decide +kernel

example :
    let first := textInput framedParams solo (some 0)
      (bytes "kill-pane -f 1; display-message -p skipped")
    let result := runText framedParams first (some 0) (bytes "display-message -p later")
    view result = ["-f only valid with -a", "later"].map bytes ∧ clock result = 2 := by decide +kernel

def multiHook : QState :=
  let name := bytes "after-list-panes"
  let hooks : Options.Value := .array
    [(.index 0, .command (bytes "list-panes; display-message -p first; display-message -p second"))]
  { solo with state := { solo.state with
    options := Options.options_replace solo.state.options .globalSession ⟨name, hooks⟩ } }

example :
    let result := go "list-panes; display-message -p tail" multiHook
    view result = ["panes", "panes", "first", "second", "tail"].map bytes ∧
      clock result = 5 := by decide +kernel

example :
    view (go "if-shell -F 1 { display-message -p yes } { display-message -p no }; display-message -p tail"
      solo) = ["yes", "tail"].map bytes := by decide +kernel

example :
    view (go "if-shell -F 01 { display-message -p yes } { display-message -p no }" solo) =
      [bytes "no"] := by decide +kernel

def reverseWaiters : Result :=
  thenRun (go "wait-for n" initialQ 1) (some 0) "wait-for n"

example :
    let waiters := ((named reverseWaiters).getD {}).waiters
    waiters.length = 2 ∧
      (queueOf (thenRun reverseWaiters (some 2) "wait-for -S n")).wakeOrder = waiters := by decide +kernel

example :
    let pending := ((named lockers).getD {}).lockers
    let released := thenRun lockers (some 0) "wait-for -U n"
    pending.length = 2 ∧ (queueOf released).wakeOrder = pending.take 1 ∧
      (named released).any (·.locked) = true ∧ ((named released).getD {}).lockers = pending.drop 1 := by
  decide +kernel

def withoutWaiterClient : Result :=
  match go "wait-for n" solo with
  | .blocked q => run params { q with state := { q.state with clients := [] } }
  | other => other

example : isBlocked withoutWaiterClient = true ∧
    (((named withoutWaiterClient).getD {}).waiters.length = 1) ∧
    (queueOf withoutWaiterClient).wakeOrder = [] := by decide +kernel

def oneAdvance (p : Params) (q : QState) : QueueData :=
  let scan := startScan q.state
  match advance p q (action p q.queue scan) scan with
  | .ok (after, _) => after.queue
  | .error _ => {}

def plainFrame : QState := textInput framedParams solo (some 0) (bytes "display-message -p x")

example :
    (plainFrame.queue.allItems.map Item.id).Nodup ∧
    plainFrame.queue.allItems.length = 1 ∧
    (plainFrame.queue.allItems.all fun item => (get plainFrame.queue.contexts item.context).isSome) = true ∧
    (oneAdvance framedParams plainFrame).allItems.isEmpty = true := by decide +kernel

def duplicateExec (st : State) (q : QueueData) (prep : Prepared) (_ : Invocation) :
    Option (Step × QueueData) :=
  let data := setItems q (some 0) [prep.parent, prep.parent, prep.parent]
  some ({ state := st }, data)

def duplicates : Params := { framedParams with execQueued := some duplicateExec }

example : ¬ ((oneAdvance duplicates plainFrame).allItems.map Item.id).Nodup := by decide +kernel

example :
    let startup : QState := { solo with queue := { cfgFinished := false } }
    let result := go "source-file /current" startup
    isBlocked result = false ∧
      (get (queueOf result).sourceDepth (some 0)).getD 0 = 1 ∧
      (queueOf result).openSources (some 0) = 0 := by decide +kernel

def hookedWithoutTarget : QState :=
  { multiHook with state := { multiHook.state with sessions := [], windows := [] } }

example :
    view (runText { params with metadata := fun _ => { afterHook := true } }
      hookedWithoutTarget (some 0) (bytes "list-panes")) = [bytes "panes"] := by decide +kernel

example :
    (match go "wait-for n" solo with
    | .blocked q =>
      let cleaned := clientLost q.queue 0
      let result := run params ⟨{ q.state with clients := [] }, cleaned⟩
      isBlocked result && ((queueOf result).channels.isEmpty && !(queueOf result).wakeOrder.isEmpty)
    | _ => false) = true := by decide +kernel

example :
    let result := go "source-file /current" solo
    (get (queueOf result).sourceDepth (some 0)).getD 0 = 0 ∧
      (queueOf result).openSources (some 0) = 0 ∧ clock result = 2 := by decide +kernel

theorem case_wait_for_two_followups :
    let waiting := thenRun
      (go "wait-for n; display-message -p Y1; display-message -p Y2" initialQ 1)
      (some 0) "wait-for n; display-message -p X1; display-message -p X2"
    let released := thenRun waiting (some 2) "wait-for -S n"
    (items (queueOf waiting) (some 0)).length = 3 ∧
      (items (queueOf waiting) (some 1)).length = 3 ∧
      (match released with | .done _ => true | _ => false) = true ∧
      view released = ["X1", "X2", "Y1", "Y2"].map bytes := by
  decide +kernel

end Cases
end Tmuxspec.Server.Queue
