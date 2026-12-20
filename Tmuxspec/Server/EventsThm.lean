import Tmuxspec.Server.EventsExamples
import Tmuxspec.Server.EventsVisitThm

namespace Tmuxspec.Server.Events

open Parse (bytes)
open Sessions (flag has)

theorem queueNotifications (lines : List Bytes) (q : ControlLines) (h : q.depth ≠ 0) :
    lines.foldl writeNotification q =
      { q with deferred := q.deferred ++ lines } := by
  induction lines generalizing q with
  | nil => simp
  | cons line rest ih =>
    have depth : (writeNotification q line).depth = q.depth := by
      simp [writeNotification, h]
    rw [List.foldl_cons, ih _ (by simpa [depth] using h)]
    cases q
    simp_all [writeNotification, List.append_assoc]

theorem framed_guarded (guard : Guard) (step : Step) (notifications : List Bytes) :
    framed guard step notifications =
      [encodeGuard guard .begin] ++ commandLines step ++
        [encodeGuard guard (if step.status == .error then .error else .end)] ++ notifications := by
  let printed : ControlLines := ⟨1, [], [encodeGuard guard .begin] ++ commandLines step⟩
  change (writeGuard (notifications.foldl writeNotification printed) guard (guardClose step)).ready = _
  rw [queueNotifications notifications printed (by simp [printed])]
  cases h : step.status <;> simp [printed, writeGuard, guardClose, h, List.append_assoc]

theorem metadata_silent (client : Nat) (json : Bool)
    (events : List Occurrence)
    (h : ∀ observation ∈ events,
      (∃ name cmd target, observation.2 = .afterCommand name cmd target) ∨
      (∃ cmd target, observation.2 = .commandError cmd target)) :
    notificationsFor events client json = [] := by
  induction events with
  | nil => rfl
  | cons first rest ih =>
    have restEmpty := ih (fun event mem => h event (by simp [mem]))
    obtain ⟨snapshot, event⟩ := first
    have muted : renderWith snapshot client json event = none := by
      rcases h (snapshot, event) (by simp) with ⟨name, cmd, target, he⟩ | ⟨cmd, target, he⟩ <;>
        change event = _ at he <;> subst event <;>
        cases hr : recipient snapshot client <;> simp [renderWith, renderEligible, hr]
    unfold notificationsFor at restEmpty ⊢
    rw [List.filterMap_cons]
    dsimp only
    rw [muted]
    exact restEmpty

theorem closingEvents_metadata (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (fired : List Occurrence) (event : Occurrence)
    (mem : event ∈ closingEvents g st inv cmd step fired) :
    (∃ name cmd target, event.2 = .afterCommand name cmd target) ∨
      (∃ cmd target, event.2 = .commandError cmd target) := by
  unfold closingEvents at mem
  split at mem
  · simp only [List.mem_singleton] at mem
    subst event
    exact Or.inr ⟨_, _, rfl⟩
  · obtain ⟨name, _, h⟩ := List.mem_filterMap.mp mem
    unfold afterOccurrence at h
    split at h
    · cases ht : commandAfterTarget g st inv cmd step fired name with
      | none => simp [ht] at h
      | some target =>
        simp [ht] at h
        subst event
        exact Or.inl ⟨_, _, _, rfl⟩
    · simp at h

theorem eventsOf_snapshot {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {events : List Occurrence} (trace : eventsOf g st inv cmd step = some events) :
    ∃ prefixEvents, lifecycleEvents g st inv cmd step = some prefixEvents ∧
      events = prefixEvents ++ closingEvents g st inv cmd step prefixEvents := by
  unfold eventsOf at trace
  split at trace
  · contradiction
  · split at trace
    · contradiction
    · cases hp : lifecycleEvents g st inv cmd step with
      | none => rw [hp] at trace; contradiction
      | some prefixEvents =>
        rw [hp] at trace
        change (if (prefixEvents ++ closingEvents g st inv cmd step prefixEvents).any
            (fun (state, event) => hookMayRun state event) then none
          else some (prefixEvents ++ closingEvents g st inv cmd step prefixEvents)) = some events at trace
        split at trace
        · contradiction
        · exact ⟨prefixEvents, rfl, (Option.some.inj trace).symm⟩

theorem transcript_guarded {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {time : Int} {control next : Control} {lines : List (Nat × List Bytes)}
    {client : Nat} {output : List Bytes}
    (trace : transcript g st inv cmd step time control = some (next, lines))
    (received : (client, output) ∈ lines) :
    ∃ events, eventsOf g st inv cmd step = some events ∧
      let guard : Guard := ⟨time, control.number + 1, control.fromControlInput⟩
      let notifications := notificationsFor events client (control.newLayouts.contains client)
      output = if inv.client = some client then
        [encodeGuard guard .begin] ++ step.lines ++ step.error.toList ++
          [encodeGuard guard (if step.status = .error then .error else .end)] ++ notifications ++
          (if startupExits step control client then [bytes "%exit"] else [])
        else notifications := by
  cases he : eventsOf g st inv cmd step with
  | none =>
    change (do let events ← eventsOf g st inv cmd step; _) = _ at trace
    rw [he] at trace
    contradiction
  | some events =>
    let guard : Guard := ⟨time, control.number + 1, control.fromControlInput⟩
    unfold transcript at trace
    rw [he] at trace
    have outputLines : lines = (List.range st.clients.length).filterMap
        (transcriptFor st inv step guard control events) := by
      injection trace with hp
      exact (congrArg Prod.snd hp).symm
    rw [outputLines] at received
    obtain ⟨index, _, found⟩ := List.mem_filterMap.mp received
    refine ⟨events, rfl, ?_⟩
    change output = _
    unfold transcriptFor at found
    cases hr : recipient st index with
    | none => rw [hr] at found; contradiction
    | some c =>
      rw [hr] at found
      by_cases hi : inv.client = some index
      · have pairEq : (index, framed guard step (notificationsFor events index
              (control.newLayouts.contains index)) ++
                (if startupExits step control index then [bytes "%exit"] else [])) =
            (client, output) := by
          simpa [hi] using found
        have idEq := congrArg Prod.fst pairEq
        change index = client at idEq
        subst index
        simpa [hi, framed_guarded, commandLines, List.append_assoc] using (congrArg Prod.snd pairEq).symm
      · have pairEq : (index, notificationsFor events index (control.newLayouts.contains index)) =
            (client, output) := by
          simpa [hi] using found
        have idEq := congrArg Prod.fst pairEq
        change index = client at idEq
        subst index
        simpa [hi] using (congrArg Prod.snd pairEq).symm

theorem notifications_only_attached (st : State) (client : Nat) (c : Client)
    (json : Bool) (event : Event) (line : Bytes)
    (hc : recipient st client = some c) (hs : c.session = none)
    (received : renderWith st client json event = some line) :
    ∃ tag ∈ ["%window-pane-changed", "%client-detached", "%session-renamed",
      "%sessions-changed", "%session-window-changed", "%paste-buffer-changed",
      "%paste-buffer-deleted", "%pane-mode-changed"],
      ∃ id : Option Nat, ∃ suffix, line = id.elim (bytes tag) (encodeWithId tag) ++ suffix := by
  have tagField (tag : String) (tail : Bytes) :
      field (bytes tag) tail = (none : Option Nat).elim (bytes tag) (encodeWithId tag) ++ (32 :: tail) := by
    simp [field]
  have tagWindow (tag : String) (window : Nat) (tail : Bytes) :
      field (encodeWithId tag window) tail =
        (some window).elim (bytes tag) (encodeWithId tag) ++ (32 :: tail) := by
    simp [field]
  unfold renderWith at received
  rw [hc] at received
  cases event <;> simp [renderEligible, hs, Option.bind_eq_some_iff] at received
  case windowPaneChanged =>
    obtain ⟨_, _, _, _, eq⟩ := received
    exact ⟨"%window-pane-changed", by decide, some _, _, eq.symm.trans (tagWindow ..)⟩
  case clientDetached =>
    exact ⟨"%client-detached", by decide, none, _, received.symm.trans (tagField ..)⟩
  case sessionRenamed session oldName newName =>
    obtain ⟨host, _, eq⟩ := received
    refine ⟨"%session-renamed", by decide, none, 32 :: sessionId session ++ 32 :: host.name, ?_⟩
    rw [← eq]
    simp [field, List.append_assoc]
  case sessionCreated =>
    subst line
    exact ⟨"%sessions-changed", by decide, none, [], by simp⟩
  case sessionClosed =>
    subst line
    exact ⟨"%sessions-changed", by decide, none, [], by simp⟩
  case sessionWindowChanged session link oldLink =>
    obtain ⟨_, _, current, _, eq⟩ := received
    refine ⟨"%session-window-changed", by decide, none,
      32 :: sessionId session ++ 32 :: bytes ("@" ++ toString current.window), ?_⟩
    rw [← eq]
    simp [field, List.append_assoc]
  case pasteBufferChanged =>
    exact ⟨"%paste-buffer-changed", by decide, none, _, received.symm.trans (tagField ..)⟩
  case pasteBufferDeleted =>
    exact ⟨"%paste-buffer-deleted", by decide, none, _, received.symm.trans (tagField ..)⟩
  case paneModeChanged =>
    exact ⟨"%pane-mode-changed", by decide, none, _, received.symm.trans (tagField ..)⟩

def windowDelivery (event : Event) : Option (String × Nat) :=
  match event with
  | .windowLinked _ link => some ("add", link.window)
  | .windowUnlinked _ link => some ("close", link.window)
  | .windowRenamed window .. => some ("renamed", window)
  | _ => none

theorem no_linked_window_form {st : State} {client : Nat} {c : Client} {s : Session}
    {json : Bool} {event : Event} {tag : String} {window : Nat} {line : Bytes}
    (hc : recipient st client = some c) (hs : c.session.bind (sessionById st) = some s)
    (unlinked : firstLink s window = none) (kind : windowDelivery event = some (tag, window))
    (received : renderWith st client json event = some line) :
    ∃ suffix : Bytes, line = encodeWithId ("%unlinked-window-" ++ tag) window ++ suffix := by
  cases event <;> simp [windowDelivery] at kind
  all_goals
    rcases kind with ⟨rfl, rfl⟩
    simp [renderWith, hc, renderEligible, hs, windowPrefix, unlinked] at received
  · exact ⟨[], by simp [← received]⟩
  · exact ⟨[], by simp [← received]⟩
  · obtain ⟨w, _, eq⟩ := Option.bind_eq_some_iff.mp received
    have same := Option.some.inj eq
    subst line
    exact ⟨32 :: w.name, by simp [field]⟩

theorem layout_wire {st : State} {client window : Nat} {json root : Bool}
    {unassigned : Option Nat} {line : Bytes} :
    renderWith st client json (.windowLayoutChanged window root unassigned) = some line ↔
      root = true ∧ ∃ c s link w,
        recipient st client = some c ∧ c.session.bind (sessionById st) = some s ∧
        firstLink s window = some link ∧ windowById st window = some w ∧
        line = layoutLine st s link w json unassigned := by
  cases root
  · cases hc : recipient st client <;> simp [renderWith, renderEligible, hc]
  · cases hc : recipient st client with
    | none => simp [renderWith, hc]
    | some c =>
      cases hs : c.session.bind (sessionById st) with
      | none => simp [renderWith, hc, renderEligible, hs]
      | some s =>
        cases hl : firstLink s window with
        | none => simp [renderWith, hc, renderEligible, hs, hl]
        | some link =>
          cases hw : windowById st window with
          | none => simp [renderWith, hc, renderEligible, hw]
          | some w => simp [renderWith, hc, renderEligible, hs, hl, hw, eq_comm]

theorem eventsOf_of_lifecycle {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {events : List Occurrence}
    (covered : ∀ reason, step.status ≠ .outside reason)
    (observed : observationSupported g st cmd = true)
    (reconstructed : lifecycleEvents g st inv cmd step = some events)
    (noHooks : (events ++ closingEvents g st inv cmd step events).any
      (fun (state, event) => hookMayRun state event) = false) :
    eventsOf g st inv cmd step = some (events ++ closingEvents g st inv cmd step events) := by
  unfold eventsOf
  split
  · rename_i reason h
    exact False.elim (covered reason h)
  · simp only [observed, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [reconstructed]
    change (if (events ++ closingEvents g st inv cmd step events).any
      (fun (state, event) => hookMayRun state event) then none
      else some (events ++ closingEvents g st inv cmd step events)) = _
    simp [noHooks]

theorem sessionDispatcher {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (known : (Sessions.run g st inv cmd).isSome = true) (step : Step) :
    lifecycleEvents g st inv cmd step = sessionEvents g st inv cmd step := by
  unfold Sessions.run at known
  simp only [Option.isSome_map] at known
  simp [lifecycleEvents, known]

theorem paneDispatcher {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (noSession : Sessions.run g st inv cmd = none) (known : (Panes.run g st inv cmd).isSome = true)
    (step : Step) : lifecycleEvents g st inv cmd step = paneEvents g st inv cmd step := by
  have unknown : (Sessions.command (Sessions.entryName cmd)).isSome = false := by
    unfold Sessions.run at noSession
    cases h : Sessions.command (Sessions.entryName cmd) <;> simp_all
  have entry : Panes.entryName cmd = Sessions.entryName cmd := by cases cmd <;> rfl
  unfold Panes.run at known
  rw [entry] at known
  simp only [Option.isSome_map] at known
  simp [lifecycleEvents, unknown, known]

theorem eventsOf_defined {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {events : List Occurrence}
    (path : (Sessions.run g st inv cmd = some step ∧ sessionEvents g st inv cmd step = some events) ∨
      (Sessions.run g st inv cmd = none ∧ Panes.run g st inv cmd = some step ∧
        paneEvents g st inv cmd step = some events))
    (covered : ∀ reason, step.status ≠ .outside reason)
    (observed : observationSupported g st cmd = true)
    (noHooks : (events ++ closingEvents g st inv cmd step events).any
      (fun (state, event) => hookMayRun state event) = false) :
    eventsOf g st inv cmd step = some (events ++ closingEvents g st inv cmd step events) := by
  apply eventsOf_of_lifecycle covered observed _ noHooks
  rcases path with ⟨run, events⟩ | ⟨noSession, run, events⟩
  · rw [sessionDispatcher (by simp [run])]
    exact events
  · rw [paneDispatcher noSession (by simp [run])]
    exact events

theorem eventsOf_error_defined {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (run : runCommand g st inv cmd = some step) (error : step.status = .error)
    (nonfork : Sessions.isForkError step = false)
    (observed : observationSupported g st cmd = true)
    (noHooks : ∀ snapshot event, hookMayRun snapshot event = false) :
    ∃ events, eventsOf g st inv cmd step = some events := by
  have ready : ∃ prefixEvents, lifecycleEvents g st inv cmd step = some prefixEvents := by
    unfold runCommand at run
    cases hs : Sessions.run g st inv cmd with
    | some result =>
      rw [hs] at run
      rw [sessionDispatcher (by simp [hs])]
      exact ⟨[], by simp [sessionEvents, error, nonfork]⟩
    | none =>
      have hp : Panes.run g st inv cmd = some step := by simpa [hs] using run
      rw [paneDispatcher hs (by simp [hp])]
      simp only [paneEvents, error, beq_self_eq_true, ite_true]
      split
      · cases resizePaneTrace g st inv cmd step <;> simp
      · split
        · cases respawnTrace g st inv cmd step true <;> simp
        · exact ⟨[], rfl⟩
  obtain ⟨prefixEvents, lifecycle⟩ := ready
  refine ⟨_, eventsOf_of_lifecycle (by simp [error]) observed lifecycle ?_⟩
  apply List.any_eq_false.mpr
  rintro ⟨snapshot, event⟩ _
  simp [noHooks snapshot event]

theorem eventsOf_outside_iff (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) :
    eventsOf g st inv cmd step = none ↔
      (∃ reason, step.status = .outside reason) ∨ observationSupported g st cmd = false ∨
      lifecycleEvents g st inv cmd step = none ∨
      ∃ events, lifecycleEvents g st inv cmd step = some events ∧
        (events ++ closingEvents g st inv cmd step events).any
          (fun (state, event) => hookMayRun state event) = true := by
  unfold eventsOf
  split
  · rename_i reason h
    simp [h]
  · rename_i h
    have noh : ¬ ∃ reason, step.status = .outside reason := by
      rintro ⟨reason, hr⟩
      exact h reason hr
    simp only [noh, false_or]
    cases ho : observationSupported g st cmd
    · simp
    · cases he : lifecycleEvents g st inv cmd step
      · simp [Bind.bind]
      · rename_i events
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, Option.some_ne_none, false_or]
        change (if (events ++ closingEvents g st inv cmd step events).any
          (fun (state, event) => hookMayRun state event) then none
          else some (events ++ closingEvents g st inv cmd step events)) = none ↔ _
        simp only [Option.some.injEq]
        split <;> simp_all

def SafeFailures (p : ε → Prop) : Except ε α → Prop
  | .ok _ => True
  | .error e => p e

theorem safeBind {p : ε → Prop} {x : Except ε α} {f : α → Except ε β}
    (hx : SafeFailures p x) (hf : ∀ a, SafeFailures p (f a)) : SafeFailures p (x >>= f) := by
  cases x with
  | ok a => exact hf a
  | error e => exact hx

theorem safeMapError {p : ε' → Prop} (x : Except ε α) (f : ε → ε')
    (h : ∀ e, p (f e)) : SafeFailures p (x.mapError f) := by
  cases x
  · exact h _
  · trivial

def noCreate (e : Find.Resolution.FindError) : Prop := e.message.take 2 ≠ [99, 114]

theorem diagnostic_safe (tag : String) (rest : Bytes) (flags : Find.Flags)
    (current : Find.FindState) (h : (bytes tag).take 2 ≠ [99, 114]) (len : 2 ≤ (bytes tag).length) :
    noCreate (Find.Resolution.diagnostic flags (bytes tag ++ rest) current) := by
  change ((bytes tag ++ rest).take 2) ≠ _
  rwa [List.take_append_of_le_length len]

theorem resolveParts_safe (ev : Find.Resolution.Eval) (parts : Find.Resolution.Parts) :
    SafeFailures noCreate (Find.Resolution.resolveParts ev parts) := by
  by_cases forbidden : (parts.pane.isSome && ev.flags.windowIndex) = true
  · simp only [Find.Resolution.resolveParts, forbidden, ite_true]
    change (bytes "can't specify pane here").take 2 ≠ [99, 114]
    decide +kernel
  · simp only [Find.Resolution.resolveParts, forbidden, Bool.false_eq_true, ite_false]
    repeat (first
      | trivial
      | (intro _; exact diagnostic_safe _ _ _ _ (by decide +kernel) (by decide +kernel))
      | (apply safeMapError)
      | apply safeBind
      | intro _
      | split)

theorem resolveWithCurrent_safe (ev : Find.Resolution.Eval) (ctx : Find.Context)
    (target : Option Bytes) (kind : Find.FindType) :
    SafeFailures noCreate (Find.Resolution.resolveWithCurrent ev ctx target kind) := by
  let text := target.getD []
  have textEq : target.getD [] = text := rfl
  by_cases empty : text.isEmpty = true
  · simp only [Find.Resolution.resolveWithCurrent, textEq, empty, ite_true]
    trivial
  · by_cases active : (text == bytes "@" || text == bytes "{active}" || text == bytes "{current}") = true
    · simp only [Find.Resolution.resolveWithCurrent, Find.Resolution.ascii,
        textEq, empty, active, Bool.false_eq_true, ite_true, ite_false]
      cases (Find.Resolution.clientAt ev.srv ctx.client).bind (·.session)
      · change (bytes "no current client").take 2 ≠ [99, 114]
        decide +kernel
      · trivial
    · by_cases mouse : (text == bytes "=" || text == bytes "{mouse}") = true
      · simp only [Find.Resolution.resolveWithCurrent, Find.Resolution.ascii,
          textEq, empty, active, mouse, Bool.false_eq_true, ite_true, ite_false]
        change (bytes "no mouse target").take 2 ≠ [99, 114]
        decide +kernel
      · by_cases marked : (text == bytes "~" || text == bytes "{marked}") = true
        · simp only [Find.Resolution.resolveWithCurrent, Find.Resolution.ascii,
            textEq, empty, active, mouse, marked, Bool.false_eq_true, ite_true, ite_false]
          by_cases valid : Find.checkMarked ev.srv = true
          · simp only [valid, ite_true]
            trivial
          · simp only [valid]
            change (bytes "no marked target").take 2 ≠ [99, 114]
            decide +kernel
        · simp only [Find.Resolution.resolveWithCurrent, Find.Resolution.ascii,
            textEq, empty, active, mouse, marked, Bool.false_eq_true, ite_false]
          apply resolveParts_safe

theorem findFailure_noCreate {g : Find.Given} {srv : Find.Server} {ctx : Find.Context}
    {target : Option Bytes} {kind : Find.FindType} {flags : Find.Flags}
    {message : Bytes} {reported : Bool} {current : Find.FindState}
    (h : Find.resolve g srv ctx target kind flags = .failed message reported current) :
    message.take 2 ≠ [99, 114] := by
  unfold Find.resolve at h
  split at h
  · injection h with hm
    subst message
    decide +kernel
  · rename_i state _
    split at h
    · cases hr : Find.Resolution.resolveWithCurrent ⟨g, srv, state, flags⟩ ctx target kind with
      | ok result => simp [hr, Find.Resolution.toOutcome] at h
      | error e =>
        have safe := resolveWithCurrent_safe ⟨g, srv, state, flags⟩ ctx target kind
        rw [hr] at safe
        simp only [hr, Find.Resolution.toOutcome, Find.Outcome.failed.injEq] at h
        exact h.1 ▸ safe
    · contradiction

def forkMessage : Bytes := bytes "create window failed: fork failed: Resource temporarily unavailable"

def Nonfork (step : Step) : Prop := step.error ≠ some forkMessage

theorem resolve_nonfork (g : Given) (st : State) (inv : Invocation) (target : Option Bytes) :
    SafeFailures Nonfork (Sessions.resolve g st inv target .session) := by
  unfold Sessions.resolve resolveTarget
  split
  · trivial
  · rename_i message reported current failed
    have diagnostic := findFailure_noCreate failed
    split
    · trivial
    · cases reported
      · simp [SafeFailures, Nonfork, Sessions.failure]
      · intro h
        have same : message = forkMessage := Option.some.inj h
        subst message
        exact diagnostic (by decide +kernel)
  · simp [SafeFailures, Nonfork, Sessions.outside]

theorem sortOrder_nonfork (st : State) (cmd : Parse.Cmd) :
    SafeFailures Nonfork (Sessions.sortOrder st cmd) := by
  unfold Sessions.sortOrder
  split
  · trivial
  · dsimp only
    split
    · trivial
    · change some (bytes "invalid sort order") ≠ some forkMessage
      decide +kernel

theorem resolveSession_nonfork (st : State) (target : Find.FindState) :
    SafeFailures Nonfork (Sessions.resolvedSession st target) := by
  unfold Sessions.resolvedSession Sessions.require
  split <;> simp [SafeFailures, Nonfork, Sessions.outside]

theorem expand_nonfork (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (text : Bytes) : SafeFailures Nonfork (Sessions.expand g st inv target text) := by
  unfold Sessions.expand
  split <;> simp [SafeFailures, Nonfork, Sessions.outside]

theorem safeMap {p : ε → Prop} {x : Except ε α} (hx : SafeFailures p x) (f : α → β) :
    SafeFailures p (x.map f) := by
  cases x
  · exact hx
  · trivial

theorem printRow_nonfork (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (line : Nat) (template : String) :
    SafeFailures Nonfork (Sessions.printRow g st inv cmd target line template) := by
  unfold Sessions.printRow
  apply safeBind
  · unfold Sessions.matchesFilter
    split
    · trivial
    · exact safeMap (expand_nonfork ..) _
  · intro matching
    by_cases unmatched : (!matching) = true
    · simp only [unmatched, ite_true]
      trivial
    · simp only [unmatched]
      exact safeMap (expand_nonfork ..) _

theorem filterMap_safe {f : α → Except ε (Option β)} {p : ε → Prop}
    (safe : ∀ a, SafeFailures p (f a)) (xs : List α) :
    SafeFailures p (xs.filterMapM f) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    rw [List.filterMapM_cons]
    apply safeBind (safe a)
    intro v
    cases v
    · exact ih
    · apply safeBind ih
      intro rest
      trivial

theorem finishBind_nonfork {x : Except Step α} {f : α → Except Step Step}
    (hx : SafeFailures Nonfork x) (hf : ∀ a, Nonfork (Sessions.finish (f a))) :
    Nonfork (Sessions.finish (x >>= f)) := by
  cases x with
  | error e => exact hx
  | ok a => exact hf a

theorem listFormatRows_nonfork (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (scratch : Option Format.LoopKind) (rows : List Find.FindState) (line : Nat → Nat)
    (template : String) {fallback : Unit → Sessions.CommandM (List Bytes)}
    (before : ∀ arg, SafeFailures Nonfork (fallback arg)) :
    SafeFailures Nonfork (Sessions.listFormatRows g st inv cmd scratch rows line template fallback) := by
  unfold Sessions.listFormatRows
  cases g.listFormat with
  | none => exact before ()
  | some render =>
    cases observed : render st inv ⟨scratch, rows, flag cmd 'f', (flag cmd 'F').getD (bytes template), line⟩ <;>
      simp [observed, Except.mapError, SafeFailures, Nonfork, Sessions.outside]

theorem listSessions_nonfork (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Nonfork (Sessions.listSessions g st inv cmd) := by
  unfold Sessions.listSessions
  apply finishBind_nonfork (sortOrder_nonfork st cmd)
  intro order
  apply finishBind_nonfork (listFormatRows_nonfork g st inv cmd _ _ _ _
    (fun _ => filterMap_safe (fun (s, i) => printRow_nonfork g st inv cmd (Sessions.fromCurrent st s) i _) _))
  intro lines
  simp [Nonfork, Sessions.finish, Pure.pure, Except.pure, Sessions.ok]

theorem listWindows_nonfork (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Nonfork (Sessions.listWindows g st inv cmd) := by
  unfold Sessions.listWindows
  apply finishBind_nonfork (resolve_nonfork g st inv _)
  intro target
  apply finishBind_nonfork (sortOrder_nonfork st cmd)
  intro order
  by_cases allSessions : has cmd 'a' = true
  · simp only [allSessions, ite_true]
    apply finishBind_nonfork (x := Except.ok st.sessions) trivial
    intro sessions
    apply finishBind_nonfork (listFormatRows_nonfork g st inv cmd _ _ _ _
      (fun _ => filterMap_safe (fun row : Sessions.WindowRow => printRow_nonfork g st inv cmd
        (Sessions.fromLink st row.session row.link) _ _) _))
    intro lines
    simp [Nonfork, Sessions.finish, Pure.pure, Except.pure, Sessions.ok]
  · simp only [allSessions, Bool.false_eq_true, ite_false]
    apply finishBind_nonfork (safeMap (resolveSession_nonfork st target) _)
    intro sessions
    apply finishBind_nonfork (listFormatRows_nonfork g st inv cmd _ _ _ _
      (fun _ => filterMap_safe (fun row : Sessions.WindowRow => printRow_nonfork g st inv cmd
        (Sessions.fromLink st row.session row.link) _ _) _))
    intro lines
    simp [Nonfork, Sessions.finish, Pure.pure, Except.pure, Sessions.ok]

theorem hasSession_nonfork (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Nonfork (Sessions.hasSession g st inv cmd) := by
  unfold Sessions.hasSession
  apply finishBind_nonfork (resolve_nonfork g st inv _)
  intro target
  simp [Nonfork, Sessions.finish, Pure.pure, Except.pure, Sessions.ok]

theorem checked_nonfork (st : State) (cmd : Parse.Cmd) (raw : Step) (h : Nonfork raw) :
    Nonfork (Sessions.checkedStep st cmd raw) := by
  rw [Sessions.checkedStep_eq]
  have boundary : Nonfork (Sessions.commandBoundary st cmd raw) := by
    unfold Sessions.commandBoundary
    cases raw.status
    · exact h
    · dsimp only
      split <;> exact h
    · simp [Nonfork]
  split
  · exact boundary
  · simp [Nonfork, Sessions.outside]

def ReadsSessions (cmd : Parse.Cmd) : Prop :=
  Sessions.entryName cmd = bytes "has-session" ∨ Sessions.entryName cmd = bytes "list-sessions" ∨
    Sessions.entryName cmd = bytes "list-windows"

def ReadsPanes (cmd : Parse.Cmd) : Prop :=
  Panes.textOf (Sessions.entryName cmd) = "list-panes" ∨
    (Panes.textOf (Sessions.entryName cmd) = "display-message" ∧ has cmd 'p' = true)

theorem session_read_trace {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (read : ReadsSessions cmd) (runner : Sessions.run g st inv cmd = some step) :
    sessionEvents g st inv cmd step = some [] := by
  have nf : Nonfork step := by
    unfold Sessions.run at runner
    rcases read with h | h | h <;> rw [h] at runner
    · have dispatch : Sessions.command (bytes "has-session") = some Sessions.hasSession := by
        with_unfolding_all rfl
      simp only [dispatch, Option.map_some, Option.some.injEq] at runner
      subst step
      exact checked_nonfork st cmd _ (hasSession_nonfork g st inv cmd)
    · have dispatch : Sessions.command (bytes "list-sessions") = some Sessions.listSessions := by
        with_unfolding_all rfl
      simp only [dispatch, Option.map_some, Option.some.injEq] at runner
      subst step
      exact checked_nonfork st cmd _ (listSessions_nonfork g st inv cmd)
    · have dispatch : Sessions.command (bytes "list-windows") = some Sessions.listWindows := by
        with_unfolding_all rfl
      simp only [dispatch, Option.map_some, Option.some.injEq] at runner
      subst step
      exact checked_nonfork st cmd _ (listWindows_nonfork g st inv cmd)
  have noFork : Sessions.isForkError step = false := by
    change step.error ≠ some forkMessage at nf
    simpa [Sessions.isForkError, nf, forkMessage] using
      (show (step.status == .error && step.error == some forkMessage) = false by simp [nf])
  have names : Panes.textOf (Sessions.entryName cmd) = "has-session" ∨
      Panes.textOf (Sessions.entryName cmd) = "list-sessions" ∨
      Panes.textOf (Sessions.entryName cmd) = "list-windows" := by
    rcases read with h | h | h <;> rw [h]
    · exact Or.inl (by decide +kernel)
    · exact Or.inr (Or.inl (by decide +kernel))
    · exact Or.inr (Or.inr (by decide +kernel))
  unfold sessionEvents
  rcases names with h | h | h <;> simp [h, noFork]

theorem pane_read_trace {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (read : ReadsPanes cmd) (_runner : Panes.run g st inv cmd = some step) :
    paneEvents g st inv cmd step = some [] := by
  unfold ReadsPanes at read
  rcases read with h | ⟨h, hp⟩
  · simp [paneEvents, h]
  · simp [paneEvents, h, hp]

theorem readonly_silent {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {events : List Occurrence} (client : Nat) (json : Bool)
    (read : (ReadsSessions cmd ∧ Sessions.run g st inv cmd = some step) ∨
      (ReadsPanes cmd ∧ Sessions.run g st inv cmd = none ∧ Panes.run g st inv cmd = some step))
    (observed : eventsOf g st inv cmd step = some events) :
    notificationsFor events client json = [] := by
  have life : lifecycleEvents g st inv cmd step = some [] := by
    rcases read with ⟨read, run⟩ | ⟨read, noSession, run⟩
    · have known : (Sessions.command (Sessions.entryName cmd)).isSome = true := by
        unfold Sessions.run at run
        cases h : Sessions.command (Sessions.entryName cmd) <;> simp_all
      simp [lifecycleEvents, known, session_read_trace read run]
    · have unknown : (Sessions.command (Sessions.entryName cmd)).isSome = false := by
        unfold Sessions.run at noSession
        cases h : Sessions.command (Sessions.entryName cmd) <;> simp_all
      have known : (Panes.executor (Panes.textOf (Sessions.entryName cmd))).isSome = true := by
        unfold Panes.run at run
        have entry : Panes.entryName cmd = Sessions.entryName cmd := by cases cmd <;> rfl
        rw [entry] at run
        cases h : Panes.executor (Panes.textOf (Sessions.entryName cmd)) <;> simp_all
      simp [lifecycleEvents, unknown, known, pane_read_trace read run]
  obtain ⟨pre, hp, rfl⟩ := eventsOf_snapshot observed
  rw [life] at hp
  cases hp
  exact metadata_silent client json _ (closingEvents_metadata g st inv cmd step [])

def layoutWindow : Occurrence → Option Nat
  | (_, .windowLayoutChanged window ..) => some window
  | _ => none

theorem layout_metadata {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {fired : List Occurrence} :
    (closingEvents g st inv cmd step fired).filterMap layoutWindow = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro event hm
  rcases closingEvents_metadata g st inv cmd step fired event hm with
    ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩ <;> cases event <;> simp [layoutWindow] at eq ⊢ <;> simp_all

@[simp] theorem layout_resize_pane (st : State) (window pane : Nat) (old new : Nat × Nat) :
    (paneResize st window pane old new).filterMap layoutWindow = [] := by
  unfold paneResize
  split <;> rfl

@[simp] theorem layout_fix_panes (g : Given) (before after : State) (old new : Window)
    (order : List Nat) : (fixPanes g before after old new order).filterMap layoutWindow = [] := by
  unfold fixPanes
  induction order with
  | nil => rfl
  | cons pane rest ih =>
    simp only [List.flatMap_cons, List.filterMap_append, ih, List.append_nil]
    split <;> simp

@[simp] theorem layout_pane_change (st : State) (old new : Window) :
    (paneChange st old new).filterMap layoutWindow = [] := by
  unfold paneChange
  split <;> rfl

theorem panes_of_eventsOf {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {events : List Occurrence}
    (noSession : Sessions.run g st inv cmd = none) (runner : Panes.run g st inv cmd = some step)
    (trace : eventsOf g st inv cmd step = some events) :
    ∃ panes, paneEvents g st inv cmd step = some panes ∧
      events.filterMap layoutWindow = panes.filterMap layoutWindow := by
  have unknown : (Sessions.command (Sessions.entryName cmd)).isSome = false := by
    unfold Sessions.run at noSession
    cases h : Sessions.command (Sessions.entryName cmd) <;> simp_all
  have known : (Panes.executor (Panes.textOf (Sessions.entryName cmd))).isSome = true := by
    unfold Panes.run at runner
    have entry : Panes.entryName cmd = Sessions.entryName cmd := by cases cmd <;> rfl
    rw [entry] at runner
    cases h : Panes.executor (Panes.textOf (Sessions.entryName cmd)) <;> simp_all
  obtain ⟨life, hl, rfl⟩ := eventsOf_snapshot trace
  simp only [lifecycleEvents, unknown, known, Bool.false_eq_true, ite_false, ite_true] at hl
  exact ⟨life, hl, by simp [layout_metadata]⟩

theorem pane_layout_membership {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {events : List Occurrence} {scheduled : List Nat} {window : Nat}
    (noSession : Sessions.run g st inv cmd = none) (runner : Panes.run g st inv cmd = some step)
    (trace : eventsOf g st inv cmd step = some events)
    (schedule : ∀ life, paneEvents g st inv cmd step = some life →
      life.filterMap layoutWindow = scheduled) :
    (∃ snapshot root vacant, (snapshot, .windowLayoutChanged window root vacant) ∈ events) ↔
      window ∈ scheduled := by
  obtain ⟨life, hl, hs⟩ := panes_of_eventsOf noSession runner trace
  rw [← schedule life hl, ← hs]
  constructor
  · rintro ⟨snapshot, root, vacant, mem⟩
    exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  · intro h
    obtain ⟨⟨snapshot, event⟩, mem, visible⟩ := List.mem_filterMap.mp h
    cases event <;> simp [layoutWindow] at visible
    subst window
    exact ⟨_, _, _, mem⟩

theorem rotate_layout_schedule {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {life : List Occurrence}
    (name : Panes.textOf (Sessions.entryName cmd) = "rotate-window")
    (trace : paneEvents g st inv cmd step = some life) :
    life.filterMap layoutWindow = [] := by
  by_cases error : step.status == .error
  · simp [paneEvents, name, error] at trace
    subst life
    rfl
  · simp [paneEvents, name, error] at trace
    unfold rotateTrace at trace
    cases ht : paneTargetWindow g st inv cmd .window with
    | none => rw [ht] at trace; contradiction
    | some target =>
      obtain ⟨target, w⟩ := target
      rw [ht] at trace
      cases hw : windowById step.state w.id with
      | none =>
        change ((windowById step.state w.id).bind _) = _ at trace
        rw [hw] at trace
        contradiction
      | some new =>
        change ((windowById step.state w.id).bind _) = _ at trace
        rw [hw] at trace
        have eq := Option.some.inj trace
        rw [← eq]
        simp

theorem resizeWindow_layout_schedule {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {life : List Occurrence} {target : Find.FindState} {old new : Window}
    (name : Panes.textOf (Sessions.entryName cmd) = "resize-window")
    (resolved : paneTargetWindow g st inv cmd .window = some (target, old))
    (window : windowById step.state old.id = some new)
    (trace : paneEvents g st inv cmd step = some life) :
    life.filterMap layoutWindow = if step.status == .error then [] else [new.id] := by
  by_cases error : step.status == .error
  · simp [paneEvents, name, error] at trace
    subst life
    simp [error]
  · simp only [paneEvents, name, error] at trace
    unfold resizeWindowTrace at trace
    rw [resolved] at trace
    change ((windowById step.state old.id).bind _) = _ at trace
    rw [window] at trace
    rw [← Option.some.inj trace]
    simp [error, layoutChange, layoutWindow]

@[simp] theorem layout_optional_resize (size : Option (Nat × Nat)) (st : State)
    (window pane : Nat) (oldSize : Nat × Nat) :
    (size.elim [] (paneResize st window pane oldSize)).filterMap layoutWindow = [] := by
  cases size <;> simp

theorem layout_filter_ite (p : Prop) [Decidable p] (xs ys : List Occurrence) :
    (if p then xs else ys).filterMap layoutWindow =
      if p then xs.filterMap layoutWindow else ys.filterMap layoutWindow := by
  split <;> rfl

@[simp] theorem flatMap_empty_results (xs : List α) : (xs.flatMap (fun _ => ([] : List β))) = [] :=
  List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)

theorem split_layout_schedule {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {life : List Occurrence} {target : Find.FindState} {old new : Window}
    {s : Session} {link : Winlink} {pane : Pane}
    (name : Panes.textOf (Sessions.entryName cmd) = "split-window")
    (resolved : paneTargetWindow g st inv cmd = some (target, old))
    (session : target.session.bind (sessionById st) = some s)
    (linked : target.link.bind (fun l => linkAt s l.index) = some link)
    (window : windowById step.state old.id = some new) (created : paneIn new st.nextPane = some pane)
    (spawned : (!(has cmd 'E' || Sessions.positionals cmd == [[]]) && pane.pid == 0) = false)
    (trace : paneEvents g st inv cmd step = some life) :
    life.filterMap layoutWindow = if step.status == .error then [] else [new.id] := by
  by_cases error : step.status == .error
  · simp [paneEvents, name, error] at trace
    subst life
    simp [error]
  · simp only [paneEvents, name, error] at trace
    unfold splitTrace at trace
    simp only [resolved, Bind.bind, Option.bind_some, session, linked, window, created,
      spawned, Bool.false_eq_true, ite_false] at trace
    cases ht : flag cmd 'T' with
    | none =>
      rw [ht] at trace
      have eq := Option.some.inj trace
      subst life
      simp [error, List.filterMap_flatMap, layout_filter_ite, List.filterMap_cons, layoutChange, layoutWindow, newPaneEvent, Panes.modifyPane]
    | some fmt =>
      simp only [ht] at trace
      cases hexpand : g.expand (g.recordStyles (replaceWindow step.state
        (Panes.modifyPane new pane.id (fun _ => { pane with title := [] }))) ) inv target fmt with
      | none =>
        simp only [hexpand] at trace
        contradiction
      | some caption =>
        simp only [hexpand] at trace
        have eq := Option.some.inj trace
        subst life
        simp [error, List.filterMap_flatMap, layout_filter_ite, List.filterMap_cons, layoutChange, layoutWindow, newPaneEvent, Panes.modifyPane]

theorem layout_change_iff {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {events : List Occurrence} {window client : Nat} {json : Bool} {line : Bytes}
    (trace : eventsOf g st inv cmd step = some events) :
    (∃ snapshot root vacant, (snapshot, .windowLayoutChanged window root vacant) ∈ events ∧
      renderWith snapshot client json (.windowLayoutChanged window root vacant) = some line) ↔
    ∃ life snapshot vacant c s link w,
      lifecycleEvents g st inv cmd step = some life ∧
      (snapshot, .windowLayoutChanged window true vacant) ∈ life ∧
      recipient snapshot client = some c ∧
      c.session.bind (sessionById snapshot) = some s ∧ firstLink s window = some link ∧
      windowById snapshot window = some w ∧ line = layoutLine snapshot s link w json vacant := by
  obtain ⟨life, hl, rfl⟩ := eventsOf_snapshot trace
  constructor
  · rintro ⟨snapshot, root, vacant, hm, hw⟩
    obtain ⟨rfl, c, s, link, w, hc, hs, hk, hv, hline⟩ := layout_wire.mp hw
    rw [List.mem_append] at hm
    rcases hm with h | h
    · exact ⟨life, snapshot, vacant, c, s, link, w, hl, h, hc, hs, hk, hv, hline⟩
    · rcases closingEvents_metadata g st inv cmd step life _ h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
        contradiction
  · rintro ⟨found, snapshot, vacant, c, s, link, w, hf, hm, hc, hs, hk, hv, hline⟩
    have eq := Option.some.inj (hl.symm.trans hf)
    subst found
    exact ⟨snapshot, true, vacant, List.mem_append_left _ hm,
      layout_wire.mpr ⟨rfl, c, s, link, w, hc, hs, hk, hv, hline⟩⟩

def linkAddingState (st : State) (s : Session) (link : Winlink) : State :=
  let s := Sessions.insertLink s link
  replaceSession (replaceSession st s) s

structure LinkIntoVacancy (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (dst : Session) (link : Winlink) : Prop where
  source : ∃ target s old,
    resolve g st inv cmd 's' .window = some target ∧
    target.session.bind (sessionById st) = some s ∧
    target.link.bind (fun l => linkAt s l.index) = some old ∧ old.window = link.window
  destination : ∃ target,
    resolve g st inv cmd 't' .window { windowIndex := true } = some target ∧
    target.session.bind (sessionById st) = some dst ∧ Sessions.targetIndex target = some link.index
  stableIndex : (has cmd 'a' || has cmd 'b') = false
  detached : has cmd 'd' = true
  existing : sessionById st dst.id = some dst
  vacant : linkAt dst link.index = none

theorem link_into_vacancy {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {dst : Session} {link : Winlink} (path : LinkIntoVacancy g st inv cmd dst link) :
    relocateTrace g st inv cmd false =
      some [(linkAddingState st dst link, .windowLinked dst.id link)] := by
  obtain ⟨source, src, old, hr, hs, hl, wid⟩ := path.source
  obtain ⟨target, ht, hd, hi⟩ := path.destination
  have linkEq : (⟨link.index, old.window⟩ : Winlink) = link := by cases link; simp_all
  simp [relocateTrace, hr, ht, hs, hd, hl, path.stableIndex, hi, path.vacant, path.existing,
    path.detached, Bind.bind, Option.orElse, linkEq, linkAddingState, Sessions.insertLink]

structure UnlinkNonCurrent (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (dst : Session) (link : Winlink) : Prop where
  target : ∃ t, resolve g st inv cmd 't' .window = some t ∧
    t.session.bind (sessionById st) = some dst ∧
    t.link.bind (fun l => linkAt dst l.index) = some link
  notLast : dst.links.length ≠ 1
  ungrouped : dst.group = none
  noncurrent : dst.current ≠ link.index
  existing : sessionById st dst.id = some dst

theorem unlink_noncurrent {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {dst : Session} {link : Winlink} {step : Step} (path : UnlinkNonCurrent g st inv cmd dst link)
    (name : Panes.textOf (Sessions.entryName cmd) = "unlink-window")
    (ok : step.status = .ok) :
    sessionEvents g st inv cmd step = some (unlink st dst link).2 := by
  obtain ⟨t, ht, hs, hl⟩ := path.target
  simp [sessionEvents, name, ok, ht, hs, hl, detach, path.notLast, path.ungrouped,
    path.noncurrent, path.existing, Bind.bind]

theorem session_observation {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {events life : List Occurrence}
    (runner : Sessions.run g st inv cmd = some step)
    (trace : eventsOf g st inv cmd step = some events)
    (expected : sessionEvents g st inv cmd step = some life) :
    events = life ++ closingEvents g st inv cmd step life := by
  unfold Sessions.run at runner
  have known : (Sessions.command (Sessions.entryName cmd)).isSome = true := by
    cases h : Sessions.command (Sessions.entryName cmd) <;> simp_all
  obtain ⟨seen, dispatch, eq⟩ := eventsOf_snapshot trace
  simp only [lifecycleEvents, known, ite_true, expected, Option.some.injEq] at dispatch
  subst seen
  exact eq

theorem notifications_append (a b : List Occurrence) (client : Nat) (json : Bool) :
    notificationsFor (a ++ b) client json = notificationsFor a client json ++
      notificationsFor b client json := by
  simp [notificationsFor]

theorem unlink_notification (st : State) (s : Session) (link : Winlink)
    (client : Nat) (json : Bool) :
    notificationsFor (unlink st s link).2 client json =
      (renderWith st client json (.windowUnlinked s.id link)).toList := by
  unfold unlink released
  dsimp only
  split
  · cases h : renderWith st client json (.windowUnlinked s.id link) <;>
      simp [notificationsFor, h]
  · have muted : renderWith
        (Sessions.clearLinkMark (replaceSession st (Sessions.eraseLink s link.index)) s.id link.index)
          client json (.windowClosed link.window) = none := by
      unfold renderWith
      cases recipient
        (Sessions.clearLinkMark (replaceSession st (Sessions.eraseLink s link.index)) s.id link.index)
        client <;> rfl
    cases h : renderWith st client json (.windowUnlinked s.id link) <;>
      simp [notificationsFor, h, muted]

def WindowReceiver (st : State) (client window : Nat) (linked : Bool) : Prop :=
  ∃ c s, recipient st client = some c ∧ c.session.bind (sessionById st) = some s ∧
    (firstLink s window).isSome = linked

theorem window_add_close_balance {g : Given} {st : State} {inv : Invocation}
    {addCmd closeCmd : Parse.Cmd} {addStep closeStep : Step} {added closed : List Occurrence}
    {dst during : Session} {link : Winlink}
    (addName : Sessions.entryName addCmd = bytes "link-window")
    (closeName : Sessions.entryName closeCmd = bytes "unlink-window")
    (addRun : Sessions.run g st inv addCmd = some addStep)
    (closeRun : Sessions.run g addStep.state inv closeCmd = some closeStep)
    (addOk : addStep.status = .ok) (closeOk : closeStep.status = .ok)
    (addPath : LinkIntoVacancy g st inv addCmd dst link)
    (closePath : UnlinkNonCurrent g addStep.state inv closeCmd during link)
    (_owner : during.id = dst.id)
    (addTrace : eventsOf g st inv addCmd addStep = some added)
    (closeTrace : eventsOf g addStep.state inv closeCmd closeStep = some closed)
    (client : Nat) (json linked : Bool)
    (onAdd : WindowReceiver (linkAddingState st dst link) client link.window linked)
    (onClose : WindowReceiver addStep.state client link.window linked) :
    notificationsFor added client json =
        [encodeWithId (if linked then "%window-add" else "%unlinked-window-add") link.window] ∧
      notificationsFor closed client json =
        [encodeWithId (if linked then "%window-close" else "%unlinked-window-close") link.window] := by
  have addText : Panes.textOf (Sessions.entryName addCmd) = "link-window" := by
    rw [addName]
    decide +kernel
  have closeText : Panes.textOf (Sessions.entryName closeCmd) = "unlink-window" := by
    rw [closeName]
    decide +kernel
  obtain ⟨c, s, hc, hs, hb⟩ := onAdd
  obtain ⟨c', s', hc', hs', hb'⟩ := onClose
  have dstUngrouped : dst.group.isSome = false := by
    obtain ⟨source, src, old, hSrc, hSrcS, hSrcL, _⟩ := addPath.source
    obtain ⟨target, hDst, hDstS, hDstI⟩ := addPath.destination
    unfold resolve at hSrc hDst
    cases hResS : Sessions.resolve g st inv (flag addCmd 's') .window with
    | error _ => simp [hResS, Except.toOption] at hSrc
    | ok sRes =>
      simp only [hResS, Except.toOption, Option.some.injEq] at hSrc
      subst sRes
      cases hResT : Sessions.resolve g st inv (flag addCmd 't') .window { windowIndex := true } with
      | error _ => simp [hResT, Except.toOption] at hDst
      | ok tRes =>
        simp only [hResT, Except.toOption, Option.some.injEq] at hDst
        subst tRes
        have hLinkCmd : Sessions.command (Sessions.entryName addCmd) = some Sessions.linkWindow := by
          rw [addName]
          unfold Sessions.command
          simp only [List.find?_cons, Option.map_some,
            show (bytes "new-session" == bytes "link-window") = false from by decide +kernel,
            show (bytes "kill-session" == bytes "link-window") = false from by decide +kernel,
            show (bytes "rename-session" == bytes "link-window") = false from by decide +kernel,
            show (bytes "has-session" == bytes "link-window") = false from by decide +kernel,
            show (bytes "new-window" == bytes "link-window") = false from by decide +kernel,
            show (bytes "kill-window" == bytes "link-window") = false from by decide +kernel,
            show (bytes "rename-window" == bytes "link-window") = false from by decide +kernel,
            show (bytes "select-window" == bytes "link-window") = false from by decide +kernel,
            show (bytes "next-window" == bytes "link-window") = false from by decide +kernel,
            show (bytes "previous-window" == bytes "link-window") = false from by decide +kernel,
            show (bytes "last-window" == bytes "link-window") = false from by decide +kernel,
            show (bytes "move-window" == bytes "link-window") = false from by decide +kernel,
            show (bytes "link-window" == bytes "link-window") = true from by decide +kernel]
        unfold Sessions.run at addRun
        simp only [hLinkCmd, Option.map_some, Option.some.injEq] at addRun
        by_cases hGrp : dst.group.isSome = true
        · exfalso
          have hRaw : (Sessions.linkWindow g st inv addCmd).status ≠ .ok := by
            unfold Sessions.linkWindow Sessions.relocate Sessions.relocateRaw
            have hRS : Sessions.resolvedSession st source = .ok src := by
              unfold Sessions.resolvedSession Sessions.require
              simp [hSrcS]
            have hRL : Sessions.resolvedLink st src source = .ok old := by
              unfold Sessions.resolvedLink Sessions.require
              simp [hSrcL]
            have hRD : Sessions.resolvedSession st target = .ok dst := by
              unfold Sessions.resolvedSession Sessions.require
              simp [hDstS]
            let rawStep := Sessions.finish (do
              let source ← Sessions.resolve g st inv (flag addCmd 's') .window
              let src ← Sessions.resolvedSession st source
              let link ← Sessions.resolvedLink st src source
              let target ← Sessions.resolve g st inv (flag addCmd 't') .window { windowIndex := true }
              let dst ← Sessions.resolvedSession st target
              let idx := Sessions.targetIndex target
              let (st, dst, idx, link) ← if has addCmd 'a' || has addCmd 'b' then do
                  let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
                  let some (st, dst', idx, rekey) := Sessions.shuffle st dst anchor (has addCmd 'b') | throw (Sessions.failure st none)
                  let link := if src.id == dst.id then { link with index := rekey link.index } else link
                  pure (st, dst', some idx, link)
                else pure (st, dst, idx, link)
              if Sessions.sameGroup src dst then throw (Sessions.error st "sessions are grouped")
              let base := Sessions.baseIndex g st dst
              let some idx := idx.orElse (fun () => Sessions.vacancy dst base true)
                | throw (Sessions.failure st (some (bytes "index in use: -" ++ Sessions.numbered (base + 1))))
              let victim := linkAt dst idx
              if victim.any (·.window == link.window) then
                throw (Sessions.failure st (some (bytes "same index: " ++ Sessions.numbered idx)))
              if victim.isSome && !has addCmd 'k' then
                throw (Sessions.failure st (some (bytes "index in use: " ++ Sessions.numbered idx)))
              if dst.group.isSome || false then
                throw (Sessions.outside st "move/link-window session group")
              let force := victim.isSome && dst.current == idx
              let (st, dst, removed) := victim.elim (st, dst, []) (Sessions.dropLink st dst)
              let newLink : Winlink := ⟨idx, link.window⟩
              let (st, _, selected) := Sessions.attachLink st dst newLink (has addCmd 'd') force
              let st := Sessions.transferMark st src link dst idx
              let (st, detached) ← pure (st, [])
              let st := if has addCmd 's' then st else Sessions.renumberIf g st src.id
              return Sessions.ok st (removed ++ ["window-linked"] ++ selected ++ detached))
            have rawNotOk : rawStep.status ≠ .ok := by
              dsimp only [rawStep]
              simp only [Sessions.finish, bind, Except.bind, pure, Except.pure,
                hResS, hResT, hRS, hRL, hRD, addPath.stableIndex, hDstI, Option.orElse,
                addPath.vacant, Option.any, Bool.false_eq_true, ite_false, hGrp, Bool.true_or, ite_true]
              by_cases hSG : Sessions.sameGroup src dst = true
              · simp [hSG, throw, throwThe, MonadExceptOf.throw, Sessions.error, Sessions.failure]
              · simp [hSG, throw, throwThe, MonadExceptOf.throw, Sessions.outside]
            have atomNotOk : (Sessions.atomicOutside st rawStep).status ≠ .ok := by
              unfold Sessions.atomicOutside
              cases hSt : rawStep.status
              · exact (rawNotOk hSt).elim
              · simp [hSt]
              · simp
            change (Sessions.recalculateSizes g (Sessions.atomicOutside st rawStep)).status ≠ .ok
            unfold Sessions.recalculateSizes
            have hNotOkB : ((Sessions.atomicOutside st rawStep).status == .ok) = false :=
              beq_eq_false_iff_ne.mpr atomNotOk
            simp only [hNotOkB, Bool.and_false, Bool.false_eq_true, ite_false]
            exact atomNotOk
          have stepNotOk {x : Step} (hx : x.status ≠ .ok) :
              (Sessions.checkedStep st addCmd x).status ≠ .ok := by
            rw [Sessions.checkedStep_eq]
            split
            · unfold Sessions.commandBoundary
              cases hs : x.status with
              | ok => exact (hx hs).elim
              | error =>
                by_cases ec : Sessions.errorChangesState addCmd x = true <;> simp [ec, hs]
              | outside _ => simp
            · simp [Sessions.outside]
          exact stepNotOk hRaw (addRun.symm ▸ addOk)
        · exact Bool.eq_false_iff.mpr hGrp
  have first : sessionEvents g st inv addCmd addStep =
      some [(linkAddingState st dst link, .windowLinked dst.id link)] := by
    obtain ⟨target, ht, hd, _⟩ := addPath.destination
    simp [sessionEvents, addText, addOk, ht, hd, dstUngrouped, link_into_vacancy addPath]
  have second := unlink_noncurrent closePath closeText closeOk
  rw [session_observation addRun addTrace first, session_observation closeRun closeTrace second]
  rw [notifications_append, notifications_append, unlink_notification]
  rw [metadata_silent client json _ (closingEvents_metadata g st inv addCmd addStep _),
    metadata_silent client json _ (closingEvents_metadata g addStep.state inv closeCmd closeStep _)]
  cases linked <;> simp [notificationsFor, renderWith, renderEligible, hc, hs, hb, hc', hs', hb', windowPrefix]

theorem closedCell_layout_schedule {g : Given} {st next : State} {w : Window} {pane : Nat}
    {activeFirst : Bool} {events : List Occurrence}
    (closed : closedCell g st w pane activeFirst = some (next, events)) :
    events.filterMap layoutWindow = [w.id] := by
  unfold closedCell at closed
  cases h : Panes.removeTiledPane w pane with
  | none => rw [h] at closed; contradiction
  | some new =>
    rw [h] at closed
    have rest := congrArg Prod.snd (Option.some.inj closed)
    have sameId : new.id = w.id := by
      unfold Panes.removeTiledPane at h
      split at h
      · cases h
        rfl
      · contradiction
    cases activeFirst <;>
      simpa [layoutChange, layoutWindow, sameId, List.filterMap_append] using
        (congrArg (List.filterMap layoutWindow) rest).symm

theorem killPane_layout_schedule {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {life : List Occurrence} {target : Find.FindState} {w : Window} {pane : Nat}
    (name : Panes.textOf (Sessions.entryName cmd) = "kill-pane")
    (resolved : paneTargetWindow g st inv cmd = some (target, w)) (pid : target.pane = some pane)
    (onlyTarget : has cmd 'a' = false) (survives : w.panes.length ≠ 1)
    (trace : paneEvents g st inv cmd step = some life) :
    life.filterMap layoutWindow = if step.status == .error then [] else [w.id] := by
  by_cases error : step.status == .error
  · simp [paneEvents, name, error] at trace
    subst life
    simp [error]
  · simp only [paneEvents, name, error] at trace
    unfold killPaneTrace at trace
    simp only [resolved, Bind.bind, Option.bind_some, pid, onlyTarget, Bool.not_false, ite_true,
      survives, Bool.false_eq_true, beq_iff_eq, ite_false] at trace
    cases h : closedCell g st w pane with
    | none => rw [h] at trace; contradiction
    | some pair =>
      obtain ⟨next, events⟩ := pair
      rw [h] at trace
      have eq := Option.some.inj trace
      subst life
      simpa [error] using closedCell_layout_schedule h

def LayoutSilent (events : List Occurrence) : Prop := events.filterMap layoutWindow = []

theorem layoutSilent_append {a b : List Occurrence} (ha : LayoutSilent a) (hb : LayoutSilent b) :
    LayoutSilent (a ++ b) := by
  simp [LayoutSilent, show a.filterMap layoutWindow = [] from ha,
    show b.filterMap layoutWindow = [] from hb]

theorem layoutSilent_fold {α β : Type} (p : β → Prop) (f : β → α → β)
    (stable : ∀ b a, p b → p (f b a)) (xs : List α) (init : β) (holds : p init) :
    p (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact holds
  | cons a rest ih => exact ih (f init a) (stable init a holds)

theorem layoutSilent_foldM {α β : Type} (p : β → Prop) (f : β → α → Option β)
    (stable : ∀ b a out, p b → f b a = some out → p out) (xs : List α) (init out : β)
    (holds : p init) (run : xs.foldlM f init = some out) : p out := by
  induction xs generalizing init with
  | nil =>
    cases Option.some.inj run
    exact holds
  | cons a rest ih =>
    rw [List.foldlM_cons] at run
    cases h : f init a with
    | none => rw [h] at run; contradiction
    | some next =>
      rw [h] at run
      exact ih next (stable init a next holds h) run

theorem selected_layoutSilent (st : State) (s : Session) (index : Nat) :
    LayoutSilent (selected st s index).2 := by
  unfold selected
  by_cases same : s.current = index
  · simp [same, LayoutSilent]
  · simp only [beq_iff_eq, same, ite_false]
    split <;> rfl

theorem released_layoutSilent (st : State) (window : Nat) (pin : Option Nat) :
    LayoutSilent (released st window pin).2 := by
  unfold released
  dsimp only
  split <;> rfl

theorem unlink_layoutSilent (st : State) (s : Session) (link : Winlink) (pin : Option Nat) :
    LayoutSilent (unlink st s link pin).2 := by
  unfold unlink LayoutSilent
  rw [List.filterMap_cons]
  exact released_layoutSilent _ _ _

theorem destroy_layoutSilent {st next : State} {s : Session} {pin : Option Nat} {dispose : Option Given}
    {events : List Occurrence} (run : destroy st s pin dispose = some (next, events)) :
    LayoutSilent events := by
  unfold destroy at run
  split at run
  · contradiction
  · have eq : _ = events := congrArg Prod.snd (Option.some.inj run)
    rw [← eq]
    apply layoutSilent_fold (p := fun acc : State × List Occurrence => LayoutSilent acc.2)
    · intro acc link silent
      obtain ⟨state, events⟩ := acc
      obtain ⟨l, i⟩ := link
      dsimp only
      exact layoutSilent_append (layoutSilent_append silent (by rfl)) (released_layoutSilent _ _ _)
    · rfl

theorem traceOccurrences_append (a b : List TraceEntry) :
    traceOccurrences (a ++ b) = traceOccurrences a ++ traceOccurrences b := by
  simp [traceOccurrences]

theorem traceOccurrences_map_inl (xs : List Occurrence) :
    traceOccurrences (xs.map Sum.inl) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [traceOccurrences, List.map_cons]
    exact congrArg (x :: ·) ih

theorem selectSlotTrace_layoutSilent (st : State) (s : Session) (index : Nat) :
    LayoutSilent (traceOccurrences (selectSlotTrace st s index).2) := by
  unfold selectSlotTrace
  cases linkAt s index with
  | none => rfl
  | some l =>
    dsimp only
    split <;> rfl

theorem drainLinksTrace_layoutSilent (st : State) (sid : Nat) (kept : List Winlink)
    (pin : Option Nat) (ls : List Winlink) :
    LayoutSilent (traceOccurrences (drainLinksTrace st sid kept pin ls).2) := by
  induction ls generalizing st with
  | nil => rfl
  | cons l rest ih =>
    unfold drainLinksTrace
    dsimp only
    rw [traceOccurrences_append, traceOccurrences_append, traceOccurrences_map_inl]
    apply layoutSilent_append
    · apply layoutSilent_append
      · split <;> rfl
      · exact released_layoutSilent _ _ _
    · exact ih _

theorem rebuildPeerTrace_layoutSilent (st : State) (source recipient : Session) (pin : Option Nat) :
    LayoutSilent (traceOccurrences (rebuildPeerTrace st source recipient pin).2) := by
  unfold rebuildPeerTrace
  cases source.links.head? with
  | none => rfl
  | some first =>
    dsimp only
    rw [traceOccurrences_append]
    apply layoutSilent_append
    · apply layoutSilent_fold (p := fun acc : Session × List TraceEntry => LayoutSilent (traceOccurrences acc.2))
      · intro acc l silent
        dsimp only
        rw [traceOccurrences_append]
        exact layoutSilent_append silent (by rfl)
      · rfl
    · exact drainLinksTrace_layoutSilent _ _ _ _ _

theorem syncOneTrace_layoutSilent (st : State) (src dst : Nat) (pin : Option Nat) :
    LayoutSilent (traceOccurrences (syncOneTrace st src dst pin).2) := by
  unfold syncOneTrace
  split
  · rfl
  · cases sessionById st src with
    | none => rfl
    | some source =>
      cases sessionById st dst with
      | none => rfl
      | some recipient =>
        dsimp only
        split
        · rfl
        · have hPrep : LayoutSilent (traceOccurrences
              ((Groups.chooseOldCurrent source recipient).elim (st, []) (selectSlotTrace st recipient)).2) := by
            cases Groups.chooseOldCurrent source recipient with
            | none => rfl
            | some i => exact selectSlotTrace_layoutSilent st recipient i
          cases sessionById _ src with
          | none => exact hPrep
          | some s' =>
            cases sessionById _ dst with
            | none => exact hPrep
            | some r' =>
              rw [traceOccurrences_append]
              exact layoutSilent_append hPrep (rebuildPeerTrace_layoutSilent _ s' r' pin)

theorem syncFromTrace_layoutSilent (st : State) (sid : Nat) (pin : Option Nat) :
    LayoutSilent (traceOccurrences (syncFromTrace st sid pin).2) := by
  unfold syncFromTrace
  cases sessionById st sid with
  | none => rfl
  | some s =>
    apply layoutSilent_fold (p := fun acc : State × List TraceEntry => LayoutSilent (traceOccurrences acc.2))
    · intro acc peer silent
      dsimp only
      rw [traceOccurrences_append]
      exact layoutSilent_append silent (syncOneTrace_layoutSilent acc.1 sid peer.id pin)
    · rfl

theorem destroyMemberTrace_layoutSilent {st next : State} {s : Session} {pin : Option Nat} {dispose : Option Given}
    {entries : List TraceEntry} (run : destroyMemberTrace st s pin dispose = some (next, entries)) :
    LayoutSilent (traceOccurrences entries) := by
  unfold destroyMemberTrace at run
  split at run
  · contradiction
  · have eq := congrArg Prod.snd (Option.some.inj run)
    dsimp only at eq
    rw [← eq, traceOccurrences_append, traceOccurrences_append]
    apply layoutSilent_append
    · apply layoutSilent_append (by rfl)
      cases s.group <;> rfl
    · exact drainLinksTrace_layoutSilent _ _ _ _ _

theorem layoutSilent_entries : ∀ (entries : List TraceEntry),
    LayoutSilent (traceOccurrences entries) ↔ ∀ e ∈ entries, LayoutSilent (traceOccurrences [e])
  | [] => by simp [LayoutSilent, traceOccurrences]
  | e :: rest => by
    rw [show e :: rest = [e] ++ rest from rfl, traceOccurrences_append]
    have tail := layoutSilent_entries rest
    constructor
    · intro silent x mem
      unfold LayoutSilent at silent
      rw [List.filterMap_append, List.append_eq_nil_iff] at silent
      rcases List.mem_append.mp mem with here | later
      · rw [List.mem_singleton.mp here]
        exact silent.1
      · exact tail.mp silent.2 x later
    · intro all
      exact layoutSilent_append (all e (List.mem_append_left _ (List.mem_singleton_self e)))
        (tail.mpr fun x mem => all x (List.mem_append_right _ mem))

private theorem traceSteps (g : Given) (pin : Option Nat) :
    VisitSteps (traceSweep g pin) (fun _ => True) (fun e => LayoutSilent (traceOccurrences [e])) where
  dispose st sid c n a e := sessionDisposer_moved g st sid c n a e
  clear _ _ _ := trivial
  move _ _ _ _ _ _ _ := trivial
  detach _ _ _ _ _ := trivial
  exit _ _ _ _ _ := trivial
  recount _ _ := trivial
  close st s _ _ _ := by
    refine ⟨trivial, ?_⟩
    change ∀ e ∈ ((destroyMemberTrace st s pin).getD ((Groups.destroyMember st s pin).1, [])).2, _
    cases traced : destroyMemberTrace st s pin with
    | none => simp
    | some out =>
      obtain ⟨next, entries⟩ := out
      exact (layoutSilent_entries entries).mp (destroyMemberTrace_layoutSilent traced)
  moved st i id e mem := by
    simp only [traceSweep, List.mem_singleton] at mem
    subst mem
    rfl
  marker e mem := by simp [traceSweep] at mem

theorem dispositionMemberTrace_layoutSilent {st next : State} {g : Given} {s : Session}
    {pin : Option Nat} {entries : List TraceEntry}
    (run : dispositionMemberTrace g st s pin = some (next, entries)) :
    LayoutSilent (traceOccurrences entries) := by
  have visited := (visitSession_holds (traceSteps g pin) st s.id trivial).2
  have hidden (list : List TraceEntry) (all : ∀ e ∈ list, LayoutSilent (traceOccurrences [e])) :
      LayoutSilent (traceOccurrences (list.map hideEntry)) := by
    apply (layoutSilent_entries _).mpr
    intro e mem
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
    have silent := all old oldMem
    have snapFree (a b : State) (ev : Event) : layoutWindow (a, ev) = layoutWindow (b, ev) := by
      cases ev <;> rfl
    rcases old with ⟨snap, event⟩ | ⟨snap, member⟩
    · change [(hideExiting snap, event)].filterMap layoutWindow = []
      change [(snap, event)].filterMap layoutWindow = [] at silent
      simpa only [List.filterMap_cons, List.filterMap_nil, snapFree (hideExiting snap) snap] using silent
    · change [(hideExiting snap, _)].filterMap layoutWindow = []
      change [(snap, _)].filterMap layoutWindow = [] at silent
      simpa only [List.filterMap_cons, List.filterMap_nil, snapFree (hideExiting snap) snap] using silent
  unfold dispositionMemberTrace at run
  rcases out : visitSession (traceSweep g pin) st s.id with ⟨after, before⟩
  rw [out] at visited run
  dsimp only at visited run
  split at run
  · cases run
    exact hidden before visited
  · obtain ⟨⟨state, emitted⟩, traced, eq⟩ := Option.map_eq_some_iff.mp run
    cases eq
    exact hidden _ (all_append visited ((layoutSilent_entries emitted).mp (destroyMemberTrace_layoutSilent traced)))

theorem disposeMemberTrace_layoutSilent {st next : State} {s : Session} {pin : Option Nat}
    {dispose : Option Given} {entries : List TraceEntry}
    (run : disposeMemberTrace st s pin dispose = some (next, entries)) :
    LayoutSilent (traceOccurrences entries) := by
  cases dispose
  · exact destroyMemberTrace_layoutSilent run
  · exact dispositionMemberTrace_layoutSilent run

theorem detach_layoutSilent {st next : State} {s : Session} {link : Winlink} {pin : Option Nat} {dispose : Option Given}
    {events : List Occurrence} (run : detach st s link pin dispose = some (next, events)) :
    LayoutSilent events := by
  unfold detach at run
  by_cases last : s.links.length = 1
  · simp only [beq_iff_eq, last, ite_true] at run
    cases dispose with
    | none => exact destroy_layoutSilent run
    | some g =>
      obtain ⟨⟨state, entries⟩, traced, eq⟩ := Option.map_eq_some_iff.mp run
      cases eq
      exact dispositionMemberTrace_layoutSilent traced
  · simp only [beq_iff_eq, last, ite_false] at run
    by_cases grouped : s.group.isSome = true
    · simp [grouped] at run
    · let fallback := ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true)
          |>.filter (· != link.index)
      let selection := if s.current = link.index then fallback.elim (st, []) (selected st s) else (st, [])
      have silent : LayoutSilent selection.2 := by
        unfold selection
        split
        · cases fallback <;> first | rfl | exact selected_layoutSilent _ _ _
        · rfl
      simp only [grouped, Bool.false_eq_true, ite_false] at run
      change ((sessionById selection.1 s.id).bind _) = _ at run
      cases h : sessionById selection.1 s.id with
      | none => rw [h] at run; contradiction
      | some current =>
        rw [h] at run
        have eq : _ = events := congrArg Prod.snd (Option.some.inj run)
        rw [← eq]
        exact layoutSilent_append silent (unlink_layoutSilent _ _ _ _)

theorem destroyGroupTrace_layoutSilent {st next : State} {s : Session} {pin : Option Nat} {dispose : Option Given}
    {entries : List TraceEntry} (run : destroyGroupTrace st s pin dispose = some (next, entries)) :
    LayoutSilent (traceOccurrences entries) := by
  unfold destroyGroupTrace at run
  refine layoutSilent_foldM (p := fun acc : State × List TraceEntry => LayoutSilent (traceOccurrences acc.2))
    _ ?_ _ (st, []) (next, entries) (by rfl) run
  intro base victim out silent ran
  rcases base with ⟨state, prev⟩
  dsimp only at silent ran
  cases hl : sessionById state victim.id with
  | none =>
    simp [hl] at ran
    cases ran
    exact silent
  | some live =>
    simp only [hl] at ran
    cases hd : disposeMemberTrace state live pin dispose with
    | none => simp [hd, bind, Option.bind] at ran
    | some res =>
      simp only [hd, bind, Option.bind, pure, Option.some.injEq] at ran
      rw [← ran]
      dsimp only
      rw [traceOccurrences_append]
      exact layoutSilent_append silent (disposeMemberTrace_layoutSilent hd)

theorem detachGroupedTrace_layoutSilent {st next : State} {s : Session} {link : Winlink}
    {pin : Option Nat} {dispose : Option Given} {entries : List TraceEntry}
    (run : detachGroupedTrace st s link pin dispose = some (next, entries)) :
    LayoutSilent (traceOccurrences entries) := by
  unfold detachGroupedTrace at run
  split at run
  · exact destroyGroupTrace_layoutSilent run
  · dsimp only at run
    let fallback := ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true)
      |>.filter (· != link.index)
    let sel := if s.current == link.index then fallback.elim (st, []) (selectSlotTrace st s) else (st, [])
    have hSel : LayoutSilent (traceOccurrences sel.2) := by
      unfold sel
      split
      · cases fallback with
        | none => rfl
        | some i => exact selectSlotTrace_layoutSilent st s i
      · rfl
    obtain ⟨live, hs, hOut⟩ := Option.bind_eq_some_iff.mp run
    have eq := congrArg Prod.snd (Option.some.inj hOut)
    dsimp only at eq
    rw [← eq, traceOccurrences_append, traceOccurrences_append, traceOccurrences_map_inl]
    exact layoutSilent_append (layoutSilent_append hSel (unlink_layoutSilent _ _ _ _))
      (syncFromTrace_layoutSilent _ _ _)

theorem killHostedTrace_layoutSilent {wid sid : Nat} {pin : Option Nat} {dispose : Option Given} {fuel : Nat}
    {st next : State} {entries : List TraceEntry}
    (run : killHostedTrace wid sid pin dispose fuel st = some (next, entries)) :
    LayoutSilent (traceOccurrences entries) := by
  induction fuel generalizing st next entries with
  | zero =>
    cases run
    rfl
  | succ n ih =>
    unfold killHostedTrace at run
    cases hs : sessionById st sid with
    | none =>
      simp [hs] at run
      obtain ⟨rfl, rfl⟩ := run
      rfl
    | some s =>
      simp only [hs] at run
      cases hl : s.links.find? (·.window == wid) with
      | none =>
        simp [hl] at run
        obtain ⟨rfl, rfl⟩ := run
        rfl
      | some link =>
        simp only [hl] at run
        cases hd : detachGroupedTrace st s link pin dispose with
        | none => simp [hd, bind, Option.bind] at run
        | some res =>
          simp only [hd, bind, Option.bind] at run
          cases hk : killHostedTrace wid sid pin dispose n res.1 with
          | none => simp [hk] at run
          | some later =>
            simp only [hk, pure, Option.some.injEq] at run
            have eq := congrArg Prod.snd run
            dsimp only at eq
            rw [← eq, traceOccurrences_append]
            exact layoutSilent_append (detachGroupedTrace_layoutSilent hd) (ih hk)

theorem killWindowGroupedTrace_layoutSilent {g : Given} {st next : State} {wid : Nat}
    {rekey : Bool} {entries : List TraceEntry}
    (run : killWindowGroupedTrace g st wid rekey = some (next, entries)) :
    LayoutSilent (traceOccurrences entries) := by
  unfold killWindowGroupedTrace at run
  obtain ⟨acc, hFold, hOut⟩ := Option.bind_eq_some_iff.mp run
  have hAcc : LayoutSilent (traceOccurrences acc.2) := by
    refine layoutSilent_foldM (p := fun p : State × List TraceEntry => LayoutSilent (traceOccurrences p.2))
      _ ?_ _ (st, []) acc (by rfl) hFold
    intro base cand out silent ran
    rcases base with ⟨state, prev⟩
    dsimp only at silent ran
    cases hs : sessionById state cand.id with
    | none => simp [hs] at ran; cases ran; exact silent
    | some s =>
      simp only [hs] at ran
      split at ran
      · cases ran; exact silent
      · cases hk : killHostedTrace wid s.id (some wid) (some g) s.links.length state with
        | none => simp [hk, bind, Option.bind] at ran
        | some k =>
          simp only [hk, bind, Option.bind, pure, Option.some.injEq] at ran
          rw [← ran]
          dsimp only
          rw [traceOccurrences_append]
          exact layoutSilent_append silent (killHostedTrace_layoutSilent hk)
  have eq := congrArg Prod.snd (Option.some.inj hOut)
  dsimp only at eq
  rw [← eq, traceOccurrences_append, traceOccurrences_map_inl]
  exact layoutSilent_append hAcc (released_layoutSilent _ _ _)

theorem killWindow_layoutSilent {g : Given} {st next : State} {window : Nat} {renumber : Bool}
    {events : List Occurrence} (run : killWindowTrace g st window renumber = some (next, events)) :
    LayoutSilent events := by
  unfold killWindowTrace at run
  split at run
  · cases hg : killWindowGroupedTrace g st window renumber with
    | none => simp [hg, bind, Option.bind] at run
    | some pair =>
      simp only [hg, bind, Option.bind, pure, Option.some.injEq] at run
      have eq := congrArg Prod.snd run
      dsimp only at eq
      rw [← eq]
      exact killWindowGroupedTrace_layoutSilent hg
  · change (Option.bind _ _) = _ at run
    obtain ⟨⟨state, emitted⟩, folded, eq⟩ := Option.bind_eq_some_iff.mp run
    have silent : LayoutSilent emitted := by
      refine layoutSilent_foldM (p := fun acc : State × List Occurrence => LayoutSilent acc.2)
        _ ?_ _ (st, []) (state, emitted) (by rfl) folded
      intro base host out previous ran
      obtain ⟨before, prior⟩ := base
      change (Option.bind _ _) = _ at ran
      obtain ⟨⟨_, more⟩, inner, result⟩ := Option.bind_eq_some_iff.mp ran
      have eq : more = out.2 := congrArg Prod.snd (Option.some.inj result)
      rw [← eq]
      refine layoutSilent_foldM (p := fun acc : State × List Occurrence => LayoutSilent acc.2)
        _ ?_ _ _ _ previous inner
      intro base link out before ran
      obtain ⟨state, prev⟩ := base
      dsimp only at ran
      split at ran
      · change (Option.bind _ _) = _ at ran
        obtain ⟨⟨_, more⟩, removed, ret⟩ := Option.bind_eq_some_iff.mp ran
        have eq : _ = out.2 := congrArg Prod.snd (Option.some.inj ret)
        rw [← eq]
        exact layoutSilent_append before (detach_layoutSilent removed)
      · have eq : prev = out.2 := congrArg Prod.snd (Option.some.inj ran)
        rw [← eq]
        exact before
    have same : emitted ++ (released state window).2 = events := congrArg Prod.snd (Option.some.inj eq)
    rw [← same]
    exact layoutSilent_append silent (released_layoutSilent _ _ _)

theorem killPane_last_layout_schedule {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {life : List Occurrence} {target : Find.FindState} {w : Window} {pane : Nat}
    (name : Panes.textOf (Sessions.entryName cmd) = "kill-pane")
    (resolved : paneTargetWindow g st inv cmd = some (target, w)) (pid : target.pane = some pane)
    (onlyTarget : has cmd 'a' = false) (last : w.panes.length = 1) (ok : step.status = .ok)
    (trace : paneEvents g st inv cmd step = some life) :
    life.filterMap layoutWindow = [] := by
  simp only [paneEvents, name, ok, beq_iff_eq] at trace
  unfold killPaneTrace at trace
  simp only [resolved, Bind.bind, Option.bind_some, pid, onlyTarget, Bool.not_false, ite_true,
    last, beq_iff_eq] at trace
  obtain ⟨⟨_, events⟩, ran, eq⟩ := Option.bind_eq_some_iff.mp trace
  have same := Option.some.inj eq
  subst life
  exact killWindow_layoutSilent ran

def killAllLayoutPlan (g : Given) (inv : Invocation) (target : Find.FindState) (window : Nat)
    (pattern : Option Bytes) : List Pane → State → Option (State × Nat)
  | [], st => some (st, 0)
  | pane :: rest, st => do
    let matchesFilter ← (Sessions.matchesFilter g st { inv with client := none }
      (Panes.paneTarget target pane.id) pattern).toOption
    if !matchesFilter then killAllLayoutPlan g inv target window pattern rest st else do
      let w ← windowById st window
      let (next, _) ← closedCell g st w pane.id
      let (final, count) ← killAllLayoutPlan g inv target window pattern rest next
      return (final, count + 1)

def killAllEventStep (g : Given) (inv : Invocation) (target : Find.FindState) (window : Nat)
    (pattern : Option Bytes) (acc : State × List Occurrence) (pane : Pane) :
    Option (State × List Occurrence) := do
  let (st, events) := acc
  let keep ← (Sessions.matchesFilter g st { inv with client := none }
      (Panes.paneTarget target pane.id) pattern).toOption
  if !keep then return (st, events)
  let current ← windowById st window
  let (st, here) ← closedCell g st current pane.id
  return (st, events ++ here)

theorem killAll_layout_plan (g : Given) (inv : Invocation) (target : Find.FindState) (window : Nat)
    (pattern : Option Bytes) (victims : List Pane) (st final : State)
    (seen events : List Occurrence)
    (trace : victims.foldlM (killAllEventStep g inv target window pattern) (st, seen) = some (final, events)) :
    ∃ count, killAllLayoutPlan g inv target window pattern victims st = some (final, count) ∧
      events.filterMap layoutWindow = seen.filterMap layoutWindow ++ List.replicate count window := by
  induction victims generalizing st seen with
  | nil =>
    have eq : (st, seen) = (final, events) := Option.some.inj trace
    cases eq
    exact ⟨0, rfl, by simp⟩
  | cons pane rest ih =>
    rw [List.foldlM_cons] at trace
    unfold killAllLayoutPlan
    cases hm : (Sessions.matchesFilter g st { inv with client := none }
        (Panes.paneTarget target pane.id) pattern).toOption with
    | none =>
      have first : killAllEventStep g inv target window pattern (st, seen) pane = none := by
        simp [killAllEventStep, hm, Bind.bind]
      rw [first] at trace
      contradiction
    | some keep =>
      cases keep
      · have first : killAllEventStep g inv target window pattern (st, seen) pane = some (st, seen) := by
          simp [killAllEventStep, hm, Bind.bind]
        rw [first] at trace
        simpa [hm, Bind.bind] using ih st seen trace
      · cases hw : windowById st window with
        | none =>
          have first : killAllEventStep g inv target window pattern (st, seen) pane = none := by
            simp [killAllEventStep, hm, hw, Bind.bind]
          rw [first] at trace
          contradiction
        | some w =>
          have id : w.id = window := by
            unfold windowById at hw
            have found := List.find?_some (p := fun (candidate : Window) => candidate.id == window) hw
            exact beq_iff_eq.mp found
          cases hc : closedCell g st w pane.id with
          | none =>
            have first : killAllEventStep g inv target window pattern (st, seen) pane = none := by
              simp [killAllEventStep, hm, hw, hc, Bind.bind]
            rw [first] at trace
            contradiction
          | some pair =>
            obtain ⟨next, here⟩ := pair
            have first : killAllEventStep g inv target window pattern (st, seen) pane =
                some (next, seen ++ here) := by simp [killAllEventStep, hm, hw, hc, Bind.bind]
            rw [first] at trace
            obtain ⟨count, plan, layout⟩ := ih next (seen ++ here) trace
            refine ⟨count + 1, ?_, ?_⟩
            · simp [hc, plan, Bind.bind]
            · simpa [List.filterMap_append, closedCell_layout_schedule hc, id, List.replicate_succ,
                List.append_assoc] using layout

theorem killPane_all_layout_schedule {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {life : List Occurrence} {target : Find.FindState} {w : Window} {pane : Nat}
    (name : Panes.textOf (Sessions.entryName cmd) = "kill-pane")
    (resolved : paneTargetWindow g st inv cmd = some (target, w)) (pid : target.pane = some pane)
    (allPanes : has cmd 'a' = true) (ok : step.status = .ok)
    (trace : paneEvents g st inv cmd step = some life) :
    ∃ final count,
      killAllLayoutPlan g inv target w.id (flag cmd 'f') (w.panes.filter (·.id != pane)) st =
        some (final, count) ∧ life.filterMap layoutWindow = List.replicate count w.id := by
  simp only [paneEvents, name, ok, beq_iff_eq] at trace
  unfold killPaneTrace at trace
  simp only [resolved, Bind.bind, Option.bind_some, pid, allPanes, Bool.not_true,
    Bool.false_eq_true, ite_false] at trace
  let victims := w.panes.filter (·.id != pane)
  let fold := victims.foldlM (killAllEventStep g inv target w.id (flag cmd 'f')) (st, [])
  change (fold.bind fun pair => some pair.2) = some life at trace
  obtain ⟨⟨final, events⟩, found, eq⟩ := Option.bind_eq_some_iff.mp trace
  have same := Option.some.inj eq
  subst life
  obtain ⟨count, plan, layout⟩ := killAll_layout_plan g inv target w.id (flag cmd 'f')
    victims st final [] events found
  exact ⟨final, count, plan, by simpa using layout⟩

def resizeLayoutPlan (extra : Nat := 0) : List (Except Bytes Tmuxspec.Cmd) → Window → Bool × List Nat
  | [], _ => (true, [])
  | .error _ :: _, _ => (false, [])
  | .ok command :: rest, old =>
    match old.layout.exec command extra with
    | .done _ =>
      let (complete, windows) := resizeLayoutPlan extra rest { old with layout := old.layout.step command extra }
      (complete, old.id :: windows)
    | _ => resizeLayoutPlan extra rest old

abbrev ResizeCursor := Option (List Occurrence) × Window × List Occurrence

def resizeLoopAction (g : Given) (st : State) (extra : Nat) (arg : Except Bytes Tmuxspec.Cmd)
    (cursor : ResizeCursor) : Option (ForInStep ResizeCursor) :=
  let old := cursor.2.1
  let events := cursor.2.2
  match arg with
  | .error _ => some (.done (some events, old, events))
  | .ok command =>
    match old.layout.exec command extra with
    | .done _ =>
      let new := { old with layout := old.layout.step command extra }
      let snapshot := replaceWindow st new
      some (.yield (none, new, events ++ fixPanes g st snapshot old new (new.panes.map Pane.id) ++
        [layoutChange snapshot new]))
    | _ => some (.yield (none, old, events))

theorem resizeLoop_layout_plan (g : Given) (st : State) (extra : Nat) (args : List (Except Bytes Tmuxspec.Cmd))
    (old : Window) (seen : List Occurrence) :
    ∃ final events, forIn args (none, old, seen) (resizeLoopAction g st extra) =
      some (if (resizeLayoutPlan extra args old).1 then none else some events, final, events) ∧
      events.filterMap layoutWindow = seen.filterMap layoutWindow ++ (resizeLayoutPlan extra args old).2 := by
  induction args generalizing old seen with
  | nil => exact ⟨old, seen, rfl, by simp [resizeLayoutPlan]⟩
  | cons arg rest ih =>
    cases arg with
    | error message =>
      exact ⟨old, seen, by simp [List.forIn_cons, resizeLoopAction, resizeLayoutPlan, Bind.bind],
        by simp [resizeLayoutPlan]⟩
    | ok command =>
      cases h : old.layout.exec command extra with
      | done layout =>
        let new := { old with layout := old.layout.step command extra }
        let snapshot := replaceWindow st new
        have tail := ih new (seen ++ fixPanes g st snapshot old new (new.panes.map Pane.id) ++
          [layoutChange snapshot new])
        obtain ⟨final, events, run, sites⟩ := tail
        refine ⟨final, events, ?_, ?_⟩
        · simpa [List.forIn_cons, resizeLoopAction, resizeLayoutPlan, h, Bind.bind] using run
        · simpa [resizeLayoutPlan, h, layoutChange, layoutWindow, new, List.filterMap_append,
            List.append_assoc] using sites
      | noop => simpa [List.forIn_cons, resizeLoopAction, resizeLayoutPlan, h, Bind.bind] using ih old seen
      | undefined => simpa [List.forIn_cons, resizeLoopAction, resizeLayoutPlan, h, Bind.bind] using ih old seen

theorem resizePane_layout_schedule {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {life : List Occurrence} {target : Find.FindState} {old new : Window}
    {pane : Nat}
    (name : Panes.textOf (Sessions.entryName cmd) = "resize-pane")
    (resolved : paneTargetWindow g st inv cmd = some (target, old)) (pid : target.pane = some pane)
    (window : windowById step.state old.id = some new)
    (trace : paneEvents g st inv cmd step = some life) :
    let plan := resizeLayoutPlan (Panes.scrollbarExtra g st old) (Panes.paneResizeArguments g st old cmd pane) old
    life.filterMap layoutWindow =
      if has cmd 'T' || has cmd 'M' then []
      else plan.2 ++ (if plan.1 && !(step.status == .error) then [new.id] else []) := by
  let extra := Panes.scrollbarExtra g st old
  let args := Panes.paneResizeArguments g st old cmd pane
  let plan := resizeLayoutPlan extra args old
  obtain ⟨final, events, loop, sites⟩ := resizeLoop_layout_plan g st extra args old []
  let result := if has cmd 'T' || has cmd 'M' then [] else
    events ++ (if plan.1 && !(step.status == Status.error) then [layoutChange step.state new] else [])
  have resize : resizePaneTrace g st inv cmd step = some result := by
    unfold resizePaneTrace
    by_cases mode : has cmd 'T' || has cmd 'M'
    · simp [mode, result]
    · simp only [mode, Bool.false_eq_true, ite_false, resolved, pid, Bind.bind, Option.bind_some]
      conv =>
        lhs
        arg 1
        arg 3
        tactic =>
          refine (show _ = resizeLoopAction g st extra from ?_)
          funext argument cursor
          cases argument with
          | error message => rfl
          | ok command => cases cursor.2.1.layout.exec command extra <;> rfl
      rw [loop]
      cases complete : plan.1 <;> by_cases failed : step.status = Status.error <;>
        simp [complete, failed, window, result, mode]
  have eq : result = life := by
    by_cases failed : step.status == Status.error <;> simpa [paneEvents, failed, name, resize] using trace
  rw [← eq]
  change result.filterMap layoutWindow =
    if has cmd 'T' || has cmd 'M' then []
    else plan.2 ++ (if plan.1 && !(step.status == Status.error) then [new.id] else [])
  have prefixSites : events.filterMap layoutWindow = plan.2 := by simpa [plan] using sites
  by_cases mode : has cmd 'T' || has cmd 'M'
  · simp [result, mode]
  · by_cases finalSite : plan.1 && !(step.status == Status.error) <;>
      simp [result, mode, finalSite, prefixSites, layoutChange, layoutWindow]

theorem arrange_layout_schedule {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {life : List Occurrence} {target : Find.FindState} {old new : Window}
    {name : String}
    (command : Panes.textOf (Sessions.entryName cmd) = name)
    (kind : name = "select-layout" ∨ name = "next-layout" ∨ name = "previous-layout")
    (resolved : paneTargetWindow g st inv cmd (if name == "select-layout" then .pane else .window) =
      some (target, old))
    (window : windowById step.state old.id = some new)
    (trace : paneEvents g st inv cmd step = some life) :
    life.filterMap layoutWindow =
      if step.status == .error || !named step "window-layout-changed" then []
      else if extraArrangeLayout st cmd old new name then [new.id, new.id] else [new.id] := by
  by_cases error : step.status == .error
  · rcases kind with rfl | rfl | rfl <;> simp [paneEvents, command, error] at trace <;>
      subst life <;> simp [error]
  · have arranged : arrangeTrace g st inv cmd step name = some life := by
      rcases kind with rfl | rfl | rfl <;> simpa [paneEvents, command, error] using trace
    unfold arrangeTrace at arranged
    by_cases fires : named step "window-layout-changed" = true
    · simp only [fires, Bool.not_true, Bool.false_eq_true, ite_false, Bind.bind,
        resolved, Option.bind_some, window] at arranged
      change some (fixPanes g st step.state old new (new.panes.map Pane.id) ++
        (if extraArrangeLayout st cmd old new name then
          [layoutChange step.state new, layoutChange step.state new] else [layoutChange step.state new])) =
          some life at arranged
      rw [← Option.some.inj arranged]
      cases extraArrangeLayout st cmd old new name <;>
        simp [layoutChange, layoutWindow, error, fires]
    · simp [fires] at arranged
      subst life
      simp [fires, error]

theorem swap_layout_schedule {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} {life : List Occurrence} {source target : Find.FindState} {src dst left right : Window}
    {fromPane toPane : Nat} {fromSize toSize : Nat × Nat}
    (name : Panes.textOf (Sessions.entryName cmd) = "swap-pane")
    (srcTarget : resolve g st inv cmd 's' .pane { defaultMarked := true } = some source)
    (dstTarget : paneTargetWindow g st inv cmd = some (target, dst))
    (srcWindow : (if has cmd 'U' || has cmd 'D' then some dst
      else source.window.bind (windowById st)) = some src)
    (srcPane : (if has cmd 'U' || has cmd 'D' then
      some (Panes.adjacentId dst.layout.paneIds toPane (has cmd 'D')) else source.pane) = some fromPane)
    (dstPane : target.pane = some toPane)
    (srcAfter : windowById step.state src.id = some left) (dstAfter : windowById step.state dst.id = some right)
    (size1 : paneSize g st src fromPane = some fromSize) (size2 : paneSize g st dst toPane = some toSize)
    (trace : paneEvents g st inv cmd step = some life) :
    life.filterMap layoutWindow =
      if step.status == .error || fromPane == toPane then []
      else if src.id == dst.id then [left.id] else [left.id, right.id] := by
  by_cases error : step.status == .error
  · simp [paneEvents, name, error] at trace
    subst life
    simp [error]
  · simp only [paneEvents, name, error] at trace
    unfold swapPaneTrace at trace
    simp only [srcTarget, dstTarget, dstPane, Bind.bind, Option.bind_some] at trace
    by_cases directional : has cmd 'U' || has cmd 'D' <;>
      first
      | (have sourceWindow : dst = src := by simpa [directional] using srcWindow
         have sourcePane : Panes.adjacentId dst.layout.paneIds toPane (has cmd 'D') = fromPane := by
           simpa [directional] using srcPane
         have sameWindowGuard : (src.id == dst.id) = true := by simp [sourceWindow]
         simp only [directional, ite_true, sourcePane] at trace
         rw [sourceWindow] at trace dstAfter size2)
      | (have sourceWindow : source.window.bind (windowById st) = some src := by
           simpa [directional] using srcWindow
         have sourcePane : source.pane = some fromPane := by simpa [directional] using srcPane
         simp only [directional, Bool.false_eq_true, ite_false, sourceWindow, sourcePane, Option.bind_some]
           at trace)
    all_goals
      by_cases samePane : fromPane == toPane
      · simp [samePane] at trace
        subst life
        simp [samePane, error]
      · simp only [samePane, ite_false, Bool.false_eq_true, srcAfter, dstAfter, size1, size2,
          Option.bind_some] at trace
        by_cases sameWindow : src.id == dst.id
        · simp [sameWindow] at trace
          rw [← trace]
          simp [error, samePane, sameWindow, List.filterMap_append, layoutChange, layoutWindow]
        · first
          | contradiction
          | (simp [sameWindow] at trace
             rw [← trace]
             simp [error, samePane, sameWindow, List.filterMap_append, layoutChange]
             rfl)


set_option maxRecDepth 8192
set_option maxHeartbeats 0

def resizeSame : List String := ["resize-pane", "-t", "%0"]

private theorem resizePane_state_without_arguments (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (arguments : ∀ w id, Panes.paneResizeArguments g st w cmd id = []) :
    (Panes.resizePane g st inv cmd).state = st := by
  simp only [Panes.resizePane, Panes.withWindow, Panes.withTarget, Id.run, pure]
  split
  · split
    · split
      · rfl
      · split
        · rfl
        · split <;> (try split) <;> simp [arguments, Panes.success, Panes.silentError, Panes.outside, Bind.bind, pure]
    · rfl
  · unfold Panes.failedTarget
    split <;> rfl
  · rfl

example : (sceneStep fixtureB resizeSame).map Step.state = some fixtureB := by
  let cmd := (parseWords resizeSame).getD default
  have parsed : parseWords resizeSame = some cmd := by
    have present : (parseWords resizeSame).isSome = true := by decide +kernel
    obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp present
    simp only [cmd, found, Option.getD_some]
  have session : Sessions.command (Sessions.entryName cmd) = none := by
    have absent : (Sessions.command (Sessions.entryName cmd)).isSome = false := by decide +kernel
    cases h : Sessions.command (Sessions.entryName cmd) with
    | none => rfl
    | some _ => simp [h] at absent
  have name : Panes.textOf (Panes.entryName cmd) = "resize-pane" := by decide +kernel
  have fast : Panes.zoomFastPath fixtureB cmd = true := by decide +kernel
  have toggle : Panes.isZoomToggle cmd = false := by decide +kernel
  obtain ⟨hx, hy, hU, hD, hL, hR⟩ :
      Panes.has cmd 'x' = false ∧ Panes.has cmd 'y' = false ∧ Panes.has cmd 'U' = false ∧
      Panes.has cmd 'D' = false ∧ Panes.has cmd 'L' = false ∧ Panes.has cmd 'R' = false := by
    decide +kernel
  have arguments (w : Window) (id : Nat) :
      Panes.paneResizeArguments fixtureGiven fixtureB w cmd id = [] := by
    simp [Panes.paneResizeArguments, hx, hy, hU, hD, hL, hR]
  let raw := Panes.resizePane fixtureGiven fixtureB origin cmd
  have same : raw.state = fixtureB :=
    resizePane_state_without_arguments fixtureGiven fixtureB origin cmd arguments
  have finished : (Panes.finish fixtureB "resize-pane" raw).state = fixtureB := by
    unfold Panes.finish
    split <;> simp [same, Panes.errorMayChangeState]
  change (Panes.finish fixtureB "resize-pane" (Panes.resizePane fixtureGiven fixtureB origin cmd)).state =
    fixtureB at finished
  simp only [sceneStep, parsed, Bind.bind, Option.bind_some, runCommand, Sessions.run, session,
    Option.map_none, Option.orElse, Panes.run, name, Panes.executor, Option.map_some,
    Panes.paneTransition, toggle, Bool.false_eq_true, ↓reduceIte, Panes.paneRunArgs, fast,
    Panes.decoratePaneStep, Bool.true_or, Panes.completePaneStep, finished]

example : sample fixtureB resizeSame =
    expected 0 "1" "%end" [] ["%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *"] := by
  decide +kernel

def spreadOne : List String := ["select-layout", "-E", "-t", "main:0"]

def storedLayout (st : State) : Option String :=
  (windowById st 0).map fun w => LayoutV1.print w.layout.root

example :
    (sceneStep fixtureB spreadOne >>= fun step => storedLayout step.state) = storedLayout fixtureB ∧
    sample fixtureB spreadOne =
      expected 0 "1" "%end" [] ["%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *"] := by
  decide +kernel

example :
    (sceneStep fixtureH ["rotate-window", "-t", "main:0"] >>= fun step => storedLayout step.state) ≠
      storedLayout fixtureH ∧
    sample fixtureH ["rotate-window", "-t", "main:0"] =
      expected 0 "1" "%end" [] ["%window-pane-changed @0 %0"] := by
  decide +kernel

def newPeer : List String := ["new-window", "-d", "-E", "-t", "main:1", "-n", "spare"]

def linkPeer : List String := ["link-window", "-d", "-s", "main:1", "-t", "main:2"]

def repeatedAdds : Option (List (Nat × List Bytes) × List (Nat × List Bytes)) := do
  let create ← parseWords newPeer
  let first ← runCommand fixtureGiven fixtureB origin create
  let (control, firstLines) ← transcript fixtureGiven fixtureB origin create first 11 {}
  let link ← parseWords linkPeer
  let second ← runCommand fixtureGiven first.state origin link
  let (_, secondLines) ← transcript fixtureGiven first.state origin link second 11 control
  return (firstLines, secondLines)

example : repeatedAdds = some
    ([(0, ["%begin 11 1 1", "%end 11 1 1", "%window-add @1"].map bytes)],
     [(0, ["%begin 11 2 1", "%end 11 2 1", "%window-add @1"].map bytes)]) := by
  decide +kernel


def linkThenUnlink : Option (List (Nat × List Bytes) × List (Nat × List Bytes)) := do
  let st := setup fixtureD ["new-session", "-d", "-s", "observer"]
  let st := addClient st "observer-client" (some 2)
  let add ← parseWords ["link-window", "-d", "-s", "other:0", "-t", "main:1"]
  let first ← Sessions.run fixtureGiven st origin add
  let (control, firstLines) ← transcript fixtureGiven st origin add first 11 {}
  let close ← parseWords ["unlink-window", "-t", "main:1"]
  let second ← Sessions.run fixtureGiven first.state origin close
  let (_, secondLines) ← transcript fixtureGiven first.state origin close second 11 control
  return (firstLines, secondLines)

example : linkThenUnlink = some
    ([(0, ["%begin 11 1 1", "%end 11 1 1", "%window-add @1"].map bytes),
      (1, [bytes "%window-add @1"]), (2, [bytes "%unlinked-window-add @1"])],
     [(0, ["%begin 11 2 1", "%end 11 2 1", "%window-close @1"].map bytes),
      (1, [bytes "%window-close @1"]), (2, [bytes "%unlinked-window-close @1"])]) := by
  decide +kernel

example : sample fixtureD ["split-window", "-h", "-E", "-t", "%0"] =
    expected 0 "1" "%end" []
      ["%window-pane-changed @0 %2",
       "%layout-change @0 0206,80x24,0,0{40x24,0,0,0,39x24,41,0,2} 0206,80x24,0,0{40x24,0,0,0,39x24,41,0,2} *"]
      ["%window-pane-changed @0 %2"] [0, 1] := by
  decide +kernel

example : (sceneStep fixtureB ["display-message", "hello"]).map Step.status = some .ok ∧
    sample fixtureB ["display-message", "hello"] = none := by
  decide +kernel

end Tmuxspec.Server.Events
