import Tmuxspec.Server.Locks
import Tmuxspec.Server.ClientsThm

namespace Tmuxspec.Server.Locks

theorem lockRow_control {g : Given} {st : State} {scope : Scope} {row : Client × Nat}
    (control : selected scope row = true → row.1.control = true) :
    lockRow g st scope row = row.1 := by
  unfold lockRow
  split
  · rename_i h
    cases row.1.session <;> simp [lockOne, control h]
  · rfl

theorem lockChanges_control (g : Given) (st : State) (scope : Scope)
    (controls : ∀ row ∈ st.clients.zipIdx, selected scope row = true → row.1.control = true) :
    (lockChanges g st scope).state = (recountPending st).state ∧ lockEffects g st scope = [] := by
  have same : ∀ row ∈ st.clients.zipIdx, lockRow g st scope row = row.1 :=
    fun row member => lockRow_control (controls row member)
  constructor
  · have clients : st.clients.zipIdx.map (recountClient ∘ lockRow g st scope) =
        st.clients.zipIdx.map (recountClient ∘ Prod.fst) := by
      apply List.map_congr_left
      intro row member
      simp [Function.comp_def, same row member]
    simp only [lockChanges, recountPending, recountRows, Clients.putClients, clients]
  · unfold lockEffects
    apply List.flatMap_eq_nil_iff.mpr
    intro row member
    rw [same row member]
    split
    · rfl
    · rename_i awake
      cases h : row.1.lockRequest <;> simp [awake, h]

theorem lock_control_noop (g : Given) (st : State) (scope : Scope)
    (ev : List Bytes)
    (controls : ∀ row ∈ st.clients.zipIdx, selected scope row = true → row.1.control = true) :
    let result := lockSelected g st scope ev
    result.reply.change.state = (recountPending st).state ∧
      result.terminal = [] ∧ result.recalculate = true := by
  have noTerminal : st.clients.zipIdx.any (fun row => selected scope row && !row.1.control &&
      !Clients.clientHas row.1 "suspended" && row.1.session.isNone) = false := by
    rw [Bool.eq_false_iff]
    intro found
    obtain ⟨row, member, ok⟩ := List.any_eq_true.mp found
    have included : selected scope row = true := by
      cases h : selected scope row <;> simp_all
    simp [controls row member included] at ok
  have unchanged := lockChanges_control g st scope controls
  simp [lockSelected, noTerminal, unchanged.1, unchanged.2]

theorem run_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {result : Result st} (ran : run g st inv cmd = some result) (wf : WellFormed st) :
    WellFormed (result.step inv).state :=
  result.reply.change.wellFormed wf

theorem run_clientsWF {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {result : Result st} (ran : run g st inv cmd = some result)
    (wf : WellFormed st) (cf : Clients.ClientsWF st) : Clients.ClientsWF (result.step inv).state :=
  result.reply.change.clientsWF wf cf

theorem unlock_wellFormed (g : Given) (st : State) (i now : Nat) (live : Bool) (size : Nat)
    (wf : WellFormed st) : WellFormed (unlock g st i now live size).reply.change.state :=
  (unlock g st i now live size).reply.change.wellFormed wf

theorem unlock_clientsWF (g : Given) (st : State) (i now : Nat) (live : Bool) (size : Nat)
    (wf : WellFormed st) (cf : Clients.ClientsWF st) :
    Clients.ClientsWF (unlock g st i now live size).reply.change.state :=
  (unlock g st i now live size).reply.change.clientsWF wf cf

open Parse (bytes)
open Clients (clientHas setClientFlag)

inductive CommandScope (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Scope → Prop where
  | server (entry : Sessions.entryName cmd = bytes "lock-server") : CommandScope g st inv cmd .server
  | client {i : Nat} {c : Client}
      (entry : Sessions.entryName cmd = bytes "lock-client")
      (target : Clients.lookupClient g st inv (Sessions.flag cmd 't') = .ok (i, c)) :
      CommandScope g st inv cmd (.client i)
  | session {target : Find.FindState}
      (entry : Sessions.entryName cmd = bytes "lock-session")
      (resolved : Sessions.resolve g st inv (Sessions.flag cmd 't') .session = .ok target) :
      CommandScope g st inv cmd (.session target.session)

theorem run_scope {g st inv cmd scope} (input : CommandScope g st inv cmd scope) :
    ∃ ev, run g st inv cmd = some (lockSelected g st scope ev) := by
  cases input with
  | server entry =>
    have handledServer : handled (bytes "lock-server") = true := by decide +kernel
    have notClient : (bytes "lock-server" == bytes "lock-client") = false := by decide +kernel
    have notSession : (bytes "lock-server" == bytes "lock-session") = false := by decide +kernel
    exact ⟨Clients.events (Sessions.automaticHook g st inv {} "after-lock-server"),
      by simp [run, entry, handledServer, notClient, notSession]⟩
  | client entry target =>
    have handledClient : handled (bytes "lock-client") = true := by decide +kernel
    exact ⟨Clients.events (Sessions.automaticHook g st inv {} "after-lock-client"),
      by simp [run, entry, handledClient, target]⟩
  | @session target entry resolved =>
    have handledSession : handled (bytes "lock-session") = true := by decide +kernel
    have notClient : (bytes "lock-session" == bytes "lock-client") = false := by decide +kernel
    exact ⟨Clients.events (Sessions.automaticHook g st inv target "after-lock-session"),
      by simp [run, entry, handledSession, notClient, resolved]⟩

def InvalidSelection (st : State) (scope : Scope) : Bool :=
  st.clients.zipIdx.any (fun row => selected scope row && !row.1.control &&
    !clientHas row.1 "suspended" && row.1.session.isNone)

def SelectionDefined (st : State) (scope : Scope) : Prop :=
  ∀ row ∈ st.clients.zipIdx, selected scope row = true → row.1.control = false →
    clientHas row.1 "suspended" = false → row.1.session.isSome = true

theorem selection_defined {st : State} {scope : Scope} (defined : SelectionDefined st scope) :
    InvalidSelection st scope = false := by
  apply Bool.eq_false_iff.mpr
  intro invalid
  obtain ⟨row, member, h⟩ := List.any_eq_true.mp invalid
  cases hs : row.1.session with
  | none =>
    simp [hs, Bool.and_eq_true, and_assoc] at h
    obtain ⟨included, terminal, awake⟩ := h
    simpa [hs] using defined row member included terminal awake
  | some _ => simp [hs] at h

def payloadFor (c : Client) (raw : Bytes) : Option Bytes :=
  let command := Parse.Lex.cString raw
  if c.control || clientHas c "suspended" || command.isEmpty ||
      command.length + 1 > capacity then none else some (command ++ [0])

def eligiblePayload (g : Given) (st : State) (scope : Scope) (row : Client × Nat) : Option Bytes :=
  if selected scope row then row.1.session.bind (fun sid => payloadFor row.1 (lockCommand g st sid))
  else none

def markLocked (c : Client) (payload : Bytes) : Client :=
  { setClientFlag c (bytes "suspended") true with lockRequest := some payload }

def terminalSequence (i : Nat) (payload : Bytes) : List (Nat × TerminalEffect) :=
  ([.stop, .smcup, .clear, .e3, .lock payload] : List TerminalEffect).map (i, ·)

theorem markLocked_suspended (c : Client) (payload : Bytes) :
    clientHas (markLocked c payload) "suspended" = true := by
  simp only [markLocked, clientHas, setClientFlag, ↓reduceIte]
  split <;> simp_all

theorem lockRow_exact (g : Given) (st : State) (scope : Scope) (row : Client × Nat) :
    lockRow g st scope row = (eligiblePayload g st scope row).elim row.1 (markLocked row.1) := by
  by_cases included : selected scope row = true
  · cases session : row.1.session with
    | none => simp [lockRow, eligiblePayload, included, session]
    | some sid =>
      simp only [lockRow, eligiblePayload, included, ↓reduceIte, session,
        Option.elim_some, Option.bind_some, lockOne, payloadFor]
      split <;> rfl
  · simp [lockRow, eligiblePayload, included]

theorem eligiblePayload_awake {g st scope row payload}
    (h : eligiblePayload g st scope row = some payload) :
    clientHas row.1 "suspended" = false := by
  cases awake : clientHas row.1 "suspended" with
  | false => rfl
  | true =>
    by_cases member : selected scope row = true <;>
      cases sess : row.1.session <;> simp [eligiblePayload, payloadFor, member, sess, awake] at h

theorem lockEffects_exact (g : Given) (st : State) (scope : Scope) :
    lockEffects g st scope = st.clients.zipIdx.flatMap (fun row =>
      (eligiblePayload g st scope row).elim [] (terminalSequence row.2)) := by
  simp only [lockEffects, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro row member
  rw [lockRow_exact]
  cases h : eligiblePayload g st scope row with
  | none =>
    simp only [Option.elim_none]
    split
    · rfl
    · rename_i awake
      cases pending : row.1.lockRequest <;> simp [pending, awake]
  | some payload =>
    have pending : (markLocked row.1 payload).lockRequest = some payload := rfl
    simp [eligiblePayload_awake h, markLocked_suspended, pending, terminalSequence]

theorem lockChanges_clients (g : Given) (st : State) (scope : Scope) :
    (lockChanges g st scope).state.clients = st.clients.zipIdx.map (fun row =>
      recountClient ((eligiblePayload g st scope row).elim row.1 (markLocked row.1))) := by
  change st.clients.zipIdx.map (recountClient ∘ lockRow g st scope) = _
  apply List.map_congr_left
  intro row _
  rw [Function.comp_apply, lockRow_exact]

theorem lockSelected_exact (g : Given) (st : State) (scope : Scope) (ev : List Bytes)
    (valid : InvalidSelection st scope = false) :
    let out := lockSelected g st scope ev
    out.reply.status = .ok ∧ out.recalculate = true ∧
    out.reply.change.state.clients = st.clients.zipIdx.map (fun row =>
      recountClient ((eligiblePayload g st scope row).elim row.1 (markLocked row.1))) ∧
    out.terminal = st.clients.zipIdx.flatMap (fun row =>
      (eligiblePayload g st scope row).elim [] (terminalSequence row.2)) := by
  unfold InvalidSelection at valid
  simp [lockSelected, valid, lockChanges_clients, lockEffects_exact]

theorem run_locks_exact {g st inv cmd scope} (input : CommandScope g st inv cmd scope)
    (valid : SelectionDefined st scope) :
    ∃ out : Result st, run g st inv cmd = some out ∧ out.reply.status = .ok ∧
      out.recalculate = true ∧
      out.reply.change.state.clients = st.clients.zipIdx.map (fun row =>
        recountClient ((eligiblePayload g st scope row).elim row.1 (markLocked row.1))) ∧
      out.terminal = st.clients.zipIdx.flatMap (fun row =>
        (eligiblePayload g st scope row).elim [] (terminalSequence row.2)) := by
  obtain ⟨ev, dispatch⟩ := run_scope input
  exact ⟨_, dispatch, lockSelected_exact g st scope ev (selection_defined valid)⟩

theorem resize_clients (g : Given) (st : State) :
    (resize g st).change.state.clients = st.clients := by
  unfold resize
  split
  · rfl
  · rename_i plan _
    exact (Clients.applyResizePlan_frame st _ (some g)).1

theorem withResize_clients {st : State} (out : Result st)
    (resizer : (s : State) → Clients.Result s)
    (frame : ∀ s, (resizer s).change.state.clients = s.clients) :
    (withResize out resizer).reply.change.state.clients = out.reply.change.state.clients := by
  unfold withResize
  split
  · exact frame _
  · rfl

theorem withResize_wellFormed {st : State} (out : Result st)
    (resizer : (s : State) → Clients.Result s) (wf : WellFormed st) :
    WellFormed (withResize out resizer).reply.change.state :=
  (withResize out resizer).reply.change.wellFormed wf

theorem withResize_clientsWF {st : State} (out : Result st)
    (resizer : (s : State) → Clients.Result s) (wf : WellFormed st) (cf : Clients.ClientsWF st) :
    Clients.ClientsWF (withResize out resizer).reply.change.state :=
  (withResize out resizer).reply.change.clientsWF wf cf

theorem expire_wellFormed (g : Given) (st : State) (sid now : Nat) (wf : WellFormed st) :
    WellFormed (expire g st sid now).reply.change.state :=
  (expire g st sid now).reply.change.wellFormed wf

theorem expire_clientsWF (g : Given) (st : State) (sid now : Nat)
    (wf : WellFormed st) (cf : Clients.ClientsWF st) :
    Clients.ClientsWF (expire g st sid now).reply.change.state :=
  (expire g st sid now).reply.change.clientsWF wf cf

theorem expire_empty (g : Given) (st : State) (sid now due : Nat) (s : Session)
    (found : sessionById st sid = some s) (deadline : s.lockDeadline = some due)
    (elapsed : due ≤ now) (empty : s.attached = 0) :
    let out := expire g st sid now
    out.reply.change.state = (clearDeadline st sid).state ∧
      out.terminal = [] ∧ out.recalculate = false := by
  simp [expire, found, deadline, elapsed, empty, Clients.success]

theorem expire_locks_exact (g : Given) (st : State) (sid now due : Nat) (s : Session)
    (found : sessionById st sid = some s) (deadline : s.lockDeadline = some due)
    (elapsed : due ≤ now) (occupied : s.attached ≠ 0) :
    let out := expire g st sid now
    let scope := Scope.session (some sid)
    out.reply.status = .ok ∧ out.recalculate = true ∧
    out.reply.change.state.clients = st.clients.zipIdx.map (fun row =>
      recountClient ((eligiblePayload g st scope row).elim row.1 (markLocked row.1))) ∧
    out.terminal = st.clients.zipIdx.flatMap (fun row =>
      (eligiblePayload g st scope row).elim [] (terminalSequence row.2)) := by
  let before := (clearDeadline st sid).state
  have valid : InvalidSelection before (.session (some sid)) = false := by
    apply Bool.eq_false_iff.mpr
    intro someInvalid
    obtain ⟨row, _, h⟩ := List.any_eq_true.mp someInvalid
    cases hs : row.1.session <;> simp [selected, hs] at h
  have exactLock := lockSelected_exact g before (.session (some sid)) [] valid
  have payloads (row : Client × Nat) :
      eligiblePayload g before (.session (some sid)) row =
      eligiblePayload g st (.session (some sid)) row := by
    rfl
  have clients : (clearDeadline st sid).state.clients = st.clients := rfl
  simpa [expire, found, deadline, elapsed, occupied, rebase, Clients.Change.next,
    before, payloads, clients] using exactLock

theorem run_withResize_control {g st inv cmd scope} {i : Nat} {c : Client}
    (input : CommandScope g st inv cmd scope) (client : st.clients[i]? = some c)
    (control : c.control = true) :
    ∃ out : Result st, run g st inv cmd = some out ∧
      ((withResize out (resize g)).reply.change.state.clients[i]? = some c ∨
       (withResize out (resize g)).reply.change.state.clients[i]? = some (recountClient c)) := by
  obtain ⟨ev, dispatch⟩ := run_scope input
  refine ⟨_, dispatch, ?_⟩
  rw [withResize_clients _ _ (resize_clients g)]
  unfold lockSelected
  split
  · exact Or.inl client
  · right
    change (st.clients.zipIdx.map (recountClient ∘ lockRow g st scope))[i]? = _
    simp only [List.getElem?_map, List.getElem?_zipIdx, client, Option.map_some,
      Function.comp_apply, Nat.zero_add]
    rw [lockRow_control (fun _ => control)]

theorem run_withResize_control_stable {g st inv cmd scope} {i : Nat} {c : Client}
    (input : CommandScope g st inv cmd scope) (client : st.clients[i]? = some c)
    (control : c.control = true) (cached : c.countedExit = c.accessExit.isSome) :
    ∃ out : Result st, run g st inv cmd = some out ∧
      (withResize out (resize g)).reply.change.state.clients[i]? = some c := by
  obtain ⟨out, ran, h⟩ := run_withResize_control input client control
  have same : recountClient c = c := by
    cases c
    simp_all [recountClient]
  exact ⟨out, ran, h.elim id (fun hs => hs.trans (congrArg some same))⟩

theorem run_controls_recalculate {g st inv cmd scope}
    (input : CommandScope g st inv cmd scope)
    (controls : ∀ row ∈ st.clients.zipIdx, selected scope row = true → row.1.control = true)
    (resizer : (s : State) → Clients.Result s) :
    ∃ out : Result st, run g st inv cmd = some out ∧ out.recalculate = true ∧ out.terminal = [] ∧
      (withResize out resizer).reply.change.state =
        (resizer (recountPending st).state).change.state := by
  obtain ⟨ev, dispatch⟩ := run_scope input
  have h := lock_control_noop g st scope ev controls
  refine ⟨_, dispatch, h.2.2, h.2.1, ?_⟩
  simp only [withResize, h.2.2, ↓reduceIte, rebase, Clients.Change.next]
  exact congrArg (fun s => (resizer s).change.state) h.1

theorem unlock_client_state (g : Given) (st : State) (i now : Nat) (liveTTY : Bool) (c : Client)
    (client : st.clients[i]? = some c) (suspended : clientHas c "suspended" = true) :
    let live := liveTTY && c.session.isSome
    let out := unlock g st i now liveTTY
    out.reply.status = .ok ∧
    out.reply.change.state.clients[i]? = some (wake c now live) ∧
    out.terminal = (if live then [(i, .start), (i, .redraw)] else []) ∧
    out.recalculate = live := by
  cases live : liveTTY && c.session.isSome with
  | false =>
    simp [unlock, client, suspended, live, Clients.success, Clients.changeClient, Clients.modifyClient,
      Clients.putClients, Clients.recount, wake, setClientFlag]
  | true =>
    simp [unlock, client, suspended, live, Clients.success, Clients.changeClient, Clients.modifyClient,
      Clients.putClients, Clients.recount, Clients.Change.next, activity, editTimer,
      Clients.mapSessions, recountPending, recountRows, wake, recountClient, setClientFlag,
      List.getElem?_zipIdx, Function.comp_def]

theorem unlock_clears (g : Given) (st : State) (i now : Nat) (liveTTY : Bool) (c : Client)
    (client : st.clients[i]? = some c) (suspended : clientHas c "suspended" = true) :
    ∃ awake, (unlock g st i now liveTTY).reply.change.state.clients[i]? = some awake ∧
      awake.lockRequest = none ∧ clientHas awake "suspended" = false := by
  refine ⟨_, (unlock_client_state g st i now liveTTY c client suspended).2.1, rfl, ?_⟩
  simp [wake, clientHas, setClientFlag, List.contains_iff_mem, List.mem_filter]

theorem run_lock_then_unlock {g st inv cmd scope} {i : Nat} {c : Client} {payload : Bytes}
    (input : CommandScope g st inv cmd scope) (valid : SelectionDefined st scope)
    (client : st.clients[i]? = some c) (eligible : eligiblePayload g st scope (c, i) = some payload)
    (now : Nat) (liveTTY : Bool) :
    ∃ out : Result st, ∃ awake, run g st inv cmd = some out ∧
      out.reply.change.state.clients[i]? = some (recountClient (markLocked c payload)) ∧
      (unlock g out.reply.change.state i now liveTTY).reply.change.state.clients[i]? = some awake ∧
      awake.lockRequest = none ∧ clientHas awake "suspended" = false := by
  obtain ⟨out, ran, _, _, clients, _⟩ := run_locks_exact input valid
  have locked : out.reply.change.state.clients[i]? = some (recountClient (markLocked c payload)) := by
    simp [clients, List.getElem?_zipIdx, client, eligible]
  obtain ⟨awake, woke, cleared, flag⟩ := unlock_clears g out.reply.change.state i now liveTTY
    _ locked (markLocked_suspended c payload)
  exact ⟨out, awake, ran, locked, woke, cleared, flag⟩

end Tmuxspec.Server.Locks
