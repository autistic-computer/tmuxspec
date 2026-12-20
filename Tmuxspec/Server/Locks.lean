import Tmuxspec.Server.Clients

namespace Tmuxspec.Server.Locks

open Parse (bytes)
open Clients (Change unchanged changeClient clientHas setClientFlag)

inductive Scope where
  | server
  | session (id : Option Nat)
  | client (index : Nat)
deriving DecidableEq, Repr

inductive TerminalEffect where
  | stop
  | smcup
  | clear
  | e3
  | lock (payload : Bytes)
  | start
  | redraw
deriving DecidableEq, Repr

structure Result (st : State) where
  reply : Clients.Result st
  terminal : List (Nat × TerminalEffect) := []
  recalculate : Bool := false

def Result.step (r : Result st) (inv : Invocation) : Step := r.reply.step inv

def handled (name : Bytes) : Bool :=
  ["lock-server", "lock-session", "lock-client"].any (fun s => bytes s == name)

def selected (scope : Scope) (row : Client × Nat) : Bool :=
  match scope with
  | .server => row.1.session.isSome
  | .session sid => row.1.session == sid
  | .client i => row.2 == i

def capacity : Nat := 16384 - 16

def lockOne (c : Client) (command : Bytes) : Client :=
  let command := Parse.Lex.cString command
  if c.control || clientHas c "suspended" || command.isEmpty ||
      command.length + 1 > capacity then c
  else { setClientFlag c (bytes "suspended") true with lockRequest := some (command ++ [0]) }

theorem lockOne_session (c : Client) (command : Bytes) :
    (lockOne c command).session = c.session := by
  simp only [lockOne]
  split <;> rfl

theorem lockOne_lastSession (c : Client) (command : Bytes) :
    (lockOne c command).lastSession = c.lastSession := by
  simp only [lockOne]
  split <;> rfl

def lockCommand (g : Given) (st : State) (sid : Nat) : Bytes :=
  (Options.options_get_string g.catalog st.options (.session sid) (bytes "lock-command")).toOption
    |>.getD (bytes "lock -np")

def lockRow (g : Given) (st : State) (scope : Scope) (row : Client × Nat) : Client :=
  if selected scope row then
    row.1.session.elim row.1 (fun sid => lockOne row.1 (lockCommand g st sid))
  else row.1

theorem lockRow_session (g : Given) (st : State) (scope : Scope) (row : Client × Nat) :
    (lockRow g st scope row).session = row.1.session := by
  unfold lockRow
  split
  · cases h : row.1.session <;> simp [h, lockOne_session]
  · rfl

theorem lockRow_lastSession (g : Given) (st : State) (scope : Scope) (row : Client × Nat) :
    (lockRow g st scope row).lastSession = row.1.lastSession := by
  unfold lockRow
  split
  · cases row.1.session <;> simp [lockOne_lastSession]
  · rfl

def recountClient (c : Client) : Client := { c with countedExit := c.accessExit.isSome }

def recountRows (st : State) (f : Client × Nat → Client)
    (session : ∀ row, (f row).session = row.1.session)
    (last : ∀ row, (f row).lastSession = row.1.lastSession) : Change st :=
  let clients := st.clients.zipIdx.map (recountClient ∘ f)
  have source (row : Client × Nat) (member : row ∈ st.clients.zipIdx) : row.1 ∈ st.clients := by
    simpa using List.mem_map_of_mem (f := Prod.fst) member
  Clients.putClients st clients (by
    intro wf c member k reference
    obtain ⟨row, mem, rfl⟩ := List.mem_map.mp member
    exact wf.clientSessions row.1 (source row mem) k ((session row).symm.trans reference))
    (by
      intro _ wf c member k reference
      obtain ⟨row, mem, rfl⟩ := List.mem_map.mp member
      exact wf.lastSessions row.1 (source row mem) k ((last row).symm.trans reference))

def lockChanges (g : Given) (st : State) (scope : Scope) : Change st :=
  recountRows st (lockRow g st scope) (lockRow_session g st scope) (lockRow_lastSession g st scope)

def recountPending (st : State) : Change st :=
  recountRows st Prod.fst (fun _ => rfl) (fun _ => rfl)

def lockEffects (g : Given) (st : State) (scope : Scope) : List (Nat × TerminalEffect) :=
  st.clients.zipIdx.flatMap fun row =>
    let next := lockRow g st scope row
    if clientHas row.1 "suspended" then []
    else match next.lockRequest with
      | some payload =>
        if clientHas next "suspended" then
          ([.stop, .smcup, .clear, .e3, .lock payload] : List TerminalEffect).map (row.2, ·)
        else []
      | none => []

def lockSelected (g : Given) (st : State) (scope : Scope)
    (ev : List Bytes := []) : Result st :=
  if st.clients.zipIdx.any (fun row => selected scope row && !row.1.control &&
      !clientHas row.1 "suspended" && row.1.session.isNone) then
    ⟨Clients.outside st "terminal lock without session", [], false⟩
  else
    ⟨{ change := lockChanges g st scope, events := ev },
      lockEffects g st scope, true⟩

def run (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option (Result st) := Id.run do
  let name := Sessions.entryName cmd
  if !handled name then return none
  if name == bytes "lock-client" then
    return some (match Clients.lookupClient g st inv (Sessions.flag cmd 't') with
      | .error err => ⟨Clients.fail st err, [], false⟩
      | .ok (i, _) => lockSelected g st (.client i) (Clients.events
          (Sessions.automaticHook g st inv {} "after-lock-client")))
  if name == bytes "lock-session" then
    return some (match Sessions.resolve g st inv (Sessions.flag cmd 't') .session with
      | .error err => ⟨Clients.failed st err, [], false⟩
      | .ok target => lockSelected g st (.session target.session) (Clients.events
          (Sessions.automaticHook g st inv target "after-lock-session")))
  return some (lockSelected g st .server (Clients.events
    (Sessions.automaticHook g st inv {} "after-lock-server")))

def deadline (g : Given) (st : State) (s : Session) (now : Nat) : Option Nat :=
  let seconds := Sessions.optionNumber g st (.session s.id) "lock-after-time"
  if s.attached == 0 || seconds ≤ 0 then none else some (now + seconds.toNat)

def editTimer (st : State) (sid : Nat) (f : Session → Session)
    (id : ∀ s, (f s).id = s.id) (name : ∀ s, (f s).name = s.name)
    (links : ∀ s, (f s).links = s.links) (valid : ∀ s, s.Valid → (f s).Valid)
    (count : ∀ s, (f s).attached = s.attached)
    (group : ∀ s, (f s).group = s.group := by intro _; rfl)
    (pos : ∀ s, (f s).groupPosition = s.groupPosition := by intro _; rfl) : Change st :=
  Clients.mapSessions st (fun s => if s.id == sid then f s else s)
    (by intro s; split; exact id s; rfl)
    (by intro s; split; exact name s; rfl)
    (by intro s; split; exact links s; rfl)
    (by intro s _ hs; split; exact valid s hs; exact hs)
    (by intro s; split; exact count s; rfl)
    (by intro s; split; exact group s; rfl)
    (by intro s; split; exact pos s; rfl)

def activity (g : Given) (st : State) (sid now : Nat) : Change st :=
  editTimer st sid (fun s => { s with activity := now, lockDeadline := deadline g st s now })
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ v => ⟨v.linkOrder, v.currentLink, v.lastWindows⟩) (fun _ => rfl)

def rebase (first : Change st) (r : Clients.Result first.state) : Clients.Result st :=
  { change := first.next r.change, status := r.status, lines := r.lines, error := r.error
    current := r.current, events := r.events, output := r.output, deferredSizes := r.deferredSizes
    appliedSizes := r.appliedSizes }

def clearDeadline (st : State) (sid : Nat) : Change st :=
  editTimer st sid (fun s => { s with lockDeadline := none })
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ v => ⟨v.linkOrder, v.currentLink, v.lastWindows⟩) (fun _ => rfl)

def expire (g : Given) (st : State) (sid now : Nat) : Result st :=
  match sessionById st sid with
  | none => ⟨Clients.success (unchanged st), [], false⟩
  | some s =>
    if s.lockDeadline.any (· ≤ now) then
      let clear := clearDeadline st sid
      if s.attached == 0 then ⟨Clients.success clear, [], false⟩
      else
        let result := lockSelected g clear.state (.session (some sid))
        { reply := rebase clear result.reply
          terminal := result.terminal, recalculate := result.recalculate }
    else ⟨Clients.success (unchanged st), [], false⟩

def wake (c : Client) (now : Nat) (live : Bool) : Client :=
  { setClientFlag c (bytes "suspended") false with
    lockRequest := none
    countedExit := !live || c.accessExit.isSome
    activity := if live then now else c.activity }

def unlock (g : Given) (st : State) (i now : Nat) (liveTTY : Bool) (payloadLength : Nat := 0) :
    Result st := Id.run do
  if payloadLength != 0 then return ⟨Clients.outside st "nonempty unlock protocol payload", [], false⟩
  let some c := st.clients[i]? | return ⟨Clients.success (unchanged st), [], false⟩
  if !clientHas c "suspended" then return ⟨Clients.success (unchanged st), [], false⟩
  let sid := c.session
  let live := liveTTY && sid.isSome
  let edited := changeClient st i (fun c => wake c now live)
  if live then
    let peers := recountPending edited.state
    let updated := edited.next (peers.next (activity g peers.state (sid.getD 0) now))
    return ⟨Clients.success updated, [(i, .start), (i, .redraw)], true⟩
  return ⟨Clients.success edited, [], false⟩

def resize (g : Given) (st : State) : Clients.Result st :=
  match Clients.planResize g st (st.windows.map Window.id) with
  | .error reason => Clients.outside st reason
  | .ok plan =>
    let immediate := plan.filter (fun (id, size) => Clients.manualSize g st id &&
      (windowById st id).any (fun w => Formats.floatingWindowSize w != size))
    let deferred := plan.filter (fun (id, _) => !Clients.manualSize g st id)
    let (change, ev) := Clients.applyResizePlan st immediate (some g)
    { change, events := Clients.events ev, deferredSizes := some deferred
      appliedSizes := immediate.map Prod.fst }

def withResize (result : Result st) (recalculate : (s : State) → Clients.Result s) : Result st :=
  if result.recalculate then
    let reply := result.reply
    let resized := recalculate reply.change.state
    let finished := rebase reply.change resized
    { result with
      reply := { finished with
        current := reply.current
        lines := reply.lines ++ resized.lines
        events := resized.events ++ reply.events
        output := reply.output ++ resized.output }
      recalculate := false }
  else result

end Tmuxspec.Server.Locks
