import Tmuxspec.Server.Clients
import Tmuxspec.Server.GroupsLifetimeThm

namespace Tmuxspec.Server.Clients

inductive DispositionAction where
  | keep
  | move (destination : Nat)
  | exit
deriving DecidableEq

structure ClientIdentityWF (st : State) : Prop where
  distinct : (st.clients.map Client.created).Nodup
  bounded : ∀ c ∈ st.clients, c.created ≤ st.clock

theorem restoreExitingClients_created (before after : State) (keepSession : Bool) :
    (restoreExitingClients before after keepSession).state.clients.map Client.created =
      before.clients.map Client.created := by
  change (before.clients.map _).map Client.created = _
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  cases found : after.clients.find? (fun live => live.created == c.created && live.name == c.name) with
  | none => simp [found, exitingClient, sessionExit]
  | some live =>
    have same : (live.created == c.created && live.name == c.name) = true :=
      List.find?_some (p := fun row : Client => row.created == c.created && row.name == c.name) found
    have same : live.created = c.created := beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).1
    simpa [Function.comp_def, found] using same

@[simp] theorem scheduleSessionExits_sameClientCount (g : Given) (name : Bytes) {st : State}
    (result : Result st) (count : result.change.state.clients.length = st.clients.length) :
    scheduleSessionExits g name result = result := by
  simp [scheduleSessionExits, count]

theorem scheduleSessionExits_clientIdentityWF (g : Given) (name : Bytes) {st : State}
    (result : Result st) (before : ClientIdentityWF st)
    (after : ClientIdentityWF result.change.state) :
    ClientIdentityWF (scheduleSessionExits g name result).change.state := by
  unfold scheduleSessionExits
  split
  · change ClientIdentityWF (restoreExitingClients st result.change.state (name == Parse.bytes "detach-client")).state
    have created := restoreExitingClients_created st result.change.state (name == Parse.bytes "detach-client")
    refine ⟨created.symm ▸ before.distinct, ?_⟩
    intro c live
    have hc : c.created ∈ st.clients.map Client.created :=
      created ▸ List.mem_map_of_mem live
    obtain ⟨old, member, stamp⟩ := List.mem_map.mp hc
    change c.created ≤ max st.clock result.change.state.clock
    exact stamp ▸ Nat.le_trans (before.bounded old member) (Nat.le_max_left _ _)
  · exact after

def dispositionAction (g : Given) (st : State) (sid : Nat) (c : Client) : DispositionAction :=
  if c.session == some sid then
    let (primary, fallback) := sessionDisposition g st sid
    let destination := (survivingId st sid primary).orElse fun _ =>
      if clientHas c "no-detach-on-destroy" then survivingId st sid fallback else none
    destination.elim .exit .move
  else .keep

def afterDisposition (sid : Nat) (deferExit : Bool) (c : Client) :
    DispositionAction → Option Client
  | .keep => some { c with lastSession := c.lastSession.filter (· != sid) }
  | .move destination => some { c with session := some destination, lastSession := none, focused := true }
  | .exit =>
    if deferExit then
      some { c with
        session := none
        lastSession := none
        accessExit := some (c.accessExit.getD [])
        returnCode := 0
        countedExit := true
        detachNoticePending := true }
    else none

theorem dispositionFrame_trans {a b c : State} {pin : Option Nat}
    (ab : Groups.DispositionFrame pin a b) (bc : Groups.DispositionFrame pin b c) :
    Groups.DispositionFrame pin a c :=
  .trans ab bc

theorem recount_dispositionFrame (st : State) (clients : List Client) {pin : Option Nat} :
    Groups.DispositionFrame pin st (recount { st with clients }) :=
  .metadata (fun s => { s with attached := attachedCount clients s.id }) rfl (fun _ => rfl)

theorem finishDisposition_frame (st : State) {pin : Option Nat} :
    Groups.DispositionFrame pin st (finishDisposition st) :=
  recount_dispositionFrame st _

theorem finishDisposition_clientsWF (st : State) : ClientsWF (finishDisposition st) := by
  apply recount_clientsWF
  intro c hc id ref
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp hc
  exact List.contains_iff_mem.mp (Option.filter_eq_some_iff.mp ref).2

theorem finishDisposition_eq_self {st : State} (wf : ClientsWF st) :
    finishDisposition st = st := by
  have clients : (st.clients.map fun c =>
      { c with lastSession := c.lastSession.filter (st.sessions.map Session.id).contains }) = st.clients := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro c mem
    cases found : c.lastSession with
    | none => cases c; simp_all
    | some sid =>
      have live := List.contains_iff_mem.mpr (wf.lastSessions c mem sid found)
      cases c
      simp_all [Option.filter]
  have sessions : (st.sessions.map fun s => { s with attached := attachedCount st.clients s.id }) =
      st.sessions := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro s mem
    have count := wf.counts s mem
    cases s
    simp_all
  unfold finishDisposition recount
  simp only [clients, sessions]

theorem killSession_finishDisposition (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (clients : ClientsWF st) :
    let raw := (killSession g st inv cmd).change.state
    ClientsWF raw ∧ finishDisposition raw = raw := by
  let raw := (killSession g st inv cmd).change
  have hf := raw.clientsWF wf clients
  exact ⟨hf, finishDisposition_eq_self hf⟩

theorem finishDisposition_wellFormed {st : State} (wf : WellFormed st) :
    WellFormed (finishDisposition st) := by
  apply Sessions.OpenWF.close
  apply Groups.dispositionFrame_open (Sessions.OpenWF.of_wellFormed wf []) (finishDisposition_frame st (pin := none)) (pinned := by simp)
  intro c hc id ref
  obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hc
  obtain ⟨row, hrs, key⟩ := wf.clientSessions old mem id ref
  exact ⟨_, List.mem_map_of_mem hrs, key⟩

theorem touchDispositionSession_frame (st : State) (id : Nat) {pin : Option Nat} :
    Groups.DispositionFrame pin st (touchDispositionSession st id) := by
  refine .metadata (fun s => if s.id == id then { s with activity := st.clock + 1 } else s) rfl ?_
  intro s
  by_cases eq : s.id == id <;> simp [eq]

theorem touchDispositionSession_clients (moves : List (Client × Nat)) (st : State) :
    (moves.foldl (fun state (_, id) => touchDispositionSession state id) st).clients = st.clients := by
  induction moves generalizing st with
  | nil => rfl
  | cons move rest ih =>
    rw [List.foldl_cons, ih]
    rfl

theorem touchDispositionSession_foldFrame (moves : List (Client × Nat)) (st : State)
    {pin : Option Nat} :
    Groups.DispositionFrame pin st (moves.foldl (fun state (_, id) => touchDispositionSession state id) st) := by
  induction moves generalizing st with
  | nil => exact .metadata id (by simp) (fun _ => rfl)
  | cons move rest ih =>
    exact dispositionFrame_trans (touchDispositionSession_frame st move.2) (ih _)

theorem disposeSessionClients_ids (g : Given) (st : State) (sid : Nat) (deferExit : Bool) :
    (disposeSessionClients g st sid deferExit).1.sessions.map Session.id = st.sessions.map Session.id := by
  have same (moves : List (Client × Nat)) (state : State) :
      (moves.foldl (fun state (_, id) => touchDispositionSession state id) state).sessions.map Session.id =
        state.sessions.map Session.id := by
    induction moves generalizing state with
    | nil => rfl
    | cons move rest ih =>
      rw [List.foldl_cons, ih]
      simp only [touchDispositionSession, List.map_map]
      apply List.map_congr_left
      intro row _
      dsimp only [Function.comp_def]
      split <;> rfl
  unfold disposeSessionClients
  exact (same _ _).trans (recount_ids _)

theorem dispositionClients_sessions (g : Given) (st : State) (sid : Nat) (deferExit : Bool)
    (refs : ∀ c ∈ st.clients, ∀ id, c.session = some id → ∃ s ∈ st.sessions, s.id = id) :
    ∀ c ∈ dispositionClients g st sid deferExit, ∀ id, c.session = some id →
      id ≠ sid ∧ ∃ s ∈ st.sessions, s.id = id := by
  intro c hc id ref
  obtain ⟨old, mem, edit⟩ := List.mem_filterMap.mp hc
  cases hd : sessionDisposer g st sid old with
  | none =>
    cases deferExit <;> simp [hd, Option.orElse] at edit
    cases edit
    cases ref
  | some next =>
    have edited : sessionDisposer g st sid old = some c := by
      simpa [hd, Option.orElse] using congrArg (fun x : Option Client => x) edit
    unfold sessionDisposer at edited
    rcases dispose_properties edited with ⟨same, diff, _⟩ | ⟨_, key, eq, live⟩
    · have r := same.symm.trans ref
      exact ⟨fun e => diff (e ▸ r), refs old mem id r⟩
    · cases Option.some.inj (eq.symm.trans ref)
      have hit := live.elim survivingId_live survivingId_live
      obtain ⟨s, hs, hid⟩ := hit
      obtain ⟨present, neq⟩ := List.mem_filter.mp hs
      exact ⟨by simpa [hid] using neq, s, present, hid⟩

private theorem disposeSessionClients_frameContract (g : Given) (st : State) (sid : Nat) (deferExit : Bool)
    {pin : Option Nat} :
    let next := (disposeSessionClients g st sid deferExit).1
    Groups.DispositionFrame pin st next ∧
      ((∀ c ∈ st.clients, ∀ id, c.session = some id → ∃ s ∈ st.sessions, s.id = id) →
        ∀ c ∈ next.clients, ∀ id, c.session = some id → id ≠ sid ∧ ∃ s ∈ st.sessions, s.id = id) := by
  let clients := dispositionClients g st sid deferExit
  let initial := recount { st with clients }
  refine ⟨dispositionFrame_trans (recount_dispositionFrame st clients)
    (touchDispositionSession_foldFrame _ initial), ?_⟩
  intro refs
  have same : (disposeSessionClients g st sid deferExit).1.clients = clients :=
    touchDispositionSession_clients _ initial
  rw [same]
  exact dispositionClients_sessions g st sid deferExit refs

theorem dispositionEdit (g : Given) (st : State) (sid : Nat) (deferExit : Bool) (c : Client) :
      (sessionDisposer g st sid c).orElse (fun _ => afterDisposition sid deferExit c .exit) =
        afterDisposition sid deferExit c (dispositionAction g st sid c) ∧
      (if c.session == some sid then
        ((sessionDisposer g st sid c).bind Client.session).map (c, ·) else none).isSome =
        (match dispositionAction g st sid c with | .move _ => true | _ => false) := by
  cases picked : sessionDisposition g st sid with
  | mk primary fallback =>
    cases attached : (c.session == some sid) with
    | false => simp [sessionDisposer, dispositionAction, disposeClient, attached, afterDisposition]
    | true =>
      simp only [sessionDisposer, dispositionAction, disposeClient, picked, attached, ite_true]
      generalize ((survivingId st sid primary).orElse (fun _ =>
        if clientHas c "no-detach-on-destroy" then survivingId st sid fallback else none)) = chosen
      cases chosen <;> simp [afterDisposition, Option.orElse]

theorem dispositionEdits (g : Given) (st : State) (sid : Nat) (deferExit : Bool) :
    let action := dispositionAction g st sid
    let next := disposeSessionClients g st sid deferExit
    next.1.clients = st.clients.filterMap (fun c => afterDisposition sid deferExit c (action c)) ∧
      next.2 = st.clients.countP (fun c => match action c with | .move _ => true | _ => false) := by
  refine ⟨?_, ?_⟩
  · unfold disposeSessionClients
    dsimp only
    rw [touchDispositionSession_clients]
    change dispositionClients g st sid deferExit = _
    unfold dispositionClients
    apply congrArg (fun f : Client → Option Client => st.clients.filterMap f)
    funext c
    exact (dispositionEdit g st sid deferExit c).1
  · unfold disposeSessionClients
    dsimp only
    rw [List.length_filterMap_eq_countP]
    congr 1
    funext c
    exact (dispositionEdit g st sid deferExit c).2

theorem disposeSessionClients_rawWF (g : Given) (st : State) (sid : Nat) (deferExit : Bool)
    (before : ClientsWF st) :
    let next := (disposeSessionClients g st sid deferExit).1
    ClientsWF next ∧ ∀ c ∈ next.clients, c.lastSession ≠ some sid := by
  let edited := recount { st with clients := dispositionClients g st sid deferExit }
  let project := fun s : Session => (s.id, s.attached)
  have touch (xs : List (Client × Nat)) (a : State) :
      ((xs.foldl (fun state (_, id) => touchDispositionSession state id) a).sessions.map project) =
        a.sessions.map project := by
    induction xs generalizing a with
    | nil => rfl
    | cons row rest ih =>
      rw [List.foldl_cons, ih]
      simp only [touchDispositionSession, List.map_map]
      apply congrArg (fun f => a.sessions.map f)
      funext s
      dsimp only [Function.comp_def]
      split <;> rfl
  let next := (disposeSessionClients g st sid deferExit).1
  have projected : next.sessions.map project = edited.sessions.map project := touch _ edited
  have keys : next.sessions.map Session.id = st.sessions.map Session.id := by
    have same := congrArg (List.map Prod.fst) projected
    simp only [List.map_map, project, Function.comp_def] at same
    change next.sessions.map Session.id = (recount { st with clients := dispositionClients g st sid deferExit }).sessions.map Session.id at same
    simpa only [recount_ids] using same
  have last (c : Client) (mem : c ∈ next.clients) (id : Nat) (ref : c.lastSession = some id) :
      id ∈ st.sessions.map Session.id ∧ id ≠ sid := by
    rw [(dispositionEdits g st sid deferExit).1] at mem
    obtain ⟨old, present, edit⟩ := List.mem_filterMap.mp mem
    cases action : dispositionAction g st sid old with
    | keep =>
      simp only [action, afterDisposition, Option.some.injEq] at edit
      subst c
      have facts := Option.filter_eq_some_iff.mp ref
      exact ⟨before.lastSessions old present id facts.1, by simpa using facts.2⟩
    | move dest =>
      simp only [action, afterDisposition, Option.some.injEq] at edit
      subst c
      cases ref
    | exit =>
      cases deferExit <;> simp [action, afterDisposition] at edit
      subst c
      cases ref
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c hc id ref
    rw [keys]
    exact (last c hc id ref).1
  · intro s hs
    have pair := List.mem_map_of_mem (f := project) hs
    rw [projected] at pair
    obtain ⟨row, hr, matching⟩ := List.mem_map.mp pair
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp hr
    have edit : next.clients = edited.clients := touchDispositionSession_clients _ edited
    have id := congrArg Prod.fst matching
    have count := congrArg Prod.snd matching
    change old.id = s.id at id
    change attachedCount edited.clients old.id = s.attached at count
    rw [edit, ← id]
    exact count.symm
  · intro c hc ref
    exact (last c hc sid ref).2 rfl

theorem disposeSessionClients_identityWF (g : Given) (st : State) (sid : Nat) (deferExit : Bool)
    (before : ClientIdentityWF st) :
    ClientIdentityWF (disposeSessionClients g st sid deferExit).1 := by
  let edit := fun c => afterDisposition sid deferExit c (dispositionAction g st sid c)
  have preserves (old c : Client) (chosen : edit old = some c) : c.created = old.created := by
    unfold edit at chosen
    cases action : dispositionAction g st sid old with
    | keep | move _ => simp [action, afterDisposition] at chosen; cases chosen; rfl
    | exit =>
      cases deferExit <;> simp [action, afterDisposition] at chosen
      cases chosen
      rfl
  have sub (xs : List Client) :
      ((xs.filterMap edit).map Client.created).Sublist (xs.map Client.created) := by
    induction xs with
    | nil => exact .slnil
    | cons head tail ih =>
      cases ed : edit head with
      | none => simpa [ed] using ih.cons head.created
      | some next =>
        simpa [ed, preserves _ _ ed] using ih.cons_cons head.created
  have tick (xs : List (Client × Nat)) (state : State) :
      state.clock ≤ (xs.foldl (fun state (_, id) => touchDispositionSession state id) state).clock := by
    induction xs generalizing state with
    | nil => exact Nat.le_refl _
    | cons row rest ih =>
      rw [List.foldl_cons]
      obtain ⟨old, id⟩ := row
      exact Nat.le_trans (Nat.le_succ _) (ih (touchDispositionSession state id))
  let next := (disposeSessionClients g st sid deferExit).1
  have roster : next.clients = st.clients.filterMap edit := (dispositionEdits g st sid deferExit).1
  have clock : st.clock ≤ next.clock :=
    tick _ (recount { st with clients := dispositionClients g st sid deferExit })
  refine ⟨?_, ?_⟩
  · rw [roster]
    exact (sub _).nodup before.distinct
  · intro c hc
    rw [roster] at hc
    obtain ⟨old, mem, chosen⟩ := List.mem_filterMap.mp hc
    rw [preserves old c chosen]
    exact Nat.le_trans (before.bounded old mem) clock

theorem disposeSessionClients_contract (g : Given) (st : State) (sid : Nat) (deferExit : Bool)
    {pin : Option Nat} :
    let next := disposeSessionClients g st sid deferExit
    let action := dispositionAction g st sid
    (Groups.DispositionFrame pin st next.1 ∧
      ((∀ c ∈ st.clients, ∀ id, c.session = some id → ∃ s ∈ st.sessions, s.id = id) →
        ∀ c ∈ next.1.clients, ∀ id, c.session = some id → id ≠ sid ∧ ∃ s ∈ st.sessions, s.id = id)) ∧
      next.1.clients = st.clients.filterMap (fun c => afterDisposition sid deferExit c (action c)) ∧
      next.2 = st.clients.countP (fun c => match action c with | .move _ => true | _ => false) :=
  ⟨disposeSessionClients_frameContract g st sid deferExit, dispositionEdits g st sid deferExit⟩

theorem killOne_dispositionEdits (g : Given) (st : State) (sid : Nat) :
    (killOne st sid (sessionDisposition g st sid).1 (sessionDisposition g st sid).2).state.clients =
      st.clients.filterMap (fun c => afterDisposition sid false c (dispositionAction g st sid c)) := by
  rw [← (dispositionEdits g st sid false).1]
  unfold killOne disposeSessionClients
  dsimp only
  rw [touchDispositionSession_clients]
  change st.clients.filterMap (sessionDisposer g st sid) = dispositionClients g st sid false
  unfold dispositionClients
  congr 1
  funext c
  cases sessionDisposer g st sid c <;> rfl

def indexedDisposition (g : Given) (st : State) (sid : Nat) (rows : List (Nat × Client)) :
    List (Nat × Client) :=
  rows.filterMap fun (index, c) =>
    (afterDisposition sid false c (dispositionAction g st sid c)).map (index, ·)

def visitExitLines (g : Given) (st : State) (sid : Nat) (rows : List (Nat × Client)) :
    List (Nat × Bytes) :=
  rows.filterMap fun (index, c) =>
    match dispositionAction g st sid c with
    | .exit => some (index, Parse.bytes "%exit")
    | _ => none

def visitKillEvents (g : Given) (st : State) (s : Session) (rows : List (Nat × Client)) : List Bytes :=
  let moves := rows.countP fun (_, c) =>
    match dispositionAction g st s.id c with | .move _ => true | _ => false
  let exits := visitExitLines g st s.id rows
  let killed := (Sessions.destroySession st s).2
  let groupEvent := if s.group.isSome then ["session-removed-from-group"] else []
  events (List.replicate moves "client-session-changed" ++ killed.take 1 ++ groupEvent ++
    killed.drop 1 ++ List.replicate exits.length "client-closed")

def replayDispositionVisits (g : Given) :
    List (State × Session) → List (Nat × Client) → List (Nat × Client) × List Bytes × List (Nat × Bytes)
  | [], rows => (rows, [], [])
  | (st, s) :: rest, rows =>
    let (kept, events, output) := replayDispositionVisits g rest (indexedDisposition g st s.id rows)
    (kept, visitKillEvents g st s rows ++ events, visitExitLines g st s.id rows ++ output)

def sessionRemovalState (g : Given) (st : State) (sid : Nat) : State :=
  let (primary, fallback) := sessionDisposition g st sid
  let moves := st.clients.filterMap fun c =>
    if c.session == some sid then (sessionDisposer g st sid c).bind fun next =>
      next.session.map (c, ·)
    else none
  let dropped := killOne st sid primary fallback
  (moves.foldl (fun (acc : Change st) (c, destination) =>
    acc.next (updateSession g acc.state destination c none false true)) dropped).state

def killSelectedVisits (g : Given) (filter : Option Bytes) : List Nat → State → List (State × Session)
  | [], _ => []
  | sid :: rest, st =>
    match sessionById st sid with
    | none => killSelectedVisits g filter rest st
    | some s =>
      if filter.elim true (fun input => (expandFor g st {} (Sessions.sessionScope s) input).any Sessions.formatTrue)
      then (st, s) :: killSelectedVisits g filter rest (sessionRemovalState g st s.id)
      else killSelectedVisits g filter rest st

def killSessionVisits (g : Given) (st : State) (s : Session) (cmd : Parse.Cmd) : List (State × Session) :=
  let ids :=
    if Sessions.has cmd 'a' then (st.sessions.filter (·.id != s.id)).map Session.id
    else if Sessions.has cmd 'g' && s.group.isSome then
      (sortBy (fun a b => a.groupPosition ≤ b.groupPosition) (st.sessions.filter (·.group == s.group))).map Session.id
    else [s.id]
  killSelectedVisits g (Sessions.flag cmd 'f') ids st

def originalClientDisposition (g : Given) :
    List (State × Session) → Nat → Client → List (Nat × Nat × DispositionAction)
  | [], _, _ => []
  | (st, s) :: rest, index, c =>
    let action := dispositionAction g st s.id c
    (index, s.id, action) :: ((afterDisposition s.id false c action).elim []
      (originalClientDisposition g rest index))

theorem originalClientDisposition_exit {g : Given} {visits : List (State × Session)}
    {rows : List (Nat × Client)} {index sid : Nat} {c : Client}
    (row : (index, c) ∈ rows)
    (exit : (index, sid, .exit) ∈ originalClientDisposition g visits index c) :
    (index, Parse.bytes "%exit") ∈ (replayDispositionVisits g visits rows).2.2 := by
  induction visits generalizing rows c with
  | nil => simp [originalClientDisposition] at exit
  | cons visit rest ih =>
    obtain ⟨st, s⟩ := visit
    let action := dispositionAction g st s.id c
    change (index, sid, .exit) ∈ (index, s.id, action) :: _ at exit
    change _ ∈ visitExitLines g st s.id rows ++
      (replayDispositionVisits g rest (indexedDisposition g st s.id rows)).2.2
    cases chosen : action with
    | exit =>
      apply List.mem_append_left
      exact List.mem_filterMap.mpr ⟨(index, c), row, by
        simpa only [visitExitLines, action] using congrArg (fun a =>
          match a with | .exit => some (index, Parse.bytes "%exit") | _ => none) chosen⟩
    | keep | move _ =>
      have tail := (List.mem_cons.mp exit).resolve_left (by simp [chosen])
      let next := (afterDisposition s.id false c action).getD c
      have edit : afterDisposition s.id false c action = some next := by
        simp [next, chosen, afterDisposition]
      rw [edit] at tail
      exact List.mem_append_right _ (ih (List.mem_filterMap.mpr ⟨(index, c), row,
        by simp [indexedDisposition, ← show action = dispositionAction g st s.id c from rfl, edit]⟩) tail)

theorem killSelected_disposition {g : Given} {st : State} {filter : Option Bytes} {ids : List Nat}
    {original : List (Nat × Client)} {change : Change st} {ev : List Bytes} {out : List (Nat × Bytes)}
    (aligned : original.map Prod.snd = st.clients)
    (ran : killSelected g st filter ids original = .ok (change, ev, out)) :
    ∃ visits : List (State × Session), visits = killSelectedVisits g filter ids st ∧
      (visits.map (fun (_, s) => s.id)).Sublist ids ∧
      (∀ v ∈ visits, sessionById v.1 v.2.id = some v.2) ∧
      let replay := replayDispositionVisits g visits original
      replay.1.map Prod.snd = change.state.clients ∧ replay.2.1 = ev ∧ replay.2.2 = out := by
  change killSelected.go g filter st original ids = .ok (change, ev, out) at ran
  induction ids generalizing st original ev out with
  | nil =>
    cases ran
    exact ⟨[], rfl, .slnil, by simp, aligned, rfl, rfl⟩
  | cons sid rest ih =>
    have skip (ran : killSelected.go g filter st original rest = .ok (change, ev, out))
        (trace : killSelectedVisits g filter rest st = killSelectedVisits g filter (sid :: rest) st) :
        ∃ visits : List (State × Session), visits = killSelectedVisits g filter (sid :: rest) st ∧
          (visits.map (fun (_, s) => s.id)).Sublist (sid :: rest) ∧
          (∀ v ∈ visits, sessionById v.1 v.2.id = some v.2) ∧
          let replay := replayDispositionVisits g visits original
          replay.1.map Prod.snd = change.state.clients ∧ replay.2.1 = ev ∧ replay.2.2 = out := by
      obtain ⟨visits, exactVisits, order, snapshots, replay⟩ := ih aligned ran
      exact ⟨visits, exactVisits.trans trace, .cons _ order, snapshots, replay⟩
    rw [killSelected.go] at ran
    cases found : sessionById st sid with
    | none => exact skip (by simpa [found] using ran) (by simp [killSelectedVisits, found])
    | some s =>
      have key := (Sessions.session_lookup found).2
      subst sid
      rw [found] at ran
      let sid := s.id
      let action := dispositionAction g st sid
      let dispose := sessionDisposer g st sid
      let moved := original.filterMap fun (_, c) =>
        if c.session == some sid then (dispose c).bind (fun next => next.session.map (c, ·)) else none
      let kept := original.filterMap fun (i, c) => (dispose c).map (i, ·)
      let gone := original.filter fun (_, c) => (dispose c).isNone
      let chosen := sessionDisposition g st sid
      let dropped := killOne st sid chosen.1 chosen.2
      let stage := moved.foldl (fun (acc : Change st) (c, destination) =>
        acc.next (updateSession g acc.state destination c none false true)) dropped
      have stageState : sessionRemovalState g st sid = stage.state := by
        have moves : (st.clients.filterMap fun c =>
            if c.session == some sid then (dispose c).bind (fun next => next.session.map (c, ·)) else none) = moved := by
          rw [← aligned]
          simp only [moved, List.filterMap_map, Function.comp_def]
        unfold sessionRemovalState
        cases selected : sessionDisposition g st sid with
        | mk primary fallback =>
          dsimp only
          rw [show sessionDisposer g st sid = dispose from rfl, moves]
          simp [stage, dropped, chosen, selected]
      let killed := (Sessions.destroySession st s).2
      let groupEvent := if s.group.isSome then ["session-removed-from-group"] else []
      have exactClient (c : Client) : dispose c = afterDisposition sid false c (action c) := by
        have edit := (dispositionEdit g st sid false c).1
        change (dispose c).orElse (fun _ => none) = _ at edit
        cases h : dispose c <;> simpa [h, Option.orElse] using edit
      have keptEq : kept = indexedDisposition g st sid original := by
        unfold kept indexedDisposition
        apply congrArg (fun f : Nat × Client → Option (Nat × Client) => original.filterMap f)
        funext row
        obtain ⟨i, c⟩ := row
        exact congrArg (Option.map (i, ·)) (exactClient c)
      have foldClients (xs : List (Client × Nat)) (acc : Change st) :
          (xs.foldl (fun (acc : Change st) (c, destination) =>
            acc.next (updateSession g acc.state destination c none false true)) acc).state.clients =
            acc.state.clients := by
        induction xs generalizing acc with
        | nil => rfl
        | cons x xs ih => rw [List.foldl_cons, ih]; rfl
      have stageClients : kept.map Prod.snd = stage.state.clients := by
        rw [show stage.state.clients = dropped.state.clients from foldClients _ _]
        rw [show dropped.state.clients = st.clients.filterMap dispose from rfl, ← aligned]
        simp only [kept, List.map_filterMap, List.filterMap_map, Function.comp_def, Option.map_map]
        apply congrArg (fun f => original.filterMap f)
        funext row
        obtain ⟨i, c⟩ := row
        cases dispose c <;> rfl
      have exits : gone.map (fun (i, _) => (i, Parse.bytes "%exit")) = visitExitLines g st sid original := by
        rw [show gone = original.filter (fun (_, c) => (dispose c).isNone) from rfl]
        rw [← List.filterMap_eq_map, List.filterMap_filter]
        apply congrArg (fun f => original.filterMap f)
        funext row
        obtain ⟨i, c⟩ := row
        dsimp only
        change (if (dispose c).isNone then some (i, Parse.bytes "%exit") else none) =
          (match action c with | .exit => some (i, Parse.bytes "%exit") | _ => none)
        cases selectedAction : action c <;> simp [exactClient c, selectedAction, afterDisposition]
      have movesCount : moved.length = original.countP (fun (_, c) =>
          match action c with | .move _ => true | _ => false) := by
        unfold moved
        rw [List.length_filterMap_eq_countP]
        apply congrArg (fun f => original.countP f)
        funext row
        obtain ⟨i, c⟩ := row
        simpa only [Option.map_bind, Function.comp_def] using (dispositionEdit g st sid false c).2
      have moveEvents : moved.map (fun _ => "client-session-changed") =
          List.replicate moved.length "client-session-changed" := by
        exact List.map_const'
      have exitEvents : gone.map (fun _ => "client-closed") = List.replicate
          (visitExitLines g st sid original).length "client-closed" := by
        rw [List.map_const', ← exits, List.length_map]
      have enter (path :
          (do
            let (tail, ev, out) ← killSelected.go g filter stage.state kept rest
            pure (stage.next tail,
              events (moved.map (fun _ => "client-session-changed") ++ killed.take 1 ++ groupEvent ++
                killed.drop 1 ++ gone.map (fun _ => "client-closed")) ++ ev,
              gone.map (fun row : Nat × Client => (row.1, Parse.bytes "%exit")) ++ out)) = .ok (change, ev, out))
          (trace : killSelectedVisits g filter (s.id :: rest) st =
            (st, s) :: killSelectedVisits g filter rest stage.state) :
          ∃ visits : List (State × Session), visits = killSelectedVisits g filter (s.id :: rest) st ∧
            (visits.map fun (_, s) => s.id).Sublist (s.id :: rest) ∧
            (∀ v ∈ visits, sessionById v.1 v.2.id = some v.2) ∧
            let replay := replayDispositionVisits g visits original
            replay.1.map Prod.snd = change.state.clients ∧ replay.2.1 = ev ∧ replay.2.2 = out := by
        cases tailRan : killSelected.go g filter stage.state kept rest with
        | error error => simp [tailRan, Bind.bind, Except.bind] at path
        | ok next =>
          obtain ⟨tail, events, output⟩ := next
          obtain ⟨visits, exactVisits, order, snapshots, roster, evEq, outEq⟩ := ih stageClients tailRan
          simp only [tailRan, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at path
          cases path
          refine ⟨(st, s) :: visits, ?_, .cons_cons _ order, ?_, ?_⟩
          · rw [trace, exactVisits]
          · intro v present
            rcases List.mem_cons.mp present with rfl | later
            · exact found
            · exact snapshots v later
          · change ((replayDispositionVisits g visits (indexedDisposition g st sid original)).1.map Prod.snd = _) ∧
              (visitKillEvents g st s original ++ (replayDispositionVisits g visits
                (indexedDisposition g st sid original)).2.1 = _) ∧
              (visitExitLines g st sid original ++ (replayDispositionVisits g visits
                (indexedDisposition g st sid original)).2.2 = _)
            rw [← keptEq]
            refine ⟨roster, ?_, ?_⟩
            · simp only [evEq, visitKillEvents, moveEvents, movesCount, exitEvents, killed, groupEvent, sid, action]
            · rw [outEq, exits]
      cases selected : filter with
      | none =>
        simpa only [selected] using enter (by simpa only [selected] using ran)
          (by simp [killSelectedVisits, found, selected, show sessionRemovalState g st s.id = stage.state from stageState])
      | some input =>
        cases expanded : expandFor g st {} (Sessions.sessionScope s) input with
        | none =>
          simp only [selected, expanded] at ran
          change Except.error "format expansion" = .ok (change, ev, out) at ran
          cases ran
        | some value =>
          cases matched : Sessions.formatTrue value with
          | false =>
            simpa only [selected] using skip (by simpa [selected, expanded, matched, Bind.bind, Except.bind] using ran)
              (by simp [killSelectedVisits, found, selected, expanded, matched])
          | true =>
            simpa only [selected] using enter (by simpa only [selected, expanded, matched, Bool.not_true,
              Bool.false_eq_true, ite_false] using ran)
              (by simp [killSelectedVisits, found, selected, expanded, matched,
                show sessionRemovalState g st s.id = stage.state from stageState])

end Tmuxspec.Server.Clients
