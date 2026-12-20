import Tmuxspec.Server.ExecDispositionRenumberThm

namespace Tmuxspec.Server.Exec

open Sessions (session_lookup)

private def countedRoster (st : State) : List (Nat × Nat) :=
  st.sessions.map fun row => (row.id, row.attached)

private def ClientRosterFrame (old new : State) : Prop :=
  new.clients = old.clients ∧ countedRoster new = countedRoster old

private theorem clientWF_of_rosterFrame {a b : State} (frame : ClientRosterFrame a b) (wf : Clients.ClientsWF a) :
    Clients.ClientsWF b := by
  refine ⟨?_, ?_⟩
  · intro c mem sid ref
    rw [frame.1] at mem
    have ids := congrArg (List.map Prod.fst) frame.2
    simp only [countedRoster, List.map_map, Function.comp_def] at ids
    change sid ∈ b.sessions.map Session.id
    exact ids.symm ▸ wf.lastSessions c mem sid ref
  · intro s mem
    have pair := List.mem_map_of_mem (f := fun row : Session => (row.id, row.attached)) mem
    change (s.id, s.attached) ∈ countedRoster b at pair
    rw [frame.2] at pair
    obtain ⟨old, present, same⟩ := List.mem_map.mp pair
    have id : old.id = s.id := congrArg Prod.fst same
    have count : old.attached = s.attached := congrArg Prod.snd same
    simpa only [frame.1, id, count] using wf.counts old present

private theorem mapClientRosterFrame (state : State) (edit : Session → Session)
    (preserve : ∀ s ∈ state.sessions, ((edit s).id, (edit s).attached) = (s.id, s.attached)) :
    ClientRosterFrame state { state with sessions := state.sessions.map edit } := by
  refine ⟨rfl, ?_⟩
  simp only [countedRoster, List.map_map]
  exact List.map_congr_left preserve

private theorem replaceClientRosterFrame (state : State) (s : Session) (wf : Clients.ClientsWF state)
    (count : s.attached = Clients.attachedCount state.clients s.id) :
    ClientRosterFrame state (replaceSession state s) := by
  apply mapClientRosterFrame
  intro old present
  have attached := wf.counts old present
  by_cases key : old.id = s.id
  · simp [key, attached, count]
  · simp [key]

private theorem transClientRosterFrame {a b c : State} (x : ClientRosterFrame a b) (y : ClientRosterFrame b c) :
    ClientRosterFrame a c := ⟨y.1.trans x.1, y.2.trans x.2⟩

private theorem releaseClientRosterFrame (state : State) (wid : Nat) (pin : Option Nat) :
    ClientRosterFrame state (Sessions.releaseWindow state wid pin).1 := by
  unfold Sessions.releaseWindow
  split <;> exact ⟨rfl, rfl⟩

private theorem selectClientRosterFrame (state : State) (row : Session) (slot : Nat) (wf : Clients.ClientsWF state)
    (count : row.attached = Clients.attachedCount state.clients row.id) :
    ClientRosterFrame state (Sessions.select state row slot).1 := by
  unfold Sessions.select
  split
  · exact ⟨rfl, rfl⟩
  · rename_i neq
    simpa [ClientRosterFrame, countedRoster, tick, Sessions.selectIndex, neq] using replaceClientRosterFrame state { row with
      current := slot
      windowActivity := ((do
        let time ← some (state.nextWindow, state.clock + 1)
        let link ← linkAt row slot
        return (link.window, time) :: row.windowActivity.filter (·.1 != link.window)
        : Option _).getD row.windowActivity)
      lastWindows := row.current :: Sessions.eraseHistory (Sessions.eraseHistory row.lastWindows slot) row.current
    } wf count

private theorem clearAlertsClientRosterFrame (state : State) (wid : Nat) : ClientRosterFrame state (Groups.clearAlertsOn state wid) :=
  mapClientRosterFrame state _ (fun _ _ => rfl)

private theorem selectSlotClientRosterFrame (state : State) (row : Session) (slot : Nat) (wf : Clients.ClientsWF state)
    (count : row.attached = Clients.attachedCount state.clients row.id) :
    ClientRosterFrame state (Groups.selectSlot state row slot).1 := by
  unfold Groups.selectSlot
  split
  · split
    · exact ⟨rfl, rfl⟩
    · exact transClientRosterFrame (selectClientRosterFrame state row slot wf count) (clearAlertsClientRosterFrame _ _)
  · exact ⟨rfl, rfl⟩

private theorem renumberOneClientRosterFrame (g : Given) (state : State) (s : Session)
    (wf : Clients.ClientsWF state) (counts : s.attached = Clients.attachedCount state.clients s.id) :
    ClientRosterFrame state (Groups.renumberOne g state s) := by
  have ren : ClientRosterFrame state (Sessions.renumber g state s) := by
    unfold Sessions.renumber
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · exact replaceClientRosterFrame _ _ wf counts
  unfold Groups.renumberOne
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ren
    · rename_i row found
      exact transClientRosterFrame ren (replaceClientRosterFrame _ _ (clientWF_of_rosterFrame ren wf)
        ((clientWF_of_rosterFrame ren wf).counts row (session_lookup found).1))

private theorem renumberGroup_clientsWF (g : Given) (state : State) (sid : Nat) (wf : Clients.ClientsWF state) :
    Clients.ClientsWF (Groups.renumberGroup g state sid) := by
  have loop (rows : List Session) (state : State) (wf : Clients.ClientsWF state)
      (counts : ∀ s ∈ rows, s.attached = Clients.attachedCount state.clients s.id) :
      Clients.ClientsWF (rows.foldl (Groups.renumberOne g) state) := by
    induction rows generalizing state with
    | nil => exact wf
    | cons head rest ih =>
      rw [List.foldl_cons]
      have row := renumberOneClientRosterFrame g state head wf (counts head (by simp))
      exact ih _ (clientWF_of_rosterFrame row wf) (fun s hs => by rw [row.1]; exact counts s (by simp [hs]))
  unfold Groups.renumberGroup
  cases found : sessionById state sid with
  | none => exact wf
  | some s =>
    dsimp only
    split
    · exact wf
    · exact loop _ _ wf (fun peer hp => wf.counts peer
        ((Groups.mem_peers_iff (session_lookup found).1).mp hp).1)

private theorem syncFrom_clientsWF (state : State) (sid : Nat) (pin : Option Nat)
    (wf : Clients.ClientsWF state) : Clients.ClientsWF (Groups.syncFrom state sid pin).1 := by
  have drained (state : State) (sid : Nat) (kept : List Winlink) (pin : Option Nat) (links : List Winlink) :
      ClientRosterFrame state (Groups.drainLinks state sid kept pin links).1 := by
    induction links generalizing state with
    | nil => exact ⟨rfl, rfl⟩
    | cons link rest ih =>
      rw [Groups.drainLinks]
      exact transClientRosterFrame (releaseClientRosterFrame state link.window _) (ih _)
  have syncOne (state : State) (src dst : Nat) (pin : Option Nat) (wf : Clients.ClientsWF state) :
      ClientRosterFrame state (Groups.syncOne state src dst pin).1 := by
    unfold Groups.syncOne
    split
    · exact ⟨rfl, rfl⟩
    · split
      · rename_i source receiver _ recv
        split
        · exact ⟨rfl, rfl⟩
        · let picked := (Groups.chooseOldCurrent source receiver).elim
            (state, []) (Groups.selectSlot state receiver)
          have first : ClientRosterFrame state picked.1 := by
            unfold picked
            cases Groups.chooseOldCurrent source receiver
            · exact ⟨rfl, rfl⟩
            · exact selectSlotClientRosterFrame state receiver _ wf (wf.counts receiver (session_lookup recv).1)
          have pickedWF := clientWF_of_rosterFrame first wf
          change ClientRosterFrame state (match sessionById picked.1 src, sessionById picked.1 dst with
            | some owner, some peer =>
              let rebuilt := Groups.rebuildPeer picked.1 owner peer pin
              (rebuilt.1, picked.2 ++ rebuilt.2)
            | _, _ => picked).1
          split
          · rename_i owner peer _ peerFound
            apply transClientRosterFrame first
            unfold Groups.rebuildPeer
            split
            · exact ⟨rfl, rfl⟩
            · rename_i link _
              let updated := Groups.rebuildSession owner peer link
              have counts := pickedWF.counts peer (session_lookup peerFound).1
              have row := replaceClientRosterFrame picked.1 updated pickedWF counts
              have invalidated : ClientRosterFrame (replaceSession picked.1 updated)
                  (Groups.invalidateLinks (replaceSession picked.1 updated) peer.id) := by
                let edit := fun row : Session =>
                  { row with dormantMark := row.dormantMark.filter (fun mark => mark.1.session != peer.id) }
                exact ⟨rfl, (mapClientRosterFrame (replaceSession picked.1 updated) edit (fun _ _ => rfl)).2⟩
              exact transClientRosterFrame (transClientRosterFrame row invalidated) (drained _ _ _ _ _)
          · exact first
      · exact ⟨rfl, rfl⟩
  have loop (peers : List Session) (acc : State × List Groups.Event) (wf : Clients.ClientsWF acc.1) :
      Clients.ClientsWF (peers.foldl (fun (state, events) peer =>
        let (next, emitted) := Groups.syncOne state sid peer.id pin
        (next, events ++ emitted)) acc).1 := by
    induction peers generalizing acc with
    | nil => exact wf
    | cons peer rest ih =>
      rw [List.foldl_cons]
      exact ih _ (clientWF_of_rosterFrame (syncOne acc.1 sid peer.id pin wf) wf)
  unfold Groups.syncFrom
  split
  · exact wf
  · exact loop _ _ wf

private theorem detachedSlot_clientsWF (state : State) (s : Session) (link : Winlink) (pin : Option Nat)
    (wf : Clients.ClientsWF state) (mem : s ∈ state.sessions) (many : s.links.length ≠ 1) :
    Clients.ClientsWF (Groups.detachedSlot state s link pin).1 := by
  have keepCount := wf.counts s mem
  have dropping (state : State) (r : Session) (wf : Clients.ClientsWF state)
      (count : r.attached = Clients.attachedCount state.clients r.id) :
      ClientRosterFrame state (Sessions.dropLink state r link pin).1 := by
    unfold Sessions.dropLink
    exact transClientRosterFrame (replaceClientRosterFrame state (Sessions.eraseLink r link.index) wf count)
      (releaseClientRosterFrame _ _ _)
  have preserved : ClientRosterFrame state (Sessions.detach state s link pin).1 := by
    unfold Sessions.detach
    simp only [beq_iff_eq, many, ite_false]
    split
    · split
      · rename_i index _
        let chosen := Sessions.select state s index
        have first := selectClientRosterFrame state s index wf keepCount
        have count : chosen.2.1.attached = Clients.attachedCount chosen.1.clients chosen.2.1.id := by
          have clients : chosen.1.clients = state.clients := first.1
          rw [clients]
          unfold chosen Sessions.select
          split
          · exact keepCount
          · rename_i different
            simpa [Sessions.selectIndex, different] using keepCount
        exact transClientRosterFrame first (dropping chosen.1 chosen.2.1 (clientWF_of_rosterFrame first wf) count)
      · exact dropping state s wf keepCount
    · exact dropping state s wf keepCount
  unfold Groups.detachedSlot
  dsimp only
  let base := (Sessions.detach state s link pin).1
  let stage := Groups.eraseSlotAlerts base s.id link.index
  have alerts : ClientRosterFrame base stage := by
    apply mapClientRosterFrame
    intro row _
    split <;> rfl
  generalize (if (Sessions.detach state s link pin).2.contains "session-window-changed" then
    (sessionById (Sessions.detach state s link pin).1 s.id).bind
      (fun live => linkAt live live.current) else none) = current
  cases current with
  | none => exact clientWF_of_rosterFrame (transClientRosterFrame preserved alerts) wf
  | some link => exact clientWF_of_rosterFrame (transClientRosterFrame (transClientRosterFrame preserved alerts) (clearAlertsClientRosterFrame stage link.window)) wf

private theorem linkDispositionView_clientsWF (g : Given) (deferExit : Bool) (state : State) (s : Session) (link : Winlink) (pin : Option Nat)
    (wf : Clients.ClientsWF state) (mem : s ∈ state.sessions) :
    Clients.ClientsWF (linkDispositionView g deferExit state s link pin).1 := by
  unfold linkDispositionView
  split
  · have raw := destroyGroup_rawClientsWF g state s pin deferExit wf
    have view := destroyGroup_disposition g deferExit state s pin
    cases ran : Groups.destroyGroup state s pin (some (windowSessionDispose g deferExit)) with
    | error reason => simp [ran, Sessions.Outcomes] at raw
    | ok output =>
      obtain ⟨next, events⟩ := output
      rw [ran] at raw view
      exact view.1 ▸ raw.1
  · rename_i many
    exact syncFrom_clientsWF _ _ _ (detachedSlot_clientsWF state s link pin wf mem many)

private theorem detachLink_clientsWF (g : Given) (deferExit : Bool) (st : State) (s : Session)
    (link : Winlink) (pin : Option Nat) (before : Clients.ClientsWF st) (live : s ∈ st.sessions) :
    Sessions.Outcomes (Groups.detachLink st s link pin (some (windowSessionDispose g deferExit)))
      (fun out => Clients.ClientsWF out.1) (fun _ => False) :=
  (detachLink_disposition g deferExit st s link pin).mono
    (fun _ step => step.1.symm ▸ linkDispositionView_clientsWF g deferExit st s link pin before live)
    (fun _ impossible => impossible)

theorem killWindowId_rawClientsWF (g : Given) (st : State) (wid : Nat) (rekey deferExit : Bool)
    (before : Clients.ClientsWF st) :
    Sessions.Outcomes (Groups.killWindowId g st wid rekey (some (windowSessionDispose g deferExit)))
      (fun out => Clients.ClientsWF out.1 ∧ Clients.finishDisposition out.1 = out.1)
      (fun _ => False) := by
  have host (wid sid fuel : Nat) (state : State) (wf : Clients.ClientsWF state) :
      Clients.ClientsWF (hostedDispositionVisits g deferExit wid sid (some wid) fuel state).1 := by
    induction fuel generalizing state with
    | zero => exact wf
    | succ fuel ih =>
      rw [hostedDispositionVisits]
      cases found : sessionById state sid with
      | none => exact wf
      | some s =>
        dsimp only
        cases foundLink : s.links.find? (·.window == wid) with
        | none => exact wf
        | some link => exact ih _ (linkDispositionView_clientsWF g deferExit state s link (some wid) wf (session_lookup found).1)
  have visits (ids : List Nat) (state : State) (wf : Clients.ClientsWF state) :
      Clients.ClientsWF (windowRemovalVisits g deferExit wid rekey ids state).1 := by
    induction ids generalizing state with
    | nil => exact wf
    | cons id rest ih =>
      rw [windowRemovalVisits]
      apply ih
      unfold windowDispositionVisit
      cases found : sessionById state id with
      | none => exact wf
      | some current =>
        dsimp only
        split
        · exact wf
        · have after := host wid current.id current.links.length state wf
          cases rekey
          · exact after
          · exact renumberGroup_clientsWF g _ _ after
  let view := windowRemovalVisits g deferExit wid rekey (st.sessions.map Session.id) st
  refine (killWindowId_disposition g deferExit st wid rekey).mono (fun out exactOut => ?_)
    (fun _ impossible => impossible)
  have wf := clientWF_of_rosterFrame (releaseClientRosterFrame view.1 wid none) (visits _ st before)
  change Clients.ClientsWF (Sessions.releaseWindow
    (windowRemovalVisits g deferExit wid rekey (st.sessions.map Session.id) st).1 wid).1 at wf
  rw [← exactOut.1] at wf
  exact ⟨wf, Clients.finishDisposition_eq_self wf⟩

theorem killGroupedAll_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat) (deferExit : Bool) (before : Clients.ClientsWF st) :
    Sessions.Outcomes (Sessions.killGroupedAll g st inv cmd s wid
        (dispose := some (windowSessionDispose g deferExit)))
      (fun raw => Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state)
      Sessions.DeferredOutside := by
  let dispose := some (windowSessionDispose g deferExit)
  have one (state : State) (window : Nat) (wf : Clients.ClientsWF state) :
      Clients.ClientsWF (removedWindowState g deferExit state window) := by
    have preserved := killWindowId_rawClientsWF g state window false deferExit wf
    have projected := removedWindowState_eq g deferExit state window
    cases ran : Groups.killWindowId g state window false (some (windowSessionDispose g deferExit)) with
    | error why => simp [ran, Sessions.Outcomes] at preserved
    | ok removed =>
      rw [ran] at preserved projected
      have eq := Except.ok.inj projected
      exact eq ▸ preserved.1
  have others (fuel : Nat) (state : State) (wf : Clients.ClientsWF state) :
      Sessions.Outcomes (bulkOtherRemovals g inv cmd s.id wid deferExit fuel state)
        Clients.ClientsWF Sessions.DeferredOutside := by
    induction fuel generalizing state with
    | zero => exact wf
    | succ fuel ih =>
      rw [bulkOtherRemovals]
      cases found : sessionById state s.id with
      | none => exact wf
      | some owner =>
        let first := (owner.links.filter (·.window != wid)).findSomeM? fun link => do
          let passes ← Sessions.matchesFilter g state { inv with client := none }
            (Sessions.windowScope state owner link) (Sessions.flag cmd 'f')
          return if passes then some link else none
        change Sessions.Outcomes (first >>= fun candidate => match candidate with
          | some link => bulkOtherRemovals g inv cmd s.id wid deferExit fuel (removedWindowState g deferExit state link.window)
          | _ => .ok state) Clients.ClientsWF Sessions.DeferredOutside
        refine (Groups.findSomeM_outcomes _ _ (fun _ =>
          (Sessions.matchesFilter_deferred ..).map fun _ _ => trivial)).bind fun candidate _ => ?_
        cases candidate with
        | none => exact wf
        | some link => exact ih _ (one state link.window wf)
  have protectedWindows (state : State) (wf : Clients.ClientsWF state) :
      Sessions.Outcomes (bulkProtectedRemoval g inv cmd s.id wid deferExit state)
        Clients.ClientsWF Sessions.DeferredOutside := by
    unfold bulkProtectedRemoval
    cases found : sessionById state s.id with
    | none => exact wf
    | some owner =>
      let aliases := owner.links.filter (·.window == wid)
      let flags := aliases.mapM fun link => Sessions.matchesFilter g state { inv with client := none }
        (Sessions.windowScope state owner link) (Sessions.flag cmd 'f')
      change Sessions.Outcomes (flags >>= fun values =>
        .ok (if aliases.length > 1 && values.contains true then removedWindowState g deferExit state wid else state))
        Clients.ClientsWF Sessions.DeferredOutside
      refine (Groups.mapM_outcomes _ _ (fun _ => Sessions.matchesFilter_deferred ..)).bind
        fun values _ => ?_
      simp only [Sessions.Outcomes]
      split
      · exact one state wid wf
      · exact wf
  have bulk : Sessions.Outcomes (bulkWindowLinkRemovals g st inv cmd s wid deferExit)
      Clients.ClientsWF Sessions.DeferredOutside := by
    unfold bulkWindowLinkRemovals
    exact (others s.links.length st before).bind fun after wf => protectedWindows after wf
  have allRenumber (rows : List Session) (state : State) (wf : Clients.ClientsWF state) :
      Clients.ClientsWF (rows.foldl (fun state s => Groups.renumberGroup g state s.id) state) := by
    induction rows generalizing state with
    | nil => exact wf
    | cons row rest ih => exact ih _ (renumberGroup_clientsWF g state row.id wf)
  unfold Sessions.killGroupedAll
  split
  · exact ⟨before, Clients.finishDisposition_eq_self before⟩
  · have projection := bulkWindowLinkRemovals_eq g st inv cmd s wid deferExit
    cases plan : Sessions.killGroupedAllPlan g st inv cmd s wid (some (windowSessionDispose g deferExit)) with
    | error why =>
      have projection := bulkWindowLinkRemovals_eq g st inv cmd s wid deferExit
      rw [plan, Except.map] at projection
      rw [← projection] at bulk
      exact bulk
    | ok result =>
      obtain ⟨after, events⟩ := result
      rw [plan, Except.map] at projection
      rw [← projection] at bulk
      have wf := allRenumber after.sessions after bulk
      exact ⟨wf, Clients.finishDisposition_eq_self wf⟩

def replayWindowClient (g : Given) (deferExit : Bool) :
    List DispositionVisit → Client → Option Client
  | [], c => some c
  | visit :: rest, c =>
    (windowDispositionClient g deferExit visit c).bind (replayWindowClient g deferExit rest)

theorem groupDispositionRoster_filterMap (g : Given) (deferExit : Bool)
    (visits : List DispositionVisit) (clients : List Client) :
    groupDispositionRoster g deferExit visits clients =
      clients.filterMap (replayWindowClient g deferExit visits) := by
  induction visits generalizing clients with
  | nil => simp [groupDispositionRoster, replayWindowClient]
  | cons visit rest ih =>
    change groupDispositionRoster g deferExit rest (clients.filterMap _) =
      clients.filterMap (replayWindowClient g deferExit (visit :: rest))
    rw [ih, List.filterMap_filterMap]
    rfl

theorem publishDisposition_indexedExits {g : Given} {full : Full} {raw : Step} {result : Result}
    {visits : List DispositionVisit} {deferExit : Bool}
    (identity : Clients.ClientIdentityWF full.state)
    (roster : raw.state.clients = groupDispositionRoster g deferExit visits full.state.clients)
    (published : publishDisposition full raw false = .step result) :
    (result.controlOutput = full.state.clients.zipIdx.filterMap (fun (old, index) =>
      if old.control && old.session.isSome && (replayWindowClient g deferExit visits old).isNone
      then some (index, Parse.bytes "%exit") else none)) ∧
    (raw.state.clients.map Client.created).Nodup := by
  have same (trace : List DispositionVisit) (old current : Client)
      (survived : replayWindowClient g deferExit trace old = some current) :
      sameDispositionClient old current = true := by
    induction trace generalizing old with
    | nil =>
      cases survived
      simp [sameDispositionClient]
    | cons visit rest ih =>
      let changed := windowDispositionClient g deferExit visit old
      cases edited : changed with
      | none =>
        change changed.bind _ = _ at survived
        simp [edited] at survived
      | some next =>
        change changed.bind _ = _ at survived
        simp only [edited, Option.bind_some] at survived
        have key := windowDispositionClient_same edited
        have later := ih next survived
        simp only [sameDispositionClient, Bool.and_eq_true, beq_iff_eq] at key later ⊢
        exact ⟨key.1.trans later.1, key.2.trans later.2⟩
  have aligned := roster.trans (groupDispositionRoster_filterMap g deferExit visits full.state.clients)
  have survivingKeys (clients : List Client) :
      ((clients.filterMap (replayWindowClient g deferExit visits)).map Client.created).Sublist
        (clients.map Client.created) := by
    induction clients with
    | nil => exact .slnil
    | cons old rest ih =>
      cases kept : replayWindowClient g deferExit visits old with
      | none => simpa [kept] using ih.cons old.created
      | some next =>
        have key := same visits old next kept
        simp only [sameDispositionClient, Bool.and_eq_true, beq_iff_eq] at key
        simpa [kept, ← key.1] using ih.cons_cons old.created
  refine ⟨?_, by rw [aligned]; exact (survivingKeys _).nodup identity.distinct⟩
  have live (old : Client) (index : Nat) (member : (old, index) ∈ full.state.clients.zipIdx) :
      raw.state.clients.any (sameDispositionClient old) = (replayWindowClient g deferExit visits old).isSome := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro present
      obtain ⟨next, mem, matchOld⟩ := List.any_eq_true.mp present
      rw [aligned] at mem
      obtain ⟨source, original, kept⟩ := List.mem_filterMap.mp mem
      obtain ⟨sourceIndex, found⟩ := List.getElem?_of_mem original
      have indexEq := sameDispositionClient_originalIndex identity
        (List.mk_mem_zipIdx_iff_getElem?.mp member) found matchOld (same visits source next kept)
      have oldEq := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp member).symm.trans (indexEq ▸ found))
      simp only [oldEq, kept, Option.isSome_some]
    · intro present
      obtain ⟨next, kept⟩ := Option.isSome_iff_exists.mp present
      apply List.any_eq_true.mpr
      refine ⟨next, ?_, same visits old next kept⟩
      rw [aligned]
      exact List.mem_filterMap.mpr ⟨old, List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp member), kept⟩
  rw [(publishDisposition_unchecked_clientsWF published).2.2.2.1]
  let f : Client × Nat → Option (Nat × Bytes) := fun (c, i) =>
    if c.control && c.session.isSome && !raw.state.clients.any (sameDispositionClient c)
    then some (i, Parse.bytes "%exit") else none
  let h : Client × Nat → Option (Nat × Bytes) := fun (c, i) =>
    if c.control && c.session.isSome && (replayWindowClient g deferExit visits c).isNone
    then some (i, Parse.bytes "%exit") else none
  change full.state.clients.zipIdx.filterMap f = full.state.clients.zipIdx.filterMap h
  have agree (rows : List (Client × Nat)) (subset : ∀ x ∈ rows, x ∈ full.state.clients.zipIdx) :
      rows.filterMap f = rows.filterMap h := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨c, i⟩ := row
      have head : f (c, i) = h (c, i) := by
        simp only [f, h, live c i (subset _ (by simp))]
        cases replayWindowClient g deferExit visits c <;> rfl
      rw [List.filterMap_cons, List.filterMap_cons, head, ih (fun r hr => subset r (by simp [hr]))]
  exact agree _ fun _ mem => mem

theorem publishDisposition_unchecked_of_rawClientsWF {full : Full} {raw : Step} {result : Result}
    (wf : Clients.ClientsWF raw.state) (published : publishDisposition full raw false = .step result) :
    result.full.state = raw.state ∧ Clients.ClientsWF result.full.state := by
  have same := (publishDisposition_unchecked_clientsWF published).2.2.2.2 wf
  exact ⟨same, same.symm ▸ wf⟩

theorem recalculateSizes_clientsWF (g : Given) (step : Step) (before : Clients.ClientsWF step.state) :
    Clients.ClientsWF (Sessions.recalculateSizes g step).state := by
  have one (r : Step) (id : Nat) : (Sessions.recalculateWindow g r id).state.sessions = r.state.sessions := by
    unfold Sessions.recalculateWindow
    cases windowById r.state id with
    | none => rfl
    | some w =>
      dsimp only
      split
      · rfl
      · split <;> rfl
  have loop (ids : List Nat) (raw : Step) :
      (ids.foldl (Sessions.recalculateWindow g) raw).state.sessions = raw.state.sessions := by
    induction ids generalizing raw with
    | nil => rfl
    | cons id rest ih => exact (ih _).trans (one _ _)
  have sessions : (Sessions.recalculateSizes g step).state.sessions = step.state.sessions := by
    unfold Sessions.recalculateSizes
    split
    · exact loop _ _
    · rfl
  have clients := recalculateSizes_clients g step
  exact ⟨by simpa only [sessions, clients] using before.lastSessions,
    by simpa only [sessions, clients] using before.counts⟩

private theorem atomicOutside_clientsWF (st : State) (step : Step) (before : Clients.ClientsWF st)
    (valid : Clients.ClientsWF step.state) : Clients.ClientsWF (Sessions.atomicOutside st step).state := by
  unfold Sessions.atomicOutside
  split <;> first | exact before | exact valid

private theorem ordinaryFailure_clientsWF {st : State} {step : Step} (before : Clients.ClientsWF st)
    (ordinary : Sessions.OrdinaryFailure st step) : Clients.ClientsWF step.state := by
  rcases ordinary with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact before

theorem paneTransition_disposition_rawClientsWF {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {execute : Panes.Executor} (before : Clients.ClientsWF st)
    (ordinary : Panes.isZoomToggle cmd = false)
    (body : Clients.ClientsWF (execute (Panes.paneRunArgs g st inv cmd).1 st inv
      (Panes.paneRunArgs g st inv cmd).2).state) :
    let raw := Panes.paneTransition g st inv cmd execute
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  let args := Panes.paneRunArgs g st inv cmd
  let core := Panes.finish st (Panes.textOf (Panes.entryName cmd)) (execute args.1 st inv args.2)
  have valid : Clients.ClientsWF core.state := Panes.finish_property before body
  have decorated := Panes.decoratePaneStep_property (g := g) (inv := inv) (cmd := cmd) before valid
    (fun fields => clientWF_of_rosterFrame (a := core.state) ⟨rfl, rfl⟩ valid)
  dsimp only
  simp only [Panes.paneTransition, ordinary, Bool.false_eq_true, ite_false, Panes.completePaneStep]
  exact ⟨decorated, Clients.finishDisposition_eq_self decorated⟩

theorem windowDispositionStep_singleKill_rawClientsWF {params : Params} {full : Full}
    {inv : Invocation} {cmd : Parse.Cmd} {raw : Step} {target : Find.FindState} {wid : Nat}
    (before : Clients.ClientsWF full.state) (command : Sessions.entryName cmd = Parse.bytes "kill-window")
    (routed : windowDispositionTarget params full inv cmd = some false)
    (resolved : Sessions.resolve { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv (Sessions.flag cmd 't') .window = .ok target)
    (window : target.window = some wid)
    (all : Sessions.has cmd 'a' = false) (filter : Sessions.has cmd 'f' = false)
    (ran : windowDispositionStep params full inv cmd = some raw) :
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let deferExit := params.deferWindowSizes
  let dispose := some (windowSessionDispose g deferExit)
  let st := full.state
  have titled : Panes.textOf (Sessions.entryName cmd) = "kill-window" := by rw [command]; decide +kernel
  have resolvedWindow : Sessions.require st target.window = .ok wid := by
    simp [Sessions.require, window]
  change Sessions.resolve g st inv (Sessions.flag cmd 't') .window = .ok target at resolved
  have killed := killWindowId_rawClientsWF g st wid true deferExit before
  change Sessions.Outcomes (Groups.killWindowId g st wid true dispose) _ _ at killed
  cases close : Groups.killWindowId g st wid true dispose with
  | error reason => simp [close, Sessions.Outcomes] at killed
  | ok output =>
    obtain ⟨after, events⟩ := output
    rw [close] at killed
    let step := Sessions.groupStep after events
    let final := Sessions.recalculateSizes g step
    have body : runWindowDispositionCore g st inv cmd deferExit false = some final := by
      simp [runWindowDispositionCore, dispositionInputGuard, titled, Sessions.killGroupedWindow,
        resolved, resolvedWindow, all, filter, close, st, g, deferExit, dispose, final, step,
        Sessions.finish, Sessions.atomicOutside, Sessions.groupStep, Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp only [windowDispositionStep, routed, bind, Option.bind, Bool.false_eq_true, ite_false,
      runWindowDisposition] at ran
    change (runWindowDispositionCore g st inv cmd deferExit false).map _ = some raw at ran
    rw [body] at ran
    simp only [Option.map_some, Option.some.injEq] at ran
    split at ran
    · rw [← ran]
      exact ⟨before, Clients.finishDisposition_eq_self before⟩
    · rw [← ran]
      have wf := recalculateSizes_clientsWF g step killed.1
      exact ⟨wf, Clients.finishDisposition_eq_self wf⟩

theorem killPaneGrouped_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    {target : Find.FindState} {w : Window} {id : Nat} (deferExit : Bool)
    (before : Clients.ClientsWF st) (resolved : resolveTarget g st inv (Panes.flag cmd 't') .pane {} = .found target)
    (window : Panes.targetWindow st target = some w) (pane : target.pane = some id)
    (live : (paneIn w id).isSome = true) (last : w.panes.length = 1)
    (all : Panes.has cmd 'a' = false) (filter : Panes.has cmd 'f' = false) :
    let raw := Panes.killPaneGrouped (some (windowSessionDispose g deferExit)) g st inv cmd
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  let dispose := some (windowSessionDispose g deferExit)
  have available : (paneIn w id).isNone = false := by cases h : paneIn w id <;> simp_all
  have sound := killWindowId_rawClientsWF g st w.id true deferExit before
  change Sessions.Outcomes (Groups.killWindowId g st w.id true dispose) _ _ at sound
  cases killed : Groups.killWindowId g st w.id true dispose with
  | error reason => simp [killed, Sessions.Outcomes] at sound
  | ok out =>
    obtain ⟨after, events⟩ := out
    rw [killed] at sound
    have exactKill : Groups.killWindowId g st w.id true
        (some (windowSessionDispose g deferExit)) = .ok (after, events) := killed
    simp only [Panes.killPaneGrouped, Panes.withWindow, Panes.withTarget, resolved, window, pane,
      available, last, all, filter, Bool.not_false, Bool.false_and,
      Bool.false_eq_true, beq_self_eq_true, ite_false, ite_true, exactKill]
    exact sound

theorem killGroupedWindow_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (deferExit : Bool) (before : Clients.ClientsWF st) :
    let raw := Sessions.killGroupedWindow g st inv cmd (dispose := some (windowSessionDispose g deferExit))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  let valid := fun step : Step => Clients.ClientsWF step.state
  let failure := fun step => Sessions.OrdinaryFailure st step ∨ Sessions.DeferredOutside step
  dsimp only
  suffices wf : Clients.ClientsWF _ from ⟨wf, Clients.finishDisposition_eq_self wf⟩
  unfold Sessions.killGroupedWindow
  apply recalculateSizes_clientsWF
  apply Sessions.finish_outcomes (P := fun step => valid (Sessions.atomicOutside st step))
  suffices paths : Sessions.Outcomes _ valid failure by
    exact paths.mono (fun _ wf => atomicOutside_clientsWF _ _ before wf) fun step failed => by
      rcases failed with ordinary | ⟨_, _, rfl⟩
      · exact atomicOutside_clientsWF st step before (ordinaryFailure_clientsWF before ordinary)
      · exact before
  refine ((Sessions.resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun target _ => ?_
  by_cases bad : (Sessions.has cmd 'f' && !Sessions.has cmd 'a') = true
  · simp only [bad, ite_true]
    exact Or.inl (Or.inl ⟨_, _, rfl⟩)
  · simp only [bad]
    refine ((Sessions.require_outcomes st target.window).mono (fun _ h => h) (fun _ h => Or.inl h)).bind
      fun wid _ => ?_
    cases all : Sessions.has cmd 'a'
    · simp only [all, Bool.not_false, ite_true]
      refine ((killWindowId_rawClientsWF g st wid true deferExit before).mono
        (fun _ h => h.1) (fun _ h => h.elim)).bind fun out wf => ?_
      exact wf
    · simp only [all, Bool.not_true, Bool.false_eq_true, ite_false]
      refine ((Sessions.resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => Or.inl h)).bind
        fun s _ => ?_
      exact (killGroupedAll_rawClientsWF g st inv cmd s wid deferExit before).mono
        (fun _ h => h.1) (fun _ h => Or.inr h)

theorem unlinkGroupedWindow_last_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    {target : Find.FindState} {s : Session} {link : Winlink} (deferExit : Bool)
    (before : Clients.ClientsWF st)
    (resolved : Sessions.resolve g st inv (Sessions.flag cmd 't') .window = .ok target)
    (session : Sessions.resolvedSession st target = .ok s)
    (linked : Sessions.resolvedLink st s target = .ok link)
    (allowed : (!Sessions.has cmd 'k' && Sessions.linkCount st link.window == (Groups.peers st s).length) = false)
    (last : s.links.length = 1) :
    let raw := Sessions.unlinkGroupedWindow g st inv cmd (dispose := some (windowSessionDispose g deferExit))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  have sound := destroyGroup_rawClientsWF g st s none deferExit before
  cases destroyed : Groups.destroyGroup st s none (some (windowSessionDispose g deferExit)) with
  | error step => simp [destroyed, Sessions.Outcomes] at sound
  | ok result =>
    obtain ⟨after, events⟩ := result
    rw [destroyed] at sound
    let step := Sessions.groupStep after events
    have route : Sessions.unlinkGroupedWindow g st inv cmd (dispose := some (windowSessionDispose g deferExit)) =
        Sessions.recalculateSizes g step := by
      simp [Sessions.unlinkGroupedWindow, resolved, session, linked, allowed, Groups.detachLink, last, destroyed,
        Sessions.finish, Sessions.atomicOutside, Sessions.groupStep, bind, Except.bind, pure, Except.pure, step]
    dsimp only
    rw [route]
    have valid := recalculateSizes_clientsWF g step sound.1
    exact ⟨valid, Clients.finishDisposition_eq_self valid⟩

theorem unlinkGroupedWindow_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (deferExit : Bool) (before : Clients.ClientsWF st) :
    let raw := Sessions.unlinkGroupedWindow g st inv cmd (dispose := some (windowSessionDispose g deferExit))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  let valid := fun result : Step => Clients.ClientsWF result.state
  have failed (step : Step) (ordinary : Sessions.OrdinaryFailure st step) : valid step :=
    ordinaryFailure_clientsWF before ordinary
  dsimp only
  suffices wf : Clients.ClientsWF _ from ⟨wf, Clients.finishDisposition_eq_self wf⟩
  unfold Sessions.unlinkGroupedWindow
  apply recalculateSizes_clientsWF
  apply atomicOutside_clientsWF _ _ before
  refine Sessions.finish_outcomes (((Sessions.resolve_outcomes g st inv (Sessions.flag cmd 't') .window).mono
    (fun _ result => result) failed).bind fun target _ => ?_)
  refine (((Sessions.resolvedSession_outcomes st target).mono (fun _ present => present) failed).bind
    fun s present => ?_)
  refine (((Sessions.resolvedLink_outcomes st s target).mono (fun _ found => found) failed).bind
    fun link _ => ?_)
  simp only
  split
  · exact before
  · exact ((detachLink_clientsWF g deferExit st s link none before present).mono
        (fun _ wf => wf) (fun _ impossible => impossible.elim)).bind fun _ wf => wf

theorem windowDisposition_killOrUnlink_rawClientsWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step}
    (before : Clients.ClientsWF full.state)
    (name : Sessions.entryName cmd = Parse.bytes "kill-window" ∨
      Sessions.entryName cmd = Parse.bytes "unlink-window")
    (ran : windowDispositionStep params full inv cmd = some raw) : Clients.ClientsWF raw.state := by
  let st := full.state
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let d := params.deferWindowSizes
  let dispose := some (windowSessionDispose g d)
  have core (floating : Bool) (step : Step)
      (ran : runWindowDispositionCore g st inv cmd d floating = some step) :
      Clients.ClientsWF step.state := by
    rcases name with kill | unlink
    · have spelling : Panes.textOf (Sessions.entryName cmd) = "kill-window" := by rw [kill]; decide +kernel
      cases floating
      · have eq : Sessions.killGroupedWindow g st inv cmd (dispose := dispose) = step := by
          simpa [runWindowDispositionCore, dispositionInputGuard, spelling, dispose] using ran
        rw [← eq]
        exact (killGroupedWindow_rawClientsWF g st inv cmd d before).1
      · have paneName : Panes.textOf (Panes.entryName cmd) = "kill-window" := by
          simpa only [panes_entryName_eq] using spelling
        simp [runWindowDispositionCore, dispositionInputGuard, spelling, floatingUnsafeReason,
          Panes.runFloatingUnchecked, Panes.floatTransition, paneName] at ran
    · have spelling : Panes.textOf (Sessions.entryName cmd) = "unlink-window" := by rw [unlink]; decide +kernel
      cases floating
      · have eq : Sessions.unlinkGroupedWindow g st inv cmd (dispose := dispose) = step := by
          simpa [runWindowDispositionCore, dispositionInputGuard, spelling, dispose] using ran
        rw [← eq]
        exact (unlinkGroupedWindow_rawClientsWF g st inv cmd d before).1
      · have paneName : Panes.textOf (Panes.entryName cmd) = "unlink-window" := by
          simpa only [panes_entryName_eq] using spelling
        simp [runWindowDispositionCore, dispositionInputGuard, spelling, floatingUnsafeReason,
          Panes.runFloatingUnchecked, Panes.floatTransition, paneName] at ran
  unfold windowDispositionStep at ran
  cases picked : windowDispositionTarget params full inv cmd with
  | none => simp [picked, bind, Option.bind] at ran
  | some floating =>
    simp only [picked, bind, Option.bind] at ran
    simp only [runWindowDisposition] at ran
    change (runWindowDispositionCore g st inv cmd d floating).map _ = some raw at ran
    cases step : runWindowDispositionCore g st inv cmd d floating with
    | none => simp [step] at ran
    | some rawStep =>
      simp only [step, Option.map_some, Option.some.injEq] at ran
      split at ran
      · rw [← ran]
        exact before
      · rw [← ran]
        exact core floating rawStep step

theorem windowDisposition_killOrUnlink_eq_raw {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} {result : Result} {check : Bool}
    (before : Clients.ClientsWF full.state)
    (name : Sessions.entryName cmd = Parse.bytes "kill-window" ∨
      Sessions.entryName cmd = Parse.bytes "unlink-window")
    (ran : windowDispositionStep params full inv cmd = some raw)
    (published : publishDisposition full raw check = .step result) :
    result.full.state = raw.state ∧ Clients.ClientsWF raw.state := by
  have rawWF := windowDisposition_killOrUnlink_rawClientsWF before name ran
  cases check
  · exact ⟨(publishDisposition_unchecked_of_rawClientsWF rawWF published).1, rawWF⟩
  · cases status : raw.status <;> simp only [publishDisposition, status, ite_true] at published
    case outside => cases published
    all_goals
      split at published
      · cases published
        exact ⟨Clients.finishDisposition_eq_self rawWF, rawWF⟩
      · cases published

theorem transferPaneGrouped_last_rawClientsWF (g : Given) (st : State) (cmd : Parse.Cmd)
    (target : Find.FindState) (src dst : Window) (source : Pane) (id : Nat) (layout : Layout)
    (deferExit : Bool) (before : Clients.ClientsWF st) (distinct : src.id ≠ dst.id)
    (last : src.panes.length = 1) :
    let raw := Panes.transferPaneGrouped g st cmd target src dst source id layout
      (some (windowSessionDispose g deferExit))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  let selected := (transferLinkRemovalStart st cmd target dst source).1
  have chosen : Clients.ClientsWF selected := by
    let base := Panes.clearPaneMark st source.id
    have marked : Clients.ClientsWF base := clientWF_of_rosterFrame (a := st) ⟨rfl, rfl⟩ before
    unfold selected transferLinkRemovalStart
    dsimp only
    split
    · exact marked
    · change Clients.ClientsWF (match target.session.bind (sessionById base) with
        | none => (base, [], none)
        | some s =>
          match ((target.link.bind fun ref => linkAt s ref.index).filter (fun link : Winlink => link.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => (base, [], none)
          | some link =>
            let result := Groups.selectSlot base s link.index
            (result.1, result.2, some s.id)).1
      cases found : target.session.bind (sessionById base) with
      | none => exact marked
      | some s =>
        dsimp only
        split
        · exact marked
        · rename_i link _
          have count : s.attached = Clients.attachedCount base.clients s.id := by
            obtain ⟨sid, _, session⟩ := Option.bind_eq_some_iff.mp found
            exact before.counts s (session_lookup session).1
          exact clientWF_of_rosterFrame (selectSlotClientRosterFrame base s link.index marked count) marked
  let dispose := some (windowSessionDispose g deferExit)
  have removed := killWindowId_rawClientsWF g selected src.id true deferExit chosen
  change Sessions.Outcomes (Groups.killWindowId g selected src.id true dispose) _ _ at removed
  cases killed : Groups.killWindowId g selected src.id true dispose with
  | error err => simp [killed, Sessions.Outcomes] at removed
  | ok result =>
    obtain ⟨after, events⟩ := result
    rw [killed] at removed
    have same : (src.id == dst.id) = false := by simp [distinct]
    have single : (src.panes.length != 1) = false := by simp [last]
    simp only [Panes.transferPaneGrouped, same, single, Bool.false_or, Bool.false_eq_true, ite_false, Id.run, pure]
    conv in (occs := *) (Groups.killWindowId g _ src.id true _) =>
      arg 2
      change selected
    have exactKill : Groups.killWindowId g selected src.id true
        (some (windowSessionDispose g deferExit)) = .ok (after, events) := killed
    simp only [exactKill]
    split
    · exact ⟨before, Clients.finishDisposition_eq_self before⟩
    · split
      · split
        · have finish {next : State} (frame : ClientRosterFrame after next) :
              Clients.ClientsWF next ∧ Clients.finishDisposition next = next := by
            have wf := clientWF_of_rosterFrame frame removed.1
            exact ⟨wf, Clients.finishDisposition_eq_self wf⟩
          apply finish
          cases keepFocus : Panes.transferKeepsFocus cmd dst source.id
          · simp only [Bool.false_eq_true, ite_false, Panes.activate]
            split <;> exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
        · exact ⟨before, Clients.finishDisposition_eq_self before⟩
      · exact ⟨before, Clients.finishDisposition_eq_self before⟩

set_option maxHeartbeats 2000000 in
theorem joinMixed_last_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (src dst : Window) (source : Pane) (id : Nat) (deferExit : Bool)
    (before : Clients.ClientsWF st) (distinct : src.id ≠ dst.id) (different : source.id ≠ id)
    (plainDistinct : (mixedTransferWindow g st src).id ≠ (mixedTransferWindow g st dst).id)
    (last : (mixedTransferWindow g st src).panes.length = 1) :
    let raw := Panes.joinMixed g st inv cmd target src dst source id (some (windowSessionDispose g deferExit))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  let origin := mixedTransferWindow g st src
  let dest := mixedTransferWindow g st dst
  let base := mixedTransferState g st src dst
  let backing := Panes.addFloatingSlot dest st.nextPane
    (Layout.insertPane id st.nextPane (Panes.has cmd 'b') dest.layout.paneIds)
  let dispose := some (windowSessionDispose g deferExit)
  let transfer := Panes.transferPaneGrouped g base cmd target origin dest source id backing dispose
  have baseWF : Clients.ClientsWF base := clientWF_of_rosterFrame (a := st) ⟨rfl, rfl⟩ before
  have sound : Clients.ClientsWF transfer.state :=
    (transferPaneGrouped_last_rawClientsWF g base cmd target origin dest source id backing
      deferExit baseWF plainDistinct last).1
  have srcDiff : (src.id == dst.id) = false := by simp [distinct]
  have paneDiff : (source.id == id) = false := by simp [different]
  have originEq : (if src.floating.isSome then Panes.mixedUnzoom src (Panes.floatLayoutOf g st src)
      else Panes.unzoom src) = origin := rfl
  have destEq : (if dst.floating.isSome then Panes.mixedUnzoom dst (Panes.floatLayoutOf g st dst)
      else Panes.unzoom dst) = dest := rfl
  have baseEq : replaceWindow (replaceWindow st dest) origin = base := rfl
  have backingEq : Panes.addFloatingSlot dest st.nextPane
      (Layout.insertPane id st.nextPane (Panes.has cmd 'b') dest.layout.paneIds) = backing := rfl
  dsimp only
  suffices wf : Clients.ClientsWF _ from ⟨wf, Clients.finishDisposition_eq_self wf⟩
  unfold Panes.joinMixed
  simp only [srcDiff, paneDiff, Bool.false_eq_true, ite_false, Id.run, Pure.pure, originEq, destEq, baseEq, backingEq]
  rw [destEq]
  repeat' first
    | exact before
    | exact baseWF
    | exact sound
    | exact clientWF_of_rosterFrame (a := transfer.state) ⟨rfl, rfl⟩ sound
    | split

private theorem breakExistingGrouped_rawClientsWF_of_count (g : Given) (original st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (src dst : Session) (sourceIndex index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes) (deferExit : Bool) (initial : Clients.ClientsWF original)
    (before : Clients.ClientsWF st) (count : dst.attached = Clients.attachedCount st.clients dst.id) :
    let raw := Panes.breakExistingGrouped g original st inv cmd src dst sourceIndex index w p name
      (some (windowSessionDispose g deferExit))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  let inserted := Sessions.insertLink dst ⟨index, w.id⟩
  let linked := replaceSession st inserted
  let synced := (Groups.syncFrom linked dst.id).1
  let marked := Panes.relinkPaneMark synced src.id dst.id sourceIndex index
  let selected := if Panes.has cmd 'd' then (marked, []) else
    match sessionById marked dst.id with
    | some live => Groups.selectSlot marked live index
    | none => (marked, [])
  let ready := match name with
    | none => selected.1
    | some title => Panes.setNumber (replaceWindow selected.1 { w with name := title })
        (.window w.id) "automatic-rename" 0
  have linkedWF : Clients.ClientsWF linked :=
    clientWF_of_rosterFrame (replaceClientRosterFrame st inserted before count) before
  have syncedWF : Clients.ClientsWF synced := syncFrom_clientsWF _ _ _ linkedWF
  have markedWF : Clients.ClientsWF marked := clientWF_of_rosterFrame (a := synced) ⟨rfl, rfl⟩ syncedWF
  have selectedWF : Clients.ClientsWF selected.1 := by
    unfold selected
    split
    · exact markedWF
    · split
      · rename_i live found
        exact clientWF_of_rosterFrame
          (selectSlotClientRosterFrame marked live index markedWF (markedWF.counts live (session_lookup found).1)) markedWF
      · exact markedWF
  have readyWF : Clients.ClientsWF ready := by
    unfold ready
    split
    · exact selectedWF
    · exact clientWF_of_rosterFrame (a := selected.1) ⟨rfl, rfl⟩ selectedWF
  dsimp only
  suffices wf : Clients.ClientsWF _ from ⟨wf, Clients.finishDisposition_eq_self wf⟩
  unfold Panes.breakExistingGrouped
  simp only [Id.run, Pure.pure]
  split
  · exact before
  · split
    · exact before
    · split
      · rename_i oldLink _
        split
        · exact initial
        · conv in (occs := *) (sessionById _ src.id) =>
            arg 1
            first | change ready | skip
          split
          · rename_i srcLive found
            split
            · rename_i srcLink _
              have preserved := detachLink_clientsWF g deferExit ready srcLive srcLink none readyWF (session_lookup found).1
              split
              · rename_i failed was
                change Groups.detachLink ready srcLive srcLink none (some (windowSessionDispose g deferExit)) = _ at was
                rw [was] at preserved
                exact preserved.elim
              · rename_i next events was
                change Groups.detachLink ready srcLive srcLink none (some (windowSessionDispose g deferExit)) = _ at was
                rw [was] at preserved
                split
                · split
                  · exact Panes.printResult_property initial preserved
                  · exact initial
                · exact initial
            · exact initial
          · exact initial
      · exact initial

theorem breakExistingGrouped_rawClientsWF (g : Given) (original st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (src dst : Session) (sourceIndex index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes) (deferExit : Bool) (initial : Clients.ClientsWF original)
    (before : Clients.ClientsWF st) (target : dst ∈ st.sessions) :
    let raw := Panes.breakExistingGrouped g original st inv cmd src dst sourceIndex index w p name
      (some (windowSessionDispose g deferExit))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state :=
  breakExistingGrouped_rawClientsWF_of_count g original st inv cmd src dst sourceIndex index w p name
    deferExit initial before (before.counts dst target)

private theorem attachGroupedLink_clientsWF (st : State) (src dst : Session) (link : Winlink) (idx : Nat)
    (detached : Bool) (wf : Clients.ClientsWF st)
    (count : dst.attached = Clients.attachedCount st.clients dst.id) :
    Clients.ClientsWF (Sessions.attachGroupedLink st src dst link idx detached).1 := by
  let linked := (Sessions.publishGroupedLink st dst link idx).1
  have linkedWF : Clients.ClientsWF linked := by
    rcases h : linkAt dst idx with _ | victim
    · unfold linked Sessions.publishGroupedLink
      simp only [h, Option.elim, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact clientWF_of_rosterFrame (replaceClientRosterFrame st _ wf count) wf
    · let dropped := (Sessions.dropLink st dst victim).1
      have erased := replaceClientRosterFrame st (Sessions.eraseLink dst victim.index) wf count
      have frame : ClientRosterFrame st dropped :=
        transClientRosterFrame erased (releaseClientRosterFrame _ _ _)
      have droppedWF := clientWF_of_rosterFrame frame wf
      unfold linked Sessions.publishGroupedLink
      simp only [h, Option.elim, Option.isSome_some, ite_true]
      apply clientWF_of_rosterFrame (a := dropped) _ droppedWF
      apply replaceClientRosterFrame _ _ droppedWF
      change dst.attached = Clients.attachedCount dropped.clients dst.id
      rwa [frame.1]
  let synced := (Groups.syncFrom linked dst.id).1
  let marked := Sessions.transferMark synced src link dst idx
  have syncedWF : Clients.ClientsWF synced := syncFrom_clientsWF _ _ _ linkedWF
  have markedWF : Clients.ClientsWF marked := by
    unfold marked Sessions.transferMark Sessions.installMark
    dsimp only
    split
    · exact syncedWF
    · rename_i moved _
      let visible := Sessions.visibleMark synced moved
      let current := { synced with marked := visible }
      let dormant := if visible.isNone then some (moved.link, moved.window, moved.pane) else none
      let displacedMark := dormant.bind fun (ref, wid, p) => saveDisplacedLink current moved.origin ref wid p
      let base := { current with displacedMark }
      have prep : Clients.ClientsWF base := clientWF_of_rosterFrame (a := synced) ⟨rfl, rfl⟩ syncedWF
      unfold Sessions.rememberMark
      dsimp only
      split
      · rename_i row found
        have live : row ∈ synced.sessions := (session_lookup found).1
        exact clientWF_of_rosterFrame (replaceClientRosterFrame _ _ prep (syncedWF.counts row live)) prep
      · exact prep
  change Clients.ClientsWF (Sessions.selectGroupedLink marked dst.id idx _ detached).1
  unfold Sessions.selectGroupedLink
  split
  · exact clientWF_of_rosterFrame (a := marked) ⟨rfl, rfl⟩ markedWF
  · split
    · exact markedWF
    · split
      · exact markedWF
      · rename_i row found
        exact clientWF_of_rosterFrame
          (selectSlotClientRosterFrame _ _ _ markedWF (markedWF.counts row (session_lookup found).1)) markedWF

private theorem detachRelocatedLink_clientsWF (g : Given) (deferExit : Bool) (st : State)
    (sid : Nat) (link : Winlink) (wf : Clients.ClientsWF st) :
    Sessions.Outcomes (Sessions.detachRelocatedLink st sid link true (some (windowSessionDispose g deferExit)))
      (fun out => Clients.ClientsWF out.1) (fun failed => Clients.ClientsWF failed.state) := by
  unfold Sessions.detachRelocatedLink
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  cases found : sessionById st sid with
  | none => exact wf
  | some src =>
    cases hit : (linkAt src link.index).filter (·.window == link.window) with
    | none =>
      simp only [Sessions.require, hit, Bind.bind, Except.bind, Sessions.Outcomes]
      exact wf
    | some live =>
      simp only [Sessions.require, hit, Bind.bind, Except.bind]
      exact (detachLink_clientsWF g deferExit st src live none wf (session_lookup found).1).mono
        (fun _ good => good) (fun _ impossible => impossible.elim)

theorem relocateGroupedWindow_plain_rawClientsWF (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (source target : Find.FindState) (src dst : Session) (link : Winlink) (deferExit : Bool)
    (before : Clients.ClientsWF st) (sourceFound : Sessions.resolve g st inv (Sessions.flag cmd 's') .window = .ok source)
    (srcFound : Sessions.resolvedSession st source = .ok src) (linkFound : Sessions.resolvedLink st src source = .ok link)
    (targetFound : Sessions.resolve g st inv (Sessions.flag cmd 't') .window { windowIndex := true } = .ok target)
    (dstFound : Sessions.resolvedSession st target = .ok dst) (dstMem : dst ∈ st.sessions)
    (noShuffle : (Sessions.has cmd 'a' || Sessions.has cmd 'b') = false)
    (noRenumber : Sessions.has cmd 'r' = false) (explicitSource : Sessions.has cmd 's' = true) :
    let raw := Sessions.relocateGroupedWindow g st inv cmd true (dispose := some (windowSessionDispose g deferExit))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  let dispose := some (windowSessionDispose g deferExit)
  have prepared : Sessions.Outcomes (Sessions.groupRelocationPlan g st inv cmd source true dispose)
      (fun out => Clients.ClientsWF out.1) (fun failed => Clients.ClientsWF failed.state) := by
    simp only [Sessions.groupRelocationPlan, srcFound, linkFound, targetFound, dstFound,
      Sessions.groupLinkSlot, noShuffle, Bool.false_eq_true, ite_false, Bind.bind, Except.bind]
    split
    · exact before
    · split
      · rename_i idx _
        split
        · exact before
        · split
          · exact before
          · have attached := attachGroupedLink_clientsWF st src dst link idx (Sessions.has cmd 'd') before (before.counts dst dstMem)
            exact (detachRelocatedLink_clientsWF g deferExit _ src.id link attached).map fun _ valid => valid
      · exact before
  dsimp only
  suffices wf : Clients.ClientsWF _ from ⟨wf, Clients.finishDisposition_eq_self wf⟩
  unfold Sessions.relocateGroupedWindow
  apply recalculateSizes_clientsWF
  apply atomicOutside_clientsWF _ _ before
  simp only [sourceFound, Bind.bind, Except.bind, noRenumber, Bool.and_false, Bool.false_eq_true, ite_false]
  exact Sessions.finish_outcomes (prepared.bind fun _ valid => by
    simpa only [explicitSource, ite_true, Pure.pure, Except.pure, Sessions.Outcomes, Sessions.groupStep] using valid)

private theorem shuffleLinks_clientCounts {st out : State} {s shifted : Session}
    {anchor : Option Winlink} {first : Bool} {index : Nat} {rekey : Nat → Nat}
    (before : Clients.ClientsWF st) (count : s.attached = Clients.attachedCount st.clients s.id)
    (ran : Groups.shuffleLinks st s anchor first = some (out, shifted, index, rekey)) :
    Clients.ClientsWF out ∧ shifted.attached = Clients.attachedCount out.clients shifted.id := by
  unfold Groups.shuffleLinks at ran
  obtain ⟨⟨mid, row, slot, key⟩, shuffled, final⟩ := Option.bind_eq_some_iff.mp ran
  unfold Sessions.shuffle at shuffled
  obtain ⟨link, _, shuffled⟩ := Option.bind_eq_some_iff.mp shuffled
  dsimp only at shuffled
  split at shuffled
  · contradiction
  · obtain ⟨free, _, shuffled⟩ := Option.bind_eq_some_iff.mp shuffled
    split at shuffled
    · contradiction
    · cases shuffled
      cases final
      let start := link.index + if first then 0 else 1
      let key := fun idx => if start ≤ idx && idx < free then idx + 1 else idx
      let row := Sessions.shiftedSession s key
      let mid := Sessions.rekeyMark (replaceSession st row) s.id key
      have frame : ClientRosterFrame st mid := replaceClientRosterFrame st row before count
      have midWF := clientWF_of_rosterFrame frame before
      exact ⟨clientWF_of_rosterFrame (replaceClientRosterFrame mid _ midWF count) midWF, count⟩

private theorem groupLinkSlot_clientCounts (st : State) (src dst : Session) (link : Winlink)
    (target : Find.FindState) (cmd : Parse.Cmd) (before : Clients.ClientsWF st) (found : dst ∈ st.sessions) :
    Sessions.Outcomes (Sessions.groupLinkSlot st src dst link target cmd)
      (fun out => Clients.ClientsWF out.1 ∧ out.2.1.attached =
        Clients.attachedCount out.1.clients out.2.1.id) (fun failed => Clients.ClientsWF failed.state) := by
  let count := before.counts dst found
  unfold Sessions.groupLinkSlot
  split
  · dsimp only
    cases shuffle : Groups.shuffleLinks st dst
      ((target.link.bind fun ref => linkAt dst ref.index).orElse fun () => linkAt dst dst.current)
      (Sessions.has cmd 'b') with
    | none => exact before
    | some out =>
      obtain ⟨next, shifted, index, rekey⟩ := out
      exact shuffleLinks_clientCounts before count shuffle
  · exact ⟨before, count⟩

set_option maxHeartbeats 2000000 in
theorem relocateGroupedWindow_move_rawClientsWF (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (deferExit : Bool) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Sessions.relocateGroupedWindow g st inv cmd true
      (dispose := some (windowSessionDispose g deferExit))).state := by
  let dispose := some (windowSessionDispose g deferExit)
  let valid := fun step : Step => Clients.ClientsWF step.state
  have ordinary := fun step => ordinaryFailure_clientsWF before (step := step)
  have plan (source : Find.FindState) :
      Sessions.Outcomes (Sessions.groupRelocationPlan g st inv cmd source true dispose)
        (fun out => Clients.ClientsWF out.1) valid := by
    unfold Sessions.groupRelocationPlan
    refine ((Sessions.resolvedSession_outcomes st source).mono (fun _ h => h) ordinary).bind fun src _ => ?_
    refine ((Sessions.resolvedLink_outcomes st src source).mono (fun _ h => h) ordinary).bind fun link _ => ?_
    refine ((Sessions.resolve_outcomes g st inv (Sessions.flag cmd 't') .window { windowIndex := true }).mono
      (fun _ h => h) ordinary).bind fun target _ => ?_
    refine ((Sessions.resolvedSession_outcomes st target).mono (fun _ h => h) ordinary).bind fun dst mem => ?_
    refine (groupLinkSlot_clientCounts st src dst link target cmd before mem).bind
      fun ⟨mid, shifted, slot, moved⟩ ⟨wf, count⟩ => ?_
    dsimp only
    by_cases related : Sessions.sameGroup src shifted = true
    · simp only [related, ite_true]
      exact wf
    · simp only [related, Bool.false_eq_true, ite_false]
      cases chosen : slot.orElse (fun () => Sessions.vacancy shifted (Sessions.baseIndex g mid shifted) true) with
      | none => exact wf
      | some idx =>
        by_cases same : (linkAt shifted idx).any (·.window == moved.window) = true
        · simp only [same, ite_true]
          exact wf
        · simp only [same, Bool.false_eq_true, ite_false]
          by_cases occupied : ((linkAt shifted idx).isSome && !Sessions.has cmd 'k') = true
          · simp only [occupied, ite_true]
            exact wf
          · simp only [occupied, Bool.false_eq_true, ite_false]
            have attached := attachGroupedLink_clientsWF mid src shifted moved idx (Sessions.has cmd 'd') wf count
            exact (detachRelocatedLink_clientsWF g deferExit _ src.id moved attached).bind fun _ h => h
  unfold Sessions.relocateGroupedWindow
  apply recalculateSizes_clientsWF
  apply atomicOutside_clientsWF _ _ before
  apply Sessions.finish_outcomes (P := valid)
  refine ((Sessions.resolve_outcomes g st inv (Sessions.flag cmd 's') .window {}).mono
    (fun _ h => h) ordinary).bind fun source _ => ?_
  by_cases explicit : Sessions.has cmd 'r' = true
  · simp only [explicit, Bool.and_true, ite_true]
    refine ((Sessions.resolve_outcomes g st inv (Sessions.flag cmd 't') .session { quiet := true }).mono
      (fun _ h => h) ordinary).bind fun target _ => ?_
    refine ((Sessions.resolvedSession_outcomes st target).mono (fun _ h => h) ordinary).bind fun dst mem => ?_
    exact clientWF_of_rosterFrame (renumberOneClientRosterFrame g st dst before (before.counts dst mem)) before
  · simp only [explicit, Bool.and_false, Bool.false_eq_true, ite_false]
    refine (plan source).bind fun ⟨mid, sid, _⟩ wf => ?_
    change Clients.ClientsWF (if Sessions.has cmd 's' then mid else Groups.renumberLocalIf g mid sid)
    split
    · exact wf
    · unfold Groups.renumberLocalIf
      split
      · exact wf
      · rename_i row found
        split
        · exact clientWF_of_rosterFrame (renumberOneClientRosterFrame g mid row wf
            (wf.counts row (session_lookup found).1)) wf
        · exact wf

private theorem windowDispositionStep_clients_of_core {params : Params} {full : Full}
    {inv : Invocation} {cmd : Parse.Cmd} {raw : Step}
    (before : Clients.ClientsWF full.state) (ran : windowDispositionStep params full inv cmd = some raw)
    (core : ∀ floating step, runWindowDispositionCore
      { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv cmd params.deferWindowSizes floating = some step → Clients.ClientsWF step.state) :
    Clients.ClientsWF raw.state := by
  unfold windowDispositionStep at ran
  cases picked : windowDispositionTarget params full inv cmd with
  | none => simp [picked, bind, Option.bind] at ran
  | some floating =>
    simp only [picked, bind, Option.bind] at ran
    simp only [runWindowDisposition] at ran
    cases step : runWindowDispositionCore
        { givenForCommand params full inv cmd with guardGroupRenumber := true }
        full.state inv cmd params.deferWindowSizes floating with
    | none => simp [step] at ran
    | some rawStep =>
      simp only [step, Option.map_some, Option.some.injEq] at ran
      split at ran
      · rw [← ran]
        exact before
      · rw [← ran]
        exact core floating rawStep step

theorem windowDisposition_moveWindow_rawClientsWF {params : Params} {full : Full}
    {inv : Invocation} {cmd : Parse.Cmd} {raw : Step}
    (before : Clients.ClientsWF full.state) (name : Sessions.entryName cmd = Parse.bytes "move-window")
    (ran : windowDispositionStep params full inv cmd = some raw) : Clients.ClientsWF raw.state := by
  apply windowDispositionStep_clients_of_core before ran
  intro floating step ranCore
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let st := full.state
  let dispose := some (windowSessionDispose g params.deferWindowSizes)
  have spelling : Panes.textOf (Sessions.entryName cmd) = "move-window" := by rw [name]; decide +kernel
  change runWindowDispositionCore g st inv cmd params.deferWindowSizes floating = some step at ranCore
  cases guard : dispositionInputGuard g st inv cmd with
  | some reason =>
    have eq : Sessions.outside st reason = step := Option.some.inj (by
      simpa only [runWindowDispositionCore, guard] using ranCore)
    rw [← eq]
    exact before
  | none =>
    cases floating
    · have eq : Sessions.commandBoundary st cmd (Sessions.relocateGroupedWindow g st inv cmd true
          (dispose := dispose)) = step := Option.some.inj (by
        simpa only [runWindowDispositionCore, guard, spelling, Bool.false_eq_true, ite_false] using ranCore)
      rw [← eq]
      have valid := relocateGroupedWindow_move_rawClientsWF g st inv cmd params.deferWindowSizes before
      unfold Sessions.commandBoundary
      split
      · exact before
      · split
        · exact valid
        · exact before
      · exact valid
    · cases cleared : floatingUnsafeReason g st inv cmd with
      | some reason =>
        have eq : Sessions.outside st reason = step := Option.some.inj (by
          simpa only [runWindowDispositionCore, guard, cleared, ite_true] using ranCore)
        rw [← eq]
        exact before
      | none =>
        have paneName : Panes.textOf (Panes.entryName cmd) = "move-window" := by
          simpa only [panes_entryName_eq] using spelling
        have impossible : Panes.runFloatingUnchecked g st inv cmd dispose = some step := by
          simpa only [runWindowDispositionCore, guard, cleared, ite_true] using ranCore
        simp [Panes.runFloatingUnchecked, Panes.floatTransition, paneName] at impossible

private theorem killFromWindow_clientRosterFrame {st next : State} {w : Window} {id : Nat}
    {events : List String} (removed : Panes.killFromWindow st w id = some (next, events)) :
    ClientRosterFrame st next := by
  unfold Panes.killFromWindow at removed
  cases cut : Panes.removeTiledPane w id with
  | none => simp [cut, Bind.bind, Option.bind] at removed
  | some remaining =>
    simp only [cut, Bind.bind, Option.bind, Pure.pure, Option.some.injEq, Prod.mk.injEq] at removed
    obtain ⟨rfl, _⟩ := removed
    exact ⟨rfl, rfl⟩

private theorem killOthers_clientsWF (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (w : Window) (keep : Nat) (filter : Option Bytes) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.killOthers g st inv target w keep filter).state := by
  unfold Panes.killOthers
  simp only [Id.run, Bind.bind, Pure.pure]
  generalize loopEq : (forIn w.panes _ _ : Id (Option Step × State × List String)) = loop
  let Invariant := fun (b : Option Step × State × List String) =>
    (∀ r, b.1 = some r → Clients.ClientsWF r.state) ∧ Clients.ClientsWF b.2.1
  have valid : Invariant loop := by
    rw [← loopEq]
    apply Panes.forIn_keeps (P := Invariant)
    · exact ⟨by simp, before⟩
    · intro pane _ b wf
      rcases b with ⟨result, mid, events⟩
      dsimp only [Invariant] at wf
      dsimp only
      have keepGoing : Invariant (none, mid, events) := ⟨by simp, wf.2⟩
      have early (step : Step) (wfStep : Clients.ClientsWF step.state) :
          Invariant (some step, mid, events) := ⟨fun _ eq => Option.some.inj eq ▸ wfStep, wf.2⟩
      have remove (cur : Window) :
          (match Panes.killFromWindow mid cur pane.id with
           | none => Invariant (some (Panes.outside st "kill layout"), mid, events)
           | some (next, added) => Invariant (none, next, events ++ added)) := by
        cases cut : Panes.killFromWindow mid cur pane.id with
        | none => exact early _ before
        | some result =>
          obtain ⟨next, added⟩ := result
          exact ⟨by simp, clientWF_of_rosterFrame (killFromWindow_clientRosterFrame cut) wf.2⟩
      by_cases pass : (pane.id != keep) = true
      · rw [ite_eq_left pass]
        cases f : filter with
        | none =>
          dsimp only
          rw [ite_eq_left trivial]
          cases cur : windowById mid w.id with
          | none => exact early _ wf.2
          | some w =>
            dsimp only
            cases cut : Panes.killFromWindow mid w pane.id with
            | none => exact early _ before
            | some result => simpa only [cut] using remove w
        | some format =>
          dsimp only
          cases expanded : g.expand mid { inv with client := none } (Panes.paneTarget target pane.id) format with
          | none => exact early _ before
          | some value =>
            dsimp only
            by_cases yes : Panes.formatTrue value = true
            · rw [ite_eq_left yes]
              cases cur : windowById mid w.id with
              | none => exact early _ wf.2
              | some w =>
                dsimp only
                cases cut : Panes.killFromWindow mid w pane.id with
                | none => exact early _ before
                | some result => simpa only [cut] using remove w
            · rw [ite_eq_right yes]
              exact keepGoing
      · rw [ite_eq_right pass]
        exact keepGoing
  cases done : loop.1 with
  | none => exact valid.2
  | some step => exact valid.1 step done

theorem killPaneGrouped_all_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (deferExit : Bool) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.killPaneGrouped (some (windowSessionDispose g deferExit)) g st inv cmd).state := by
  apply Panes.withWindow_prop (P := Clients.ClientsWF) before
  intro target w _
  dsimp only
  split
  · exact before
  · cases pane : target.pane with
    | none => exact before
    | some id =>
      dsimp only
      split
      · exact before
      · split
        · exact killOthers_clientsWF g st inv target w id _ before
        · split
          · have sound := killWindowId_rawClientsWF g st w.id true deferExit before
            cases killed : Groups.killWindowId g st w.id true (some (windowSessionDispose g deferExit)) with
            | error failed => rw [killed] at sound; exact sound.elim
            | ok result =>
              obtain ⟨next, events⟩ := result
              rw [killed] at sound
              exact sound.1
          · cases removed : Panes.killFromWindow st w id with
            | none => exact before
            | some result =>
              obtain ⟨next, events⟩ := result
              exact clientWF_of_rosterFrame (killFromWindow_clientRosterFrame removed) before

private theorem clientsWF_ite {P : Prop} [Decidable P] {a b : Step}
    (ha : Clients.ClientsWF a.state) (hb : Clients.ClientsWF b.state) :
    Clients.ClientsWF (if P then a else b).state := by
  by_cases h : P <;> simp only [h, ite_true, ite_false] <;> assumption

private theorem transferPane_nonempty_rawClientsWF (g : Given) (st : State) (cmd : Parse.Cmd)
    (target : Find.FindState) (src dst : Window) (source : Pane) (id : Nat) (after : Layout)
    (before : Clients.ClientsWF st) (nonempty : src.id = dst.id ∨ src.panes.length ≠ 1) :
    Clients.ClientsWF (Panes.transferPane g st cmd target src dst source id after).state := by
  have selected (next : State) (wf : Clients.ClientsWF next) (row : Session)
      (found : (target.session >>= sessionById next) = some row) (index : Nat) :
      Clients.ClientsWF (replaceSession next (Panes.selectSessionLink row index)) := by
    obtain ⟨sid, _, hit⟩ := Option.bind_eq_some_iff.mp found
    have count : (Panes.selectSessionLink row index).attached =
        Clients.attachedCount next.clients (Panes.selectSessionLink row index).id := by
      unfold Panes.selectSessionLink
      split <;> exact wf.counts row (session_lookup hit).1
    exact clientWF_of_rosterFrame (replaceClientRosterFrame next _ wf count) wf
  unfold Panes.transferPane
  dsimp only [Id.run, Pure.pure]
  split
  next layout _ =>
    generalize remEq : (if src.id == dst.id || src.panes.length == 1 then none
      else Panes.removeTiledPane src source.id) = remaining
    by_cases failed : (!(src.id == dst.id) && remaining.isNone && src.panes.length != 1) = true
    · rw [ite_eq_left failed]
      exact before
    · rw [ite_eq_right failed]
      have finishPair (remOpt : Option Window) (hNone : remOpt = none → src.id = dst.id) :
          let w := Panes.transferLayoutPane dst
              (Panes.manualRefit g st dst { layout with next := dst.layout.next }) source id (Panes.has cmd 'b')
          let pair := if Panes.transferKeepsFocus cmd dst source.id then (st, w) else Panes.activate st w source.id
          let base := replaceWindow (if src.id == dst.id then pair.1 else Panes.clearPaneMark pair.1 source.id) pair.2
          let core := if src.id == dst.id then base else
            match remOpt with
            | none => Panes.destroyWindow g base { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
            | some old => replaceWindow base old
          Clients.ClientsWF { core with options := Options.reparentPane core.options source.id dst.id } := by
        let w := Panes.transferLayoutPane dst
            (Panes.manualRefit g st dst { layout with next := dst.layout.next }) source id (Panes.has cmd 'b')
        generalize activeEq :
          (if Panes.transferKeepsFocus cmd dst source.id then (st, w) else Panes.activate st w source.id) = active
        obtain ⟨mid, changed⟩ := active
        have midWF : Clients.ClientsWF mid := by
          rw [← show (mid, changed).1 = mid from rfl, ← activeEq]
          split
          · exact before
          · apply clientWF_of_rosterFrame (a := st) _ before
            unfold Panes.activate
            split <;> exact ⟨rfl, rfl⟩
        dsimp only
        rw [activeEq]
        by_cases same : (src.id == dst.id) = true
        · simp only [same, ite_true]
          exact clientWF_of_rosterFrame (a := mid) ⟨rfl, rfl⟩ midWF
        · simp only [same, Bool.false_eq_true, ite_false]
          cases remOpt with
          | none => exact False.elim (same (beq_iff_eq.mpr (hNone rfl)))
          | some old => exact clientWF_of_rosterFrame (a := mid) ⟨rfl, rfl⟩ midWF
      cases remaining with
      | none =>
        have sameId : src.id = dst.id := by
          rcases nonempty with sameId | more
          · exact sameId
          · by_cases hSame : src.id = dst.id
            · exact hSame
            · have hSameF : (src.id == dst.id) = false := beq_eq_false_iff_ne.mpr hSame
              have notOne : (src.panes.length != 1) = true := bne_iff_ne.mpr more
              exact False.elim (failed (by simp [hSameF, notOne]))
        have nextWF := finishPair none (fun _ => sameId)
        dsimp only [Option.map]
        apply clientsWF_ite _ nextWF
        split
        · next row found =>
          split
          · exact selected _ nextWF row found _
          · exact nextWF
        · exact nextWF
      | some old =>
        dsimp only [Option.map]
        apply clientsWF_ite before
        have nextWF := finishPair (some { old with layout := Panes.manualRefit g st old old.layout }) (by simp)
        apply clientsWF_ite _ nextWF
        split
        · next row found =>
          split
          · exact selected _ nextWF row found _
          · exact nextWF
        · exact nextWF
  next => exact before

theorem transferPaneGrouped_rawClientsWF (g : Given) (st : State) (cmd : Parse.Cmd)
    (target : Find.FindState) (src dst : Window) (source : Pane) (id : Nat) (after : Layout)
    (deferExit : Bool) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.transferPaneGrouped g st cmd target src dst source id after
      (some (windowSessionDispose g deferExit))).state := by
  by_cases same : src.id = dst.id
  · simpa only [Panes.transferPaneGrouped, same, beq_self_eq_true, Bool.true_or, ite_true, Id.run, Pure.pure] using
      transferPane_nonempty_rawClientsWF g st cmd target src dst source id after before (Or.inl same)
  · by_cases last : src.panes.length = 1
    · exact (transferPaneGrouped_last_rawClientsWF g st cmd target src dst source id after
        deferExit before same last).1
    · have more : (src.panes.length != 1) = true := bne_iff_ne.mpr last
      simpa only [Panes.transferPaneGrouped, more, Bool.or_true, ite_true, Id.run, Pure.pure] using
        transferPane_nonempty_rawClientsWF g st cmd target src dst source id after before (Or.inr last)

theorem joinOrMoveGrouped_rawClientsWF (move : Bool) (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (deferExit : Bool) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.joinOrMoveGrouped move (some (windowSessionDispose g deferExit)) g st inv cmd).state := by
  apply Panes.withTarget_prop (P := Clients.ClientsWF) before
  intro source
  apply Panes.withWindow_prop (P := Clients.ClientsWF) before
  intro target dst _
  simp only [Id.run, Pure.pure]
  repeat' first | exact before | split
  exact transferPaneGrouped_rawClientsWF g st cmd target _ dst _ _ _ deferExit before

private theorem breakIndexGrouped_clientCounts {st mid : State} {dst shifted : Session}
    {source target : Find.FindState} {cmd : Parse.Cmd} {old : Nat} {index : Option Nat}
    (before : Clients.ClientsWF st) (found : dst ∈ st.sessions)
    (ran : Panes.breakIndexGrouped st dst source target cmd = some (mid, shifted, old, index)) :
    Clients.ClientsWF mid ∧ shifted.attached = Clients.attachedCount mid.clients shifted.id := by
  have count := before.counts dst found
  unfold Panes.breakIndexGrouped at ran
  by_cases shuffle : (Panes.has cmd 'a' || Panes.has cmd 'b') = true
  · simp only [shuffle, ite_true] at ran
    obtain ⟨⟨state, row, slot, rekey⟩, placed, final⟩ := Option.bind_eq_some_iff.mp ran
    cases final
    exact shuffleLinks_clientCounts before count placed
  · simp only [shuffle, ite_false, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, _, _⟩ := ran
    exact ⟨before, count⟩

private theorem breakNewGrouped_rawClientsWF (g : Given) (original st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (dst : Session) (index : Nat) (w : Window) (p : Pane) (name : Option Bytes)
    (initial : Clients.ClientsWF original) (before : Clients.ClientsWF st)
    (count : dst.attached = Clients.attachedCount st.clients dst.id) :
    Clients.ClientsWF (Panes.breakNewGrouped g original st inv cmd dst index w p name).state := by
  unfold Panes.breakNewGrouped
  simp only [Id.run, Pure.pure]
  split
  · exact before
  · split
    next remaining _ =>
      apply Panes.printResult_property initial
      let windows := insertWindow (replaceWindow (Panes.clearPaneMark (freshWindow st).2 p.id) remaining)
        { id := st.nextWindow, name := Panes.breakName p name,
          layout := { Layout.init w.layout.root.sx w.layout.root.sy with
            root := .pane p.id w.layout.root.sx w.layout.root.sy, next := st.nextPane },
          panes := [p], focus := ⟨p.id, []⟩ }
      let options := Options.reparentPane (Options.addWindow windows.options st.nextWindow) p.id st.nextWindow
      let styled := if name.isSome then Panes.setNumber { windows with options }
        (.window st.nextWindow) "automatic-rename" 0 else { windows with options }
      have styledWF : Clients.ClientsWF styled := by
        apply clientWF_of_rosterFrame (a := st) _ before
        unfold styled
        split <;> exact ⟨rfl, rfl⟩
      let linked := replaceSession styled (Sessions.insertLink dst ⟨index, st.nextWindow⟩)
      have styledClients : styled.clients = st.clients := by
        unfold styled
        split <;> rfl
      have linkedWF : Clients.ClientsWF linked := by
        apply clientWF_of_rosterFrame (a := styled) _ styledWF
        apply replaceClientRosterFrame _ _ styledWF
        change dst.attached = Clients.attachedCount styled.clients dst.id
        rw [styledClients]
        exact count
      let synced := (Groups.syncFrom linked dst.id).1
      have syncedWF : Clients.ClientsWF synced := syncFrom_clientsWF _ _ _ linkedWF
      have current (step : Step) (detached : Bool) (target : Find.FindState) :
          (Panes.setCurrent step detached target).state = step.state := by
        unfold Panes.setCurrent
        split <;> rfl
      rw [current]
      change Clients.ClientsWF (if Panes.has cmd 'd' then (synced, []) else _).1
      split
      · exact syncedWF
      · split
        · rename_i live found
          exact clientWF_of_rosterFrame (selectSlotClientRosterFrame synced live index syncedWF
            (syncedWF.counts live (session_lookup found).1)) syncedWF
        · exact syncedWF
    next => exact initial

theorem breakPaneGrouped_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (deferExit : Bool) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.breakPaneGrouped (some (windowSessionDispose g deferExit)) g st inv cmd).state := by
  apply Panes.withTarget_prop (P := Clients.ClientsWF) before
  intro source
  apply Panes.withTarget_prop (P := Clients.ClientsWF) before
  intro target
  simp only [Id.run, Pure.pure]
  split
  · exact before
  · split
    next w _ =>
      split
      next p _ =>
        split
        next src _ =>
          split
          next dst dstFound =>
            split
            · exact before
            · split
              next mid shifted old requested chosen =>
                obtain ⟨sid, _, hit⟩ := Option.bind_eq_some_iff.mp dstFound
                obtain ⟨midWF, count⟩ := breakIndexGrouped_clientCounts before (session_lookup hit).1 chosen
                split
                next index _ =>
                  split
                  · exact (breakExistingGrouped_rawClientsWF_of_count g st mid inv cmd src shifted old index w p _
                      deferExit before midWF count).1
                  · exact breakNewGrouped_rawClientsWF g st mid inv cmd shifted index w p _ before midWF count
                next => exact midWF
              next => exact before
          next => exact before
        next => exact before
      next => exact before
    next => exact before

private theorem removeFromMixed_clientRosterFrame {st next : State} {w : Window} {layout : Floating.Layout}
    {id : Nat} {status : Int} {events : List String}
    (ran : Panes.removeFromMixed st w layout id status = some (next, events)) :
    ClientRosterFrame st next := by
  unfold Panes.removeFromMixed at ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨mid, notes⟩, removed, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  have same : next.clients = mid.clients ∧ next.sessions = mid.sessions := by
    cases ran
    exact ⟨rfl, rfl⟩
  obtain ⟨clients, roster⟩ := killFromWindow_clientRosterFrame removed
  exact ⟨same.1.trans clients, (congrArg _ same.2).trans roster⟩

private theorem killMixed_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (w : Window) (id : Nat) (deferExit : Bool) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.killMixed g st inv cmd target w id (some (windowSessionDispose g deferExit))).state := by
  unfold Panes.killMixed
  dsimp only [Id.run, Pure.pure]
  split
  · exact before
  · split
    · exact killPaneGrouped_all_rawClientsWF g st inv cmd deferExit before
    · generalize loopEq : (forIn (m := Id)
        (if Panes.has cmd 'a' then w.panes.filter (·.id != id) else w.panes.filter (·.id == id)) _ _ :
          Id (Option Step × State × List String)) = loop
      let Invariant := fun (b : Option Step × State × List String) =>
        (∀ r, b.1 = some r → Clients.ClientsWF r.state) ∧ Clients.ClientsWF b.2.1
      have valid : Invariant loop := by
        rw [← loopEq]
        apply Panes.forIn_keeps (P := Invariant)
        · exact ⟨by simp, clientWF_of_rosterFrame (a := st)
            ⟨Panes.killMixedStart_clients .., congrArg (List.map fun s : Session => (s.id, s.attached))
              (Panes.killMixedStart_sessions ..)⟩ before⟩
        · intro pane _ b wf
          rcases b with ⟨result, mid, events⟩
          dsimp only [Invariant] at wf
          dsimp only [Id.run, Pure.pure, Bind.bind]
          have early (step : Step) (wfStep : Clients.ClientsWF step.state) :
              Invariant (some step, mid, events) := ⟨fun _ eq => Option.some.inj eq ▸ wfStep, wf.2⟩
          have keepGoing : Invariant (none, mid, events) := ⟨by simp, wf.2⟩
          cases filter : Panes.flag cmd 'f' with
          | none =>
            simp only [filter, ite_true]
            cases current : windowById mid w.id with
            | none => exact early (Panes.silentError st) before
            | some old =>
              cases data : old.floating with
              | none => simp only [data]; exact early (Panes.silentError st) before
              | some layout =>
                simp only [data]
                cases cut : Panes.removeFromMixed mid old layout pane.id
                    (Formats.paneStatus (Panes.zoomContext g) mid old) with
                | none => exact early (Panes.outside st "kill mixed layout") before
                | some out =>
                  obtain ⟨next, notes⟩ := out
                  exact ⟨by simp, clientWF_of_rosterFrame (removeFromMixed_clientRosterFrame cut) wf.2⟩
          | some format =>
            simp only [filter]
            cases expanded : g.expand mid { inv with client := none } (Panes.paneTarget target pane.id) format with
            | none => exact early (Panes.outside st "kill-pane filter format") before
            | some value =>
              by_cases passes : Panes.formatTrue value = true
              · simp only [passes, ite_true]
                cases current : windowById mid w.id with
                | none => exact early (Panes.silentError st) before
                | some old =>
                  cases data : old.floating with
                  | none => simp only [data]; exact early (Panes.silentError st) before
                  | some layout =>
                    simp only [data]
                    cases cut : Panes.removeFromMixed mid old layout pane.id
                        (Formats.paneStatus (Panes.zoomContext g) mid old) with
                    | none => exact early (Panes.outside st "kill mixed layout") before
                    | some out =>
                      obtain ⟨next, notes⟩ := out
                      exact ⟨by simp, clientWF_of_rosterFrame (removeFromMixed_clientRosterFrame cut) wf.2⟩
              · simp only [passes, ite_false]
                exact keepGoing

      cases loop with
      | mk early tail =>
        obtain ⟨next, events⟩ := tail
        cases ran : early with
        | some step => exact valid.1 _ ran
        | none =>
          have wf := valid.2
          have final : ClientRosterFrame next
              (if (Panes.has cmd 'a' == false && w.floating.any (·.overZoom.contains id)) && w.zoom.isSome then
                match windowById next w.id with
                | some changed =>
                  match changed.floating with
                  | some l =>
                    let zoomed := Panes.mixedZoom g next changed l
                      (Panes.popZoomTarget changed l ((w.floating.bind (·.live)).map Prod.fst))
                    (replaceWindow next zoomed, zoomed.zoom.isSome)
                  | none => (next, false)
                | none => (next, false)
              else (next, false)).1 := by
            split
            · split
              · split <;> exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
          exact clientWF_of_rosterFrame final wf

private theorem floatActivateStep_clientsWF {st : State} (cmd : Parse.Cmd) (w : Window)
    (layout : Floating.Layout) (id : Nat) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.floatActivateStep st cmd w layout id).state := by
  unfold Panes.floatActivateStep
  let changed := Panes.floatWindowWith w layout
  by_cases detached : (Panes.has cmd 'd' || layout.modal.any (· != id)) = true
  · simp only [detached, ite_true]
    exact clientWF_of_rosterFrame (a := st) ⟨rfl, rfl⟩ before
  · simp only [detached, Bool.false_eq_true, ite_false]
    have frame : ClientRosterFrame st (Panes.activate st changed id).1 := by
      unfold Panes.activate
      split <;> exact ⟨rfl, rfl⟩
    cases active : Panes.activate st changed id with
    | mk next window =>
      rw [active] at frame
      exact clientWF_of_rosterFrame (transClientRosterFrame frame ⟨rfl, rfl⟩) before

private theorem convertToFloat_clientsWF (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.convertToFloat g st inv cmd).state := by
  apply Panes.withTarget_prop (P := Clients.ClientsWF) before
  intro target
  apply Panes.withTarget_prop (P := Clients.ClientsWF) before
  intro _
  simp only [Id.run, Pure.pure]
  repeat' first
    | exact before
    | exact clientWF_of_rosterFrame (a := st) ⟨rfl, rfl⟩ before
    | exact floatActivateStep_clientsWF _ _ _ _ before
    | split

private theorem retileFloating_clientsWF (g : Given) (st : State) (cmd : Parse.Cmd) (w : Window)
    (layout : Floating.Layout) (id : Nat) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.retileFloating g st cmd w layout id).state := by
  unfold Panes.retileFloating
  simp only [Id.run, Pure.pure]
  repeat' first
    | exact before
    | exact clientWF_of_rosterFrame (a := st) ⟨rfl, rfl⟩ before
    | exact floatActivateStep_clientsWF _ _ _ _ before
    | split

private theorem moveFloating_clientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (w : Window) (layout : Floating.Layout) (id : Nat)
    (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.moveFloating g st inv cmd target w layout id).state := by
  unfold Panes.moveFloating
  simp only [Id.run, Pure.pure]
  repeat' first
    | exact before
    | exact clientWF_of_rosterFrame (a := st) ⟨rfl, rfl⟩ before
    | split

private theorem breakMixed_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (w : Window) (layout : Floating.Layout) (id : Nat) (deferExit : Bool) (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.breakMixed g st inv cmd w layout id (some (windowSessionDispose g deferExit))).state := by
  let result := Panes.breakPaneForGroups (some (windowSessionDispose g deferExit)) g st inv
    (Panes.withoutFlags cmd [Parse.Args.ascii 'P'])
  have resultWF : Clients.ClientsWF result.state :=
    breakPaneGrouped_rawClientsWF g st inv _ deferExit before
  have print (step : Step) (valid : Clients.ClientsWF step.state) :
      Clients.ClientsWF (Panes.withTarget g st inv cmd 't' .window { windowIndex := true } fun target =>
        match target.session.bind (sessionById step.state), paneById step.state id with
        | some row, some (owner, _) =>
          match row.links.find? (·.window == owner.id) with
          | some link => Panes.printResult g st inv cmd (Panes.linkTarget row link id) step
          | none => step
        | _, _ => step).state := by
    apply Panes.withTarget_prop (P := Clients.ClientsWF) before
    intro _
    split
    · split
      · exact Panes.printResult_property before valid
      · exact valid
    · exact valid
  unfold Panes.breakMixed
  dsimp only [Id.run, Pure.pure]
  split
  · exact before
  · split
    · refine Panes.unzoomMixedBreakError_property _ _ _ _ _ _ _ Clients.ClientsWF resultWF ?_
      exact clientWF_of_rosterFrame (a := result.state)
        ⟨Panes.unzoomMixedAt_clients .., congrArg (List.map fun s : Session => (s.id, s.attached))
          (Panes.unzoomMixedAt_sessions ..)⟩ resultWF
    · split
      · exact print _ resultWF
      · split
        next changed _ =>
          split
          next created _ =>
            split
            next data _ =>
              let root := Cell.pane id layout.width layout.height
              let final := replaceWindow (Panes.updateFloatingWindow result.state (Panes.unzoom changed)
                (data.fixStatus (Formats.paneStatus (Panes.zoomContext g) st w)))
                { created with layout := { created.layout with root } }
              have valid : Clients.ClientsWF final :=
                clientWF_of_rosterFrame (a := result.state) ⟨rfl, rfl⟩ resultWF
              exact print { result with state := final, events := Panes.leaveZoomEvents g st w ++ result.events } valid
            next => exact before
          next => exact resultWF
        next => exact resultWF

private theorem joinMixed_rawClientsWF (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (t : Find.FindState) (src dst : Window) (pane : Pane) (id : Nat) (deferExit : Bool)
    (before : Clients.ClientsWF st) :
    Clients.ClientsWF (Panes.joinMixed g st inv cmd t src dst pane id (some (windowSessionDispose g deferExit))).state := by
  let dest := Panes.floatLayoutOf g st dst
  let origin := Panes.floatLayoutOf g st src
  let same := src.id == dst.id
  let dstPlain := if dst.floating.isSome then Panes.mixedUnzoom dst dest else Panes.unzoom dst
  let srcPlain := if same then dstPlain else if src.floating.isSome then Panes.mixedUnzoom src origin else Panes.unzoom src
  let base := if same then replaceWindow st dstPlain else replaceWindow (replaceWindow st dstPlain) srcPlain
  have baseWF : Clients.ClientsWF base := by
    apply clientWF_of_rosterFrame (a := st) _ before
    unfold base
    split <;> exact ⟨rfl, rfl⟩
  let backed := Panes.addFloatingSlot dstPlain st.nextPane
    (Layout.insertPane id st.nextPane (Panes.has cmd 'b') dstPlain.layout.paneIds)
  let result := Panes.transferPaneForGroups g base cmd t srcPlain dstPlain pane id backed (some (windowSessionDispose g deferExit))
  have resultWF : Clients.ClientsWF result.state :=
    transferPaneGrouped_rawClientsWF g base cmd t srcPlain dstPlain pane id backed deferExit baseWF
  have modal (valid : ((origin.modal == some pane.id || dest.modal == some id)) = false) :
      Clients.ClientsWF (Panes.joinMixed g st inv cmd t src dst pane id (some (windowSessionDispose g deferExit))).state := by
    unfold Panes.joinMixed
    dsimp only [Id.run, Pure.pure]
    rw [show ((Panes.floatLayoutOf g st src).modal == some pane.id ||
      (Panes.floatLayoutOf g st dst).modal == some id) = false from valid, ite_eq_right Bool.false_ne_true]
    have layoutEq : (if dst.floating.isSome then Panes.mixedUnzoom dst (Panes.floatLayoutOf g st dst)
          else Panes.unzoom dst) = dstPlain := rfl
    have sourceEq : (if src.id == dst.id then dstPlain else
          if src.floating.isSome then Panes.mixedUnzoom src (Panes.floatLayoutOf g st src) else Panes.unzoom src)
        = srcPlain := rfl
    have baseEq : (if src.id == dst.id then replaceWindow st dstPlain
        else replaceWindow (replaceWindow st dstPlain) srcPlain) = base := rfl
    have backedEq : Panes.addFloatingSlot dstPlain st.nextPane
        (Layout.insertPane id st.nextPane (Panes.has cmd 'b') dstPlain.layout.paneIds) = backed := rfl
    have transferEq : Panes.transferPaneForGroups g base cmd t srcPlain dstPlain pane id backed
        (some (windowSessionDispose g deferExit)) = result := rfl
    rw [layoutEq, sourceEq, baseEq, backedEq, transferEq]
    apply clientsWF_ite
    · exact clientsWF_ite (retileFloating_clientsWF g base cmd dstPlain _ id baseWF) baseWF
    · apply clientsWF_ite baseWF
      split
      · split
        · apply clientsWF_ite before
          split
          · apply clientsWF_ite
            · exact resultWF
            · split
              · split
                · split
                  · exact clientWF_of_rosterFrame (a := result.state) ⟨rfl, rfl⟩ resultWF
                  · split <;> exact clientWF_of_rosterFrame (a := result.state) ⟨rfl, rfl⟩ resultWF
                · exact before
              · exact before
          · exact baseWF
        · exact baseWF
      · exact before
  cases blocked : (origin.modal == some pane.id || dest.modal == some id) with
  | false => exact modal blocked
  | true =>
    unfold Panes.joinMixed
    dsimp only [Id.run, Pure.pure]
    rw [show ((Panes.floatLayoutOf g st src).modal == some pane.id ||
      (Panes.floatLayoutOf g st dst).modal == some id) = true from blocked, ite_eq_left rfl]
    exact before

private theorem finishFloating_clientsWF {st : State} {step : Step} (name : String)
    (before : Clients.ClientsWF st) (valid : Clients.ClientsWF step.state) :
    Clients.ClientsWF (Panes.finishFloating st name step).state := by
  unfold Panes.finishFloating
  split
  · exact valid
  · exact Panes.finish_property before valid

private theorem dispositionPaneFloat_clientsWF {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} {deferExit : Bool}
    (before : Clients.ClientsWF st)
    (name : Panes.textOf (Panes.entryName cmd) = "kill-pane" ∨
      Panes.textOf (Panes.entryName cmd) = "break-pane" ∨
      Panes.textOf (Panes.entryName cmd) = "join-pane" ∨
      Panes.textOf (Panes.entryName cmd) = "move-pane")
    (ran : Panes.runFloatingUnchecked g st inv cmd (some (windowSessionDispose g deferExit)) = some step) :
    Clients.ClientsWF step.state := by
  unfold Panes.runFloatingUnchecked at ran
  obtain ⟨body, ranBody, rfl⟩ := Option.map_eq_some_iff.mp ran
  apply finishFloating_clientsWF _ before
  let engine := Panes.floatingTargetGiven g st cmd
  have killed : ∀ target w id, Clients.ClientsWF
      (Panes.killMixed engine st inv cmd target w id (some (windowSessionDispose engine deferExit))).state :=
    fun target w id => killMixed_rawClientsWF engine st inv cmd target w id deferExit before
  have broken : ∀ w layout id, Clients.ClientsWF
      (Panes.breakMixed engine st inv cmd w layout id (some (windowSessionDispose engine deferExit))).state :=
    fun w layout id => breakMixed_rawClientsWF engine st inv cmd w layout id deferExit before
  have joined : ∀ target src dst pane id, Clients.ClientsWF
      (Panes.joinMixed engine st inv cmd target src dst pane id (some (windowSessionDispose engine deferExit))).state :=
    fun target src dst pane id => joinMixed_rawClientsWF engine st inv cmd target src dst pane id deferExit before
  have dispose : windowSessionDispose g deferExit = windowSessionDispose engine deferExit := by
    rfl
  rw [dispose] at ranBody
  rcases name with spelling | spelling | spelling | spelling
  all_goals
    simp [Panes.floatTransition, spelling, Bind.bind, Option.bind, Pure.pure] at ranBody
    repeat' first
      | contradiction
      | (cases ranBody; first
          | exact killed _ _ _
          | exact broken _ _ _
          | exact joined _ _ _ _ _
          | exact convertToFloat_clientsWF _ _ _ _ before
          | (apply Panes.withTarget_prop (P := Clients.ClientsWF) before
             intro _
             exact moveFloating_clientsWF _ _ _ _ _ _ _ _ before))
      | dsimp only at ranBody
      | split at ranBody

set_option maxHeartbeats 2000000 in
theorem windowDisposition_pane_rawClientsWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step}
    (before : Clients.ClientsWF full.state)
    (name : Panes.textOf (Sessions.entryName cmd) = "kill-pane" ∨
      Panes.textOf (Sessions.entryName cmd) = "break-pane" ∨
      Panes.textOf (Sessions.entryName cmd) = "join-pane" ∨
      Panes.textOf (Sessions.entryName cmd) = "move-pane")
    (ran : windowDispositionStep params full inv cmd = some raw) : Clients.ClientsWF raw.state := by
  apply windowDispositionStep_clients_of_core before ran
  intro floating step ranCore
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let st := full.state
  let d := params.deferWindowSizes
  let dispose := some (windowSessionDispose g d)
  change runWindowDispositionCore g st inv cmd d floating = some step at ranCore
  cases guarded : dispositionInputGuard g st inv cmd with
  | some reason =>
    have eq : Sessions.outside st reason = step := Option.some.inj (by
      simpa only [runWindowDispositionCore, guarded] using ranCore)
    rw [← eq]
    exact before
  | none =>
    cases floating
    · let args := Panes.paneRunArgs g st inv cmd
      have catalog : g.catalog = args.1.catalog := by
        unfold args Panes.paneRunArgs
        split
        · rfl
        · split <;> rfl
      have disposal : windowSessionDispose g d = windowSessionDispose args.1 d := by
        unfold windowSessionDispose Events.windowDispositionSwept Events.groupsSweep Clients.destroysUnattached
          Clients.sessionDisposer Clients.sessionDisposition Clients.eligibleUnattached Sessions.optionNumber
        rw [catalog]
      have lift (execute : Panes.Executor) (normal : Panes.isZoomToggle cmd = false)
          (ran : Panes.paneTransition g st inv cmd execute = step)
          (wf : Clients.ClientsWF (execute args.1 st inv args.2).state) : Clients.ClientsWF step.state := by
        rw [← ran]
        exact (paneTransition_disposition_rawClientsWF before normal wf).1
      rcases name with killPane | breakPane | joinPane | movePane
      · apply lift (Panes.killPaneGrouped dispose)
        · simp [Panes.isZoomToggle, ← panes_entryName_eq, killPane]
        · exact Option.some.inj (by simpa only [runWindowDispositionCore, guarded, killPane, Bool.false_eq_true, ite_false] using ranCore)
        · change Clients.ClientsWF (Panes.killPaneGrouped (some (windowSessionDispose g d)) args.1 st inv args.2).state
          rw [disposal]
          exact killPaneGrouped_all_rawClientsWF args.1 st inv args.2 d before
      · apply lift (Panes.breakPaneGrouped dispose)
        · simp [Panes.isZoomToggle, ← panes_entryName_eq, breakPane]
        · exact Option.some.inj (by simpa only [runWindowDispositionCore, guarded, breakPane, Bool.false_eq_true, ite_false] using ranCore)
        · change Clients.ClientsWF (Panes.breakPaneGrouped (some (windowSessionDispose g d)) args.1 st inv args.2).state
          rw [disposal]
          exact breakPaneGrouped_rawClientsWF args.1 st inv args.2 d before
      · apply lift (Panes.joinOrMoveGrouped false dispose)
        · simp [Panes.isZoomToggle, ← panes_entryName_eq, joinPane]
        · exact Option.some.inj (by simpa [runWindowDispositionCore, guarded, joinPane] using ranCore)
        · change Clients.ClientsWF (Panes.joinOrMoveGrouped false (some (windowSessionDispose g d)) args.1 st inv args.2).state
          rw [disposal]
          exact joinOrMoveGrouped_rawClientsWF false args.1 st inv args.2 d before
      · apply lift (Panes.joinOrMoveGrouped true dispose)
        · simp [Panes.isZoomToggle, ← panes_entryName_eq, movePane]
        · exact Option.some.inj (by simpa [runWindowDispositionCore, guarded, movePane] using ranCore)
        · change Clients.ClientsWF (Panes.joinOrMoveGrouped true (some (windowSessionDispose g d)) args.1 st inv args.2).state
          rw [disposal]
          exact joinOrMoveGrouped_rawClientsWF true args.1 st inv args.2 d before
    · cases guard : floatingUnsafeReason g st inv cmd with
      | some reason =>
        have eq : Sessions.outside st reason = step := Option.some.inj (by
          simpa only [runWindowDispositionCore, guarded, guard, ite_true] using ranCore)
        rw [← eq]
        exact before
      | none =>
        apply dispositionPaneFloat_clientsWF before (by simpa only [panes_entryName_eq] using name)
        simpa only [runWindowDispositionCore, guarded, guard, ite_true] using ranCore

theorem windowDispositionStep_rawClientsWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step}
    (before : Clients.ClientsWF full.state) (ran : windowDispositionStep params full inv cmd = some raw) :
    Clients.ClientsWF raw.state := by
  have tag : windowDispositionCommand (Sessions.entryName cmd) = true := by
    cases recognized : windowDispositionCommand (Sessions.entryName cmd)
    · simp [windowDispositionStep, windowDispositionTarget, recognized, Bind.bind, Option.bind] at ran
    · rfl
  simp only [windowDispositionCommand, List.map_cons, List.map_nil, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at tag
  rcases tag with kill | unlink | move | killPane | breakPane | joinPane | movePane
  · exact windowDisposition_killOrUnlink_rawClientsWF before (Or.inl kill) ran
  · exact windowDisposition_killOrUnlink_rawClientsWF before (Or.inr unlink) ran
  · exact windowDisposition_moveWindow_rawClientsWF before move ran
  · exact windowDisposition_pane_rawClientsWF before (Or.inl (by rw [killPane]; decide +kernel)) ran
  · exact windowDisposition_pane_rawClientsWF before (Or.inr (Or.inl (by rw [breakPane]; decide +kernel))) ran
  · exact windowDisposition_pane_rawClientsWF before (Or.inr (Or.inr (Or.inl (by rw [joinPane]; decide +kernel)))) ran
  · exact windowDisposition_pane_rawClientsWF before (Or.inr (Or.inr (Or.inr (by rw [movePane]; decide +kernel)))) ran

theorem windowDispositionStep_accepts {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step}
    (before : Panes.GroupStateWF full.state) (ran : windowDispositionStep params full inv cmd = some raw) :
    @decide _ (decideDispositionPublication full.state raw.state) = true := by
  have structural := windowDispositionStep_preserves before ran
  exact @decide_eq_true _ (decideDispositionPublication full.state raw.state)
    ⟨structural.1, dispositionGroups_of_invariants full.state structural.2.1 structural.2.2⟩

theorem windowDispositionStep_unchecked_invariants {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step}
    (before : FullInvariant full) (clients : Clients.ClientsWF full.state)
    (ran : windowDispositionStep params full inv cmd = some raw) :
    publishDisposition full raw = publishDisposition full raw false ∧
    ∀ result, publishDisposition full raw false = .step result →
      FullInvariant result.full ∧ Clients.ClientsWF result.full.state ∧ result.full.state = raw.state := by
  have rawClients := windowDispositionStep_rawClientsWF clients ran
  have structural := windowDispositionStep_preserves ⟨before.1.server, before.2.1, before.2.2⟩ ran
  obtain ⟨same, valid⟩ := publishDisposition_without_net before.1 structural
  refine ⟨same, fun result published => ?_⟩
  obtain ⟨clientsWF, state⟩ := publishDisposition_unchecked_of_rawClientsWF rawClients published
  exact ⟨valid result published, state, clientsWF⟩

theorem runWindowDisposition_marked (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (deferExit floating : Bool) {raw : Step}
    (core : runWindowDispositionCore { g with guardGroupRenumber := true } st inv cmd deferExit floating = some raw)
    (marked : raw.events.contains (Parse.bytes Groups.reentrySweepFailure) = true) :
    runWindowDisposition g st inv cmd deferExit floating =
      some (Sessions.outside st (if raw.events.contains (Parse.bytes Groups.renumberFailure) then
        Groups.renumberFailure else Groups.reentrySweepFailure)) := by
  have hit : Parse.bytes Groups.reentrySweepFailure ∈ raw.events := by simpa using marked
  simp [runWindowDisposition, core, hit]

end Tmuxspec.Server.Exec
