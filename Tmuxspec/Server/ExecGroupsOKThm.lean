import Tmuxspec.Server.ExecExeThm
import Tmuxspec.Server.ExecMaintenanceThm
import Tmuxspec.Server.ExecCheckedPaneThm
import Tmuxspec.Server.GroupsRunThm
import Tmuxspec.Server.QueueThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

def RosterSubset (a b : State) : Prop :=
  ∀ row ∈ Groups.roster b, row ∈ Groups.roster a

theorem rosterSubset_refl (st : State) : RosterSubset st st :=
  fun _ h => h

theorem rosterSubset_trans {a b c : State} (h1 : RosterSubset a b) (h2 : RosterSubset b c) :
    RosterSubset a c :=
  fun row hr => h1 row (h2 row hr)

theorem rosterSubset_of_sessions {a b : State} (h : b.sessions = a.sessions) : RosterSubset a b := by
  intro row hr
  simpa [Groups.roster, h] using hr

theorem rosterSubset_of_eq {a b : State} (h : Groups.roster b = Groups.roster a) : RosterSubset a b := by
  intro row hr
  rwa [h] at hr

theorem rosterSubset_groupsOK {a b : State} (h : RosterSubset a b) (ok : Groups.GroupsOK a) :
    Groups.GroupsOK b :=
  ok.of_roster_subset h

theorem selectIndex_fields (s : Session) (idx : Nat) (birth : Option (Nat × Nat)) :
    (Sessions.selectIndex s idx birth).id = s.id ∧
    (Sessions.selectIndex s idx birth).group = s.group ∧
    (Sessions.selectIndex s idx birth).groupPosition = s.groupPosition ∧
    (Sessions.selectIndex s idx birth).links = s.links := by
  unfold Sessions.selectIndex
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem groupsPreserved_replaceSession {st : State} {s : Session}
    (h : ∃ old ∈ st.sessions, s.id = old.id ∧ s.group = old.group ∧ s.groupPosition = old.groupPosition ∧ s.links = old.links) :
    Clients.GroupsPreserved st (replaceSession st s) := by
  intro x hx
  obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hx
  by_cases hit : (y.id == s.id) = true
  · simp only [hit, ite_true] at hyEq
    subst hyEq
    exact h
  · simp only [hit, Bool.false_eq_true, ite_false] at hyEq
    subst hyEq
    exact ⟨y, hy, rfl, rfl, rfl, rfl⟩

theorem groupsPreserved_of_sessions {a b : State} (h : b.sessions = a.sessions) :
    Clients.GroupsPreserved a b := by
  intro x hx
  exact ⟨x, h ▸ hx, rfl, rfl, rfl, rfl⟩

theorem alertsShape_groupsPreserved {a b : State} (h : Alerts.shape b = Alerts.shape a) :
    Clients.GroupsPreserved a b := by
  intro x hx
  have hx' : Alerts.sessionShape x ∈ (Alerts.shape a).sessions := by
    rw [← h]
    exact List.mem_map_of_mem hx
  obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hx'
  refine ⟨y, hy, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Session.id hyEq).symm
  · exact (congrArg Session.group hyEq).symm
  · exact (congrArg Session.groupPosition hyEq).symm
  · exact (congrArg Session.links hyEq).symm

theorem clearSession_groupsPreserved (e : Alerts.Effect) (sid : Nat) :
    Clients.GroupsPreserved e.state (Alerts.clearSession e sid).state := by
  unfold Alerts.clearSession
  cases hS : sessionById e.state sid with
  | none => exact Clients.GroupsPreserved.refl _
  | some s =>
    exact groupsPreserved_replaceSession ⟨s, List.mem_of_find?_eq_some hS, rfl, rfl, rfl, rfl⟩

theorem attach_groupsPreserved (g : Given) (e : Alerts.Effect) (sid : Nat) :
    Clients.GroupsPreserved e.state (Alerts.attach g e sid).state := by
  unfold Alerts.attach
  cases hS : sessionById e.state sid with
  | none => exact Clients.GroupsPreserved.refl _
  | some s =>
    dsimp only
    have h1 : Clients.GroupsPreserved e.state (replaceSession e.state (Alerts.clearLink s s.current)) :=
      groupsPreserved_replaceSession ⟨s, List.mem_of_find?_eq_some hS, rfl, rfl, rfl, rfl⟩
    have h2 : Alerts.shape (s.links.foldl (fun eff link => Alerts.checkWindow g eff link.window)
        { e with state := replaceSession e.state (Alerts.clearLink s s.current) }).state =
        Alerts.shape (replaceSession e.state (Alerts.clearLink s s.current)) :=
      Alerts.foldl_shape s.links _ Alerts.Effect.state (fun eff link => Alerts.checkWindow g eff link.window)
        (fun a link => Alerts.checkWindow_shape g a link.window)
    exact h1.trans (alertsShape_groupsPreserved h2)

theorem commandAlertEffects_groupsPreserved (p : Queue.Params) (before : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (step : Step) (occurrences : List Events.Occurrence) :
    Clients.GroupsPreserved step.state (Queue.commandAlertEffects p before data prep step occurrences).state := by
  unfold Queue.commandAlertEffects
  dsimp only
  split
  · exact Clients.GroupsPreserved.refl _
  · let swap := prep.command.name == bytes "swap-window"
    let reindexed := prep.command.name == bytes "move-window" && prep.command.has 'r' ||
      ([bytes "new-window", bytes "break-pane"].contains prep.command.name && (prep.command.has 'a' || prep.command.has 'b'))
    let st1 := Alerts.reconcileMasks before step.state swap reindexed
    let e1 : Alerts.Effect := ⟨st1, data.alerts, [], []⟩
    let e2 := Alerts.afterSelection p.given before e1
    let e3 := if prep.command.name == bytes "kill-session" && prep.command.has 'C' then
      prep.target.session.elim e2 (Alerts.clearSession e2) else e2
    let hasSilence := prep.command.args.head?.any (fun arg => Queue.valueText arg == bytes "monitor-silence")
    let e4 := if [bytes "set-option", bytes "set-window-option"].contains prep.command.name &&
      hasSilence then Alerts.resetAllTimers p.given e3 else e3
    have h1 : Clients.GroupsPreserved step.state e1.state :=
      alertsShape_groupsPreserved (reconcileMasks_shape before step.state swap reindexed)
    have h2 : Clients.GroupsPreserved e1.state e2.state :=
      alertsShape_groupsPreserved (afterSelection_shape p.given before e1)
    have h3 : Clients.GroupsPreserved e2.state e3.state := by
      dsimp only [e3]
      split
      · cases prep.target.session with
        | none => exact Clients.GroupsPreserved.refl _
        | some sid => exact clearSession_groupsPreserved e2 sid
      · exact Clients.GroupsPreserved.refl _
    have h4 : Clients.GroupsPreserved e3.state e4.state := by
      dsimp only [e4]
      split <;> exact Clients.GroupsPreserved.refl _
    have hFold (xs : List Events.Occurrence) (init : Alerts.Effect) :
        Clients.GroupsPreserved init.state (xs.foldl (fun effect (_, event) =>
          match event with
          | .clientSessionChanged _ session _ => Alerts.attach p.given effect session
          | _ => effect) init).state := by
      induction xs generalizing init with
      | nil => exact Clients.GroupsPreserved.refl _
      | cons x rest ih =>
        rcases x with ⟨_, ev⟩
        cases ev with
        | clientSessionChanged _ sid _ => exact (attach_groupsPreserved p.given init sid).trans (ih _)
        | _ => exact ih init
    exact (((h1.trans h2).trans h3).trans h4).trans (hFold occurrences e4)

theorem stageCommandEvents_groupsPreserved (p : Queue.Params) (before : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (step : Step) (occurrences : List Events.Occurrence)
    (extra : List Hooks.Payload) :
    Clients.GroupsPreserved step.state
      (Queue.stageCommandEvents p before data prep step occurrences extra).1.state :=
  commandAlertEffects_groupsPreserved p before data prep step occurrences

theorem navigation_groupsPreserved (g : Given) {st : State} {s : Session} (hs : s ∈ st.sessions)
    (prev : Bool) : Clients.GroupsPreserved st (Alerts.navigation g st s prev).state := by
  unfold Alerts.navigation
  cases Alerts.nextAlert s prev with
  | none => exact Clients.GroupsPreserved.refl st
  | some idx =>
    dsimp only
    have hSel : Clients.GroupsPreserved st (Sessions.select st s idx).1 := by
      unfold Sessions.select
      split
      · exact Clients.GroupsPreserved.refl st
      · have hf := selectIndex_fields s idx (some (st.nextWindow, st.clock + 1))
        exact groupsPreserved_replaceSession ⟨s, hs, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
    exact hSel.trans (groupsPreserved_of_sessions (Groups.recalculateSizes_sessions g _))

theorem appendClient_groupsPreserved (full : Full) (name : Bytes) (session : Option Nat)
    (utf8 : Bool) (peer : Peer) :
    Clients.GroupsPreserved full.state (appendClient full name session utf8 peer).state := by
  intro x hx
  unfold appendClient at hx
  dsimp only [tick] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  refine ⟨y, hy, ?_, ?_, ?_, ?_⟩ <;> (unfold noteAttachment; split <;> rfl)

theorem addClient_groupsPreserved {full next : Full} {name : Bytes} {session : Option Nat}
    {utf8 : Bool} {peer : Peer} {id : Nat}
    (h : addClient full name session utf8 peer = some (next, id)) :
    Clients.GroupsPreserved full.state next.state := by
  unfold addClient at h
  split at h
  · cases h
    exact appendClient_groupsPreserved full name session utf8 peer
  · cases h

theorem rosterSubset_replaceSession {st : State} {s : Session}
    (h : ∃ old ∈ st.sessions, s.id = old.id ∧ s.group = old.group ∧ s.groupPosition = old.groupPosition) :
    RosterSubset st (replaceSession st s) := by
  intro row hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hx
  by_cases hit : (y.id == s.id) = true
  · simp only [hit, ite_true] at hyEq
    subst hyEq
    obtain ⟨old, hOld, h1, h2, h3⟩ := h
    exact List.mem_map.mpr ⟨old, hOld, by simp [Groups.membership, h1, h2, h3]⟩
  · simp only [hit, Bool.false_eq_true, ite_false] at hyEq
    subst hyEq
    exact List.mem_map.mpr ⟨y, hy, rfl⟩

theorem rosterSubset_removeSession (st : State) (sid : Nat) :
    RosterSubset st (removeSession st sid) := by
  intro row hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩

theorem rosterSubset_mapSessions (st : State) (f : Session → Session)
    (h : ∀ s ∈ st.sessions, (f s).id = s.id ∧ (f s).group = s.group ∧ (f s).groupPosition = s.groupPosition) :
    RosterSubset st { st with sessions := st.sessions.map f } := by
  intro row hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h1, h2, h3⟩ := h y hy
  exact List.mem_map.mpr ⟨y, hy, by simp [Groups.membership, h1, h2, h3]⟩

theorem rosterSubset_clearAlertsOn (st : State) (wid : Nat) :
    RosterSubset st (Groups.clearAlertsOn st wid) :=
  rosterSubset_mapSessions st _ (fun _ _ => ⟨rfl, rfl, rfl⟩)

theorem rosterSubset_invalidateLinks (st : State) (sid : Nat) :
    RosterSubset st (Groups.invalidateLinks st sid) :=
  rosterSubset_mapSessions st _ (fun _ _ => ⟨rfl, rfl, rfl⟩)

theorem rosterSubset_eraseSlotAlerts (st : State) (sid index : Nat) :
    RosterSubset st (Groups.eraseSlotAlerts st sid index) :=
  rosterSubset_mapSessions st _ (fun s _ => by split <;> exact ⟨rfl, rfl, rfl⟩)

theorem rosterSubset_select (st : State) {s : Session} (hs : s ∈ st.sessions) (idx : Nat) :
    RosterSubset st (Sessions.select st s idx).1 := by
  unfold Sessions.select
  split
  · exact rosterSubset_refl st
  · have hf := selectIndex_fields s idx (some (st.nextWindow, st.clock + 1))
    exact rosterSubset_replaceSession ⟨s, hs, hf.1, hf.2.1, hf.2.2.1⟩

theorem rosterSubset_selectSlot (st : State) {s : Session} (hs : s ∈ st.sessions) (idx : Nat) :
    RosterSubset st (Groups.selectSlot st s idx).1 := by
  unfold Groups.selectSlot
  cases linkAt s idx with
  | none => exact rosterSubset_refl st
  | some link =>
    dsimp only
    split
    · exact rosterSubset_refl st
    · exact rosterSubset_trans (rosterSubset_select st hs idx) (rosterSubset_clearAlertsOn _ link.window)

theorem rosterSubset_drainLinks (st : State) (sid : Nat) (kept : List Winlink) (pin : Option Nat)
    (links : List Winlink) :
    RosterSubset st (Groups.drainLinks st sid kept pin links).1 := by
  induction links generalizing st with
  | nil => exact rosterSubset_refl st
  | cons l rest ih =>
    simp only [Groups.drainLinks]
    have hRel : RosterSubset st (Sessions.releaseWindow st l.window
        (if rest.any (·.window == l.window) then some l.window else pin)).1 :=
      rosterSubset_of_sessions (Sessions.releaseWindow_sessions st l.window _)
    exact rosterSubset_trans hRel (ih _)

theorem rosterSubset_rebuildPeer (st : State) (src : Session) {dst : Session}
    (hd : dst ∈ st.sessions) (pin : Option Nat) :
    RosterSubset st (Groups.rebuildPeer st src dst pin).1 := by
  unfold Groups.rebuildPeer
  cases src.links.head? with
  | none => exact rosterSubset_refl st
  | some first =>
    dsimp only
    have hBind : RosterSubset st (Groups.bindReplica st src dst first) :=
      rosterSubset_trans (rosterSubset_replaceSession (s := Groups.rebuildSession src dst first) ⟨dst, hd, rfl, rfl, rfl⟩)
        (rosterSubset_invalidateLinks _ dst.id)
    exact rosterSubset_trans hBind (rosterSubset_drainLinks _ dst.id src.links pin _)

theorem rosterSubset_syncOne (st : State) (src dst : Nat) (pin : Option Nat) :
    RosterSubset st (Groups.syncOne st src dst pin).1 := by
  unfold Groups.syncOne
  split
  · exact rosterSubset_refl st
  · cases hSrc : sessionById st src with
    | none => exact rosterSubset_refl st
    | some s =>
      cases hDst : sessionById st dst with
      | none => exact rosterSubset_refl st
      | some r =>
        dsimp only
        split
        · exact rosterSubset_refl st
        · have hPrep : RosterSubset st ((Groups.chooseOldCurrent s r).elim (st, []) (Groups.selectSlot st r)).1 := by
            cases Groups.chooseOldCurrent s r with
            | none => exact rosterSubset_refl st
            | some idx => exact rosterSubset_selectSlot st (List.mem_of_find?_eq_some hDst) idx
          cases sessionById ((Groups.chooseOldCurrent s r).elim (st, []) (Groups.selectSlot st r)).1 src with
          | none => exact hPrep
          | some s' =>
            cases hR' : sessionById ((Groups.chooseOldCurrent s r).elim (st, []) (Groups.selectSlot st r)).1 dst with
            | none => exact hPrep
            | some r' => exact rosterSubset_trans hPrep (rosterSubset_rebuildPeer _ s' (List.mem_of_find?_eq_some hR') pin)

theorem rosterSubset_syncFrom (st : State) (sid : Nat) (pin : Option Nat) :
    RosterSubset st (Groups.syncFrom st sid pin).1 := by
  unfold Groups.syncFrom
  cases sessionById st sid with
  | none => exact rosterSubset_refl st
  | some s =>
    have loop (ps : List Session) (acc : State × List Groups.Event) :
        RosterSubset acc.1 (ps.foldl (fun (state, events) peer =>
          let (state, emitted) := Groups.syncOne state sid peer.id pin
          (state, events ++ emitted)) acc).1 := by
      induction ps generalizing acc with
      | nil => exact rosterSubset_refl _
      | cons p rest ih =>
        exact rosterSubset_trans (rosterSubset_syncOne acc.1 sid p.id pin) (ih _)
    exact loop _ _

theorem rosterSubset_destroyMember (st : State) (s : Session) (pin : Option Nat) :
    RosterSubset st (Groups.destroyMember st s pin).1 := by
  unfold Groups.destroyMember
  exact rosterSubset_trans (rosterSubset_trans (rosterSubset_removeSession st s.id) (rosterSubset_invalidateLinks _ s.id))
    (rosterSubset_drainLinks _ s.id [] pin _)

theorem rosterSubset_destroyGroup (st : State) (s : Session) (pin : Option Nat)
    {out : State × List Groups.Event} (h : Groups.destroyGroup st s pin = .ok out) :
    RosterSubset st out.1 := by
  have loop (ps : List Session) (acc : State × List Groups.Event) {res : State × List Groups.Event}
      (hL : ps.foldlM (fun (state, events) victim => do
        let (state, despawned) ← Groups.destroyCandidate pin state victim.id
        return (state, events ++ despawned)) acc = .ok res) :
      RosterSubset acc.1 res.1 := by
    induction ps generalizing acc with
    | nil => cases hL; exact rosterSubset_refl _
    | cons p rest ih =>
      rw [List.foldlM_cons] at hL
      cases hC : Groups.destroyCandidate pin acc.1 p.id with
      | error e => simp [hC, bind, Except.bind] at hL
      | ok pair =>
        have hL' : rest.foldlM (fun (state, events) victim => do
            let (state, despawned) ← Groups.destroyCandidate pin state victim.id
            return (state, events ++ despawned)) (pair.1, acc.2 ++ pair.2) = .ok res := by
          simpa only [hC, bind, Except.bind, pure, Except.pure] using hL
        have hStep : RosterSubset acc.1 pair.1 := by
          unfold Groups.destroyCandidate at hC
          cases hF : sessionById acc.1 p.id with
          | none => simp [hF, pure, Except.pure] at hC; rw [← hC]; exact rosterSubset_refl _
          | some v =>
            simp only [hF] at hC
            split at hC
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at hC
            · simp [pure, Except.pure] at hC; rw [← hC]; exact rosterSubset_destroyMember _ v pin
        exact rosterSubset_trans hStep (ih (pair.1, acc.2 ++ pair.2) hL')
  exact loop _ _ h

theorem destroySession_sessions (st : State) (s : Session) (pin : Option Nat) :
    (Sessions.destroySession st s pin).1.sessions = (removeSession st s.id).sessions := by
  unfold Sessions.destroySession
  have loop (ls : List Winlink) (acc : State × List String) :
      (ls.foldl (fun (state, events) link =>
        let linkedLater := ((Sessions.sessionLinkOrder s).dropWhile (·.index != link.index)).drop 1
        let linkPin := if linkedLater.any (·.window == link.window) then some link.window else pin
        let (state, close) := Sessions.releaseWindow state link.window linkPin
        (state, events ++ ["window-unlinked"] ++ close)) acc).1.sessions = acc.1.sessions := by
    induction ls generalizing acc with
    | nil => rfl
    | cons l rest ih =>
      exact (ih _).trans (Sessions.releaseWindow_sessions acc.1 l.window _)
  exact loop _ _

theorem rosterSubset_dropLink (st : State) {s : Session}
    (hs : ∃ old ∈ st.sessions, s.id = old.id ∧ s.group = old.group ∧ s.groupPosition = old.groupPosition)
    (l : Winlink) (pin : Option Nat) : RosterSubset st (Sessions.dropLink st s l pin).1 := by
  unfold Sessions.dropLink
  have h1 : RosterSubset st (replaceSession st (Sessions.eraseLink s l.index)) :=
    rosterSubset_replaceSession hs
  have h2 : (Sessions.releaseWindow (Sessions.clearLinkMark (replaceSession st (Sessions.eraseLink s l.index)) s.id l.index) l.window pin).1.sessions =
      (replaceSession st (Sessions.eraseLink s l.index)).sessions := by
    rw [Sessions.releaseWindow_sessions]; rfl
  exact rosterSubset_trans h1 (rosterSubset_of_sessions h2)

theorem rosterSubset_detach (st : State) {s : Session} (hs : s ∈ st.sessions) (l : Winlink)
    (pin : Option Nat) : RosterSubset st (Sessions.detach st s l pin).1 := by
  unfold Sessions.detach
  split
  · exact rosterSubset_trans (rosterSubset_removeSession st s.id) (rosterSubset_of_sessions (destroySession_sessions st s pin))
  · have hSel : RosterSubset st
        (if s.current == l.index then
          match ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true).filter (· != l.index) with
          | some idx => Sessions.select st s idx
          | none => (st, s, [])
        else (st, s, [])).1 ∧
        let step := if s.current == l.index then
          match ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true).filter (· != l.index) with
          | some idx => Sessions.select st s idx
          | none => (st, s, [])
        else (st, s, [])
        ∃ old ∈ step.1.sessions,
          step.2.1.id = old.id ∧ step.2.1.group = old.group ∧ step.2.1.groupPosition = old.groupPosition := by
      split
      · cases ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true).filter (· != l.index) with
        | none => exact ⟨rosterSubset_refl st, s, hs, rfl, rfl, rfl⟩
        | some idx =>
          refine ⟨rosterSubset_select st hs idx, ?_⟩
          unfold Sessions.select
          dsimp only
          split
          · exact ⟨s, hs, rfl, rfl, rfl⟩
          · have hf := selectIndex_fields s idx (some (st.nextWindow, st.clock + 1))
            refine ⟨Sessions.selectIndex s idx (some (st.nextWindow, st.clock + 1)), ?_, rfl, rfl, rfl⟩
            exact List.mem_map.mpr ⟨s, hs, by simp [hf.1]⟩
      · exact ⟨rosterSubset_refl st, s, hs, rfl, rfl, rfl⟩
    exact rosterSubset_trans hSel.1 (rosterSubset_dropLink _ hSel.2 l pin)

theorem rosterSubset_detachedSlot (st : State) {s : Session} (hs : s ∈ st.sessions) (l : Winlink)
    (pin : Option Nat) : RosterSubset st (Groups.detachedSlot st s l pin).1 := by
  unfold Groups.detachedSlot
  dsimp only
  have h1 := rosterSubset_trans (rosterSubset_detach st hs l pin) (rosterSubset_eraseSlotAlerts _ s.id l.index)
  cases (if (Sessions.detach st s l pin).2.contains "session-window-changed" then
      (sessionById (Sessions.detach st s l pin).1 s.id).bind fun live => linkAt live live.current
    else none) with
  | none => exact h1
  | some cur => exact rosterSubset_trans h1 (rosterSubset_clearAlertsOn _ cur.window)

theorem rosterSubset_detachLink (st : State) {s : Session} (hs : s ∈ st.sessions) (l : Winlink)
    (pin : Option Nat) {out : State × List Groups.Event} (h : Groups.detachLink st s l pin = .ok out) :
    RosterSubset st out.1 := by
  unfold Groups.detachLink at h
  split at h
  · exact rosterSubset_destroyGroup st s pin h
  · cases h
    exact rosterSubset_trans (rosterSubset_detachedSlot st hs l pin) (rosterSubset_syncFrom _ s.id pin)

theorem detachLink_error_outside {st : State} {s : Session} {l : Winlink} {pin : Option Nat} {e : Step}
    (h : Groups.detachLink st s l pin = .error e) : ∃ msg, e.status = .outside msg := by
  unfold Groups.detachLink at h
  split at h
  · unfold Groups.destroyGroup at h
    have loop (ps : List Session) (acc : State × List Groups.Event)
        (hF : ps.foldlM (fun (state, events) victim => do
          let (state, despawned) ← Groups.destroyCandidate pin state victim.id
          return (state, events ++ despawned)) acc = .error e) :
        ∃ msg, e.status = .outside msg := by
      induction ps generalizing acc with
      | nil => simp [pure, Except.pure] at hF
      | cons p rest ih =>
        rw [List.foldlM_cons] at hF
        cases hDC : Groups.destroyCandidate pin acc.1 p.id with
        | ok pair =>
          exact ih (pair.1, acc.2 ++ pair.2) (by simpa only [hDC, bind, Except.bind, pure, Except.pure] using hF)
        | error err0 =>
          simp only [hDC, bind, Except.bind, Except.error.injEq] at hF
          subst err0
          unfold Groups.destroyCandidate at hDC
          cases hQ : sessionById acc.1 p.id with
          | none => simp [hQ, pure, Except.pure] at hDC
          | some v =>
            simp only [hQ] at hDC
            split at hDC
            · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map, Except.error.injEq] at hDC
              rw [← hDC]; exact ⟨_, rfl⟩
            · simp [pure, Except.pure] at hDC
    exact loop _ _ h
  · simp [pure, Except.pure] at h

theorem killHosted_error_outside {wid sid : Nat} {pin : Option Nat} {fuel : Nat} {st : State} {e : Step}
    (h : Groups.killHosted wid sid pin none fuel st = .error e) : ∃ msg, e.status = .outside msg := by
  induction fuel generalizing st with
  | zero => simp [Groups.killHosted] at h
  | succ fuel ih =>
    rw [Groups.killHosted] at h
    cases hS : sessionById st sid with
    | none => simp [hS, pure, Except.pure] at h
    | some s =>
      simp only [hS] at h
      cases hL : s.links.find? (·.window == wid) with
      | none => simp [hL, pure, Except.pure] at h
      | some l =>
        simp only [hL] at h
        cases hD : Groups.detachLink st s l pin with
        | error err0 =>
          simp only [hD, bind, Except.bind, Except.error.injEq] at h; subst err0
          exact detachLink_error_outside hD
        | ok pair =>
          simp only [hD, bind, Except.bind] at h
          cases hRec : Groups.killHosted wid sid pin none fuel pair.1 with
          | ok _ => simp [hRec, pure, Except.pure] at h
          | error err0 =>
            simp only [hRec, Except.error.injEq] at h; subst err0
            exact ih hRec

theorem killWindowId_error_outside {g : Given} {st : State} {wid : Nat} {rekey : Bool} {e : Step}
    (h : Groups.killWindowId g st wid rekey = .error e) : ∃ msg, e.status = .outside msg := by
  unfold Groups.killWindowId at h
  cases hFold : st.sessions.foldlM (fun acc s => (Groups.killWindowVisit wid acc s).map (Groups.rekeyVisited g rekey)) (st, []) with
  | ok _ => simp [hFold, bind, Except.bind, pure, Except.pure] at h
  | error err0 =>
    simp only [hFold, bind, Except.bind, Except.error.injEq] at h; subst err0
    have loop (cs : List Session) (acc : State × List Groups.Event)
        (hF : cs.foldlM (fun acc s => (Groups.killWindowVisit wid acc s).map (Groups.rekeyVisited g rekey)) acc = .error e) :
        ∃ msg, e.status = .outside msg := by
      induction cs generalizing acc with
      | nil => simp [pure, Except.pure] at hF
      | cons c rest ih =>
        rw [List.foldlM_cons] at hF
        cases hV : Groups.killWindowVisit wid acc c with
        | ok stage =>
          exact ih (Groups.rekeyVisited g rekey stage) (by simpa only [hV, Except.map, bind, Except.bind] using hF)
        | error err1 =>
          simp only [hV, Except.map, bind, Except.bind, Except.error.injEq] at hF; subst err1
          unfold Groups.killWindowVisit at hV
          cases hQ : sessionById acc.1 c.id with
          | none => simp [hQ, pure, Except.pure] at hV
          | some m =>
            simp only [hQ] at hV
            split at hV
            · simp [pure, Except.pure] at hV
            · cases hKH : Groups.killHosted wid m.id (some wid) none m.links.length acc.1 with
              | ok _ => simp [hKH, bind, Except.bind, pure, Except.pure] at hV
              | error err2 =>
                simp only [hKH, bind, Except.bind, Except.error.injEq] at hV; subst err2
                exact killHosted_error_outside hKH
    exact loop _ _ hFold

theorem sessionIds_of_roster_eq {a b : State} (h : Groups.roster b = Groups.roster a) :
    b.sessions.map Session.id = a.sessions.map Session.id := by
  have p := congrArg (List.map Prod.fst) h
  simpa [Groups.roster, List.map_map, Function.comp_def, Groups.membership] using p

theorem roster_renumberOne_of_nodup (g : Given) {st : State} {s old : Session}
    (ids : (st.sessions.map Session.id).Nodup)
    (hOld : old ∈ st.sessions) (hRow : Groups.membership old = Groups.membership s) :
    Groups.roster (Groups.renumberOne g st s) = Groups.roster st := by
  unfold Groups.renumberOne
  dsimp only
  split
  · rfl
  · have hRen : Groups.roster (Sessions.renumber g st s) = Groups.roster st := by
      unfold Sessions.renumber
      dsimp only
      split
      · rfl
      · change Groups.roster (replaceSession st _) = Groups.roster st
        exact Groups.roster_replace_ids ids hOld hRow
    cases hF : sessionById (Sessions.renumber g st s) s.id with
    | none => exact hRen
    | some upd =>
      dsimp only
      have idsRen : ((Sessions.renumber g st s).sessions.map Session.id).Nodup := by
        rw [sessionIds_of_roster_eq hRen]; exact ids
      have hUpdMem : upd ∈ (Sessions.renumber g st s).sessions := List.mem_of_find?_eq_some hF
      exact (Groups.roster_replace_ids idsRen hUpdMem (by rfl)).trans hRen

theorem roster_renumberLocalIf_of_nodup (g : Given) {st : State}
    (ids : (st.sessions.map Session.id).Nodup) (sid : Nat) :
    Groups.roster (Groups.renumberLocalIf g st sid) = Groups.roster st := by
  unfold Groups.renumberLocalIf
  cases hF : sessionById st sid with
  | none => rfl
  | some s =>
    dsimp only
    split
    · exact roster_renumberOne_of_nodup g ids (List.mem_of_find?_eq_some hF) rfl
    · rfl

theorem roster_renumberGroup_of_nodup (g : Given) {st : State}
    (ids : (st.sessions.map Session.id).Nodup) (sid : Nat) :
    Groups.roster (Groups.renumberGroup g st sid) = Groups.roster st := by
  unfold Groups.renumberGroup
  cases hF : sessionById st sid with
  | none => rfl
  | some s =>
    dsimp only
    split
    · rfl
    · have hPeers : ∀ p ∈ Groups.peers st s, p ∈ st.sessions := by
        intro p hp
        unfold Groups.peers at hp
        cases hg : s.group with
        | none =>
          simp only [hg, Option.elim_none, List.mem_singleton] at hp
          subst p; exact List.mem_of_find?_eq_some hF
        | some name =>
          simp only [hg, Option.elim_some] at hp
          exact (Groups.mem_members.mp hp).1
      have loop (ps : List Session) (cur : State)
          (hRos : Groups.roster cur = Groups.roster st)
          (hSub : ∀ p ∈ ps, Groups.membership p ∈ Groups.roster st) :
          Groups.roster (ps.foldl (Groups.renumberOne g) cur) = Groups.roster st := by
        induction ps generalizing cur with
        | nil => exact hRos
        | cons p rest ih =>
          have idsCur : (cur.sessions.map Session.id).Nodup := by
            rw [sessionIds_of_roster_eq hRos]; exact ids
          have hpCur : Groups.membership p ∈ Groups.roster cur := by
            rw [hRos]; exact hSub p (List.mem_cons_self ..)
          obtain ⟨old, hOld, hRow⟩ := List.mem_map.mp hpCur
          have hStep := roster_renumberOne_of_nodup g idsCur hOld hRow
          exact ih _ (hStep.trans hRos) (fun q hq => hSub q (List.mem_cons_of_mem _ hq))
      exact loop _ st rfl (fun p hp => List.mem_map_of_mem (hPeers p hp))

theorem sessionIds_nodup_of_subset {a b : State}
    (ids : (a.sessions.map Session.id).Nodup)
    (sub : b.sessions.Sublist a.sessions) : (b.sessions.map Session.id).Nodup :=
  (sub.map Session.id).nodup ids

theorem sessionIds_nodup_replaceSession {st : State} {s : Session}
    (ids : (st.sessions.map Session.id).Nodup) :
    ((replaceSession st s).sessions.map Session.id).Nodup := by
  have hMap : (replaceSession st s).sessions.map Session.id = st.sessions.map Session.id := by
    unfold replaceSession
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp_def]
    by_cases hit : (x.id == s.id) = true
    · simp only [hit, ite_true]
      exact (beq_iff_eq.mp hit).symm
    · simp only [hit, Bool.false_eq_true, ite_false]
  rwa [hMap]

theorem sessionIds_nodup_removeSession {st : State}
    (ids : (st.sessions.map Session.id).Nodup) (sid : Nat) :
    ((removeSession st sid).sessions.map Session.id).Nodup :=
  sessionIds_nodup_of_subset ids List.filter_sublist

theorem sessionIds_nodup_mapSessions {st : State} (f : Session → Session)
    (h : ∀ s ∈ st.sessions, (f s).id = s.id)
    (ids : (st.sessions.map Session.id).Nodup) :
    (({ st with sessions := st.sessions.map f } : State).sessions.map Session.id).Nodup := by
  have hEq : (st.sessions.map f).map Session.id = st.sessions.map Session.id := by
    rw [List.map_map]
    exact List.map_congr_left fun s hs => h s hs
  rwa [hEq]

theorem sessionIds_nodup_select {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (s : Session) (idx : Nat) :
    ((Sessions.select st s idx).1.sessions.map Session.id).Nodup := by
  unfold Sessions.select
  split
  · exact ids
  · exact sessionIds_nodup_replaceSession ids

theorem sessionIds_nodup_selectSlot {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (s : Session) (idx : Nat) :
    ((Groups.selectSlot st s idx).1.sessions.map Session.id).Nodup := by
  unfold Groups.selectSlot
  cases linkAt s idx with
  | none => exact ids
  | some _ =>
    dsimp only
    split
    · exact ids
    · exact sessionIds_nodup_mapSessions _ (fun _ _ => rfl) (sessionIds_nodup_select ids s idx)

theorem sessionIds_nodup_drainLinks {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (sid : Nat) (kept : List Winlink) (pin : Option Nat) (links : List Winlink) :
    ((Groups.drainLinks st sid kept pin links).1.sessions.map Session.id).Nodup := by
  induction links generalizing st with
  | nil => exact ids
  | cons l rest ih =>
    simp only [Groups.drainLinks]
    apply ih
    rw [Sessions.releaseWindow_sessions]
    exact ids

theorem sessionIds_nodup_rebuildPeer {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (src dst : Session) (pin : Option Nat) :
    ((Groups.rebuildPeer st src dst pin).1.sessions.map Session.id).Nodup := by
  unfold Groups.rebuildPeer
  cases src.links.head? with
  | none => exact ids
  | some _ =>
    dsimp only
    apply sessionIds_nodup_drainLinks
    exact sessionIds_nodup_mapSessions _ (fun _ _ => rfl) (sessionIds_nodup_replaceSession ids)

theorem sessionIds_nodup_syncOne {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (src dst : Nat) (pin : Option Nat) :
    ((Groups.syncOne st src dst pin).1.sessions.map Session.id).Nodup := by
  unfold Groups.syncOne
  split
  · exact ids
  · cases sessionById st src with
    | none => exact ids
    | some s =>
      cases sessionById st dst with
      | none => exact ids
      | some r =>
        dsimp only
        split
        · exact ids
        · have hPrep : (((Groups.chooseOldCurrent s r).elim (st, []) (Groups.selectSlot st r)).1.sessions.map Session.id).Nodup := by
            cases Groups.chooseOldCurrent s r with
            | none => exact ids
            | some idx => exact sessionIds_nodup_selectSlot ids r idx
          cases sessionById ((Groups.chooseOldCurrent s r).elim (st, []) (Groups.selectSlot st r)).1 src with
          | none => exact hPrep
          | some s' =>
            cases sessionById ((Groups.chooseOldCurrent s r).elim (st, []) (Groups.selectSlot st r)).1 dst with
            | none => exact hPrep
            | some r' => exact sessionIds_nodup_rebuildPeer hPrep s' r' pin

theorem sessionIds_nodup_syncFrom {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (sid : Nat) (pin : Option Nat) :
    ((Groups.syncFrom st sid pin).1.sessions.map Session.id).Nodup := by
  unfold Groups.syncFrom
  cases sessionById st sid with
  | none => exact ids
  | some s =>
    have loop (ps : List Session) (acc : State × List Groups.Event)
        (hAcc : (acc.1.sessions.map Session.id).Nodup) :
        ((ps.foldl (fun (state, events) peer =>
          let (state, emitted) := Groups.syncOne state sid peer.id pin
          (state, events ++ emitted)) acc).1.sessions.map Session.id).Nodup := by
      induction ps generalizing acc with
      | nil => exact hAcc
      | cons p rest ih => exact ih _ (sessionIds_nodup_syncOne hAcc sid p.id pin)
    exact loop _ _ ids

theorem sessionIds_nodup_destroyMember {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (s : Session) (pin : Option Nat) :
    ((Groups.destroyMember st s pin).1.sessions.map Session.id).Nodup := by
  unfold Groups.destroyMember
  apply sessionIds_nodup_drainLinks
  exact sessionIds_nodup_mapSessions _ (fun _ _ => rfl) (sessionIds_nodup_removeSession ids s.id)

theorem sessionIds_nodup_destroyGroup {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (s : Session) (pin : Option Nat) {out : State × List Groups.Event}
    (h : Groups.destroyGroup st s pin = .ok out) :
    (out.1.sessions.map Session.id).Nodup := by
  have loop (ps : List Session) (acc : State × List Groups.Event) {res : State × List Groups.Event}
      (hAcc : (acc.1.sessions.map Session.id).Nodup)
      (hL : ps.foldlM (fun (state, events) victim => do
        let (state, despawned) ← Groups.destroyCandidate pin state victim.id
        return (state, events ++ despawned)) acc = .ok res) :
      (res.1.sessions.map Session.id).Nodup := by
    induction ps generalizing acc with
    | nil => cases hL; exact hAcc
    | cons p rest ih =>
      rw [List.foldlM_cons] at hL
      cases hC : Groups.destroyCandidate pin acc.1 p.id with
      | error _ => simp [hC, bind, Except.bind] at hL
      | ok pair =>
        have hL' : rest.foldlM (fun (state, events) victim => do
            let (state, despawned) ← Groups.destroyCandidate pin state victim.id
            return (state, events ++ despawned)) (pair.1, acc.2 ++ pair.2) = .ok res := by
          simpa only [hC, bind, Except.bind, pure, Except.pure] using hL
        have hStep : (pair.1.sessions.map Session.id).Nodup := by
          unfold Groups.destroyCandidate at hC
          cases hF : sessionById acc.1 p.id with
          | none => simp [hF, pure, Except.pure] at hC; rw [← hC]; exact hAcc
          | some v =>
            simp only [hF] at hC
            split at hC
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at hC
            · simp [pure, Except.pure] at hC; rw [← hC]; exact sessionIds_nodup_destroyMember hAcc v pin
        exact ih (pair.1, acc.2 ++ pair.2) hStep hL'
  exact loop _ _ ids h

theorem sessionIds_nodup_detach {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (s : Session) (l : Winlink) (pin : Option Nat) :
    ((Sessions.detach st s l pin).1.sessions.map Session.id).Nodup := by
  unfold Sessions.detach
  split
  · rw [destroySession_sessions]; exact sessionIds_nodup_removeSession ids s.id
  · have hSel : ((if s.current == l.index then
        match ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true).filter (· != l.index) with
        | some idx => Sessions.select st s idx
        | none => (st, s, [])
      else (st, s, [])).1.sessions.map Session.id).Nodup := by
      split
      · cases ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true).filter (· != l.index) with
        | none => exact ids
        | some idx => exact sessionIds_nodup_select ids s idx
      · exact ids
    unfold Sessions.dropLink
    rw [Sessions.releaseWindow_sessions]
    exact sessionIds_nodup_replaceSession hSel

theorem sessionIds_nodup_detachLink {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (s : Session) (l : Winlink) (pin : Option Nat) {out : State × List Groups.Event}
    (h : Groups.detachLink st s l pin = .ok out) :
    (out.1.sessions.map Session.id).Nodup := by
  unfold Groups.detachLink at h
  split at h
  · exact sessionIds_nodup_destroyGroup ids s pin h
  · cases h
    apply sessionIds_nodup_syncFrom
    have hDet := sessionIds_nodup_detach ids s l pin
    have hEr : ((Groups.eraseSlotAlerts (Sessions.detach st s l pin).1 s.id l.index).sessions.map Session.id).Nodup := by
      unfold Groups.eraseSlotAlerts
      exact sessionIds_nodup_mapSessions _ (fun x _ => by split <;> rfl) hDet
    have hClr (a : State) (hA : (a.sessions.map Session.id).Nodup) (w : Nat) :
        ((Groups.clearAlertsOn a w).sessions.map Session.id).Nodup :=
      sessionIds_nodup_mapSessions _ (fun _ _ => rfl) hA
    have hOpt (opt : Option Winlink) :
        ((opt.elim (Groups.eraseSlotAlerts (Sessions.detach st s l pin).1 s.id l.index)
          (fun cur => Groups.clearAlertsOn (Groups.eraseSlotAlerts (Sessions.detach st s l pin).1 s.id l.index) cur.window)).sessions.map Session.id).Nodup := by
      cases opt with
      | none => exact hEr
      | some cur => exact hClr _ hEr cur.window
    exact hOpt _

theorem killHosted_roster_nodup (wid sid : Nat) (pin : Option Nat) (fuel : Nat) (st : State)
    (ids : (st.sessions.map Session.id).Nodup) {out : State × List Groups.Event}
    (h : Groups.killHosted wid sid pin none fuel st = .ok out) :
    RosterSubset st out.1 ∧ (out.1.sessions.map Session.id).Nodup := by
  induction fuel generalizing st out with
  | zero => cases h; exact ⟨rosterSubset_refl st, ids⟩
  | succ fuel ih =>
    rw [Groups.killHosted] at h
    cases hS : sessionById st sid with
    | none => simp [hS, pure, Except.pure] at h; rw [← h]; exact ⟨rosterSubset_refl st, ids⟩
    | some s =>
      simp only [hS] at h
      cases hL : s.links.find? (·.window == wid) with
      | none => simp [hL, pure, Except.pure] at h; rw [← h]; exact ⟨rosterSubset_refl st, ids⟩
      | some l =>
        simp only [hL] at h
        cases hD : Groups.detachLink st s l pin with
        | error _ => simp [hD, bind, Except.bind] at h
        | ok pair =>
          simp only [hD, bind, Except.bind] at h
          cases hRec : Groups.killHosted wid sid pin none fuel pair.1 with
          | error _ => simp [hRec] at h
          | ok tail =>
            simp only [hRec, pure, Except.pure, Except.ok.injEq] at h
            rw [← h]
            have h1 := rosterSubset_detachLink st (List.mem_of_find?_eq_some hS) l pin hD
            have h1Ids := sessionIds_nodup_detachLink ids s l pin hD
            have ⟨h2, h2Ids⟩ := ih pair.1 h1Ids hRec
            exact ⟨rosterSubset_trans h1 h2, h2Ids⟩

theorem killWindowId_roster_nodup (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (ids : (st.sessions.map Session.id).Nodup) {out : State × List Groups.Event}
    (h : Groups.killWindowId g st wid rekey = .ok out) :
    RosterSubset st out.1 ∧ (out.1.sessions.map Session.id).Nodup := by
  unfold Groups.killWindowId at h
  have loop (cs : List Session) (acc : State × List Groups.Event) {res : State × List Groups.Event}
      (hIds : (acc.1.sessions.map Session.id).Nodup)
      (hL : cs.foldlM (fun acc s => (Groups.killWindowVisit wid acc s).map (Groups.rekeyVisited g rekey)) acc = .ok res) :
      RosterSubset acc.1 res.1 ∧ (res.1.sessions.map Session.id).Nodup := by
    induction cs generalizing acc with
    | nil => cases hL; exact ⟨rosterSubset_refl _, hIds⟩
    | cons c rest ih =>
      rw [List.foldlM_cons] at hL
      cases hV : Groups.killWindowVisit wid acc c with
      | error _ => simp [hV, Except.map, bind, Except.bind] at hL
      | ok stage =>
        have hL' : rest.foldlM (fun acc s => (Groups.killWindowVisit wid acc s).map (Groups.rekeyVisited g rekey))
            (Groups.rekeyVisited g rekey stage) = .ok res := by
          simpa only [hV, Except.map, bind, Except.bind] using hL
        have hVis : RosterSubset acc.1 stage.1 ∧ (stage.1.sessions.map Session.id).Nodup := by
          unfold Groups.killWindowVisit at hV
          cases hF : sessionById acc.1 c.id with
          | none => simp [hF, pure, Except.pure] at hV; rw [← hV]; exact ⟨rosterSubset_refl _, hIds⟩
          | some m =>
            simp only [hF] at hV
            split at hV
            · simp [pure, Except.pure] at hV; rw [← hV]; exact ⟨rosterSubset_refl _, hIds⟩
            · cases hK : Groups.killHosted wid m.id (some wid) none m.links.length acc.1 with
              | error _ => simp [hK, bind, Except.bind] at hV
              | ok pair =>
                simp only [hK, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hV
                rw [← hV]
                exact killHosted_roster_nodup wid m.id (some wid) m.links.length acc.1 hIds hK
        have hRek : RosterSubset stage.1 (Groups.rekeyVisited g rekey stage).1 ∧
            ((Groups.rekeyVisited g rekey stage).1.sessions.map Session.id).Nodup := by
          unfold Groups.rekeyVisited
          cases rekey with
          | false => exact ⟨rosterSubset_refl _, hVis.2⟩
          | true =>
            cases stage.2.2 with
            | none => exact ⟨rosterSubset_refl _, hVis.2⟩
            | some sid =>
              simp only [ite_true, Option.elim_some]
              have hRos := roster_renumberGroup_of_nodup g hVis.2 sid
              exact ⟨rosterSubset_of_eq hRos, by rw [sessionIds_of_roster_eq hRos]; exact hVis.2⟩
        obtain ⟨hTail, hTailIds⟩ := ih _ hRek.2 hL'
        exact ⟨rosterSubset_trans (rosterSubset_trans hVis.1 hRek.1) hTail, hTailIds⟩
  cases hF : st.sessions.foldlM (fun acc s => (Groups.killWindowVisit wid acc s).map (Groups.rekeyVisited g rekey)) (st, []) with
  | error _ => simp [hF, bind, Except.bind] at h
  | ok mid =>
    simp only [hF, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]
    obtain ⟨hM, hMIds⟩ := loop st.sessions (st, []) ids hF
    refine ⟨rosterSubset_trans hM (rosterSubset_of_sessions (Sessions.releaseWindow_sessions mid.1 wid none)), ?_⟩
    rw [Sessions.releaseWindow_sessions]
    exact hMIds

theorem rosterSubset_recalculateSizes (g : Given) (step : Step) :
    RosterSubset step.state (Sessions.recalculateSizes g step).state :=
  rosterSubset_of_sessions (Groups.recalculateSizes_sessions g step)

theorem atomicOutside_of_roster_or_outside {st : State} {step : Step}
    (h : RosterSubset st step.state ∨ ∃ msg, step.status = .outside msg) :
    RosterSubset st (Sessions.atomicOutside st step).state := by
  unfold Sessions.atomicOutside
  cases hs : step.status with
  | outside _ => exact rosterSubset_refl st
  | ok =>
    rcases h with hR | ⟨msg, hM⟩
    · exact hR
    · rw [hs] at hM; cases hM
  | error =>
    rcases h with hR | ⟨msg, hM⟩
    · exact hR
    · rw [hs] at hM; cases hM

theorem atomicOutside_groupsOK {st : State} {step : Step} (groups : Groups.GroupsOK st)
    (h : Groups.GroupsOK step.state ∨ ∃ msg, step.status = .outside msg) :
    Groups.GroupsOK (Sessions.atomicOutside st step).state := by
  unfold Sessions.atomicOutside
  cases hs : step.status with
  | outside _ => exact groups
  | ok =>
    rcases h with hG | ⟨msg, hM⟩
    · exact hG
    · rw [hs] at hM; cases hM
  | error =>
    rcases h with hG | ⟨msg, hM⟩
    · exact hG
    · rw [hs] at hM; cases hM

theorem finish_atomicOutside_groupsOK {st : State} {x : Sessions.CommandM Step}
    (groups : Groups.GroupsOK st)
    (h : Sessions.Outcomes x (fun step => Groups.GroupsOK step.state)
      (fun err => Groups.GroupsOK (Sessions.atomicOutside st err).state)) :
    Groups.GroupsOK (Sessions.atomicOutside st (Sessions.finish x)).state := by
  cases x with
  | ok step => exact atomicOutside_groupsOK groups (Or.inl h)
  | error err => exact h

theorem killGroupedOthers_roster_nodup (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (fuel : Nat) (st : State) (evs : List Groups.Event)
    (ids : (st.sessions.map Session.id).Nodup) {out : State × List Groups.Event}
    (h : Sessions.killGroupedOthers g inv cmd sid wid none fuel st evs = .ok out) :
    RosterSubset st out.1 ∧ (out.1.sessions.map Session.id).Nodup := by
  induction fuel generalizing st evs out with
  | zero => cases h; exact ⟨rosterSubset_refl st, ids⟩
  | succ fuel ih =>
    rw [Sessions.killGroupedOthers] at h
    cases hS : sessionById st sid with
    | none => simp [hS, pure, Except.pure] at h; rw [← h]; exact ⟨rosterSubset_refl st, ids⟩
    | some s =>
      simp only [hS, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · next opt _ =>
        cases opt with
        | none => simp only [Except.ok.injEq] at h; rw [← h]; exact ⟨rosterSubset_refl st, ids⟩
        | some link =>
          cases hK : Groups.killWindowId g st link.window false with
          | error _ => simp [hK] at h
          | ok pair =>
            have hNext : Sessions.killGroupedOthers g inv cmd sid wid none fuel pair.1 (evs ++ pair.2) = .ok out := by
              simpa only [hK] using h
            obtain ⟨h1, h1Ids⟩ := killWindowId_roster_nodup g st link.window false ids hK
            obtain ⟨h2, h2Ids⟩ := ih pair.1 (evs ++ pair.2) h1Ids hNext
            exact ⟨rosterSubset_trans h1 h2, h2Ids⟩

theorem matchesFilter_error_state {g : Given} {st : State} {inv : Invocation} {t : Find.FindState}
    {f : Option Bytes} {e : Step} (h : Sessions.matchesFilter g st inv t f = .error e) :
    e.state = st := by
  unfold Sessions.matchesFilter at h
  cases f with
  | none => cases h
  | some fmt =>
    unfold Sessions.expand at h
    cases hE : g.expand st inv t fmt with
    | some _ => simp [hE, Except.map] at h
    | none =>
      simp only [hE, Except.map, Except.error.injEq] at h
      rw [← h]; rfl

theorem findSomeM?_error_state {α : Type} {st : State} {f : α → Sessions.CommandM (Option α)}
    (hf : ∀ a e, f a = .error e → e.state = st) {ls : List α} {err0 : Step}
    (hF : ls.findSomeM? f = .error err0) : err0.state = st := by
  induction ls with
  | nil => simp [List.findSomeM?, pure, Except.pure] at hF
  | cons hd tl iht =>
    simp only [List.findSomeM?, bind, Except.bind] at hF
    cases hM : f hd with
    | error err1 =>
      simp only [hM, Except.error.injEq] at hF; rw [← hF]; exact hf hd err1 hM
    | ok opt =>
      simp only [hM] at hF
      cases opt with
      | some _ => simp [pure, Except.pure] at hF
      | none => exact iht hF

theorem killGroupedOthers_error (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (fuel : Nat) (st : State) (evs : List Groups.Event)
    (ids : (st.sessions.map Session.id).Nodup) {e : Step}
    (h : Sessions.killGroupedOthers g inv cmd sid wid none fuel st evs = .error e) :
    RosterSubset st e.state ∨ ∃ msg, e.status = .outside msg := by
  induction fuel generalizing st evs with
  | zero => simp [Sessions.killGroupedOthers] at h
  | succ fuel ih =>
    rw [Sessions.killGroupedOthers] at h
    cases hS : sessionById st sid with
    | none => simp [hS, pure, Except.pure] at h
    | some s =>
      simp only [hS, bind, Except.bind, pure, Except.pure] at h
      split at h
      · next err0 hF =>
        have hSt : err0.state = st := findSomeM?_error_state (fun link err1 hM => by
          cases hMF : Sessions.matchesFilter g st { inv with client := none } (Sessions.windowScope st s link) (Sessions.flag cmd 'f') with
          | error e1 => simp only [hMF, Except.error.injEq] at hM; rw [← hM]; exact matchesFilter_error_state hMF
          | ok _ => simp [hMF] at hM) hF
        simp only [Except.error.injEq] at h
        rw [← h]
        exact Or.inl (rosterSubset_of_sessions (congrArg State.sessions hSt))
      · next opt _ =>
        cases opt with
        | none => cases h
        | some link =>
          cases hK : Groups.killWindowId g st link.window false with
          | error err0 =>
            simp only [hK, Except.error.injEq] at h; rw [← h]
            exact Or.inr (killWindowId_error_outside hK)
          | ok pair =>
            have hNext : Sessions.killGroupedOthers g inv cmd sid wid none fuel pair.1 (evs ++ pair.2) = .error e := by
              simpa only [hK] using h
            obtain ⟨h1, h1Ids⟩ := killWindowId_roster_nodup g st link.window false ids hK
            rcases ih pair.1 (evs ++ pair.2) h1Ids hNext with hSub | hOut
            · exact Or.inl (rosterSubset_trans h1 hSub)
            · exact Or.inr hOut

theorem killGroupedWindow_groupsOK (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    Groups.GroupsOK (Sessions.killGroupedWindow g st inv cmd).state := by
  let before := Groups.live_nil wf groups
  unfold Sessions.killGroupedWindow
  apply rosterSubset_groupsOK (rosterSubset_recalculateSizes g _)
  apply finish_atomicOutside_groupsOK groups
  refine ((Sessions.resolve_outcomes g st inv (Sessions.flag cmd 't') .window).mono
    (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun target _ => ?_
  dsimp only
  split
  · exact groups
  · refine ((Sessions.require_outcomes st target.window).mono
      (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun wid _ => ?_
    split
    · cases hK : Groups.killWindowId g st wid true with
      | error e =>
        dsimp only [bind, Except.bind, pure, Except.pure, Sessions.Outcomes]
        exact atomicOutside_groupsOK groups (Or.inr (killWindowId_error_outside hK))
      | ok pair =>
        dsimp only [bind, Except.bind, pure, Except.pure, Sessions.Outcomes]
        exact rosterSubset_groupsOK (killWindowId_roster_nodup g st wid true wf.sessionIds hK).1 groups
    · refine ((Sessions.resolvedSession_outcomes st target).mono
        (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun s _ => ?_
      unfold Sessions.killGroupedAll
      dsimp only
      split
      · exact groups
      · unfold Sessions.killGroupedAllPlan
        dsimp only
        cases hOth : Sessions.killGroupedOthers g inv cmd s.id wid none s.links.length st [] with
        | error e =>
          dsimp only [bind, Except.bind, pure, Except.pure, Sessions.Outcomes]
          exact rosterSubset_groupsOK (atomicOutside_of_roster_or_outside
            (killGroupedOthers_error g inv cmd s.id wid s.links.length st [] wf.sessionIds hOth)) groups
        | ok pair =>
          dsimp only [bind, Except.bind, pure, Except.pure]
          obtain ⟨h1, h1Ids⟩ := killGroupedOthers_roster_nodup g inv cmd s.id wid s.links.length st [] wf.sessionIds hOth
          cases hProt : Sessions.killProtectedAliases g pair.1 inv cmd s.id wid pair.2 with
          | error err =>
            dsimp only [bind, Except.bind, pure, Except.pure, Sessions.Outcomes]
            unfold Sessions.killProtectedAliases at hProt
            cases hSp : sessionById pair.1 s.id with
            | none => simp [hSp, pure, Except.pure] at hProt
            | some sp =>
              simp only [hSp] at hProt
              cases hM : (sp.links.filter (·.window == wid)).mapM (fun link =>
                  Sessions.matchesFilter g pair.1 { inv with client := none } (Sessions.windowScope pair.1 sp link) (Sessions.flag cmd 'f')) with
              | error err0 =>
                simp only [hM, bind, Except.bind, Except.error.injEq] at hProt; rw [← hProt]
                have hMap (ls : List Winlink)
                    (hM0 : ls.mapM (fun link => Sessions.matchesFilter g pair.1 { inv with client := none } (Sessions.windowScope pair.1 sp link) (Sessions.flag cmd 'f')) = .error err0) :
                    err0.state = pair.1 := by
                  induction ls with
                  | nil => simp [List.mapM, List.mapM.loop, pure, Except.pure] at hM0
                  | cons hd tl iht =>
                    rw [List.mapM_cons] at hM0
                    cases hMF : Sessions.matchesFilter g pair.1 { inv with client := none } (Sessions.windowScope pair.1 sp hd) (Sessions.flag cmd 'f') with
                    | error err1 =>
                      simp only [hMF, bind, Except.bind, Except.error.injEq] at hM0; rw [← hM0]
                      exact matchesFilter_error_state hMF
                    | ok _ =>
                      simp only [hMF, bind, Except.bind] at hM0
                      cases hRest : tl.mapM (fun link => Sessions.matchesFilter g pair.1 { inv with client := none } (Sessions.windowScope pair.1 sp link) (Sessions.flag cmd 'f')) with
                      | ok _ => simp [hRest, pure, Except.pure] at hM0
                      | error err1 => simp only [hRest, Except.error.injEq] at hM0; subst hM0; exact iht hRest
                exact atomicOutside_groupsOK groups (Or.inl (hMap _ hM ▸ rosterSubset_groupsOK h1 groups))
              | ok ms =>
                simp only [hM, bind, Except.bind] at hProt
                split at hProt
                · cases hKw : Groups.killWindowId g pair.1 wid false with
                  | ok _ => simp [hKw, pure, Except.pure] at hProt
                  | error err0 =>
                    simp only [hKw, Except.error.injEq] at hProt; rw [← hProt]
                    exact atomicOutside_groupsOK groups (Or.inr (killWindowId_error_outside hKw))
                · simp [pure, Except.pure] at hProt
          | ok pair2 =>
            dsimp only [bind, Except.bind, pure, Except.pure, Sessions.Outcomes]
            have h2 : RosterSubset pair.1 pair2.1 ∧ (pair2.1.sessions.map Session.id).Nodup := by
              unfold Sessions.killProtectedAliases at hProt
              cases hSp : sessionById pair.1 s.id with
              | none => simp [hSp, pure, Except.pure] at hProt; rw [← hProt]; exact ⟨rosterSubset_refl _, h1Ids⟩
              | some sp =>
                simp only [hSp] at hProt
                cases hM : (sp.links.filter (·.window == wid)).mapM (fun link =>
                    Sessions.matchesFilter g pair.1 { inv with client := none } (Sessions.windowScope pair.1 sp link) (Sessions.flag cmd 'f')) with
                | error _ => simp [hM, bind, Except.bind] at hProt
                | ok ms =>
                  simp only [hM, bind, Except.bind] at hProt
                  split at hProt
                  · cases hKw : Groups.killWindowId g pair.1 wid false with
                    | error _ => simp [hKw] at hProt
                    | ok p3 =>
                      have hP3 := killWindowId_roster_nodup g pair.1 wid false h1Ids hKw
                      simp only [hKw, pure, Except.pure, Except.ok.injEq] at hProt
                      rw [← hProt]
                      exact hP3
                  · simp [pure, Except.pure] at hProt; rw [← hProt]; exact ⟨rosterSubset_refl _, h1Ids⟩
            have hFold (ps : List Session) (cur : State)
                (hCur : (cur.sessions.map Session.id).Nodup) :
                Groups.roster (ps.foldl (fun state ss => Groups.renumberGroup g state ss.id) cur) =
                  Groups.roster cur := by
              induction ps generalizing cur with
              | nil => rfl
              | cons q rest ih =>
                have hStep := roster_renumberGroup_of_nodup g hCur q.id
                exact (ih _ (by rw [sessionIds_of_roster_eq hStep]; exact hCur)).trans hStep
            exact rosterSubset_groupsOK (rosterSubset_trans (rosterSubset_trans h1 h2.1)
              (rosterSubset_of_eq (hFold pair2.1.sessions pair2.1 h2.2))) groups

theorem newGroupedSession_wf_groupsOK (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (targetArg : Bytes) (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    Server.WellFormed (Sessions.newGroupedSession g st inv cmd targetArg).state ∧
      Groups.GroupsOK (Sessions.newGroupedSession g st inv cmd targetArg).state := by
  let before := Groups.live_nil wf groups
  unfold Sessions.newGroupedSession
  have hOut : Sessions.Outcomes (do
      let target ← Sessions.resolve g st inv (some targetArg) .session { canFail := true }
      if !(Sessions.positionals cmd).isEmpty || Sessions.has cmd 'n' then
        throw (Sessions.error st "command or window name given with target")
      let name ← Sessions.useName g st inv {} (Sessions.flag cmd 's') "session"
      Sessions.checkGroupedSessionName st cmd target name
      Sessions.groupCreationOptions g st inv cmd targetArg target name Sessions.groupEventName)
      (fun step => Groups.Live step.state)
      (fun err => Groups.Live (Sessions.atomicOutside st err).state) := by
    refine ((Sessions.resolve_outcomes g st inv (some targetArg) .session { canFail := true }).mono
      (fun _ h => h) (fun _ fail => Groups.creationFailure_live before fail)).bind fun target _ => ?_
    dsimp only
    split
    · dsimp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Sessions.Outcomes]
      exact Groups.creationFailure_live before (Or.inl ⟨_, _, rfl⟩)
    · refine ((Sessions.useName_outcomes g st inv {} (Sessions.flag cmd 's') "session").mono
        (fun _ h => h) (fun _ fail => Groups.creationFailure_live before fail)).bind fun name _ => ?_
      cases hChk : Sessions.checkGroupedSessionName st cmd target name with
      | error e =>
        dsimp only [bind, Except.bind, Sessions.Outcomes]
        unfold Sessions.checkGroupedSessionName at hChk
        dsimp only at hChk
        split at hChk
        · simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at hChk
          rw [← hChk]; exact before
        · cases name with
          | none => simp [pure, Except.pure] at hChk
          | some n =>
            dsimp only at hChk
            split at hChk
            · simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at hChk
              rw [← hChk]; exact before
            · simp [pure, Except.pure] at hChk
      | ok _ =>
        dsimp only [bind, Except.bind]
        have hAvail : ∀ n, name = some n → sessionByName st n = none := by
          intro n hn
          unfold Sessions.checkGroupedSessionName at hChk
          rw [hn] at hChk
          dsimp only at hChk
          split at hChk
          · simp [throw, throwThe, MonadExceptOf.throw] at hChk
          · cases hS : sessionByName st n with
            | none => rfl
            | some _ => simp [hS, throw, throwThe, MonadExceptOf.throw] at hChk
        exact Groups.newGroupedSession_options_live before g inv cmd targetArg target name hAvail
  have live := Groups.finishCreation_live before hOut
  exact ⟨live.1.close, live.2⟩

theorem newGroupedSession_groupsOK (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (targetArg : Bytes) (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    Groups.GroupsOK (Sessions.newGroupedSession g st inv cmd targetArg).state :=
  (newGroupedSession_wf_groupsOK g inv cmd targetArg wf groups).2

theorem newGroupedWindow_groupsOK (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    Groups.GroupsOK (Sessions.newGroupedWindow g st inv cmd).state := by
  let before := Groups.live_nil wf groups
  unfold Sessions.newGroupedWindow
  apply finish_atomicOutside_groupsOK groups
  refine ((Sessions.resolve_outcomes g st inv (Sessions.flag cmd 't') .window { windowIndex := true }).mono
    (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun target _ => ?_
  dsimp only
  split
  · exact groups
  · refine ((Sessions.resolvedSession_outcomes st target).mono
      (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun s hs => ?_
    unfold Sessions.newGroupedWindowBody
    refine ((Sessions.useName_outcomes g st inv (Sessions.sessionScope s) (Sessions.flag cmd 'n') "window").mono
      (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun name _ => ?_
    refine ((Sessions.existingWindow_outcomes g st inv cmd s (Sessions.targetIndex target) name).mono
      (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun ⟨existing, scanned⟩ _ => ?_
    cases existing with
    | some link =>
      dsimp only
      split
      · exact groups
      · exact rosterSubset_groupsOK (rosterSubset_trans (rosterSubset_selectSlot st hs link.index)
          (rosterSubset_recalculateSizes g _)) groups
    | none =>
      dsimp only
      unfold Sessions.spawnGroupedWindow
      refine ((Sessions.expandDirectory_outcomes g st inv (Sessions.sessionScope s) (Sessions.flag cmd 'c')).mono
        (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun path _ => ?_
      have hPrep := Groups.prepareGroupedSpawn_live g inv cmd target name scanned before hs path
      generalize hP : Sessions.prepareGroupedSpawn g st inv cmd s target name scanned path = prep at hPrep ⊢
      rcases prep with ⟨prepared, old, rq⟩
      dsimp only at hPrep
      have hSpawn := Groups.spawnWindow_roster (g := g) rq hPrep.1.1.close hPrep.2.1
      cases hSp : Sessions.spawnWindow g prepared old rq with
      | error e =>
        simp only [hSp, bind, Except.bind, pure, Except.pure, Sessions.Outcomes]
        rw [hSp] at hSpawn
        exact atomicOutside_groupsOK groups (Or.inl (rosterSubset_groupsOK (rosterSubset_of_eq hSpawn) hPrep.1.2))
      | ok res =>
        simp only [hSp, bind, Except.bind]
        rw [hSp] at hSpawn
        rcases res with ⟨st1, s1, link1, evs1⟩
        dsimp only
        have hGrp1 : Groups.GroupsOK st1 := rosterSubset_groupsOK (rosterSubset_of_eq hSpawn) hPrep.1.2
        have hGrp2 : Groups.GroupsOK (Groups.syncFrom st1 s1.id).1 :=
          rosterSubset_groupsOK (rosterSubset_syncFrom st1 s1.id none) hGrp1
        unfold Sessions.finishGroupedSpawn Sessions.printResult
        dsimp only
        split
        · dsimp only [pure, Except.pure, Sessions.Outcomes]; exact hGrp2
        · cases g.expand _ _ _ _ with
          | some _ => dsimp only [bind, Except.bind, pure, Except.pure, Sessions.Outcomes]; exact hGrp2
          | none =>
            dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Sessions.Outcomes]
            exact atomicOutside_groupsOK groups (Or.inr ⟨_, rfl⟩)

theorem relocateGroupedWindow_groupsOK (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    Groups.GroupsOK (Sessions.relocateGroupedWindow g st inv cmd move).state := by
  let before := Groups.live_nil wf groups
  unfold Sessions.relocateGroupedWindow
  apply rosterSubset_groupsOK (rosterSubset_recalculateSizes g _)
  apply finish_atomicOutside_groupsOK groups
  refine ((Sessions.resolve_outcomes g st inv (Sessions.flag cmd 's') .window).mono
    (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun source _ => ?_
  dsimp only
  split
  · refine ((Sessions.resolve_outcomes g st inv (Sessions.flag cmd 't') .session { quiet := true }).mono
      (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun target _ => ?_
    refine ((Sessions.resolvedSession_outcomes st target).mono
      (fun _ h => h) (fun _ fail => (Groups.creationFailure_live before fail).2)).bind fun dst hDst => ?_
    exact rosterSubset_groupsOK (rosterSubset_of_eq (roster_renumberOne_of_nodup g wf.sessionIds hDst rfl)) groups
  · refine ((Groups.groupRelocationPlan_live g st inv cmd source move before).mono
      (fun _ h => h) (fun err h => by
        rcases h with hLive | hDef
        · exact atomicOutside_groupsOK groups (Or.inl hLive.2)
        · obtain ⟨_, _, rfl⟩ := hDef
          exact atomicOutside_groupsOK groups (Or.inr ⟨_, rfl⟩))).bind fun ⟨st1, sid, events⟩ hLive1 => ?_
    dsimp only
    split
    · exact hLive1.2
    · exact rosterSubset_groupsOK (rosterSubset_of_eq (roster_renumberLocalIf_of_nodup g hLive1.1.close.sessionIds sid)) hLive1.2

theorem groupCommand_groupsOK {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (ran : Sessions.groupCommand (Sessions.entryName cmd) g st inv cmd = some step) :
    Groups.GroupsOK step.state := by
  let name := Sessions.entryName cmd
  change Sessions.groupCommand name g st inv cmd = some step at ran
  unfold Sessions.groupCommand at ran
  split at ran
  · cases target : Sessions.flag cmd 't' with
    | none => simp [target] at ran
    | some text =>
      simp only [target, Option.map_some, Option.some.injEq] at ran
      rw [← ran]
      exact newGroupedSession_groupsOK g inv cmd text wf groups
  · split at ran
    · contradiction
    · split at ran
      · rw [← Option.some.inj ran]; exact newGroupedWindow_groupsOK g inv cmd wf groups
      · split at ran
        · rw [← Option.some.inj ran]; exact (Groups.killGroupedSession_preserves g st inv cmd wf groups).2
        · split at ran
          · rw [← Option.some.inj ran]; exact killGroupedWindow_groupsOK g inv cmd wf groups
          · split at ran
            · rw [← Option.some.inj ran]; exact (Groups.unlinkGroupedWindow_preserves g st inv cmd wf groups).2
            · split at ran
              · rw [← Option.some.inj ran]; exact relocateGroupedWindow_groupsOK g inv cmd false wf groups
              · split at ran
                · rw [← Option.some.inj ran]; exact relocateGroupedWindow_groupsOK g inv cmd true wf groups
                · split at ran
                  · rw [← Option.some.inj ran]; exact (Groups.swapGroupedWindow_preserves g st inv cmd wf groups).2
                  · split at ran
                    · rw [← Option.some.inj ran]; exact (Groups.navigateGrouped_preserves g st inv cmd name wf groups).2
                    · contradiction

theorem sessions_command_allUngrouped {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {exec : Sessions.Executor} (chosen : Sessions.command (Sessions.entryName cmd) = some exec)
    (wf : Server.WellFormed st) (u : Groups.AllUngrouped st) :
    Groups.GroupsOK (exec g st inv cmd).state := by
  unfold Sessions.command at chosen
  dsimp only at chosen
  obtain ⟨row, picked, rfl⟩ := Option.map_eq_some_iff.mp chosen
  have mem := (Sessions.find_some_key (key := Sessions.commandNameOf) picked).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Groups.newPlainSession_live g st inv cmd (Groups.live_nil wf (Groups.allUngrouped_groupsOK u))).2
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_killSession g st inv cmd u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_renameSession g st inv cmd u)
  · exact Groups.groupsOK_of_sessions (Groups.hasSession_sessions g st inv cmd) (Groups.allUngrouped_groupsOK u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_newWindow g st inv cmd wf u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_killWindow g st inv cmd u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_of_sessions (Groups.renameWindow_sessions g st inv cmd) u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_navigation g st inv cmd (bytes "select-window") u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_navigation g st inv cmd (bytes "next-window") u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_navigation g st inv cmd (bytes "previous-window") u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_navigation g st inv cmd (bytes "last-window") u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_relocate g st inv cmd true wf u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_relocate g st inv cmd false wf u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_unlinkWindow g st inv cmd u)
  · exact Groups.allUngrouped_groupsOK (Groups.allUngrouped_swapWindow g st inv cmd u)
  · exact Groups.groupsOK_of_sessions (Groups.listSessions_sessions g st inv cmd) (Groups.allUngrouped_groupsOK u)
  · exact Groups.groupsOK_of_sessions (Groups.listWindows_sessions g st inv cmd) (Groups.allUngrouped_groupsOK u)
  · exact Groups.allUngrouped_groupsOK u
  · exact Groups.allUngrouped_groupsOK u

set_option maxHeartbeats 2000000 in
theorem groupFallback_groupsOK {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {exec : Sessions.Executor} (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (grouped : st.sessions.any (·.group.isSome) = true)
    (declined : Sessions.groupCommand (Sessions.entryName cmd) g st inv cmd = none)
    (chosen : Sessions.command (Sessions.entryName cmd) = some exec) :
    Groups.GroupsOK (exec g st inv cmd).state := by
  unfold Sessions.command at chosen
  dsimp only at chosen
  obtain ⟨row, picked, rfl⟩ := Option.map_eq_some_iff.mp chosen
  have spec := Sessions.find_some_key (key := Sessions.commandNameOf) picked
  have name : Sessions.entryName cmd = bytes row.1 := spec.2.symm
  have mem := spec.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only at name ⊢
  all_goals try
    simp [Sessions.groupCommand, name, grouped] at declined
    repeat first
      | contradiction
      | (rename_i test; exact False.elim (absurd test (by decide +kernel)))
      | split at declined
    done
  · exact (Groups.newPlainSession_live g st inv cmd (Groups.live_nil wf groups)).2
  · exact Groups.renameSession_groups g st inv cmd groups
  · exact Groups.groupsOK_of_sessions (Groups.hasSession_sessions g st inv cmd) groups
  · exact (Groups.renameGroupedWindow_preserves g st inv cmd wf groups).2
  · exact Groups.groupsOK_of_sessions (Groups.listSessions_sessions g st inv cmd) groups
  · exact Groups.groupsOK_of_sessions (Groups.listWindows_sessions g st inv cmd) groups
  · exact groups
  · exact groups

theorem sessions_runWithGroups_groupsOK {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (ran : Sessions.runWithGroups g st inv cmd = some step) :
    Groups.GroupsOK step.state := by
  rw [Sessions.runWithGroups_eq] at ran
  cases hGrp : Sessions.groupCommand (Sessions.entryName cmd) g st inv cmd with
  | some rawStep =>
    simp only [hGrp, Option.some.injEq] at ran
    rw [← ran]
    split
    · exact groups
    · exact atomicOutside_groupsOK groups (Or.inl (groupCommand_groupsOK wf groups hGrp))
  | none =>
    simp only [hGrp] at ran
    unfold Sessions.run at ran
    obtain ⟨exec, chosen, rfl⟩ := Option.map_eq_some_iff.mp ran
    have hRaw : Groups.GroupsOK (exec g st inv cmd).state := by
      by_cases hasGrp : st.sessions.any (·.group.isSome) = true
      · exact groupFallback_groupsOK wf groups hasGrp hGrp chosen
      · have u : Groups.AllUngrouped st := by
          intro s hs
          cases hsg : s.group with
          | none => rfl
          | some _ => exact (hasGrp (List.any_eq_true.mpr ⟨s, hs, by simp [hsg]⟩)).elim
        exact sessions_command_allUngrouped chosen wf u
    rw [Sessions.checkedStep_eq]
    split
    · cases hS : (exec g st inv cmd).status <;> simp only [Sessions.commandBoundary, hS]
      · exact hRaw
      · split
        · exact hRaw
        · exact groups
      · exact groups
    · exact groups

theorem killFromWindow_sessions {st : State} {w : Window} {id : Nat} {pair : State × List String}
    (h : Panes.killFromWindow st w id = some pair) :
    pair.1.sessions = st.sessions := by
  unfold Panes.killFromWindow at h
  cases hRem : Panes.removeTiledPane w id with
  | none => simp [hRem, Bind.bind, Option.bind] at h
  | some after =>
    simp only [hRem, Bind.bind, Option.bind, pure, Option.some.injEq] at h
    rw [← h]; rfl

theorem killPaneGrouped_groupsOK (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    Groups.GroupsOK (Panes.killPaneGrouped none g st inv cmd).state := by
  apply Panes.withWindow_prop (P := Groups.GroupsOK) groups
  intro t w _
  dsimp only
  split
  · exact groups
  · cases t.pane with
    | none => exact groups
    | some id =>
      dsimp only
      split
      · exact groups
      · split
        · exact Groups.groupsOK_of_sessions (Panes.killOthers_sessions g inv t w id (Panes.flag cmd 'f')) groups
        · split
          · cases hK : Groups.killWindowId g st w.id true with
            | error e => exact atomicOutside_groupsOK groups (Or.inr (killWindowId_error_outside hK))
            | ok pair => exact rosterSubset_groupsOK (killWindowId_roster_nodup g st w.id true wf.sessionIds hK).1 groups
          · cases hKF : Panes.killFromWindow st w id with
            | none => exact groups
            | some pair => exact Groups.groupsOK_of_sessions (killFromWindow_sessions hKF) groups

theorem breakPaneGrouped_groupsOK (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    Groups.GroupsOK (Panes.breakPaneGrouped none g st inv cmd).state := by
  apply Panes.withTarget_prop (P := Groups.GroupsOK) groups
  intro source
  apply Panes.withTarget_prop (P := Groups.GroupsOK) groups
  intro target
  simp only [Id.run, Pure.pure, Bind.bind]
  split
  · exact groups
  · cases Panes.targetWindow st source with
    | none => exact groups
    | some w =>
      dsimp only
      cases source.pane.bind (paneIn w) with
      | none => exact groups
      | some p =>
        dsimp only
        cases source.session.bind (sessionById st) with
        | none => exact groups
        | some src =>
          dsimp only
          cases hDst : target.session.bind (sessionById st) with
          | none => exact groups
          | some dst =>
            dsimp only
            have hDstMem : dst ∈ st.sessions := by
              cases hTs : target.session with
              | none => simp [hTs] at hDst
              | some sid =>
                simp only [hTs, Option.bind_some] at hDst
                exact List.mem_of_find?_eq_some hDst
            split
            · exact groups
            · cases hIdx : Panes.breakIndexGrouped st dst source target cmd with
              | none => exact groups
              | some res =>
                rcases res with ⟨st1, dst1, old, requested⟩
                dsimp only
                have hRos1 : Groups.roster st1 = Groups.roster st ∧ dst1.id = dst.id ∧ dst1.group = dst.group ∧
                    ∃ oldD ∈ st1.sessions, dst1.id = oldD.id ∧ dst1.group = oldD.group ∧ dst1.groupPosition = oldD.groupPosition := by
                  unfold Panes.breakIndexGrouped at hIdx
                  split at hIdx
                  · let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun _ => linkAt dst dst.current
                    change (Groups.shuffleLinks st dst anchor (Panes.has cmd 'b')).bind _ = some (st1, dst1, old, requested) at hIdx
                    cases hSh : Groups.shuffleLinks st dst anchor (Panes.has cmd 'b') with
                    | none => rw [hSh] at hIdx; cases hIdx
                    | some sres =>
                      rw [hSh] at hIdx
                      rcases sres with ⟨out, shifted, idx, rekey⟩
                      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hIdx
                      obtain ⟨rfl, rfl, _, _⟩ := hIdx
                      have hSpec := Groups.shuffleLinks_roster_options (Groups.live_nil wf groups) hDstMem hSh
                      have hMemSh : dst1 ∈ st1.sessions := by
                        unfold Groups.shuffleLinks at hSh
                        change (Sessions.shuffle st dst anchor (Panes.has cmd 'b')).bind _ = some (st1, dst1, idx, rekey) at hSh
                        cases hS0 : Sessions.shuffle st dst anchor (Panes.has cmd 'b') with
                        | none => rw [hS0] at hSh; cases hSh
                        | some r0 =>
                          rw [hS0] at hSh
                          rcases r0 with ⟨mid, keys, i0, rk0⟩
                          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hSh
                          obtain ⟨rfl, rfl, _, _⟩ := hSh
                          have hSub := Sessions.shuffle_spec wf hDstMem hS0
                          exact List.mem_map.mpr ⟨keys, hSub.member, by simp⟩
                      exact ⟨hSpec.1, hSpec.2.2.1, hSpec.2.2.2.1, dst1, hMemSh, rfl, rfl, rfl⟩
                  · simp only [pure, Option.some.injEq, Prod.mk.injEq] at hIdx
                    obtain ⟨rfl, rfl, _, _⟩ := hIdx
                    exact ⟨rfl, rfl, rfl, dst, hDstMem, rfl, rfl, rfl⟩
                have hGrp1 : Groups.GroupsOK st1 := rosterSubset_groupsOK (rosterSubset_of_eq hRos1.1) groups
                cases requested.orElse (fun () => Sessions.vacancy dst1 (Sessions.baseIndex g st1 dst1) true) with
                | none => exact hGrp1
                | some index =>
                  dsimp only
                  split
                  · unfold Panes.breakExistingGrouped
                    simp only [Id.run, Pure.pure, Bind.bind]
                    split
                    · exact hGrp1
                    · cases linkAt dst1 index with
                      | some _ => exact hGrp1
                      | none =>
                        dsimp only
                        cases (sessionById st1 src.id).bind (fun s => linkAt s old) with
                        | none => exact groups
                        | some oldLink =>
                          dsimp only
                          split
                          · exact groups
                          · let dstIns := Sessions.insertLink dst1 ⟨index, w.id⟩
                            let stA := replaceSession st1 dstIns
                            let stB := (Groups.syncFrom stA dstIns.id).1
                            let stC := Panes.relinkPaneMark stB src.id dstIns.id old index
                            let stD := (if Panes.has cmd 'd' then (stC, []) else
                              match sessionById stC dstIns.id with
                              | some live => Groups.selectSlot stC live index
                              | none => (stC, [])).1
                            let stE := match (Panes.flag cmd 'n').bind Panes.cleanTitle with
                              | none => stD
                              | some name => Panes.setNumber (replaceWindow stD { w with name }) (.window w.id) "automatic-rename" 0
                            have hSub2 : RosterSubset st1 stE := by
                              have hRep : RosterSubset st1 stA := rosterSubset_replaceSession hRos1.2.2.2
                              have hSync : RosterSubset stA stB := rosterSubset_syncFrom stA dstIns.id none
                              have hSel : RosterSubset stC stD := by
                                dsimp only [stD]
                                split
                                · exact rosterSubset_refl _
                                · cases hL : sessionById stC dstIns.id with
                                  | none => exact rosterSubset_refl _
                                  | some live => exact rosterSubset_selectSlot stC (List.mem_of_find?_eq_some hL) index
                              have hName : RosterSubset stD stE := by
                                dsimp only [stE]
                                cases (Panes.flag cmd 'n').bind Panes.cleanTitle with
                                | none => exact rosterSubset_refl _
                                | some _ => exact rosterSubset_of_sessions rfl
                              exact rosterSubset_trans (rosterSubset_trans (rosterSubset_trans hRep hSync) hSel) hName
                            split
                            · next srcLive hSrcL =>
                              split
                              · next srcLink _ =>
                                split
                                · next _ hDet =>
                                  exact atomicOutside_groupsOK groups (Or.inr (detachLink_error_outside hDet))
                                · next st' _ hDet =>
                                  have hGrpFinal : Groups.GroupsOK st' :=
                                    rosterSubset_groupsOK (rosterSubset_trans hSub2
                                      (rosterSubset_detachLink stE (List.mem_of_find?_eq_some hSrcL) srcLink none hDet)) hGrp1
                                  split
                                  · split
                                    · exact Panes.printResult_property (P := Groups.GroupsOK) groups hGrpFinal
                                    · exact groups
                                  · exact groups
                              · exact groups
                            · exact groups
                  · unfold Panes.breakNewGrouped
                    simp only [Id.run, Pure.pure, Bind.bind]
                    split
                    · exact hGrp1
                    · cases Panes.removeTiledPane w p.id with
                      | none => exact groups
                      | some remaining =>
                        dsimp only
                        let newId := (freshWindow st1).1
                        let stF := (freshWindow st1).2
                        let nameOpt := (Panes.flag cmd 'n').bind Panes.cleanTitle
                        let newLay : Layout := { Layout.init w.layout.root.sx w.layout.root.sy with
                          root := .pane p.id w.layout.root.sx w.layout.root.sy, next := stF.nextPane }
                        let newW : Window :=
                          { id := newId, name := Panes.breakName p nameOpt, layout := newLay, panes := [p], focus := ⟨p.id, []⟩ }
                        let w0 := insertWindow (replaceWindow (Panes.clearPaneMark stF p.id) remaining) newW
                        let w1 := { w0 with options := Options.reparentPane (Options.addWindow w0.options newId) p.id newId }
                        let w2 := if nameOpt.isSome then
                            Panes.setNumber w1 (.window newId) "automatic-rename" 0 else w1
                        let dstIns := Sessions.insertLink dst1 ⟨index, newId⟩
                        let stA := replaceSession w2 dstIns
                        let stB := (Groups.syncFrom stA dstIns.id).1
                        have hW2Sess : w2.sessions = st1.sessions := by
                          dsimp only [w2, w1, w0, stF, freshWindow, Panes.clearPaneMark, replaceWindow, insertWindow, Panes.setNumber]
                          split <;> rfl
                        have hW2 : RosterSubset st1 w2 := rosterSubset_of_sessions hW2Sess
                        have hInW2 : ∃ oldD ∈ w2.sessions, dstIns.id = oldD.id ∧ dstIns.group = oldD.group ∧ dstIns.groupPosition = oldD.groupPosition := by
                          obtain ⟨oldD, hM, hId, hG, hP⟩ := hRos1.2.2.2
                          exact ⟨oldD, hW2Sess.symm ▸ hM, hId, hG, hP⟩
                        have hRep : RosterSubset w2 stA := rosterSubset_replaceSession hInW2
                        have hSync : RosterSubset stA stB := rosterSubset_syncFrom stA dstIns.id none
                        have hSubB : RosterSubset st1 stB := rosterSubset_trans (rosterSubset_trans hW2 hRep) hSync
                        have hGrpFinal : Groups.GroupsOK (if Panes.has cmd 'd' then (stB, []) else
                            match sessionById stB dstIns.id with
                            | some live => Groups.selectSlot stB live index
                            | none => (stB, [])).1 := by
                          split
                          · exact rosterSubset_groupsOK hSubB hGrp1
                          · cases hL : sessionById stB dstIns.id with
                            | none => exact rosterSubset_groupsOK hSubB hGrp1
                            | some live =>
                              exact rosterSubset_groupsOK (rosterSubset_trans hSubB (rosterSubset_selectSlot stB (List.mem_of_find?_eq_some hL) index)) hGrp1
                        apply Panes.printResult_property (P := Groups.GroupsOK) groups
                        have hSetCur (s : Step) (d : Bool) (c : Find.FindState) :
                            (Panes.setCurrent s d c).state = s.state := by
                          unfold Panes.setCurrent
                          split <;> rfl
                        rw [hSetCur]
                        exact hGrpFinal

theorem transferPane_groupsPreserved_of_keep (g : Given) (st : State) (cmd : Parse.Cmd) (t : Find.FindState)
    (src dst : Window) (source : Pane) (target : Nat) (after : Layout)
    (keep : (src.id == dst.id || src.panes.length != 1) = true) :
    Clients.GroupsPreserved st (Panes.transferPane g st cmd t src dst source target after).state := by
  unfold Panes.transferPane
  simp only [Id.run, Pure.pure, Bind.bind]
  cases hLay : (if (src.id == dst.id) = true then
      match ({ after with paneOrder := some (Layout.insertPane target source.id (Panes.has cmd 'b') (dst.layout.paneIds.filter (· != source.id))) } : Layout).exec (.kill source.id) with
      | .done closed => some { closed with root := closed.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i), paneOrder := some (Layout.insertPane target source.id (Panes.has cmd 'b') (dst.layout.paneIds.filter (· != source.id))) }
      | _ => none
    else some { after with paneOrder := some (Layout.insertPane target source.id (Panes.has cmd 'b') (dst.layout.paneIds.filter (· != source.id))), root := after.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i) }) with
  | none => exact Clients.GroupsPreserved.refl st
  | some layout =>
    dsimp only
    cases hNotOut : (!(src.id == dst.id) && (if (src.id == dst.id || src.panes.length == 1) = true then none else Panes.removeTiledPane src source.id).isNone && (src.panes.length != 1)) with
    | true =>
      simp only [hNotOut, ite_true]
      exact Clients.GroupsPreserved.refl st
    | false =>
      simp only [hNotOut, Bool.false_eq_true, ite_false]
      have finishPair (remOpt : Option Window)
          (hRemNone : remOpt = none → (src.id == dst.id) = true) :
          let pair := if Panes.transferKeepsFocus cmd dst source.id then
              (st, Panes.transferLayoutPane dst (Panes.manualRefit g st dst { layout with next := dst.layout.next }) source target (Panes.has cmd 'b'))
            else Panes.activate st (Panes.transferLayoutPane dst (Panes.manualRefit g st dst { layout with next := dst.layout.next }) source target (Panes.has cmd 'b')) source.id
          let next1 := if (src.id == dst.id) = true then pair.1 else Panes.clearPaneMark pair.1 source.id
          let next2 := replaceWindow next1 pair.2
          let next3 := if (src.id == dst.id) = true then next2 else
            match remOpt with
            | none => Panes.destroyWindow g next2 { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
            | some old => replaceWindow next2 old
          ({ next3 with options := Options.reparentPane next3.options source.id dst.id } : State).sessions = st.sessions := by
        have hAct : (if Panes.transferKeepsFocus cmd dst source.id then (st, Panes.transferLayoutPane dst (Panes.manualRefit g st dst { layout with next := dst.layout.next }) source target (Panes.has cmd 'b'))
            else Panes.activate st (Panes.transferLayoutPane dst (Panes.manualRefit g st dst { layout with next := dst.layout.next }) source target (Panes.has cmd 'b')) source.id).1.sessions = st.sessions := by
          split
          · rfl
          · exact Panes.activate_sessions st _ source.id
        dsimp only
        by_cases hSame : (src.id == dst.id) = true
        · simp only [hSame, ite_true]
          exact hAct
        · simp only [hSame, Bool.false_eq_true, ite_false]
          cases remOpt with
          | none => exact absurd (hRemNone rfl) hSame
          | some old => exact hAct
      have hSL (s : Session) (idx : Nat) :
          (Panes.selectSessionLink s idx).id = s.id ∧
          (Panes.selectSessionLink s idx).group = s.group ∧
          (Panes.selectSessionLink s idx).groupPosition = s.groupPosition ∧
          (Panes.selectSessionLink s idx).links = s.links := by
        unfold Panes.selectSessionLink
        split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      generalize hRemOpt : (if (src.id == dst.id || src.panes.length == 1) = true then none else Panes.removeTiledPane src source.id) = remVal at hNotOut ⊢
      cases remVal with
      | none =>
        have hSameTrue : (src.id == dst.id) = true := by
          cases hSame : (src.id == dst.id) with
          | true => rfl
          | false =>
            have hNeOne : (src.panes.length != 1) = true := by simpa [hSame] using keep
            simp [hSame, hNeOne] at hNotOut
        have hBase := finishPair none (fun _ => hSameTrue)
        simp only [hSameTrue, ite_true] at hBase
        simp only [hSameTrue, ite_true, Option.map_none]
        split
        · split
          · next s hS =>
            split
            · next l _ =>
              have hF := hSL s (((t.link.bind fun ref => linkAt s ref.index).filter (fun x : Winlink => x.window == dst.id)).getD l).index
              refine (groupsPreserved_of_sessions hBase).trans (groupsPreserved_replaceSession ⟨s, ?_, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩)
              cases hTs : t.session with
              | none => simp [hTs] at hS
              | some sid =>
                simp only [hTs, Option.bind_some] at hS
                exact List.mem_of_find?_eq_some hS
            · exact groupsPreserved_of_sessions hBase
          · exact groupsPreserved_of_sessions hBase
        · exact groupsPreserved_of_sessions hBase
      | some old =>
        by_cases hsb : (Panes.scrollbarExtraOption g st old).isNone = true
        · simp only [hsb, ite_true, Panes.outside]
          exact Clients.GroupsPreserved.refl _
        · have hBase := finishPair (some { old with layout := Panes.manualRefit g st old old.layout }) (by simp)
          dsimp only at hBase
          simp only [hsb, Bool.false_eq_true, ite_false, Option.map_some]
          split
          · split
            · next s hS =>
              split
              · next l _ =>
                have hF := hSL s (((t.link.bind fun ref => linkAt s ref.index).filter (fun x : Winlink => x.window == dst.id)).getD l).index
                refine (groupsPreserved_of_sessions hBase).trans (groupsPreserved_replaceSession ⟨s, ?_, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩)
                cases hTs : t.session with
                | none => simp [hTs] at hS
                | some sid =>
                  simp only [hTs, Option.bind_some] at hS
                  exact List.mem_of_find?_eq_some hS
              · exact groupsPreserved_of_sessions hBase
            · exact groupsPreserved_of_sessions hBase
          · exact groupsPreserved_of_sessions hBase

theorem transferPaneGrouped_groupsOK (g : Given) {st : State} (cmd : Parse.Cmd) (t : Find.FindState)
    (src dst : Window) (source : Pane) (target : Nat) (after : Layout)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    Groups.GroupsOK (Panes.transferPaneGrouped g st cmd t src dst source target after).state := by
  unfold Panes.transferPaneGrouped
  simp only [Id.run, Pure.pure, Bind.bind]
  split
  · next hSameOrMore =>
    exact groupsOK_of_groupsPreserved (transferPane_groupsPreserved_of_keep g st cmd t src dst source target after hSameOrMore) groups
  · let selected1 : State := (if Panes.has cmd 'd' then (Panes.clearPaneMark st source.id, [], none) else
      match t.session.bind (sessionById (Panes.clearPaneMark st source.id)) with
      | none => (Panes.clearPaneMark st source.id, [], none)
      | some s =>
        match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
            (fun () => s.links.find? (·.window == dst.id)) with
        | none => (Panes.clearPaneMark st source.id, [], none)
        | some l =>
          let (next, evs) := Groups.selectSlot (Panes.clearPaneMark st source.id) s l.index
          (next, evs, some s.id)).1
    have hSel : RosterSubset st selected1 ∧ (selected1.sessions.map Session.id).Nodup := by
      dsimp only [selected1]
      split
      · exact ⟨rosterSubset_refl st, wf.sessionIds⟩
      · cases hS : t.session.bind (sessionById (Panes.clearPaneMark st source.id)) with
        | none => exact ⟨rosterSubset_refl st, wf.sessionIds⟩
        | some s =>
          dsimp only
          have hs : s ∈ st.sessions := by
            cases hTs : t.session with
            | none => simp [hTs] at hS
            | some sid =>
              simp only [hTs, Option.bind_some] at hS
              exact List.mem_of_find?_eq_some hS
          cases ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => exact ⟨rosterSubset_refl st, wf.sessionIds⟩
          | some l =>
            dsimp only
            exact ⟨rosterSubset_selectSlot (Panes.clearPaneMark st source.id) hs l.index,
              sessionIds_nodup_selectSlot (st := Panes.clearPaneMark st source.id) wf.sessionIds s l.index⟩
    cases hK : Groups.killWindowId g selected1 src.id true with
    | error e => exact atomicOutside_groupsOK groups (Or.inr (killWindowId_error_outside hK))
    | ok pair =>
      dsimp only
      have hKSub := (killWindowId_roster_nodup g selected1 src.id true hSel.2 hK).1
      have hGrpK : Groups.GroupsOK pair.1 := rosterSubset_groupsOK (rosterSubset_trans hSel.1 hKSub) groups
      split
      · exact groups
      · cases windowById pair.1 dst.id with
        | none => exact groups
        | some liveDst =>
          dsimp only
          cases st.options.panes.find? (·.id == source.id) with
          | none => exact groups
          | some saved =>
            dsimp only
            have hActSess (w : Window) : (if Panes.transferKeepsFocus cmd dst source.id then (pair.1, w) else Panes.activate pair.1 w source.id).1.sessions = pair.1.sessions := by
              split
              · rfl
              · exact Panes.activate_sessions pair.1 w source.id
            exact Groups.groupsOK_of_sessions (by simpa [replaceWindow] using hActSess _) hGrpK

theorem joinOrMoveGrouped_groupsOK (move : Bool) (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    Groups.GroupsOK (Panes.joinOrMoveGrouped move none g st inv cmd).state := by
  apply Panes.withTarget_prop (P := Groups.GroupsOK) groups
  intro s
  apply Panes.withWindow_prop (P := Groups.GroupsOK) groups
  intro t dst _
  simp only [Id.run, Pure.pure, Bind.bind]
  split
  · exact groups
  · split
    · exact groups
    · cases Panes.targetWindow st s with
      | none => exact groups
      | some src =>
        dsimp only
        cases s.pane.bind (paneIn src) with
        | none => exact groups
        | some source =>
          dsimp only
          cases t.pane with
          | none => exact groups
          | some target =>
            dsimp only
            split
            · exact groups
            · cases Panes.splitSize g st inv cmd t (Panes.splitReference g st dst cmd target) with
              | none => exact groups
              | some parsed =>
                dsimp only
                cases parsed with
                | error _ => exact groups
                | ok size =>
                  dsimp only
                  split
                  · exact groups
                  · split
                    · exact groups
                    · cases ({ dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds } : Layout).exec
                          (Panes.splitCommand cmd target size) (Panes.scrollbarExtra g st dst) with
                      | undefined => exact groups
                      | noop => exact groups
                      | done after => exact transferPaneGrouped_groupsOK g cmd t src dst source target after wf groups

theorem runZoomToggle_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (Panes.runZoomToggle g st inv cmd).state.sessions = st.sessions := by
  apply Panes.withWindow_prop (P := fun s => s.sessions = st.sessions) rfl
  intro t w _
  dsimp only
  split
  · exact Panes.zoomState_sessions _ _
  · split
    · rfl
    · split
      · rfl
      · exact (Panes.zoomState_sessions _ _).trans (Panes.selectId_sessions t false)

set_option maxHeartbeats 800000 in
theorem panes_runWithGroups_groupsOK {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (ran : Panes.runWithGroups g st inv cmd = some step) :
    Groups.GroupsOK step.state := by
  by_cases hasGrp : st.sessions.any (·.group.isSome) = true
  · unfold Panes.runWithGroups at ran
    obtain ⟨exec, chosen, rfl⟩ := Option.map_eq_some_iff.mp ran
    unfold Panes.paneTransition
    split
    · exact Panes.finish_property (P := Groups.GroupsOK) groups
        (Groups.groupsOK_of_sessions (runZoomToggle_sessions (Panes.zoomTargetGiven g st cmd) st inv cmd) groups)
    · have hExec : Groups.GroupsOK (exec (Panes.paneRunArgs g st inv cmd).1 st inv (Panes.paneRunArgs g st inv cmd).2).state := by
        unfold Panes.groupedExecutor at chosen
        simp only [hasGrp, Bool.not_true, Bool.false_eq_true, ite_false] at chosen
        by_cases hKill : Panes.textOf (Panes.entryName cmd) = "kill-pane"
        · rw [hKill] at chosen; cases chosen
          exact killPaneGrouped_groupsOK _ inv _ wf groups
        · by_cases hBreak : Panes.textOf (Panes.entryName cmd) = "break-pane"
          · rw [hBreak] at chosen; cases chosen
            exact breakPaneGrouped_groupsOK _ inv _ wf groups
          · by_cases hJoin : Panes.textOf (Panes.entryName cmd) = "join-pane"
            · rw [hJoin] at chosen; cases chosen
              exact joinOrMoveGrouped_groupsOK false _ inv _ wf groups
            · by_cases hMove : Panes.textOf (Panes.entryName cmd) = "move-pane"
              · rw [hMove] at chosen; cases chosen
                exact joinOrMoveGrouped_groupsOK true _ inv _ wf groups
              · have fallback : Panes.executor (Panes.textOf (Panes.entryName cmd)) = some exec := by
                  split at chosen
                  · exact (hKill ‹_›).elim
                  · exact (hBreak ‹_›).elim
                  · exact (hJoin ‹_›).elim
                  · exact (hMove ‹_›).elim
                  · exact chosen
                have sessEq : (exec (Panes.paneRunArgs g st inv cmd).1 st inv (Panes.paneRunArgs g st inv cmd).2).state.sessions = st.sessions := by
                  rcases Panes.executorName_cases fallback with kept | splitW | killP | arrange | breakP | swapP | joinP | moveP
                  · unfold Panes.KeepsPanesCommand Panes.MetadataCommand at kept
                    rcases kept with (h | h | h | h | h | h | h | h) | h | h | h
                    all_goals simp only [h, Panes.executor] at fallback; cases fallback
                    · exact Panes.selectPane_sessions _ inv _
                    · exact Panes.lastPane_sessions _ inv _
                    · exact Panes.listPanes_sessions _ inv _
                    · exact Panes.displayMessage_sessions _ inv _
                    · rfl
                    · rfl
                    · rfl
                    · exact Panes.resizePane_sessions _ inv _
                    · exact Panes.resizeWindow_sessions _ inv _
                    · exact Panes.rotateWindow_sessions _ inv _
                  · simp only [splitW, Panes.executor] at fallback; injection fallback with fallback; subst exec
                    exact Panes.splitWindow_sessions _ inv _
                  · exact (hKill killP).elim
                  · unfold Panes.LayoutCommand at arrange
                    rcases arrange with h | h | h
                    all_goals simp only [h, Panes.executor] at fallback; injection fallback with fallback; subst exec
                    · exact Panes.arrangeLayout_sessions .select _ inv _
                    · exact Panes.arrangeLayout_sessions .next _ inv _
                    · exact Panes.arrangeLayout_sessions .previous _ inv _
                  · exact (hBreak breakP).elim
                  · simp only [swapP, Panes.executor] at fallback; injection fallback with fallback; subst exec
                    exact Panes.swapPane_sessions _ inv _
                  · exact (hJoin joinP).elim
                  · exact (hMove moveP).elim
                exact Groups.groupsOK_of_sessions sessEq groups
      let finStep := Panes.finish st (Panes.textOf (Panes.entryName cmd))
        (exec (Panes.paneRunArgs g st inv cmd).1 st inv (Panes.paneRunArgs g st inv cmd).2)
      have hFin : Groups.GroupsOK finStep.state :=
        Panes.finish_property (name := Panes.textOf (Panes.entryName cmd)) (P := Groups.GroupsOK) groups hExec
      have hDec : Groups.GroupsOK (Panes.decoratePaneStep g st inv cmd finStep).state := by
        rcases Panes.decoratePaneStep_sessions g st inv cmd finStep with hD | hD
        · exact Groups.groupsOK_of_sessions hD hFin
        · exact Groups.groupsOK_of_sessions hD groups
      exact Groups.groupsOK_of_sessions (Panes.completePaneStep_sessions g cmd _) hDec
  · have un : Panes.Ungrouped st := by
      intro s hs
      cases hsg : s.group with
      | none => rfl
      | some _ => exact (hasGrp (List.any_eq_true.mpr ⟨s, hs, by simp [hsg]⟩)).elim
    rw [Panes.runWithGroups_ungrouped un] at ran
    exact Groups.allUngrouped_groupsOK (Panes.run_ungrouped un ran)

theorem runOptions_groupsPreserved {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (h : runOptions params full inv cmd = .step result) :
    Clients.GroupsPreserved full.state result.full.state := by
  unfold runOptions at h
  split at h
  · exact groupsPreserved_of_sessions (congrArg (fun f : Full => f.state.sessions) (preserves_diagnose full _ _ h))
  · rename_i t out pushed styles _
    let afterOpts := { full.state with
      options := replaceOptions full.state.options out.world, scrollbarStyles := styles }
    let next := if isOptionShow (Sessions.entryName cmd) then full else
      let restored := (restoreManualWindows params full.state afterOpts).state
      let state := OptionEffects.applyState (given params { full with state := restored }) restored pushed
      { full with state, keys := OptionEffects.applyKeyStore state pushed inv.client full.keys }
    have hNext : Clients.GroupsPreserved full.state next.state := by
      dsimp only [next]
      split
      · exact Clients.GroupsPreserved.refl _
      · exact groupsPreserved_of_sessions (by rw [OptionEffects.applyState_sessions]; exact (Clients.applyResizePlan_frame _ _ _).2)
    dsimp only at h
    split at h
    · simp only [List.any_nil, Bool.false_eq_true, ite_false, complete] at h
      cases h
      exact hNext
    · split at h
      · cases h
      · simp only [complete] at h
        cases h
        exact hNext

theorem runEnvironment_groupsPreserved {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (h : runEnvironment params full inv cmd = .step result) :
    Clients.GroupsPreserved full.state result.full.state := by
  unfold runEnvironment at h
  split at h
  · exact groupsPreserved_of_sessions (congrArg (fun f : Full => f.state.sessions) (preserves_diagnose full _ _ h))
  · unfold complete at h; cases h; dsimp only
    split <;> exact Clients.GroupsPreserved.refl _

theorem runBuffer_groupsPreserved {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (h : runBuffer params full inv cmd = .step result) :
    Clients.GroupsPreserved full.state result.full.state := by
  unfold runBuffer at h
  cases hPrep : prepareBuffer params full inv cmd with
  | error e =>
    rw [hPrep] at h
    exact groupsPreserved_of_sessions (congrArg (fun f : Full => f.state.sessions) (preserves_diagnose full _ _ h))
  | ok pair =>
    rw [hPrep] at h
    dsimp only at h
    cases hRun : Buffers.run full.buffers cmd pair.2 with
    | none => simp [hRun, beyond, familyOutside] at h
    | some reply =>
      rw [hRun] at h
      dsimp only at h
      split at h
      · simp [beyond, familyOutside] at h
      · unfold complete at h; cases h; dsimp only
        split <;> exact Clients.GroupsPreserved.refl _

theorem finishKeys_groupsPreserved (params : Params) (full : Full) (cmd : Parse.Cmd) (reply : Keys.Reply) :
    Clients.GroupsPreserved full.state (finishKeys params full cmd reply).state := by
  unfold finishKeys
  dsimp only
  split
  · exact Clients.GroupsPreserved.refl _
  · split
    · split
      · exact (resetKeyClients params full _).groupsPreserved
      · exact Clients.GroupsPreserved.refl _
    · exact Clients.GroupsPreserved.refl _

theorem runKeys_groupsPreserved {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (h : runKeys params full inv cmd = .step result) :
    Clients.GroupsPreserved full.state result.full.state := by
  unfold runKeys at h
  cases hPrep : prepareKeys params full inv cmd with
  | error e =>
    rw [hPrep] at h
    exact groupsPreserved_of_sessions (congrArg (fun f : Full => f.state.sessions) (preserves_diagnose full _ _ h))
  | ok t =>
    rw [hPrep] at h
    dsimp only at h
    cases hRun : Keys.run (keyStoreFor full inv) (keyContext params full inv cmd t) cmd with
    | none => simp [hRun, beyond, familyOutside] at h
    | some reply =>
      rw [hRun] at h
      dsimp only at h
      cases hRes : reply.result with
      | error e =>
        rw [hRes] at h
        cases e with
        | outside _ => simp [familyOutside] at h
        | error msg =>
          unfold report at h; cases h
          exact finishKeys_groupsPreserved params full cmd reply
      | ok output =>
        rw [hRes] at h
        dsimp only at h
        split at h
        · simp [beyond, familyOutside] at h
        · split at h
          · cases hW : keyPaneWrites params full t output with
            | error e =>
              rw [hW] at h
              exact groupsPreserved_of_sessions (congrArg (fun f : Full => f.state.sessions) (preserves_diagnose full _ _ h))
            | ok sent =>
              rw [hW] at h
              unfold complete at h; cases h
              exact finishKeys_groupsPreserved params full cmd reply
          · unfold complete at h; cases h
            exact finishKeys_groupsPreserved params full cmd reply

theorem runClients_groupsPreserved {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (h : runClients params full inv cmd = .step result) :
    Clients.GroupsPreserved full.state result.full.state := by
  unfold runClients at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · next response _ =>
      have gp := (clientSnapshot full params).groupsPreserved.trans response.reply.change.groupsPreserved
      have zoomSess := switchZoom_sessions (given params full) (clientSnapshot full params).state inv cmd
        (response.step inv)
      cases hStatus : (response.step inv).status <;> simp only [hStatus] at h
      · cases h; dsimp only; split
        · exact Clients.GroupsPreserved.refl _
        · exact gp.trans (groupsPreserved_of_sessions zoomSess)
      · cases h; dsimp only; split
        · exact Clients.GroupsPreserved.refl _
        · exact gp.trans (groupsPreserved_of_sessions zoomSess)
      · cases h

theorem executeCommand_groupsOK {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result}
    (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state)
    (h : executeCommand params full inv cmd true = .step result) :
    Groups.GroupsOK result.full.state := by
  unfold executeCommand at h
  simp only [Bool.false_and, Bool.not_false, Bool.true_and] at h
  cases hCov : coverageFor (Sessions.entryName cmd) with
  | none => simp [hCov, beyond, familyOutside] at h
  | some cov =>
    rw [hCov] at h
    cases cov with
    | outside _ => simp [beyond, familyOutside] at h
    | modelled | partly _ =>
      dsimp only at h
      split at h
      · exact (runMaintenance_effect h).groupsOK wf groups
      split at h
      · rw [runDisplayMessage_frame h]
        exact groups
      split at h
      · exact groupsOK_of_groupsPreserved (runOptions_groupsPreserved h) groups
      · split at h
        · exact groupsOK_of_groupsPreserved (runEnvironment_groupsPreserved h) groups
        · split at h
          · exact groupsOK_of_groupsPreserved (runBuffer_groupsPreserved h) groups
          · split at h
            · exact groupsOK_of_groupsPreserved (runClients_groupsPreserved h) groups
            · split at h
              · exact groupsOK_of_groupsPreserved (runKeys_groupsPreserved h) groups
              · cases hDispose : windowDispositionStep params full inv cmd with
                | some step =>
                  simp only [hDispose] at h
                  exact (publishDisposition_checked_invariants h).2.1 groups
                | none =>
                  simp only [hDispose] at h
                  cases hChk : checkedPaneStep params full inv cmd with
                    | some step =>
                      simp only [hChk, ite_true] at h
                      have hGood := (checkedPaneStep_wellFormed wf groups hChk).2
                      unfold runJson at h
                      cases hs : step.status with
                      | outside _ => simp [hs, familyOutside] at h
                      | ok | error =>
                        simp only [hs] at h
                        split at h
                        · cases h; exact hGood
                        · simp [beyond, familyOutside] at h
                    | none =>
                      simp only [hChk] at h
                      simp only [runFamily, ite_true] at h
                      split at h
                      · simp [beyond, familyOutside] at h
                      · cases picked : familyStepChecked params full inv cmd with
                        | none => simp [picked, beyond, familyOutside] at h
                        | some outcome =>
                          cases outcome with
                          | error check => simp [picked] at h
                          | ok step =>
                            simp only [picked] at h
                            have hFam := familyStepChecked_legacy picked
                            have hStepGrp : Groups.GroupsOK step.state := by
                              unfold familyStep at hFam
                              cases hSess : Sessions.runWithGroups (givenForCommand params full inv cmd) full.state inv cmd with
                              | some s =>
                                simp only [hSess, ite_true, Option.orElse, Option.some.injEq] at hFam
                                rw [← hFam]
                                exact sessions_runWithGroups_groupsOK wf groups hSess
                              | none =>
                                simp only [hSess, ite_true, Option.orElse] at hFam
                                exact panes_runWithGroups_groupsOK wf groups hFam
                            split at h
                            · cases hs : step.status with
                              | outside _ => simp [hs, familyOutside] at h
                              | ok | error =>
                                simp only [hs, Outcome.step.injEq] at h
                                rw [← h]; exact groups
                            · unfold checkFamily at h
                              cases hs : step.status with
                              | outside _ => simp [hs, familyOutside] at h
                              | ok | error =>
                                simp only [hs] at h
                                split at h
                                · cases h; exact hStepGrp
                                · cases h

theorem execute_groupsOK {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result}
    (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state)
    (h : execute params full inv cmd true = .step result) :
    Groups.GroupsOK result.full.state := by
  obtain ⟨raw, hraw, settled⟩ := execute_step h
  have ok := executeCommand_groupsOK wf groups hraw
  rcases settled with rfl | rfl
  · exact ok
  · unfold Groups.GroupsOK at ok ⊢
    simpa only [settleState_sessions] using ok

theorem dispatchParsed_groupsOK {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result}
    (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state)
    (h : dispatchParsed params full inv cmd = .step result) :
    Groups.GroupsOK result.full.state := by
  unfold dispatchParsed validate at h
  cases hE : execute params full inv cmd true with
  | outside _ | rejected _ => simp [hE] at h
  | step r =>
    simp only [hE] at h
    split at h
    · cases h; exact execute_groupsOK wf groups hE
    · cases h

theorem dispatch_groupsOK {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {result : Result}
    (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state)
    (h : dispatch params full inv argv = .step result) :
    Groups.GroupsOK result.full.state := by
  unfold dispatch dispatchCandidate validate at h
  cases hP : prepare full argv with
  | error e =>
    simp only [hP] at h
    cases hD : diagnose full e with
    | outside _ | rejected _ => simp [hD] at h
    | step res =>
      simp only [hD] at h
      split at h
      · have hEq := preserves_diagnose full e res hD
        cases h
        exact Groups.groupsOK_of_sessions (congrArg (fun f : Full => f.state.sessions) hEq) groups
      · cases h
  | ok cmd =>
    simp only [hP] at h
    cases hE : execute params full inv cmd true with
    | outside _ | rejected _ => simp [hE] at h
    | step r =>
      simp only [hE] at h
      split at h
      · cases h; exact execute_groupsOK wf groups hE
      · cases h

theorem queuedCommand_groupsOK {params : Params} {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {inv : Invocation} {inputs : QueueInputs} {keys : Keys.Store}
    {result : Result} (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (h : queuedCommand params st data prep inv inputs keys = .step result) :
    Groups.GroupsOK result.full.state := by
  unfold queuedCommand queuedCommandWith at h
  dsimp only at h
  cases hP : prep.command.parsed with
  | some cmd =>
    rw [hP] at h
    exact dispatchParsed_groupsOK wf groups h
  | none =>
    rw [hP] at h
    exact dispatch_groupsOK wf groups h

theorem monitorStep_sessions {p : Queue.Params} {st : State} {q next : Queue.QueueData}
    {prep : Queue.Prepared} {step : Step}
    (h : Queue.monitorStep p st q prep = some (step, next)) :
    step.state.sessions = st.sessions := by
  unfold Queue.monitorStep at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    split at h
    · rename_i pair hRes
      have hEq : step.state.sessions = pair.1.state.sessions := (congrArg (fun x => x.1.state.sessions) h).symm
      rw [hEq]
      cases hReq : Queue.monitorRequest prep with
      | error _ => simp [hReq, bind, Except.bind] at hRes
      | ok os =>
        simp only [hReq, bind, Except.bind] at hRes
        split at hRes
        · simp [pure, Except.pure] at hRes; rw [← hRes]
        · split at hRes
          · cases hV : (prep.command.args.head?.map Queue.valueText).mapM (Queue.expand p st q prep) with
            | error _ => simp [hV] at hRes
            | ok _ => simp [hV, pure, Except.pure] at hRes; rw [← hRes]
          · simp [pure, Except.pure] at hRes; rw [← hRes]
    · exact (congrArg (fun x => x.1.state.sessions) h).symm.trans (by unfold Queue.hookErrorStep; split <;> rfl)

theorem hookShowStep_state {p : Queue.Params} {st : State} {q next : Queue.QueueData}
    {prep : Queue.Prepared} {step : Step}
    (h : Queue.hookShowStep p st q prep = some (step, next)) :
    step.state = st := by
  unfold Queue.hookShowStep at h
  dsimp only at h
  split at h
  · simp at h
  · cases hFlag : prep.command.flag 'F' with
    | some template =>
      simp only [hFlag, Bind.bind, Option.bind, Option.some.injEq] at h
      cases hFmt : Queue.formattedHooks p st q prep template with
      | ok lines =>
        simp only [hFmt] at h
        exact (congrArg (fun x => x.1.state) h).symm
      | error msg =>
        simp only [hFmt] at h
        exact (congrArg (fun x => x.1.state) h).symm.trans (by unfold Queue.hookErrorStep; split <;> rfl)
    | none =>
      simp only [hFlag] at h
      split at h
      · simp at h
      · simp only [Bind.bind, Option.bind, Option.some.injEq] at h
        cases hQ : Queue.quietHookResult (prep.command.has 'q')
            ((Queue.monitorScope prep none).bind fun owner =>
              pure ((Queue.entriesForHooksWith st q owner (prep.command.has 'A')).flatMap fun x =>
                Options.Command.printEntry p.given.convert Options.catalog (prep.command.has 'v') x.2.1 none x.2.2)) with
        | ok lines =>
          simp only [hQ] at h
          exact (congrArg (fun x => x.1.state) h).symm
        | error msg =>
          simp only [hQ] at h
          exact (congrArg (fun x => x.1.state) h).symm.trans (by unfold Queue.hookErrorStep; split <;> rfl)

theorem alertNavigateStep_groupsPreserved {base : Queue.Params} {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {inv : Invocation} {step : Step}
    (h : alertNavigateStep base st data prep inv = some step) :
    Clients.GroupsPreserved st step.state := by
  unfold alertNavigateStep at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · cases hR : Sessions.resolve base.given st inv (prep.command.flag 't')
          (if prep.command.name == bytes "select-window" then .window else .session) with
      | error errStep =>
        simp only [hR, Option.some.injEq] at h
        rw [← h]
        have hOrd := Sessions.resolve_outcomes base.given st inv (prep.command.flag 't')
          (if prep.command.name == bytes "select-window" then .window else .session)
        rw [hR] at hOrd
        rcases hOrd with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact Clients.GroupsPreserved.refl st
      | ok target =>
        simp only [hR] at h
        cases hS : target.session with
        | none => simp only [hS, Option.some.injEq] at h; rw [← h]; exact Clients.GroupsPreserved.refl st
        | some sid =>
          simp only [hS] at h
          unfold Queue.alertCommand at h
          dsimp only at h
          split at h
          · simp at h
          · rw [hS] at h
            cases hSess : sessionById st sid with
            | none => simp [hSess, Bind.bind, Option.bind] at h
            | some s =>
              simp only [hSess, Bind.bind, Option.bind, Option.some.injEq] at h
              rw [← h]
              exact navigation_groupsPreserved base.given (List.mem_of_find?_eq_some hSess) _

theorem finishSpecialStep_groupsPreserved (params : Params) (st : State) (data : Queue.QueueData)
    (base : Queue.Params) (prep : Queue.Prepared) (inv : Invocation)
    (step : Step) (next : Queue.QueueData) (gp : Clients.GroupsPreserved st step.state) :
    Clients.GroupsPreserved st (finishSpecialStep params st data base prep inv step next).1.state := by
  unfold finishSpecialStep
  cases hSt : step.status with
  | outside _ => exact gp
  | ok =>
    dsimp only
    cases hL : commandOutput params st inv step.lines with
    | none => exact Clients.GroupsPreserved.refl st
    | some lines =>
      cases hE : commandOutput params st inv step.error.toList with
      | none => exact Clients.GroupsPreserved.refl st
      | some errLines =>
        dsimp only
        exact gp.trans (stageCommandEvents_groupsPreserved base st next prep
          { state := step.state, status := .ok, lines := lines, error := errLines.head?,
            current := step.current, events := step.events } [] [])
  | error =>
    dsimp only
    cases hL : commandOutput params st inv step.lines with
    | none => exact Clients.GroupsPreserved.refl st
    | some lines =>
      cases hE : commandOutput params st inv step.error.toList with
      | none => exact Clients.GroupsPreserved.refl st
      | some errLines =>
        dsimp only
        exact gp.trans (stageCommandEvents_groupsPreserved base st next prep
          { state := step.state, status := .error, lines := lines, error := errLines.head?,
            current := step.current, events := step.events } [] [])

theorem resizeCommand_sessions (params : Params) (before : State) (inv : Invocation)
    (command : Option Parse.Cmd) (result : Result) :
    (resizeCommand params before inv command result).full.state.sessions = result.full.state.sessions := by
  unfold resizeCommand
  dsimp only
  exact (Clients.applyResizePlan_frame _ _ _).2

theorem finalizeDelegateResult_groupsOK (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    (st : State) (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation) (result : Result)
    (gBefore : Groups.GroupsOK st) (gRes : Groups.GroupsOK result.full.state) :
    Groups.GroupsOK (finalizeDelegateResult params inputs keys st data prep inv result).1.state := by
  unfold finalizeDelegateResult
  dsimp only
  split
  · exact gBefore
  · split
    · exact gBefore
    · cases controlOutputs params st inv result with
      | none => exact gBefore
      | some out =>
        rcases out with ⟨lines, errLine, comp⟩
        dsimp only
        let inv' := callerInvocation inputs st inv
        let latest := latestAfterCommand (queueFull st data keys) prep inv' result data.latestWindowClients
        let sizing := { params with latestWindowClient := fun id => latest.lookup id }
        split
        · exact gBefore
        · have hRes : Groups.GroupsOK (resizeCommand sizing st inv' prep.command.parsed { result with lines, error := errLine }).full.state :=
            Groups.groupsOK_of_sessions (resizeCommand_sessions sizing st inv' prep.command.parsed { result with lines, error := errLine }) gRes
          exact groupsOK_of_groupsPreserved (stageCommandEvents_groupsPreserved _ st _ prep _ _ _) hRes

theorem queueDelegate_groupsOK (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    {st : State} {data next : Queue.QueueData} {prep : Queue.Prepared} {inv : Invocation} {step : Step}
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (ran : queueDelegate params inputs keys st data prep inv = some (step, next)) :
    Groups.GroupsOK step.state := by
  unfold queueDelegate queueDelegateWithCheck at ran
  dsimp only at ran
  cases hCmd : queuedCommandWith id params st data prep inv inputs keys with
  | rejected check =>
    simp only [hCmd, Option.some.injEq, Prod.mk.injEq] at ran
    rw [← ran.1]
    exact groups
  | outside reason =>
    simp only [hCmd] at ran
    cases hMon : Queue.monitorStep (delegateParams params inputs keys st data) st data prep with
    | some p =>
      simp only [hMon, Option.some.injEq] at ran
      have hEq : (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv p.1 p.2).1 = step :=
        congrArg Prod.fst ran
      rw [← hEq]
      exact groupsOK_of_groupsPreserved (finishSpecialStep_groupsPreserved params st data _ prep inv p.1 p.2
        (groupsPreserved_of_sessions (monitorStep_sessions hMon))) groups
    | none =>
      simp only [hMon] at ran
      cases hShow : Queue.hookShowStep (delegateParams params inputs keys st data) st data prep with
      | some p =>
        simp only [hShow, Option.some.injEq] at ran
        have hEq : (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv p.1 p.2).1 = step :=
          congrArg Prod.fst ran
        rw [← hEq]
        exact groupsOK_of_groupsPreserved (finishSpecialStep_groupsPreserved params st data _ prep inv p.1 p.2
          (groupsPreserved_of_sessions (congrArg State.sessions (hookShowStep_state hShow)))) groups
      | none =>
        simp only [hShow] at ran
        cases hNav : alertNavigateStep (delegateParams params inputs keys st data) st data prep inv with
        | none =>
          simp only [hNav, Option.some.injEq, Prod.mk.injEq] at ran
          rw [← ran.1]; exact groups
        | some ns =>
          simp only [hNav] at ran
          have hNavGrp := groupsOK_of_groupsPreserved (alertNavigateStep_groupsPreserved hNav) groups
          cases hSt : ns.status with
          | outside _ => simp only [hSt, Option.some.injEq, Prod.mk.injEq] at ran; rw [← ran.1]; exact hNavGrp
          | ok | error =>
            simp only [hSt, Option.some.injEq] at ran
            have hEq := congrArg Prod.fst ran
            dsimp only at hEq
            rw [← hEq]
            exact finalizeDelegateResult_groupsOK _ _ _ _ _ _ _ _ groups hNavGrp
  | step result =>
    simp only [hCmd] at ran
    have hResGrp := queuedCommand_groupsOK wf groups ((queuedCommand_eq_without_validate wf).trans hCmd)
    split at ran
    · simp only [Option.some.injEq, Prod.mk.injEq] at ran; rw [← ran.1]; exact groups
    · cases hShow : (if result.status == .ok then Queue.hookShowStep (delegateParams params inputs keys st data) st data prep else none) with
      | some p =>
        simp only [hShow, Option.some.injEq] at ran
        have hEq := congrArg Prod.fst ran
        dsimp only at hEq
        rw [← hEq]
        split at hShow
        · exact groupsOK_of_groupsPreserved (finishSpecialStep_groupsPreserved params st data _ prep inv p.1 p.2
            (groupsPreserved_of_sessions (congrArg State.sessions (hookShowStep_state hShow)))) groups
        · cases hShow
      | none =>
        simp only [hShow] at ran
        cases hNav : alertNavigateStep (delegateParams params inputs keys st data) st data prep inv with
        | some ns =>
          simp only [hNav] at ran
          have hNavGrp := groupsOK_of_groupsPreserved (alertNavigateStep_groupsPreserved hNav) groups
          cases hSt : ns.status with
          | outside _ => simp only [hSt, Option.some.injEq, Prod.mk.injEq] at ran; rw [← ran.1]; exact hNavGrp
          | ok | error =>
            simp only [hSt, Option.some.injEq] at ran
            have hEq := congrArg Prod.fst ran
            dsimp only at hEq
            rw [← hEq]
            exact finalizeDelegateResult_groupsOK _ _ _ _ _ _ _ _ groups hNavGrp
        | none =>
          simp only [hNav, Option.some.injEq] at ran
          have hEq := congrArg Prod.fst ran
          dsimp only at hEq
          rw [← hEq]
          exact finalizeDelegateResult_groupsOK _ _ _ _ _ _ _ _ groups hResGrp

theorem advanceQueueCore_wf_groupsOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan)
    (before : Server.WellFormed q.state ∧ Groups.GroupsOK q.state) :
    match advanceQueueCore params inputs p q action scan with
    | .ok (next, _) => Server.WellFormed next.state ∧ Groups.GroupsOK next.state
    | .error result => result.Holds (fun st => Server.WellFormed st ∧ Groups.GroupsOK st) :=
  advanceQueueCore_preserves params inputs p q action scan true false
    (P := fun st => Server.WellFormed st ∧ Groups.GroupsOK st) (by
    intro st data prep inv step next ok ran
    exact ⟨queueDelegate_preserves params inputs q.keys ok.1 ran,
      queueDelegate_groupsOK params inputs q.keys ok.1 ok.2 ran⟩) before

theorem advanceQueue_wf_groupsOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan)
    (before : Server.WellFormed q.state ∧ Groups.GroupsOK q.state) :
    match advanceQueue params inputs p q action scan with
    | .ok (next, _) => Server.WellFormed next.state ∧ Groups.GroupsOK next.state
    | .error result => result.Holds (fun st => Server.WellFormed st ∧ Groups.GroupsOK st) := by
  apply advanceQueue_state_preserves params inputs p q action scan true false
    (P := fun st => Server.WellFormed st ∧ Groups.GroupsOK st) _ _ before
  · intro config current st data prep inv step next ok ran
    exact ⟨queueDelegate_preserves config inputs current.keys ok.1 ran,
      queueDelegate_groupsOK config inputs current.keys ok.1 ok.2 ran⟩
  · intro g index plan
    let change := applyClientKey g q.state index plan
    exact ⟨change.wellFormed before.1, groupsOK_of_groupsPreserved change.groupsPreserved before.2⟩

theorem drainCommands_wf_groupsOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (fuel : Nat) (q : QueueState) (scan : Queue.Scan)
    (before : Server.WellFormed q.state ∧ Groups.GroupsOK q.state) :
    (drainCommands params inputs p fuel q scan).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  induction fuel generalizing q scan with
  | zero =>
    unfold drainCommands
    split
    · have hStop := Queue.stopped_preserves (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) q.toQState before
      cases hS : Queue.stopped q.toQState with
      | done r | blocked r => rw [hS] at hStop; exact hStop
      | outside _ | exhausted => trivial
    · trivial
  | succ fuel ih =>
    have step := advanceQueue_wf_groupsOK params inputs p q (Queue.action p q.queue scan) scan before
    unfold drainCommands
    split
    · next state scan ran => rw [ran] at step; exact ih state scan step
    · next result ran => rw [ran] at step; exact step

theorem drainDeadClient_wf_groupsOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (dead fuel : Nat) (q : QueueState)
    (before : Server.WellFormed q.state ∧ Groups.GroupsOK q.state) :
    (drainDeadClient params inputs p dead fuel q).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  induction fuel generalizing q with
  | zero =>
    unfold drainDeadClient
    cases (Queue.items q.queue (some dead)).head? with
    | none => exact before
    | some item =>
      dsimp only
      split
      · exact before
      · trivial
  | succ fuel ih =>
    unfold drainDeadClient
    cases (Queue.items q.queue (some dead)).head? with
    | none => exact before
    | some item =>
      dsimp only
      split
      · exact before
      · have step := advanceQueueCore_wf_groupsOK params inputs p q (.fire (some dead) item [some dead])
          ⟨[some dead], false⟩ before
        split
        · next state scan ran => rw [ran] at step; exact ih (silenced q state) step
        · next result ran => rw [ran] at step; exact step

theorem runSubmitted_wf_groupsOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (submitted : Queue.QState) (keys : Keys.Store) (first : Nat)
    {clientKeys : ClientKeyQueue}
    (before : Server.WellFormed submitted.state ∧ Groups.GroupsOK submitted.state) :
    (runSubmitted params inputs p submitted keys first false clientKeys).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  unfold runSubmitted
  dsimp only
  apply drainCommands_wf_groupsOK
  simpa [authorizeSubmission_state] using before

theorem settleQueue_groupsPreserved (params : Params) (inputs : QueueInputs) (q : QueueState)
    (before : Option State) :
    Clients.GroupsPreserved q.state (settleQueue params inputs q before).state := by
  unfold settleQueue
  dsimp only
  exact (((finishAccessExits q).groupsPreserved.trans (settleRecalc _ _ _).change.groupsPreserved).trans
    (exitSweep _ _ _).1.groupsPreserved).trans (Clients.applyResizePlan _ _ _).1.groupsPreserved

theorem postAlerts_state {p : Queue.Params} {q next : Queue.QState} {effect : Alerts.Effect}
    (h : Queue.postAlerts p q effect = .ok next) : next.state = effect.state := by
  unfold Queue.postAlerts at h
  dsimp only at h
  generalize hF : effect.events.foldlM (fun data event => Queue.enqueueEvent p effect.state data event)
    (effect.presentation.foldl Queue.presentAlert { q.queue with alerts := effect.timers }) = res at h
  cases res with
  | error _ => cases h
  | ok data => cases h; rfl

theorem submitEvents_state {p : Queue.Params} {q next : Queue.QState} {events : List Hooks.Payload}
    (h : Queue.submitEvents p q events = .ok next) : next.state = q.state := by
  unfold Queue.submitEvents at h
  cases hF : events.foldlM (fun data event => Queue.enqueueEvent p q.state data event) q.queue with
  | error _ => simp [hF, bind, Except.bind] at h
  | ok data => simp [hF, bind, Except.bind, pure, Except.pure] at h; rw [← h]

theorem settleAndDrain_post_wf_groupsOK (params : Params) (inputs : QueueInputs)
    (before : Option State) (fuel : Nat) (settled : QueueState) (blocked : Bool)
    (p : Queue.Params) (resizePayloads : List Hooks.Payload) (alertEffect : Alerts.Effect)
    (moreResize needsPost : Bool)
    (hWf : Server.WellFormed settled.state) (hGrp : Groups.GroupsOK settled.state)
    (hShape : Alerts.shape alertEffect.state = Alerts.shape settled.state)
    (ih : ∀ q' b', Server.WellFormed q'.state ∧ Groups.GroupsOK q'.state →
      (settleAndDrain params inputs before fuel q' b').Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s)) :
    (if !needsPost then
        if blocked then QueueResult.blocked settled else QueueResult.done settled
      else
        match Queue.postAlerts p settled.toQState alertEffect with
        | .error reason => .outside reason
        | .ok afterAlerts =>
          match Queue.submitEvents p afterAlerts resizePayloads with
          | .error reason => .outside reason
          | .ok afterEvents =>
            let next : QueueState := ⟨afterEvents, settled.keys, settled.clientKeys⟩
            if !queueHasPending next.queue && !moreResize then .done next
            else
              match drainCommands params inputs p p.fuel next (Queue.startScan next.state) with
              | .done drained =>
                let rekeyed := rekeyAfter before settled drained
                withNotices rekeyed.queue.notices
                  (settleAndDrain params inputs before fuel (quietNotices rekeyed) false)
              | .blocked drained =>
                let rekeyed := rekeyAfter before settled drained
                withNotices rekeyed.queue.notices
                  (settleAndDrain params inputs before fuel (quietNotices rekeyed) true)
              | .outside reason => .outside reason
              | .rejected check => .rejected check
              | .exhausted => .exhausted).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  split
  · cases blocked <;> exact ⟨hWf, hGrp⟩
  · cases hPA : Queue.postAlerts p settled.toQState alertEffect with
    | error _ => trivial
    | ok afterAlerts =>
      dsimp only
      have hEqA := postAlerts_state hPA
      have hWfA : Server.WellFormed afterAlerts.state := by
        rw [hEqA, ← Alerts.shape_wellFormed, hShape, Alerts.shape_wellFormed]; exact hWf
      have hGrpA : Groups.GroupsOK afterAlerts.state :=
        groupsOK_of_groupsPreserved (alertsShape_groupsPreserved (hEqA.symm ▸ hShape)) hGrp
      cases hSE : Queue.submitEvents p afterAlerts resizePayloads with
      | error _ => trivial
      | ok afterEvents =>
        dsimp only
        have hEqE := submitEvents_state hSE
        have hBNext : Server.WellFormed afterEvents.state ∧ Groups.GroupsOK afterEvents.state :=
          ⟨hEqE ▸ hWfA, hEqE ▸ hGrpA⟩
        split
        · cases blocked <;> exact hBNext
        · have hDr := drainCommands_wf_groupsOK params inputs p p.fuel ⟨afterEvents, settled.keys, settled.clientKeys⟩
            (Queue.startScan afterEvents.state) hBNext
          cases hD : drainCommands params inputs p p.fuel ⟨afterEvents, settled.keys, settled.clientKeys⟩
              (Queue.startScan afterEvents.state) with
          | done drained => rw [hD] at hDr; exact withNotices_holds _ (ih _ false hDr)
          | blocked drained => rw [hD] at hDr; exact withNotices_holds _ (ih _ true hDr)
          | outside _ => trivial
          | rejected _ => trivial
          | exhausted => trivial

set_option maxHeartbeats 1000000 in
theorem settleAndDrain_wf_groupsOK (params : Params) (inputs : QueueInputs) (before : Option State)
    (fuel : Nat) (q : QueueState) (blocked : Bool)
    (hB : Server.WellFormed q.state ∧ Groups.GroupsOK q.state) :
    (settleAndDrain params inputs before fuel q blocked).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  induction fuel generalizing q blocked with
  | zero =>
    unfold settleAndDrain
    dsimp only
    by_cases held : exitHeld params q = true
    · simp only [held, ↓reduceIte] <;> trivial
    simp only [held, Bool.false_eq_true, ↓reduceIte]
    have hWf := settleQueue_preserves params inputs q hB.1 before
    have hGrp := groupsOK_of_groupsPreserved (settleQueue_groupsPreserved params inputs q before) hB.2
    cases blocked <;> exact ⟨hWf, hGrp⟩
  | succ fuel ih =>
    unfold settleAndDrain
    dsimp only
    by_cases order : (clientRetirementOrder q || exitHeld params q) = true
    · simp only [order, ↓reduceIte] <;> trivial
    simp only [order, Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    let sized := settleQueue params inputs q before
    cases result : OptionEffects.finishRenames (formatContext params (noteState sized).environment) sized.state with
    | error _ => trivial
    | ok renames =>
      dsimp only
      exact settleAndDrain_post_wf_groupsOK params inputs before fuel
        (rekeyAfter before sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue }) blocked _ _ _ _ _
        (renames.wellFormed (settleQueue_preserves params inputs q hB.1 before))
        (Groups.groupsOK_of_sessions renames.sessions
          (groupsOK_of_groupsPreserved (settleQueue_groupsPreserved params inputs q before) hB.2))
        (Alerts.settleSelections_shape _ _)
        ih

theorem settleResult_wf_groupsOK (params : Params) (inputs : QueueInputs) (before : Option State)
    (res : QueueResult) (hB : res.Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s)) :
    (settleResult params inputs before res).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  cases res with
  | done q => exact settleAndDrain_wf_groupsOK params inputs before 16 q false hB
  | blocked q => exact settleAndDrain_wf_groupsOK params inputs before 16 q true hB
  | outside _ | rejected _ | exhausted => trivial

theorem checkQueueStores_holds {P : State → Prop} {res : QueueResult} (h : res.Holds P) :
    (checkQueueStores res).Holds P := by
  cases res with
  | done q =>
    simp only [checkQueueStores]
    split <;> first | exact h | trivial
  | blocked q =>
    simp only [checkQueueStores]
    split <;> first | exact h | trivial
  | outside _ | rejected _ | exhausted => trivial

theorem runLockEvent_groupsOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (event : LockEvent) (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    (runLockEvent params inputs q event).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  unfold runLockEvent
  dsimp only
  cases hSt : (lockEventResult (queueSizing params q) q.state event).reply.status with
  | outside _ => trivial
  | ok | error =>
    dsimp only
    apply checkQueueStores_holds
    apply settleResult_wf_groupsOK
    exact ⟨(lockEventResult (queueSizing params q) q.state event).reply.change.wellFormed wf,
      groupsOK_of_groupsPreserved (lockEventResult (queueSizing params q) q.state event).reply.change.groupsPreserved groups⟩

theorem runText_groupsOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (text : Bytes) (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    (runText params inputs q client text).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  unfold runText
  dsimp only
  apply checkQueueStores_holds
  apply settleResult_wf_groupsOK
  apply runSubmitted_wf_groupsOK
  exact ⟨wf, groups⟩

theorem runArgv_groupsOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (argv : List Bytes) (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    (runArgv params inputs q client argv).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  unfold runArgv
  dsimp only
  apply checkQueueStores_holds
  apply settleResult_wf_groupsOK
  apply runSubmitted_wf_groupsOK
  exact ⟨wf, groups⟩

theorem runAlertInput_groupsOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (input : Alerts.Input) (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    (runAlertInput params inputs q input).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  unfold runAlertInput
  dsimp only
  cases hSub : Queue.submitInput _ (clearOutput q none).toQState input with
  | error _ => trivial
  | ok submitted =>
    have hShape := Queue.submitInput_shape _ (clearOutput q none).toQState input submitted hSub
    apply checkQueueStores_holds
    apply settleResult_wf_groupsOK
    apply runSubmitted_wf_groupsOK
    exact ⟨by rw [← Alerts.shape_wellFormed, hShape, Alerts.shape_wellFormed]; exact wf,
      groupsOK_of_groupsPreserved (alertsShape_groupsPreserved hShape) groups⟩

theorem runExternalEvents_groupsOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (events : List Hooks.Payload) (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    (runExternalEvents params inputs q events).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  unfold runExternalEvents
  dsimp only
  cases hSub : Queue.submitEvents _ (clearOutput q none).toQState events with
  | error _ => trivial
  | ok submitted =>
    have hEq := submitEvents_state hSub
    apply checkQueueStores_holds
    apply settleResult_wf_groupsOK
    apply runSubmitted_wf_groupsOK
    exact ⟨hEq ▸ wf, hEq ▸ groups⟩

theorem disconnectClient_groupsOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Nat) (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    (disconnectClient params inputs q client).Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
  unfold disconnectClient
  cases hC : q.state.clients[client]? with
  | none => trivial
  | some old =>
    dsimp only
    let clear := clearOutput q none
    let lost := Queue.clientLost clear.queue client
    let before := q.state
    let len := before.clients.length
    let after := (dropClientAt before client).state
    let latest := latestAfterRemoval after lost.latestWindowClients
    let g := queueSizing params q
    let activePayloads := clientActivePayloads g before after lost.latestWindowClients latest
    let detachedPayloads := if old.session.isSome then
        [Hooks.forClient g before (bytes "client-detached") client] else []
    let closedPayloads := if !old.name.isEmpty then
        [Hooks.forClient g before (bytes "client-closed") client] else []
    let detachNotices := if inputs.notes && old.session.isSome then
        let layouts := before.clients.zipIdx.filterMap fun (c, i) =>
          if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none
        (renderAdditional before after layouts [(before, .clientDetached old.name)]).flatMap
          fun (i, lines) => lines.map (i, ·)
      else []
    let reindexed := { reindexQueue client len lost with
      latestWindowClients := latest
      notices := lost.notices ++ detachNotices }
    let detached : QueueState := ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩
    let base := queueParams params inputs (noteState detached)
    let p := liveQueueParams params inputs base detached
    have hDropWf : Server.WellFormed detached.state := (dropClientAt before client).wellFormed wf
    have hDropGrp : Groups.GroupsOK detached.state :=
      groupsOK_of_groupsPreserved (dropClientAt before client).groupsPreserved groups
    have hDr := drainDeadClient_wf_groupsOK params inputs p (len - 1) p.fuel detached ⟨hDropWf, hDropGrp⟩
    cases hD : drainDeadClient params inputs p (len - 1) p.fuel detached with
    | outside _ | rejected _ | exhausted => trivial
    | done mid | blocked mid =>
      rw [hD] at hDr
      dsimp only
      split
      · trivial
      let cleaned : QueueState := { mid with queue := purgeDeadClient (len - 1) mid.queue }
      let swept := lossSweep params inputs before cleaned
      let quiet := quietNotices swept.1
      let p2 := liveQueueParams params inputs (queueParams params inputs (noteState quiet)) quiet
      let events := activePayloads ++ detachedPayloads ++ closedPayloads ++
        Queue.eventsFromOccurrences p2 cleaned.state swept.2
      have hSw : Server.WellFormed quiet.state ∧ Groups.GroupsOK quiet.state :=
        ⟨lossSweep_wellFormed params inputs before cleaned hDr.1,
          groupsOK_of_groupsPreserved (lossSweep_groupsPreserved params inputs before cleaned) hDr.2⟩
      apply withNotices_holds
      cases hSub : Queue.submitEvents p2 quiet.toQState events with
      | error _ => trivial
      | ok submitted =>
        have hEq := submitEvents_state hSub
        apply checkQueueStores_holds
        apply settleResult_wf_groupsOK
        apply (rekeyResult_holds (some before) quiet).mpr
        apply runSubmitted_wf_groupsOK
        exact ⟨hEq ▸ hSw.1, hEq ▸ hSw.2⟩

theorem initial_groupsOK (params : Params) : Groups.GroupsOK (Exec.initial params).state := by
  intro a ha
  simp [Exec.initial, Server.initial, Access.initializeAcl] at ha

theorem reachable_groupsOK {params : Params} {full : Full} (h : Reachable params full) :
    Groups.GroupsOK full.state := by
  induction h with
  | initial => exact initial_groupsOK params
  | boot => exact initial_groupsOK params
  | client _ added ih => exact groupsOK_of_groupsPreserved (addClient_groupsPreserved added) ih
  | queueClient _ added ih =>
    have gp := addClient_groupsPreserved added
    exact groupsOK_of_groupsPreserved gp ih
  | stepCandidate prev _ ran ih =>
    have wf := reachable_wellFormed prev
    exact dispatch_groupsOK wf.server ih ((dispatch_eq_candidate wf).trans ran)
  | @text q inputs client line _ prev _ ran ih =>
    have hR := runText_groupsOK params inputs q client line (reachable_wellFormed prev).server ih
    rcases ran with h | h <;> (rw [h] at hR; exact hR.2)
  | @argv q inputs client args _ prev _ ran ih =>
    have hR := runArgv_groupsOK params inputs q client args (reachable_wellFormed prev).server ih
    rcases ran with h | h <;> (rw [h] at hR; exact hR.2)
  | @lockEvent q _ inputs event prev ran ih =>
    have hR := runLockEvent_groupsOK params inputs q event (reachable_wellFormed prev).server ih
    rcases ran with h | h <;> (rw [h] at hR; exact hR.2)
  | @alertInput q _ inputs input prev ran ih =>
    have hR := runAlertInput_groupsOK params inputs q input (reachable_wellFormed prev).server ih
    rcases ran with h | h <;> (rw [h] at hR; exact hR.2)
  | @externalEvents q _ inputs events prev ran ih =>
    have hR := runExternalEvents_groupsOK params inputs q events (reachable_wellFormed prev).server ih
    rcases ran with h | h <;> (rw [h] at hR; exact hR.2)
  | @disconnect q _ inputs client prev ran ih =>
    have hR := disconnectClient_groupsOK params inputs q client (reachable_wellFormed prev).server ih
    rcases ran with h | h <;> (rw [h] at hR; exact hR.2)

theorem Exe.Reachable.groupsOK {exe : Exe} (reached : exe.Reachable) :
    Groups.GroupsOK exe.full.state :=
  reachable_groupsOK reached

theorem exe_fold_groupsOK (params : Params) (requests : List Request) :
    Groups.GroupsOK (requests.foldl (fun exe req => (step exe req).1) (boot params)).full.state :=
  (exe_reachable params requests).groupsOK

end Tmuxspec.Server.Exec
