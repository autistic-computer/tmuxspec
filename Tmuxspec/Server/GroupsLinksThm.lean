import Tmuxspec.Server.GroupsMembershipThm

namespace Tmuxspec.Server.Groups

open Sessions

def sessionLinks (st : State) (sid : Nat) : Option (List Winlink) :=
  (sessionById st sid).map Session.links

theorem sessionLinks_map (st : State) (f : Session → Session) (sid : Nat)
    (ids : ∀ s, (f s).id = s.id) :
    sessionLinks {st with sessions := st.sessions.map f} sid =
      ((sessionById st sid).map f).map Session.links := by
  unfold sessionLinks sessionById
  rw [List.find?_map]
  have key : (fun s => s.id == sid) ∘ f = fun s => s.id == sid := by
    funext s
    simp [ids]
  rw [key]

theorem sessionLinks_replace {st : State} {s : Session} (sid : Nat) :
    sessionLinks (replaceSession st s) sid =
      (sessionLinks st sid).map fun links => if sid = s.id then s.links else links := by
  let f := fun (old : Session) => if old.id == s.id then s else old
  change sessionLinks {st with sessions := st.sessions.map f} sid = _
  rw [sessionLinks_map st f sid (by
    intro a
    unfold f
    split
    · rename_i same
      exact (beq_iff_eq.mp same).symm
    · rfl)]
  cases eq : sessionById st sid with
  | none => simp [sessionLinks, eq]
  | some old =>
    have id := (session_lookup eq).2
    simp [sessionLinks, eq, f, id]
    split <;> rfl

theorem sessionLinks_clearAlerts (st : State) (wid sid : Nat) :
    sessionLinks (clearAlertsOn st wid) sid = sessionLinks st sid := by
  let f (s : Session) := {s with
    linkAlerts := s.linkAlerts.filter (fun pair => !(linkAt s pair.1).any (fun (link : Winlink) => link.window == wid))}
  change sessionLinks {st with sessions := st.sessions.map f} sid = _
  rw [sessionLinks_map st f sid (fun _ => rfl)]
  cases eq : sessionById st sid <;> simp [sessionLinks, eq, f]

theorem sessionLinks_invalidate (st : State) (invalidated sid : Nat) :
    sessionLinks (invalidateLinks st invalidated) sid = sessionLinks st sid := by
  let f (s : Session) := {s with dormantMark := s.dormantMark.filter (·.1.session != invalidated)}
  change sessionLinks {st with sessions := st.sessions.map f} sid = _
  rw [sessionLinks_map st f sid (fun _ => rfl)]
  cases eq : sessionById st sid <;> simp [sessionLinks, eq, f]

theorem sessionLinks_selectSlot (st : State) (s : Session) (idx sid : Nat)
    (member : s ∈ st.sessions) (wf : RegistryWF st) :
    sessionLinks (selectSlot st s idx).1 sid = sessionLinks st sid := by
  unfold selectSlot
  cases found : linkAt s idx with
  | none => rfl
  | some link =>
    by_cases same : idx = s.current
    · simp [same]
    · simp only [beq_iff_eq, same, ite_false, select]
      rw [sessionLinks_clearAlerts]
      change sessionLinks (replaceSession st (selectIndex s idx (some (st.nextWindow, st.clock + 1)))) sid = _
      rw [sessionLinks_replace]
      cases looked : sessionById st sid with
      | none => simp [sessionLinks, looked]
      | some saved =>
        have savedId := (session_lookup looked).2
        by_cases ident : sid = s.id
        · have sameSession := registryId_inj Session.id wf.sessionIds (session_lookup looked).1 member
            (savedId.trans ident)
          subst saved
          subst sid
          simp [sessionLinks, looked, selectIndex, same]
        · simp [sessionLinks, looked, selectIndex, same, ident]

theorem sessionLinks_prepared (st : State) (source recipient : Session) (sid : Nat)
    (member : recipient ∈ st.sessions) (wf : RegistryWF st) :
    sessionLinks ((chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)).1 sid =
      sessionLinks st sid := by
  cases chooseOldCurrent source recipient with
  | none => rfl
  | some i => exact sessionLinks_selectSlot st recipient i sid member wf

theorem sessionLinks_rebuildPeer (st : State) (source recipient : Session) (sid : Nat) (pin : Option Nat)
    (nonempty : source.links ≠ []) :
    sessionLinks (rebuildPeer st source recipient pin).1 sid =
      (sessionLinks st sid).map fun links => if sid = recipient.id then source.links else links := by
  unfold rebuildPeer
  cases h : source.links.head? with
  | none => exact (nonempty (List.head?_eq_none_iff.mp h)).elim
  | some first =>
    unfold sessionLinks sessionById
    rw [drainLinks_sessions]
    change sessionLinks (bindReplica st source recipient first) sid = _
    rw [bindReplica, sessionLinks_invalidate, sessionLinks_replace]
    rfl

theorem syncOne_copiesLinks {st : State} {src dst : Nat} {source recipient : Session}
    (wf : RegistryWF st) (hs : sessionById st src = some source)
    (hr : sessionById st dst = some recipient) (pin : Option Nat) (sid : Nat) :
    sessionLinks (syncOne st src dst pin).1 sid =
      (sessionLinks st sid).map fun links => if sid = dst then source.links else links := by
  by_cases same : src = dst
  · subst dst
    by_cases asked : sid = src
    · subst sid
      simp [syncOne, sessionLinks, hs]
    · simp [syncOne, asked]
  let prepared := (chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)
  have unchanged (sid : Nat) : sessionLinks prepared.1 sid = sessionLinks st sid :=
    sessionLinks_prepared st source recipient sid (session_lookup hr).1 wf
  have copied : sessionLinks prepared.1 src = some source.links := by
    simpa [sessionLinks, hs] using unchanged src
  have client : sessionLinks prepared.1 dst = some recipient.links := by
    simpa [sessionLinks, hr] using unchanged dst
  have nonempty : source.links ≠ [] := by
    intro h
    obtain ⟨l, existsLink, _⟩ := (wf.sessionsValid source (session_lookup hs).1).currentLink
    simp [h] at existsLink
  have active : source.links.isEmpty = false := by
    cases eq : source.links with
    | nil => exact (nonempty eq).elim
    | cons => rfl
  simp only [syncOne, beq_iff_eq, same, hs, hr, active, Bool.false_eq_true, ite_false]
  change sessionLinks (match sessionById prepared.1 src, sessionById prepared.1 dst with
    | some source, some recipient =>
      let rebuilt := rebuildPeer prepared.1 source recipient pin
      (rebuilt.1, prepared.2 ++ rebuilt.2)
    | _, _ => prepared).1 sid = _
  obtain ⟨template, templateFound, templateLinks⟩ := Option.map_eq_some_iff.mp copied
  obtain ⟨peer, peerFound, _⟩ := Option.map_eq_some_iff.mp client
  have id := (session_lookup peerFound).2
  rw [templateFound, peerFound]
  change sessionLinks (rebuildPeer prepared.1 template peer pin).1 sid = _
  rw [sessionLinks_rebuildPeer _ _ _ _ _ (by simpa [templateLinks] using nonempty),
    unchanged sid, id, templateLinks]

theorem syncOne_sessionLinks {st : State} {src : Nat} {links : List Winlink}
    (wf : RegistryWF st) (existsSource : sessionLinks st src = some links)
    (dst sid : Nat) (pin : Option Nat) :
    sessionLinks (syncOne st src dst pin).1 sid =
      (sessionLinks st sid).map fun original => if sid = dst then links else original := by
  obtain ⟨source, hs, rfl⟩ := Option.map_eq_some_iff.mp existsSource
  cases hr : sessionById st dst with
  | some recipient => exact syncOne_copiesLinks wf hs hr pin sid
  | none =>
    have different : src ≠ dst := by
      intro eq
      subst dst
      rw [hr] at hs
      contradiction
    simp only [syncOne, different, beq_iff_eq, ite_false, hs, hr]
    by_cases isDst : sid = dst
    · subst sid
      simp [sessionLinks, hr]
    · simp [isDst]

theorem syncFrom_sessionLinks {st : State} {source : Session} {src : Nat}
    {pin : Option Nat} {orphans : List Nat} (wf : OpenWF st orphans)
    (hs : sessionById st src = some source)
    (pinned : ∀ w, pin = some w → w ∈ orphans) (sid : Nat) :
    sessionLinks (syncFrom st src pin).1 sid =
      (sessionLinks st sid).map fun original =>
        if (peers st source).any (·.id == sid) then source.links else original := by
  unfold syncFrom
  rw [hs]
  have loop (list : List Session) (start : State × List Event)
      (wf : OpenWF start.1 orphans)
      (existsSource : sessionLinks start.1 src = some source.links) :
      sessionLinks (list.foldl (fun (state, events) peer =>
        let (state, emitted) := syncOne state src peer.id pin
        (state, events ++ emitted)) start).1 sid =
        (sessionLinks start.1 sid).map fun original =>
          if list.any (·.id == sid) then source.links else original := by
    induction list generalizing start with
    | nil => simp
    | cons peer rest ih =>
      rcases start with ⟨state, events⟩
      let next := syncOne state src peer.id pin
      have openAfter : OpenWF next.1 orphans := syncOne_open wf pinned
      have pose (queried : Nat) := syncOne_sessionLinks wf.registry existsSource peer.id queried pin
      have copied : sessionLinks next.1 src = some source.links := by
        rw [pose src, existsSource]
        simp
      change sessionLinks (rest.foldl _ (next.1, events ++ next.2)).1 sid = _
      have finished := ih (next.1, events ++ next.2) openAfter copied
      rw [finished]
      dsimp only
      rw [pose sid]
      cases old : sessionLinks state sid with
      | none => rfl
      | some original =>
        by_cases equal : sid = peer.id
        · simp [equal]
        · have neq : peer.id ≠ sid := Ne.symm equal
          simp [equal, neq]
  exact loop _ (st, []) wf (by simp [sessionLinks, hs])

theorem syncFrom_copiesLinks {st : State} {source peer : Session} {src : Nat} {pin : Option Nat}
    {orphans : List Nat} (wf : OpenWF st orphans) (hs : sessionById st src = some source)
    (hp : sessionById st peer.id = some peer) (member : peer ∈ peers st source)
    (pinned : ∀ w, pin = some w → w ∈ orphans) :
    sessionLinks (syncFrom st src pin).1 peer.id = some source.links := by
  have includes : (peers st source).any (·.id == peer.id) = true :=
    List.any_eq_true.mpr ⟨peer, member, by simp⟩
  rw [syncFrom_sessionLinks wf hs pinned, includes]
  simp [sessionLinks, hp]

theorem syncTo_copiesLinks {st : State} {source recipient candidate : Session} {sid : Nat}
    (wf : RegistryWF st) (hr : sessionById st sid = some recipient)
    (choice : (peers st recipient).find? (·.id != sid) = some candidate)
    (hs : sessionById st candidate.id = some source) :
    sessionLinks (syncTo st sid).1 sid = some source.links := by
  rw [show syncTo st sid = syncOne st candidate.id sid from by simp [syncTo, hr, choice]]
  rw [syncOne_copiesLinks wf hs hr none sid]
  simp [sessionLinks, hr]

end Tmuxspec.Server.Groups
