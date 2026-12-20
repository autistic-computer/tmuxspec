import Tmuxspec.Server.GroupsSyncInvariantThm
import Tmuxspec.Server.SessionsWfKill

namespace Tmuxspec.Server.Groups

open Sessions

theorem destroyMember_sessions (st : State) (s : Session) (pin : Option Nat) :
    (destroyMember st s pin).1.sessions = (invalidateLinks (removeSession st s.id) s.id).sessions := by
  simp only [destroyMember, drainLinks_sessions]

theorem destroyMember_groupsOK {st : State} (groups : GroupsOK st) (s : Session) (pin : Option Nat) :
    GroupsOK (destroyMember st s pin).1 := by
  apply groups.of_roster_subset
  intro row present
  change row ∈ (destroyMember st s pin).1.sessions.map membership at present
  rw [destroyMember_sessions] at present
  change row ∈ roster (invalidateLinks (removeSession st s.id) s.id) at present
  rw [roster_invalidateLinks] at present
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp present
  exact List.mem_map_of_mem (List.mem_filter.mp ha).1

theorem destroyMember_open {st : State} {s : Session} {pin : Option Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (member : s ∈ st.sessions) (free : dispositionNeeded st s = false)
    (pinned : ∀ w, pin = some w → w ∈ orphans) :
    OpenWF (destroyMember st s pin).1 orphans := by
  have gone := removeSession_open wf member free
  have cleared := invalidateLinks_open gone s.id
  let ready := { invalidateLinks (removeSession st s.id) s.id with
    options := Options.options_free st.options (.session s.id) }
  have waiting : OpenWF ready (s.links.map Winlink.window ++ orphans) := by
    simpa [ready, removeSession, invalidateLinks, Option.filter_filter, Bool.and_self] using cleared
  have visited := drainLinks_open (sid := s.id) (kept := []) (pin := pin)
    (sessionLinkOrder s) waiting
  apply visited.mono
  intro w present
  obtain ⟨before, remains⟩ := List.mem_filter.mp present
  rcases List.mem_append.mp before with lost | known
  · by_cases h : pin = some w
    · exact pinned w h
    · obtain ⟨l, mem, eq⟩ := List.mem_map.mp lost
      have drain : (sessionLinkOrder s).any (·.window == w) = true :=
        List.any_eq_true.mpr ⟨l, (sessionLinkOrder_perm _).mem_iff.mpr mem, beq_iff_eq.mpr eq⟩
      simp [h, drain] at remains
  · exact known

theorem destroyMember_other_full {st : State} {s peer : Session} {pin : Option Nat}
    (hm : peer ∈ st.sessions) (distinct : peer.id ≠ s.id) :
    ∃ member ∈ (destroyMember st s pin).1.sessions,
      member.id = peer.id ∧ member.name = peer.name ∧ member.group = peer.group ∧
      member.groupPosition = peer.groupPosition ∧ member.links = peer.links ∧
      member.linkGeneration = peer.linkGeneration := by
  rw [destroyMember_sessions]
  refine ⟨{peer with dormantMark := peer.dormantMark.filter (·.1.session != s.id)}, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨hm, by simp [distinct]⟩

theorem destroyMember_other {st : State} {s peer : Session} {pin : Option Nat}
    (hm : peer ∈ st.sessions) (distinct : peer.id ≠ s.id) :
    ∃ member ∈ (destroyMember st s pin).1.sessions,
      member.id = peer.id ∧ member.links = peer.links := by
  obtain ⟨m, hm', id, _, _, _, links, _⟩ := destroyMember_other_full (pin := pin) hm distinct
  exact ⟨m, hm', id, links⟩

theorem destroyMember_member_cases {st : State} {s a : Session} {pin : Option Nat}
    (ha : a ∈ (destroyMember st s pin).1.sessions) :
    ∃ a0 ∈ st.sessions, a0.id ≠ s.id ∧ a.id = a0.id ∧ a.name = a0.name ∧
      a.group = a0.group ∧ a.groupPosition = a0.groupPosition ∧
      a.links = a0.links ∧ a.linkGeneration = a0.linkGeneration := by
  rw [destroyMember_sessions] at ha
  obtain ⟨a0, h0, rfl⟩ := List.mem_map.mp ha
  obtain ⟨mem, neq⟩ := List.mem_filter.mp h0
  exact ⟨a0, mem, by simpa using neq, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem destroyMember_absent (st : State) (s : Session) (pin : Option Nat) :
    sessionById (destroyMember st s pin).1 s.id = none := by
  apply List.find?_eq_none.mpr
  intro a ha
  obtain ⟨_, _, neq, idEq, _, _, _, _, _⟩ := destroyMember_member_cases ha
  simp [idEq, neq]

theorem destroyMember_synchronized {st : State} (sync : Synchronized st) (s : Session) (pin : Option Nat) :
    Synchronized (destroyMember st s pin).1 := by
  apply synchronized_of_groupLinks_subset sync
  intro a ha
  obtain ⟨a0, h0, _, _, _, g, _, l, _⟩ := destroyMember_member_cases ha
  exact ⟨a0, h0, g.symm, l.symm⟩

theorem destroyMember_last_clears_group {st : State} {s : Session} (pin : Option Nat) (gname : Bytes)
    (last : ∀ p ∈ st.sessions, p.group = some gname → p.id = s.id) :
    members (destroyMember st s pin).1 gname = [] := by
  cases h : members (destroyMember st s pin).1 gname with
  | nil => rfl
  | cons a _ =>
    have ha : a ∈ members (destroyMember st s pin).1 gname := h ▸ List.mem_cons_self
    obtain ⟨mem, grp⟩ := mem_members.mp ha
    obtain ⟨a0, h0, neq, _, _, gEq, _, _, _⟩ := destroyMember_member_cases mem
    exact (neq (last a0 h0 (gEq.symm.trans grp))).elim

theorem destroyMember_spec {st : State} {s : Session} {pin : Option Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (groups : GroupsOK st) (sync : Synchronized st)
    (member : s ∈ st.sessions) (free : dispositionNeeded st s = false)
    (pinned : ∀ w, pin = some w → w ∈ orphans) :
    let after := (destroyMember st s pin).1
    OpenWF after orphans ∧ GroupsOK after ∧ Synchronized after ∧
      SessionTreesRetained st.options after.options ∧
      sessionById after s.id = none ∧
      (∀ peer ∈ st.sessions, peer.id ≠ s.id →
        ∃ m ∈ after.sessions, m.id = peer.id ∧ m.name = peer.name ∧ m.group = peer.group ∧
          m.groupPosition = peer.groupPosition ∧ m.links = peer.links ∧
          m.linkGeneration = peer.linkGeneration) ∧
      (∀ gname, (∀ p ∈ st.sessions, p.group = some gname → p.id = s.id) →
        members after gname = []) ∧
      (∀ saved : SavedTarget, saved.2.1 = s.id →
        liveTarget after saved = none ∧
          ∀ inv : Invocation, withLiveTarget after { inv with savedTarget := some saved } =
            { inv with savedTarget := some saved, current := {} }) := by
  refine ⟨destroyMember_open wf member free pinned, destroyMember_groupsOK groups s pin,
    destroyMember_synchronized sync s pin, destroyMember_retains st s pin,
    destroyMember_absent st s pin,
    fun peer hp neq => destroyMember_other_full hp neq,
    fun gname last => destroyMember_last_clears_group pin gname last,
    fun saved eq => ?_⟩
  have dead := liveTarget_none_of_absent (eq ▸ destroyMember_absent st s pin)
  exact ⟨dead, fun inv => withLiveTarget_fallback dead⟩

def Live (st : State) (orphans : List Nat := []) : Prop :=
  OpenWF st orphans ∧ GroupsOK st

theorem dispositionFrame_roster {st next : State} {pin : Option Nat}
    (frame : DispositionFrame pin st next) :
    ∃ kept : Session → Bool, ∃ edit : Session → Session,
      next.sessions = (st.sessions.filter kept).map edit ∧
      ∀ s, edit s = { s with
        attached := (edit s).attached, activity := (edit s).activity, dormantMark := (edit s).dormantMark } := by
  induction frame with
  | metadata edit eq fields =>
    refine ⟨fun _ => true, edit, ?_, ?_⟩
    · simpa only [List.filter_eq_self.mpr (fun _ _ => rfl)] using congrArg State.sessions eq
    · intro row
      refine (fields row).trans ?_
      have mark : (edit row).dormantMark = row.dormantMark := by
        simpa only using congrArg Session.dormantMark (fields row)
      rw [mark]
  | @prune st s _ _ =>
    exact ⟨(·.id != s.id), fun row =>
      { row with dormantMark := row.dormantMark.filter (·.1.session != s.id) },
      destroyMember_sessions st s pin, fun _ => rfl⟩
  | trans _ _ first last =>
    obtain ⟨keepA, editA, rowsA, fieldsA⟩ := first
    obtain ⟨keepB, editB, rowsB, fieldsB⟩ := last
    refine ⟨fun s => keepB (editA s) && keepA s, editB ∘ editA, ?_, ?_⟩
    · rw [rowsB, rowsA, List.filter_map, List.filter_filter, List.map_map]
      rfl
    · intro row
      change editB (editA row) = _
      refine (fieldsB (editA row)).trans ?_
      exact congrArg (fun old : Session => { old with
        attached := (editB (editA row)).attached, activity := (editB (editA row)).activity,
        dormantMark := (editB (editA row)).dormantMark }) (fieldsA row)

private theorem metadata_open {st next : State} {orphans : List Nat} (wf : OpenWF st orphans)
    (edit : Session → Session)
    (state : next = { st with
      sessions := st.sessions.map edit, clients := next.clients, clock := next.clock })
    (fields : ∀ s, edit s = { s with attached := (edit s).attached, activity := (edit s).activity })
    (refs : DispositionRefs next) : OpenWF next orphans := by
  let target := { st with sessions := st.sessions.map edit, clients := next.clients, clock := next.clock }
  have eq : next = target := state
  have ids (s : Session) : (edit s).id = s.id := by simpa only using congrArg Session.id (fields s)
  have names (s : Session) : (edit s).name = s.name := by simpa only using congrArg Session.name (fields s)
  have links (s : Session) : (edit s).links = s.links := by simpa only using congrArg Session.links (fields s)
  have sameIds : target.sessions.map Session.id = st.sessions.map Session.id := by
    simp [target, List.map_map, Function.comp_def, ids]
  rw [eq]
  refine ⟨⟨sameIds.symm ▸ wf.registry.sessionIds, wf.registry.windowIds, wf.registry.paneIds,
      ?_, wf.registry.windowOrder, ?_, wf.registry.windowBound, wf.registry.paneBound, ?_,
      wf.registry.windowsValid⟩,
    ⟨sameIds.symm ▸ wf.options.sessions, wf.options.windows, wf.options.panes⟩, ?_, ?_, ?_, ?_⟩
  · change List.Pairwise _ (st.sessions.map edit)
    rw [List.pairwise_map]
    simpa only [names] using wf.registry.sessionOrder
  · intro s present
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp present
    exact ids old ▸ wf.registry.sessionBound old mem
  · intro s present
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp present
    rw [fields]
    have valid := wf.registry.sessionsValid old mem
    exact ⟨valid.linkOrder, valid.currentLink, valid.lastWindows⟩
  · intro s present l hl
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp present
    exact wf.linked old mem l (links old ▸ hl)
  · intro w present
    refine (wf.hosted w present).imp (fun ⟨s, hs, l, hl, key⟩ => ?_) id
    exact ⟨edit s, List.mem_map_of_mem hs, l, (links s).symm ▸ hl, key⟩
  · change DispositionRefs target
    rw [← eq]
    exact refs
  · intro m present
    obtain ⟨s, hs, l, hl, w, hw, key, remaining⟩ := wf.mark m present
    exact ⟨edit s, List.mem_map_of_mem hs, l, (links s).symm ▸ hl, w, hw, (ids s).trans key, remaining⟩

theorem dispositionFrame_open {st next : State} {orphans : List Nat} {pin : Option Nat}
    (wf : OpenWF st orphans) (frame : DispositionFrame pin st next)
    (refs : DispositionRefs next) (pinned : ∀ w, pin = some w → w ∈ orphans) :
    OpenWF next orphans := by
  have blank (a : State) (h : OpenWF a orphans) :
      OpenWF { a with clients := [] } orphans :=
    ⟨⟨h.registry.sessionIds, h.registry.windowIds, h.registry.paneIds, h.registry.sessionOrder,
      h.registry.windowOrder, h.registry.sessionBound, h.registry.windowBound, h.registry.paneBound,
      h.registry.sessionsValid, h.registry.windowsValid⟩,
      ⟨h.options.sessions, h.options.windows, h.options.panes⟩, h.linked, h.hosted, by simp, h.mark⟩
  have structural : OpenWF { next with clients := [] } orphans := by
    have eraseDrain (a : State) (sid : Nat) (kept : List Winlink) (pin : Option Nat)
        (links : List Winlink) :
        (drainLinks { a with clients := [] } sid kept pin links).1 =
          { (drainLinks a sid kept pin links).1 with clients := [] } := by
      induction links generalizing a with
      | nil => rfl
      | cons l ls ih =>
        simp only [drainLinks]
        have eraseRelease (linkPin : Option Nat) :
            (releaseWindow { a with clients := [] } l.window linkPin).1 =
              { (releaseWindow a l.window linkPin).1 with clients := [] } := by
          unfold releaseWindow
          split <;> split <;> first | rfl | contradiction
        rw [← ih, eraseRelease]
    have structural' : OpenWF { st with clients := [] } orphans →
        OpenWF { next with clients := [] } orphans := by
      clear wf refs
      induction frame with
      | metadata edit state fields =>
        intro before
        exact metadata_open before edit
          (congrArg (fun a : State => { a with clients := [] }) state)
          fields (by simp [DispositionRefs])
      | @prune a s live free =>
        intro before
        have removed := destroyMember_open (pin := pin) before live (by simp [dispositionNeeded]) pinned
        let ready := { invalidateLinks (removeSession a s.id) s.id with
          options := Options.options_free a.options (.session s.id) }
        have erased : (destroyMember { a with clients := [] } s pin).1 =
            { (destroyMember a s pin).1 with clients := [] } :=
          eraseDrain ready s.id [] pin (sessionLinkOrder s)
        exact erased ▸ removed
      | trans _ _ left right => exact fun before => right (left before)
    exact structural' (blank _ wf)
  exact ⟨⟨structural.registry.sessionIds, structural.registry.windowIds, structural.registry.paneIds,
    structural.registry.sessionOrder, structural.registry.windowOrder, structural.registry.sessionBound,
    structural.registry.windowBound, structural.registry.paneBound, structural.registry.sessionsValid,
    structural.registry.windowsValid⟩, ⟨structural.options.sessions, structural.options.windows,
    structural.options.panes⟩, structural.linked, structural.hosted, refs, structural.mark⟩

theorem dispositionFrame_groups {st next : State} {pin : Option Nat} (frame : DispositionFrame pin st next)
    (groups : GroupsOK st) : GroupsOK next := by
  induction frame with
  | metadata edit state fields =>
    apply groups.of_roster_subset
    intro row present
    rw [state, roster, List.map_map] at present
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp present
    exact List.mem_map.mpr ⟨s, hs, by simpa only [membership, Function.comp_apply] using
      (congrArg membership (fields s)).symm⟩
  | prune _ _ => exact destroyMember_groupsOK groups _ pin
  | trans _ _ first last => exact last (first groups)

theorem dispositionFrame_sync {st next : State} {pin : Option Nat} (frame : DispositionFrame pin st next)
    (sync : Synchronized st) : Synchronized next := by
  apply synchronized_of_groupLinks_subset sync
  intro s hs
  obtain ⟨old, mem, _, hg, _, hl⟩ := dispositionFrame_survivors frame s hs
  exact ⟨old, mem, hg.symm, hl.symm⟩

theorem destroyMember_disposition_fields (st : State) (s : Session) (pin : Option Nat)
    (attached activity : Nat) :
    destroyMember st { s with attached, activity } pin = destroyMember st s pin := rfl

theorem dispose_prepares_member {state : State} {s : Session} {orphans : List Nat} {pin : Option Nat}
    {dispose : Dispose} (wf : OpenWF state orphans) (contract : DisposeContract (some dispose))
    (pinned : ∀ w, pin = some w → w ∈ orphans) :
    let next := (dispose state s.id pin).1
    DispositionFrame pin state next ∧ OpenWF next orphans ∧
      ∀ live ∈ next.sessions, live.id = s.id → dispositionNeeded next live = false := by
  obtain ⟨frame, refs⟩ := contract state s.id pin
  have live := refs wf.clients
  refine ⟨frame, dispositionFrame_open wf frame live.1 pinned, ?_⟩
  intro row _ same
  apply Bool.eq_false_iff.mpr
  intro needed
  obtain ⟨c, hc, ref⟩ := List.any_eq_true.mp needed
  exact live.2 c hc (same ▸ beq_iff_eq.mp ref)

theorem destroyCandidate_outcomes {state : State} {pin : Option Nat} {orphans : List Nat}
    (wf : Live state orphans) (victim : Nat) (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (destroyCandidate pin state victim dispose) (fun a => Live a.1 orphans) DeferredOutside := by
  unfold destroyCandidate
  cases hit : sessionById state victim with
  | none => exact wf
  | some s =>
    cases dispose with
    | none =>
      by_cases disp : dispositionNeeded state s = true
      · simp only [disp, ite_true]
        exact ⟨_, _, rfl⟩
      · simp only [disp]
        exact ⟨destroyMember_open wf.1 (session_lookup hit).1 (Bool.eq_false_iff.mpr disp) pinned,
          destroyMember_groupsOK wf.2 s pin⟩
    | some dispose =>
      obtain ⟨frame, prepared, free⟩ := dispose_prepares_member (s := s) wf.1 contract pinned
      have groups := dispositionFrame_groups frame wf.2
      dsimp only [completeDisposition]
      cases found : sessionById (dispose state s.id pin).1 victim with
      | none => exact ⟨prepared, groups⟩
      | some a =>
        have m := session_lookup found
        exact ⟨destroyMember_open prepared m.1 (free a m.1 (m.2.trans (session_lookup hit).2.symm)) pinned,
          destroyMember_groupsOK groups a pin⟩

theorem destroyCandidate_spec {state : State} {pin : Option Nat} {orphans : List Nat}
    (wf : Live state orphans) (sync : Synchronized state) (victim : Nat)
    (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (destroyCandidate pin state victim dispose)
      (fun a => Live a.1 orphans ∧ Synchronized a.1 ∧ SessionTreesRetained state.options a.1.options ∧
        sessionById a.1 victim = none ∧
        (∀ q ∈ state.sessions, dispose = none → q.id ≠ victim →
          ∃ q' ∈ a.1.sessions, q'.id = q.id ∧ q'.group = q.group ∧ q'.links = q.links) ∧
        (∀ x ∈ a.1.sessions, ∃ q ∈ state.sessions,
          q.id ≠ victim ∧ x.id = q.id ∧ x.group = q.group ∧ x.links = q.links))
      DeferredOutside := by
  unfold destroyCandidate
  cases hit : sessionById state victim with
  | none =>
    refine ⟨wf, sync, .refl _, hit, fun q hq _ _ => ⟨q, hq, rfl, rfl, rfl⟩, fun x hx => ?_⟩
    exact ⟨x, hx, find_none_key (key := Session.id) hit x hx, rfl, rfl, rfl⟩
  | some s =>
    cases dispose with
    | none =>
      by_cases disp : dispositionNeeded state s = true
      · simp only [disp, ite_true]
        exact ⟨_, _, rfl⟩
      · simp only [disp, Bool.false_eq_true, ite_false]
        have sid := (session_lookup hit).2
        refine ⟨⟨destroyMember_open wf.1 (session_lookup hit).1 (Bool.eq_false_iff.mpr disp) pinned,
          destroyMember_groupsOK wf.2 s pin⟩,
          destroyMember_synchronized sync s pin, destroyMember_retains state s pin,
          sid ▸ destroyMember_absent state s pin, ?_, ?_⟩
        · intro q hq _ neq
          obtain ⟨q', hq', idEq, _, gEq, _, lEq, _⟩ := destroyMember_other_full (pin := pin) hq (sid ▸ neq)
          exact ⟨q', hq', idEq, gEq, lEq⟩
        · intro x hx
          obtain ⟨q, hq, neq, idEq, _, gEq, _, lEq, _⟩ := destroyMember_member_cases hx
          exact ⟨q, hq, sid ▸ neq, idEq, gEq, lEq⟩
    | some dispose =>
      obtain ⟨frame, prepared, free⟩ := dispose_prepares_member (s := s) wf.1 contract pinned
      have groups := dispositionFrame_groups frame wf.2
      have synced := dispositionFrame_sync frame sync
      have retained := dispositionFrame_retains frame
      dsimp only [completeDisposition]
      cases found : sessionById (dispose state s.id pin).1 victim with
      | none =>
        refine ⟨⟨prepared, groups⟩, synced, retained, found, by simp, fun x hx => ?_⟩
        obtain ⟨q, hq, idEq, gEq, _, lEq⟩ := dispositionFrame_survivors frame x hx
        have neq := find_none_key (key := Session.id) found x hx
        exact ⟨q, hq, by simpa only [idEq] using neq, idEq, gEq, lEq⟩
      | some live =>
        have mem := session_lookup found
        have result := destroyMember_spec prepared groups synced mem.1
          (free live mem.1 (mem.2.trans (session_lookup hit).2.symm)) pinned
        refine ⟨⟨result.1, result.2.1⟩, result.2.2.1, retained.trans result.2.2.2.1,
          mem.2 ▸ result.2.2.2.2.1, by simp, fun x hx => ?_⟩
        obtain ⟨q, hq, neq, idEq, _, gEq, _, lEq, _⟩ := destroyMember_member_cases hx
        obtain ⟨old, hOld, oldId, oldGroup, _, oldLinks⟩ := dispositionFrame_survivors frame q hq
        exact ⟨old, hOld, by simpa only [oldId, mem.2] using neq,
          idEq.trans oldId, gEq.trans oldGroup, lEq.trans oldLinks⟩

theorem destroyGroup_spec {state : State} {s : Session} {pin : Option Nat} {orphans : List Nat}
    (wf : Live state orphans) (sync : Synchronized state) (mem : s ∈ state.sessions)
    (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (destroyGroup state s pin dispose)
      (fun a => Live a.1 orphans ∧ Synchronized a.1 ∧ SessionTreesRetained state.options a.1.options ∧
        (∀ p ∈ peers state s, sessionById a.1 p.id = none) ∧
        (∀ gname, s.group = some gname → members a.1 gname = []) ∧
        (∀ q ∈ state.sessions, dispose = none → q ∉ peers state s →
          ∃ q' ∈ a.1.sessions, q'.id = q.id ∧ q'.group = q.group ∧ q'.links = q.links) ∧
        (∀ x ∈ a.1.sessions, ∃ q ∈ state.sessions,
          q ∉ peers state s ∧ x.id = q.id ∧ x.group = q.group ∧ x.links = q.links) ∧
        (∀ p ∈ peers state s, ∀ saved : SavedTarget, saved.2.1 = p.id →
          liveTarget a.1 saved = none ∧
            ∀ inv : Invocation, withLiveTarget a.1 { inv with savedTarget := some saved } =
              { inv with savedTarget := some saved, current := {} }))
      DeferredOutside := by
  unfold destroyGroup
  have loop (victims : List Session) (acc : State × List Event)
      (wfA : Live acc.1 orphans) (syncA : Synchronized acc.1) :
      Outcomes (victims.foldlM (fun (st, events) victim => do
        let (st, emitted) ← destroyCandidate pin st victim.id dispose
        return (st, events ++ emitted)) acc)
        (fun a => Live a.1 orphans ∧ Synchronized a.1 ∧ SessionTreesRetained acc.1.options a.1.options ∧
          (∀ v ∈ victims, sessionById a.1 v.id = none) ∧
          (∀ q ∈ acc.1.sessions, dispose = none → (∀ v ∈ victims, q.id ≠ v.id) →
            ∃ q' ∈ a.1.sessions, q'.id = q.id ∧ q'.group = q.group ∧ q'.links = q.links) ∧
          (∀ x ∈ a.1.sessions, ∃ q ∈ acc.1.sessions,
            (∀ v ∈ victims, q.id ≠ v.id) ∧ x.id = q.id ∧ x.group = q.group ∧ x.links = q.links))
        DeferredOutside := by
    induction victims generalizing acc with
    | nil =>
      refine ⟨wfA, syncA, .refl _, (fun _ h => nomatch h),
        (fun q hq _ _ => ⟨q, hq, rfl, rfl, rfl⟩),
        (fun x hx => ⟨x, hx, (fun _ h => nomatch h), rfl, rfl, rfl⟩)⟩
    | cons victim rest ih =>
      rw [List.foldlM_cons]
      rcases acc with ⟨st, events⟩
      refine Outcomes.bind (P := fun a => Live a.1 orphans ∧ Synchronized a.1 ∧
          SessionTreesRetained st.options a.1.options ∧ sessionById a.1 victim.id = none ∧
          (∀ q ∈ st.sessions, dispose = none → q.id ≠ victim.id →
            ∃ q' ∈ a.1.sessions, q'.id = q.id ∧ q'.group = q.group ∧ q'.links = q.links) ∧
          (∀ x ∈ a.1.sessions, ∃ q ∈ st.sessions,
            q.id ≠ victim.id ∧ x.id = q.id ∧ x.group = q.group ∧ x.links = q.links)) ?_ ?_
      · exact (destroyCandidate_spec wfA syncA victim.id pinned dispose contract).bind fun ⟨next, emitted⟩ h => h
      · intro nxt h1
        refine (ih nxt h1.1 h1.2.1).mono (fun a h2 => ?_) (fun _ e => e)
        refine ⟨h2.1, h2.2.1, h1.2.2.1.trans h2.2.2.1, ?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | inRest
          · apply List.find?_eq_none.mpr
            intro x hx
            obtain ⟨q, hq, _, idEq, _, _⟩ := h2.2.2.2.2.2 x hx
            have noV := find_none_key (key := Session.id) h1.2.2.2.1 q hq
            simp [idEq, noV]
          · exact h2.2.2.2.1 v inRest
        · intro q hq off neAll
          obtain ⟨q1, hq1, id1, g1, l1⟩ := h1.2.2.2.2.1 q hq off (neAll victim List.mem_cons_self)
          obtain ⟨q2, hq2, id2, g2, l2⟩ := h2.2.2.2.2.1 q1 hq1 off (fun v hv =>
            id1.symm ▸ neAll v (List.mem_cons_of_mem _ hv))
          exact ⟨q2, hq2, id2.trans id1, g2.trans g1, l2.trans l1⟩
        · intro x hx
          obtain ⟨q1, hq1, neRest, id2, g2, l2⟩ := h2.2.2.2.2.2 x hx
          obtain ⟨q0, hq0, neV, id1, g1, l1⟩ := h1.2.2.2.2.2 q1 hq1
          refine ⟨q0, hq0, fun v hv => ?_, id2.trans id1, g2.trans g1, l2.trans l1⟩
          rcases List.mem_cons.mp hv with rfl | inRest
          · exact neV
          · exact id1 ▸ neRest v inRest
  refine (loop (peers state s) (state, []) wf sync).mono (fun a h => ?_) (fun _ e => e)
  have noIdPeer : ∀ q ∈ state.sessions, q ∉ peers state s → ∀ v ∈ peers state s, q.id ≠ v.id := by
    intro q hq notP v hv eq
    have vMem := ((mem_peers_iff mem).mp hv).1
    have same := registryId_inj Session.id wf.1.registry.sessionIds hq vMem eq
    exact notP (same ▸ hv)
  have memOfNotPeer : ∀ q ∈ state.sessions, (∀ v ∈ peers state s, q.id ≠ v.id) → q ∉ peers state s :=
    fun q _ neAll hp => neAll q hp rfl
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro gname sg
    cases hm : members a.1 gname with
    | nil => rfl
    | cons x _ =>
      have hx : x ∈ members a.1 gname := hm ▸ List.mem_cons_self
      obtain ⟨xMem, xGrp⟩ := mem_members.mp hx
      obtain ⟨q, hq, neAll, _, gEq, _⟩ := h.2.2.2.2.2 x xMem
      have qPeer : q ∈ peers state s := (mem_peers_iff mem).mpr
        ⟨hq, Or.inr ⟨by simp [sg], gEq.symm.trans (xGrp.trans sg.symm)⟩⟩
      exact (neAll q qPeer rfl).elim
  · intro q hq off notP
    exact h.2.2.2.2.1 q hq off (noIdPeer q hq notP)
  · intro x hx
    obtain ⟨q, hq, neAll, idEq, gEq, lEq⟩ := h.2.2.2.2.2 x hx
    exact ⟨q, hq, memOfNotPeer q hq neAll, idEq, gEq, lEq⟩
  · intro p hp saved eq
    have dead := liveTarget_none_of_absent (eq ▸ h.2.2.2.1 p hp)
    exact ⟨dead, fun inv => withLiveTarget_fallback dead⟩

theorem destroyGroup_outcomes {state : State} {s : Session} {pin : Option Nat} {orphans : List Nat}
    (wf : Live state orphans) (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (destroyGroup state s pin dispose) (fun a => Live a.1 orphans) DeferredOutside := by
  unfold destroyGroup
  have loop (victims : List Session) (acc : State × List Event) (wf : Live acc.1 orphans) :
      Outcomes (victims.foldlM (fun (state, events) victim => do
        let (state, emitted) ← destroyCandidate pin state victim.id dispose
        return (state, events ++ emitted)) acc) (fun a => Live a.1 orphans) DeferredOutside := by
    induction victims generalizing acc with
    | nil => exact wf
    | cons victim rest ih =>
      rw [List.foldlM_cons]
      rcases acc with ⟨state, events⟩
      refine Outcomes.bind (P := fun a => Live a.1 orphans) ?_ (fun nxt safe => ih nxt safe)
      refine (destroyCandidate_outcomes wf victim.id pinned dispose contract).bind fun ⟨state, _⟩ safe => ?_
      exact safe
  exact loop _ _ wf

theorem eraseSlotAlerts_open {st : State} {orphans : List Nat} (wf : OpenWF st orphans)
    (sid idx : Nat) : OpenWF (eraseSlotAlerts st sid idx) orphans := by
  refine mapMetadata_open wf
    (fun s => if s.id == sid then { s with linkAlerts := s.linkAlerts.filter (·.1 != idx) } else s)
    st.marked ?_ ?_ ?_ ?_ (fun _ h => h)
  · intro s
    split <;> rfl
  · intro s
    split <;> rfl
  · intro s
    split <;> rfl
  · intro s valid
    split
    · exact ⟨valid.linkOrder, valid.currentLink, valid.lastWindows⟩
    · exact valid

@[simp] theorem roster_eraseSlotAlerts (st : State) (sid idx : Nat) :
    roster (eraseSlotAlerts st sid idx) = roster st := by
  unfold eraseSlotAlerts roster
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  dsimp only [Function.comp]
  split <;> rfl

theorem dropLink_roster {st : State} {s : Session} (wf : RegistryWF st) (mem : s ∈ st.sessions)
    (link : Winlink) (pin : Option Nat) : roster (dropLink st s link pin).1 = roster st := by
  simp only [roster, dropLink, releaseWindow_sessions]
  exact roster_replace wf mem rfl

theorem detach_roster {st : State} {s : Session} (wf : RegistryWF st) (mem : s ∈ st.sessions)
    (link : Winlink) (pin : Option Nat) (more : s.links.length ≠ 1) :
    roster (detach st s link pin).1 = roster st := by
  simp only [detach, beq_iff_eq, more, ite_false]
  split
  · split
    · rename_i idx _
      unfold select
      split
      · exact dropLink_roster wf mem link pin
      · rename_i neq
        let chosen := selectIndex s idx (some (st.nextWindow, st.clock + 1))
        let after := eraseLink chosen link.index
        change (releaseWindow (clearLinkMark (replaceSession (tick (replaceSession st chosen)).2 after)
          after.id link.index) link.window pin).1.sessions.map membership = _
        rw [releaseWindow_sessions]
        change roster (replaceSession (replaceSession st chosen) after) = _
        rw [replaceSession_twice (s := chosen) (t := after) rfl]
        apply roster_replace wf mem
        have diff : idx ≠ s.current := fun eq => neq (beq_iff_eq.mpr eq)
        simp [membership, after, chosen, eraseLink, selectIndex, diff]
    · exact dropLink_roster wf mem link pin
  · exact dropLink_roster wf mem link pin

theorem detachedSlot_open {st : State} {s : Session} {l : Winlink} {pin : Option Nat}
    {orphans : List Nat} (wf : Live st orphans) (mem : s ∈ st.sessions) (hl : l ∈ s.links)
    (more : s.links.length ≠ 1) (pinned : ∀ w, pin = some w → w ∈ orphans) :
    Live (detachedSlot st s l pin).1 orphans := by
  have prop := (detach_open (pin := pin) wf.1 mem hl (fun h => (more h).elim)).mono
    (b := orphans) (fun w hw => by
      rcases List.mem_append.mp hw with yes | inPin
      · exact yes
      · exact pinned w (by simpa using inPin))
  have same := detach_roster wf.1.registry mem l pin more
  unfold detachedSlot
  cases plan : detach st s l pin with
  | mk state emitted =>
    rw [plan] at prop same
    dsimp only
    split
    · cases h : (sessionById state s.id).bind (fun live => linkAt live live.current) with
      | none =>
        exact ⟨eraseSlotAlerts_open prop _ _, wf.2.of_roster_subset (fun {_} h => by simpa [same] using h)⟩
      | some current =>
        exact ⟨clearAlertsOn_open (eraseSlotAlerts_open prop _ _) _,
          wf.2.of_roster_subset (fun {_} h => by simpa [same] using h)⟩
    · exact ⟨eraseSlotAlerts_open prop _ _, wf.2.of_roster_subset (fun {_} h => by simpa [same] using h)⟩

theorem detachedSlot_roster {st : State} {s : Session} (wf : RegistryWF st) (mem : s ∈ st.sessions)
    (l : Winlink) (pin : Option Nat) (more : s.links.length ≠ 1) :
    roster (detachedSlot st s l pin).1 = roster st := by
  have same := detach_roster wf mem l pin more
  unfold detachedSlot
  cases plan : detach st s l pin with
  | mk state emitted =>
    rw [plan] at same
    dsimp only
    by_cases changed : emitted.contains "session-window-changed" = true
    · simp only [changed, ite_true]
      cases (sessionById state s.id).bind (fun live => linkAt live live.current) with
      | none => simpa using same
      | some cur => simpa [roster_clearAlerts] using same
    · simp only [changed, Bool.false_eq_true, ite_false]
      simpa using same

theorem dropLink_sessionById {st : State} {s : Session} (ids : (st.sessions.map Session.id).Nodup)
    (mem : s ∈ st.sessions) (l : Winlink) (pin : Option Nat) (sid : Nat) :
    sessionById (dropLink st s l pin).1 sid =
      if sid = s.id then some (eraseLink s l.index) else sessionById st sid := by
  unfold dropLink
  change sessionById (releaseWindow (clearLinkMark (replaceSession st (eraseLink s l.index)) s.id l.index) l.window pin).1 sid = _
  unfold sessionById
  rw [releaseWindow_sessions]
  change (st.sessions.map (fun old => if old.id == s.id then eraseLink s l.index else old)).find? (·.id == sid) = _
  rw [List.find?_map]
  have key : (fun a => a.id == sid) ∘ (fun old => if old.id == s.id then eraseLink s l.index else old) =
      fun a => a.id == sid := by
    funext a
    dsimp only [Function.comp]
    by_cases h : a.id = s.id
    · simp [h, eraseLink]
    · simp [h]
  rw [key]
  by_cases eq : sid = s.id
  · subst sid
    obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨s, mem, rfl⟩
    have same := registryId_inj Session.id ids (session_lookup hx).1 mem (session_lookup hx).2
    subst x
    simp [hx]
  · cases h : st.sessions.find? (·.id == sid) with
    | none => simp [eq]
    | some a =>
      have aid := (find_some_key (key := Session.id) h).2
      have ne : a.id ≠ s.id := fun e => eq (aid.symm.trans e)
      simp [eq, ne]

theorem select_sessionById {st : State} {s : Session} (ids : (st.sessions.map Session.id).Nodup)
    (mem : s ∈ st.sessions) (idx sid : Nat) :
    sessionById (select st s idx).1 sid =
      if sid = s.id then some (select st s idx).2.1 else sessionById st sid := by
  unfold select
  by_cases same : (idx == s.current) = true
  · simp only [same, ite_true]
    by_cases eq : sid = s.id
    · subst sid
      obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨s, mem, rfl⟩
      have eqs := registryId_inj Session.id ids (session_lookup hx).1 mem (session_lookup hx).2
      subst x
      simp only [ite_true]
      exact hx
    · simp [eq]
  · simp only [same, Bool.false_eq_true, ite_false]
    let sel := selectIndex s idx (some (st.nextWindow, st.clock + 1))
    have selId : sel.id = s.id := by unfold sel selectIndex; split <;> rfl
    unfold sessionById
    dsimp only [tick, replaceSession]
    change (st.sessions.map (fun old => if old.id == sel.id then sel else old)).find? (·.id == sid) = _
    rw [selId, List.find?_map]
    have key : (fun a => a.id == sid) ∘ (fun old => if old.id == s.id then sel else old) =
        fun a => a.id == sid := by
      funext a
      dsimp only [Function.comp]
      by_cases h : a.id = s.id
      · simp [h, sel, selectIndex, same]
      · simp [h]
    rw [key]
    by_cases eq : sid = s.id
    · subst sid
      obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨s, mem, rfl⟩
      have eqs := registryId_inj Session.id ids (session_lookup hx).1 mem (session_lookup hx).2
      subst x
      simp [hx, sel]
    · cases h : st.sessions.find? (·.id == sid) with
      | none => simp [eq]
      | some a =>
        have aid := (find_some_key (key := Session.id) h).2
        have ne : a.id ≠ s.id := fun e => eq (aid.symm.trans e)
        simp [eq, ne]

theorem detach_session_props {st : State} {s : Session} (ids : (st.sessions.map Session.id).Nodup)
    (mem : s ∈ st.sessions) (l : Winlink) (pin : Option Nat) (more : s.links.length ≠ 1) :
    (∃ s' ∈ (detach st s l pin).1.sessions, sessionById (detach st s l pin).1 s.id = some s' ∧
      s'.id = s.id ∧ s'.group = s.group ∧ s'.links = s.links.filter (·.index != l.index) ∧
      s'.linkGeneration = s.linkGeneration ∧ s'.linkBirths = s.linkBirths.filter (·.1 != l.index)) ∧
    (∀ sid, sid ≠ s.id → sessionById (detach st s l pin).1 sid = sessionById st sid) := by
  have notOnly : (s.links.length == 1) = false := Bool.eq_false_iff.mpr (fun h => more (beq_iff_eq.mp h))
  have ofDrop {st1 : State} {s1 : Session} (ids1 : (st1.sessions.map Session.id).Nodup) (m1 : s1 ∈ st1.sessions)
      (id1 : s1.id = s.id) (g1 : s1.group = s.group) (l1 : s1.links = s.links)
      (gen1 : s1.linkGeneration = s.linkGeneration) (b1 : s1.linkBirths = s.linkBirths)
      (other : ∀ sid, sid ≠ s.id → sessionById st1 sid = sessionById st sid) :
      (∃ s' ∈ (dropLink st1 s1 l pin).1.sessions, sessionById (dropLink st1 s1 l pin).1 s.id = some s' ∧
        s'.id = s.id ∧ s'.group = s.group ∧ s'.links = s.links.filter (·.index != l.index) ∧
        s'.linkGeneration = s.linkGeneration ∧ s'.linkBirths = s.linkBirths.filter (·.1 != l.index)) ∧
      (∀ sid, sid ≠ s.id → sessionById (dropLink st1 s1 l pin).1 sid = sessionById st sid) := by
    have hSelf := dropLink_sessionById ids1 m1 l pin s.id
    simp only [id1, ite_true] at hSelf
    refine ⟨⟨eraseLink s1 l.index, (session_lookup hSelf).1, hSelf, id1, g1, by simp [eraseLink, l1],
      gen1, by simp [eraseLink, b1]⟩, fun sid neq => ?_⟩
    have hOth := dropLink_sessionById ids1 m1 l pin sid
    simp only [id1, neq, ite_false] at hOth
    exact hOth.trans (other sid neq)
  unfold detach
  simp only [notOnly, Bool.false_eq_true, ite_false]
  by_cases isCur : (s.current == l.index) = true
  · simp only [isCur, ite_true]
    cases fb : ((lastIndex s).orElse fun () => nextIndex s true).filter (· != l.index) with
    | none =>
      exact ofDrop ids mem rfl rfl rfl rfl rfl (fun _ _ => rfl)
    | some idx =>
      have selIds : ((select st s idx).1.sessions.map Session.id).Nodup := by
        unfold select
        by_cases eq : (idx == s.current) = true
        · simp only [eq, ite_true]; exact ids
        · simp only [eq, Bool.false_eq_true, ite_false]
          have mapEq : (replaceSession st (selectIndex s idx (some (st.nextWindow, st.clock + 1)))).sessions.map Session.id =
              st.sessions.map Session.id := by
            unfold replaceSession
            rw [List.map_map]
            apply List.map_congr_left
            intro a _
            dsimp only [Function.comp]
            have idEq : (selectIndex s idx (some (st.nextWindow, st.clock + 1))).id = s.id := by
              unfold selectIndex; split <;> rfl
            by_cases h : a.id = s.id
            · simp [idEq, h]
            · simp [idEq, h]
          change ((replaceSession st (selectIndex s idx (some (st.nextWindow, st.clock + 1)))).sessions.map Session.id).Nodup
          rw [mapEq]
          exact ids
      have selMem : (select st s idx).2.1 ∈ (select st s idx).1.sessions := by
        have h := select_sessionById ids mem idx s.id
        simp only [ite_true] at h
        exact (session_lookup h).1
      have selFields : (select st s idx).2.1.id = s.id ∧ (select st s idx).2.1.group = s.group ∧
          (select st s idx).2.1.links = s.links ∧ (select st s idx).2.1.linkGeneration = s.linkGeneration ∧
          (select st s idx).2.1.linkBirths = s.linkBirths := by
        unfold select
        by_cases eq : (idx == s.current) = true
        · simp [eq]
        · simp [eq, selectIndex]
      dsimp only
      exact ofDrop selIds selMem selFields.1 selFields.2.1 selFields.2.2.1 selFields.2.2.2.1 selFields.2.2.2.2
        (fun sid neq => by simpa [neq] using select_sessionById ids mem idx sid)
  · simp only [isCur, Bool.false_eq_true, ite_false]
    exact ofDrop ids mem rfl rfl rfl rfl rfl (fun _ _ => rfl)

theorem detachedSlot_session_props {st : State} {s : Session} (wf : RegistryWF st)
    (mem : s ∈ st.sessions) (l : Winlink) (pin : Option Nat) (more : s.links.length ≠ 1) :
    (∃ s' ∈ (detachedSlot st s l pin).1.sessions, sessionById (detachedSlot st s l pin).1 s.id = some s' ∧
      s'.id = s.id ∧ s'.group = s.group ∧ s'.links = s.links.filter (·.index != l.index) ∧
      s'.linkGeneration = s.linkGeneration ∧ s'.linkBirths = s.linkBirths.filter (·.1 != l.index)) ∧
    (∀ sid, sid ≠ s.id → sessionLinks (detachedSlot st s l pin).1 sid = sessionLinks st sid ∧
      sessionGen (detachedSlot st s l pin).1 sid = sessionGen st sid) := by
  have mapFields (state : State) (f : Session → Session) (sid : Nat)
      (ids : ∀ a, (f a).id = a.id) :
      sessionById { state with sessions := state.sessions.map f } sid = (sessionById state sid).map f := by
    unfold sessionById
    rw [List.find?_map]
    have key : (fun a => a.id == sid) ∘ f = fun a => a.id == sid := by funext a; simp [ids]
    rw [key]
  have eraseF (state : State) (sid : Nat) :
      sessionById (eraseSlotAlerts state s.id l.index) sid =
        (sessionById state sid).map (fun a => if a.id == s.id then { a with linkAlerts := a.linkAlerts.filter (·.1 != l.index) } else a) :=
    mapFields state _ sid (fun a => by split <;> rfl)
  have clearF (state : State) (wid sid : Nat) :
      sessionById (clearAlertsOn state wid) sid =
        (sessionById state sid).map (fun a => { a with linkAlerts := a.linkAlerts.filter (fun pair => !(linkAt a pair.1).any (fun (link : Winlink) => link.window == wid)) }) :=
    mapFields state _ sid (fun _ => rfl)
  have det := detach_session_props wf.sessionIds mem l pin more
  obtain ⟨s1, _, hs1, id1, g1, l1, gen1, b1⟩ := det.1
  unfold detachedSlot
  cases eq : detach st s l pin with
  | mk state events =>
    rw [eq] at hs1 det
    dsimp only
    by_cases chg : events.contains "session-window-changed" = true
    · simp only [chg, ite_true]
      cases cur : (sessionById state s.id).bind fun live => linkAt live live.current with
      | none =>
        refine ⟨?_, fun sid neq => ?_⟩
        · have h := eraseF state s.id
          rw [hs1] at h
          refine ⟨_, (session_lookup h).1, h, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [id1, g1, l1, gen1, b1]
        · have h := eraseF state sid
          rw [det.2 sid neq] at h
          cases hs0 : sessionById st sid with
          | none => simp [sessionLinks, sessionGen, h, hs0]
          | some q =>
            have qid := (session_lookup hs0).2
            simp [sessionLinks, sessionGen, h, hs0, qid, neq]
      | some w =>
        refine ⟨?_, fun sid neq => ?_⟩
        · have h := (clearF (eraseSlotAlerts state s.id l.index) w.window s.id).trans
            (by rw [eraseF, hs1])
          refine ⟨_, (session_lookup h).1, h, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [id1, g1, l1, gen1, b1]
        · have h := (clearF (eraseSlotAlerts state s.id l.index) w.window sid).trans
            (by rw [eraseF, det.2 sid neq])
          cases hs0 : sessionById st sid with
          | none => simp [sessionLinks, sessionGen, h, hs0]
          | some q =>
            have qid := (session_lookup hs0).2
            simp [sessionLinks, sessionGen, h, hs0, qid, neq]
    · simp only [chg, Bool.false_eq_true, ite_false]
      refine ⟨?_, fun sid neq => ?_⟩
      · have h := eraseF state s.id
        rw [hs1] at h
        refine ⟨_, (session_lookup h).1, h, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [id1, g1, l1, gen1, b1]
      · have h := eraseF state sid
        rw [det.2 sid neq] at h
        cases hs0 : sessionById st sid with
        | none => simp [sessionLinks, sessionGen, h, hs0]
        | some q =>
          have qid := (session_lookup hs0).2
          simp [sessionLinks, sessionGen, h, hs0, qid, neq]

theorem syncOne_source_births {st : State} {src dst : Nat} {s : Session} (wf : RegistryWF st)
    (hs : sessionById st src = some s) (pin : Option Nat) :
    ∃ s', sessionById (syncOne st src dst pin).1 src = some s' ∧
      s'.links = s.links ∧ s'.linkGeneration = s.linkGeneration ∧ s'.linkBirths = s.linkBirths := by
  by_cases same : src = dst
  · subst dst; exact ⟨s, by simp [syncOne, hs], rfl, rfl, rfl⟩
  · unfold syncOne
    simp only [beq_iff_eq, same, ite_false, hs]
    cases hr : sessionById st dst with
    | none => exact ⟨s, hs, rfl, rfl, rfl⟩
    | some recipient =>
      by_cases empty : s.links.isEmpty = true
      · simp only [empty, ite_true]; exact ⟨s, hs, rfl, rfl, rfl⟩
      · simp only [empty, Bool.false_eq_true, ite_false]
        let prepared := (chooseOldCurrent s recipient).elim (st, []) (selectSlot st recipient)
        have prepSrc : sessionById prepared.1 src = some s ∨
            ∃ s0, sessionById prepared.1 src = some s0 ∧ s0.links = s.links ∧
              s0.linkGeneration = s.linkGeneration ∧ s0.linkBirths = s.linkBirths := by
          unfold prepared
          cases chooseOldCurrent s recipient with
          | none => exact Or.inl hs
          | some idx =>
            dsimp only [Option.elim, selectSlot]
            cases hLink : linkAt recipient idx with
            | none => exact Or.inl hs
            | some l =>
              by_cases eq : (idx == recipient.current) = true
              · simp only [eq, ite_true]; exact Or.inl hs
              · simp only [eq, Bool.false_eq_true, ite_false]
                have hSel := select_sessionById wf.sessionIds (session_lookup hr).1 idx src
                have rId := (session_lookup hr).2
                simp only [rId, same, ite_false] at hSel
                have mapClear : sessionById (clearAlertsOn (select st recipient idx).1 l.window) src =
                    (sessionById (select st recipient idx).1 src).map (fun a =>
                      { a with linkAlerts := a.linkAlerts.filter (fun pair => !(linkAt a pair.1).any (fun (link : Winlink) => link.window == l.window)) }) := by
                  unfold sessionById clearAlertsOn
                  rw [List.find?_map]
                  rfl
                rw [hSel, hs] at mapClear
                exact Or.inr ⟨_, mapClear, rfl, rfl, rfl⟩
        obtain ⟨s0, hs0, l0, g0, b0⟩ : ∃ s0, sessionById prepared.1 src = some s0 ∧
            s0.links = s.links ∧ s0.linkGeneration = s.linkGeneration ∧ s0.linkBirths = s.linkBirths := by
          rcases prepSrc with h | h
          · exact ⟨s, h, rfl, rfl, rfl⟩
          · exact h
        rw [hs0]
        cases hr' : sessionById prepared.1 dst with
        | none => exact ⟨s0, hs0, l0, g0, b0⟩
        | some recp =>
          dsimp only [rebuildPeer]
          cases first : s0.links.head? with
          | none => exact ⟨s0, hs0, l0, g0, b0⟩
          | some head =>
            dsimp only
            have hAfter : sessionById (drainLinks (bindReplica prepared.1 s0 recp head) recp.id s0.links pin (sessionLinkOrder recp)).1 src =
                (sessionById prepared.1 src).map (fun a =>
                  { (if a.id == recp.id then rebuildSession s0 recp head else a) with
                    dormantMark := (if a.id == recp.id then rebuildSession s0 recp head else a).dormantMark.filter (·.1.session != recp.id) }) := by
              unfold sessionById
              rw [drainLinks_sessions]
              change ((prepared.1.sessions.map (fun a => if a.id == recp.id then rebuildSession s0 recp head else a)).map
                (fun a => { a with dormantMark := a.dormantMark.filter (·.1.session != recp.id) })).find? (·.id == src) = _
              rw [List.map_map, List.find?_map]
              have key : (fun a => a.id == src) ∘ ((fun a => { a with dormantMark := a.dormantMark.filter (·.1.session != recp.id) }) ∘
                  fun a => if a.id == recp.id then rebuildSession s0 recp head else a) =
                  fun a => a.id == src := by
                funext a
                dsimp only [Function.comp]
                by_cases h : a.id = recp.id <;> simp [h, rebuildSession]
              rw [key]
              rfl
            rw [hs0] at hAfter
            have rId := (session_lookup hr').2
            have s0Id := (session_lookup hs0).2
            have neq : s0.id ≠ recp.id := fun e => same (s0Id.symm.trans (e.trans rId))
            simp only [Option.map_some, beq_iff_eq, neq, ite_false] at hAfter
            exact ⟨_, hAfter, l0, g0, b0⟩

theorem syncFrom_source_births {st : State} {src : Nat} {s : Session} {pin : Option Nat}
    {orphans : List Nat} (wf : OpenWF st orphans) (hs : sessionById st src = some s)
    (pinned : ∀ w, pin = some w → w ∈ orphans) :
    ∃ s', sessionById (syncFrom st src pin).1 src = some s' ∧
      s'.links = s.links ∧ s'.linkGeneration = s.linkGeneration ∧ s'.linkBirths = s.linkBirths := by
  unfold syncFrom
  rw [hs]
  have loop (ps : List Session) (acc : State × List Event) (wfA : OpenWF acc.1 orphans)
      (s0 : Session) (hs0 : sessionById acc.1 src = some s0) :
      ∃ s', sessionById (ps.foldl (fun (state, events) peer =>
        let (state, emitted) := syncOne state src peer.id pin
        (state, events ++ emitted)) acc).1 src = some s' ∧
        s'.links = s0.links ∧ s'.linkGeneration = s0.linkGeneration ∧ s'.linkBirths = s0.linkBirths := by
    induction ps generalizing acc s0 with
    | nil => exact ⟨s0, hs0, rfl, rfl, rfl⟩
    | cons p rest ih =>
      rw [List.foldl_cons]
      rcases acc with ⟨state, events⟩
      obtain ⟨s1, hs1, l1, g1, b1⟩ := syncOne_source_births wfA.registry hs0 pin (dst := p.id)
      have wf1 := syncOne_open (src := src) (dst := p.id) wfA pinned
      obtain ⟨s', hs', l2, g2, b2⟩ := ih ((syncOne state src p.id pin).1, events ++ (syncOne state src p.id pin).2) wf1 s1 hs1
      exact ⟨s', hs', l2.trans l1, g2.trans g1, b2.trans b1⟩
  exact loop _ (st, []) wf s hs

theorem lookup_filter_ne {α : Type} (xs : List (Nat × α)) (a b : Nat) (neq : a ≠ b) :
    (xs.filter (·.1 != b)).lookup a = xs.lookup a := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hkb : k = b
    · subst k
      have hab : a ≠ b := neq
      have hba : (a == b) = false := beq_false_of_ne hab
      simp [List.lookup, hba, ih]
    · have hkb' : (k != b) = true := by simp [hkb]
      simp only [List.filter_cons, hkb', ite_true, List.lookup]
      cases a == k <;> simp [ih]

theorem detachLink_spec {st : State} {s : Session} {l : Winlink}
    {pin : Option Nat} {orphans : List Nat} (wf : Live st orphans) (sync : Synchronized st)
    (mem : s ∈ st.sessions) (hl : l ∈ s.links)
    (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (detachLink st s l pin dispose)
      (fun a => Live a.1 orphans ∧ Synchronized a.1 ∧ SessionTreesRetained st.options a.1.options ∧
        (s.links.length = 1 →
          (∀ p ∈ peers st s, sessionById a.1 p.id = none) ∧
          (∀ gname, s.group = some gname → members a.1 gname = []) ∧
          (∀ p ∈ peers st s, ∀ saved : SavedTarget, saved.2.1 = p.id →
            liveTarget a.1 saved = none ∧
              ∀ inv : Invocation, withLiveTarget a.1 { inv with savedTarget := some saved } =
                { inv with savedTarget := some saved, current := {} })) ∧
        (s.links.length ≠ 1 →
          roster a.1 = roster st ∧
          (∀ p ∈ peers st s,
            sessionLinks a.1 p.id = some (s.links.filter (·.index != l.index)) ∧
            ∀ p' ∈ a.1.sessions, p'.id = p.id →
              p'.links = s.links.filter (·.index != l.index) ∧ linkAt p' l.index = none) ∧
          (∀ q ∈ st.sessions, q ∉ peers st s → sessionLinks a.1 q.id = some q.links) ∧
          (∀ p ∈ peers st s, p.id ≠ s.id →
            sessionGen a.1 p.id = some (p.linkGeneration + 1) ∧
            ∀ saved : SavedTarget, saved.2.1 = p.id → saved.2.2.1 = p.linkGeneration →
              liveTarget a.1 saved = none ∧
                ∀ inv : Invocation, withLiveTarget a.1 { inv with savedTarget := some saved } =
                  { inv with savedTarget := some saved, current := {} }) ∧
          (∀ saved : SavedTarget, saved.2.1 = s.id → saved.2.2.2 = linkBirth s l.index →
            (∀ x ∈ s.links, x.index ≠ l.index → linkBirth s x.index ≠ linkBirth s l.index) →
            liveTarget a.1 saved = none ∧
              ∀ inv : Invocation, withLiveTarget a.1 { inv with savedTarget := some saved } =
                { inv with savedTarget := some saved, current := {} })))
      DeferredOutside := by
  unfold detachLink
  by_cases only : s.links.length = 1
  · have isOne : (s.links.length == 1) = true := beq_iff_eq.mpr only
    simp only [isOne, ite_true]
    refine (destroyGroup_spec wf sync mem pinned dispose contract).mono (fun a h => ?_) (fun _ e => e)
    exact ⟨h.1, h.2.1, h.2.2.1,
      fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
      fun neq => (neq only).elim⟩
  · have notOnly : (s.links.length == 1) = false := Bool.eq_false_iff.mpr (fun h => only (beq_iff_eq.mp h))
    simp only [notOnly, Bool.false_eq_true, ite_false]
    have detached := detachedSlot_open wf mem hl only pinned
    have detRoster := detachedSlot_roster wf.1.registry mem l pin only
    have detRet := detachedSlot_retains st s l pin
    have detProps := detachedSlot_session_props wf.1.registry mem l pin only
    cases localEq : detachedSlot st s l pin with
    | mk localState emitted =>
      rw [localEq] at detached detRoster detRet detProps
      obtain ⟨s1, hs1Mem, hs1Found, id1, g1, l1, gen1, b1⟩ := detProps.1
      have openAfter := syncFrom_open (sid := s.id) detached.1 pinned
      have groupsAfter := syncFrom_groupsOK detached.1 detached.2 s.id pinned
      have syncRet := syncFrom_retains localState s.id pin
      have syncRoster := roster_syncFrom detached.1 s.id pinned
      have localSyncExcept : SynchronizedExcept localState s1.group := by
        intro a ha b hb named same neS1
        obtain ⟨a0, ha0, hfa, idA, gA, _⟩ := session_of_roster wf.1.registry detRoster ha
        obtain ⟨b0, hb0, hfb, idB, gB, _⟩ := session_of_roster wf.1.registry detRoster hb
        have aNeS : a.id ≠ s.id := by
          intro eq
          have aEq := registryId_inj Session.id detached.1.registry.sessionIds ha hs1Mem (eq.trans id1.symm)
          exact neS1 (congrArg Session.group aEq)
        have bNeS : b.id ≠ s.id := by
          intro eq
          have bEq := registryId_inj Session.id detached.1.registry.sessionIds hb hs1Mem (eq.trans id1.symm)
          exact neS1 (same.trans (congrArg Session.group bEq))
        have la := sessionLinks_of_mem detached.1.registry ha
        have lb := sessionLinks_of_mem detached.1.registry hb
        rw [(detProps.2 a.id aNeS).1] at la
        rw [(detProps.2 b.id bNeS).1] at lb
        have la0 : sessionLinks st a.id = some a0.links := by simp [sessionLinks, hfa]
        have lb0 : sessionLinks st b.id = some b0.links := by simp [sessionLinks, hfb]
        rw [la0] at la; rw [lb0] at lb
        exact (Option.some.inj la).symm.trans
          ((sync a0 ha0 b0 hb0 (gA.symm ▸ named) (gA.trans (same.trans gB.symm))).trans (Option.some.inj lb))
      have syncAfter := syncFrom_synchronizes detached.1 hs1Found pinned localSyncExcept
      have srcBirths := syncFrom_source_births detached.1 hs1Found pinned
      dsimp only at openAfter groupsAfter syncRet syncRoster syncAfter srcBirths ⊢
      cases syncEq : syncFrom localState s.id pin with
      | mk after synced =>
        rw [syncEq] at openAfter groupsAfter syncRet syncRoster syncAfter srcBirths
        dsimp only at openAfter groupsAfter syncRet syncRoster syncAfter srcBirths
        have fullRoster : roster after = roster st := syncRoster.trans detRoster
        have peerMap (p : Session) (hp : p ∈ peers st s) :
            ∃ p1 ∈ peers localState s1, p1.id = p.id ∧ p1.linkGeneration = p.linkGeneration := by
          have pInfo := (mem_peers_iff mem).mp hp
          obtain ⟨p1, hp1, _, idP, gP, _⟩ := session_of_roster detached.1.registry detRoster.symm pInfo.1
          have p1Peer : p1 ∈ peers localState s1 := (mem_peers_iff hs1Mem).mpr ⟨hp1, by
            rcases pInfo.2 with ⟨sNone, rfl⟩ | ⟨sSome, pGrp⟩
            · left
              refine ⟨g1.trans sNone, registryId_inj Session.id detached.1.registry.sessionIds hp1 hs1Mem (idP.trans id1.symm)⟩
            · right
              exact ⟨g1.symm ▸ sSome, gP.trans (pGrp.trans g1.symm)⟩⟩
          have genEq : p1.linkGeneration = p.linkGeneration := by
            by_cases eq : p.id = s.id
            · have pEq := registryId_inj Session.id wf.1.registry.sessionIds pInfo.1 mem eq
              have p1Eq := registryId_inj Session.id detached.1.registry.sessionIds hp1 hs1Mem (idP.trans (eq.trans id1.symm))
              subst pEq; subst p1Eq; exact gen1
            · have gSame := (detProps.2 p.id eq).2
              have gLocal : sessionGen localState p.id = some p1.linkGeneration := by
                obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨p1, hp1, idP⟩
                have eqx := registryId_inj Session.id detached.1.registry.sessionIds (session_lookup hx).1 hp1 ((session_lookup hx).2.trans idP.symm)
                subst x
                unfold sessionGen sessionById
                rw [hx]
                rfl
              have gOrig : sessionGen st p.id = some p.linkGeneration := by
                obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨p, pInfo.1, rfl⟩
                have eqx := registryId_inj Session.id wf.1.registry.sessionIds (session_lookup hx).1 pInfo.1 (session_lookup hx).2
                subst x
                unfold sessionGen sessionById
                rw [hx]
                rfl
              rw [gLocal, gOrig] at gSame
              exact Option.some.inj gSame
          exact ⟨p1, p1Peer, idP, genEq⟩
        refine ⟨⟨openAfter, groupsAfter⟩, syncAfter, detRet.trans syncRet, fun eq => (only eq).elim, fun _ => ?_⟩
        refine ⟨fullRoster, ?_, ?_, ?_, ?_⟩
        · intro p hp
          obtain ⟨p1, hp1, idP, _⟩ := peerMap p hp
          have linkEq : sessionLinks after p.id = some (s.links.filter (·.index != l.index)) := by
            have sl := syncFrom_sessionLinks detached.1 hs1Found pinned p.id
            rw [syncEq] at sl
            dsimp only at sl
            have anyP : (peers localState s1).any (·.id == p.id) = true :=
              List.any_eq_true.mpr ⟨p1, hp1, beq_iff_eq.mpr idP⟩
            have lp1 : sessionLinks localState p.id = some p1.links :=
              idP ▸ sessionLinks_of_mem detached.1.registry ((mem_peers_iff hs1Mem).mp hp1).1
            simpa [anyP, lp1, l1] using sl
          refine ⟨linkEq, fun p' hp' idEq => ?_⟩
          have lp' := sessionLinks_of_mem openAfter.registry hp'
          rw [idEq, linkEq] at lp'
          have pl : p'.links = s.links.filter (·.index != l.index) := Option.some.inj lp'.symm
          refine ⟨pl, ?_⟩
          apply List.find?_eq_none.mpr
          intro x hx
          rw [pl] at hx
          have neq := (List.mem_filter.mp hx).2
          simpa using neq
        · intro q hq notP
          have qNeS : q.id ≠ s.id := fun eq => by
            have qEq := registryId_inj Session.id wf.1.registry.sessionIds hq mem eq
            exact notP (qEq ▸ (mem_peers_iff mem).mpr ⟨mem, by cases s.group <;> simp⟩)
          have sl := syncFrom_sessionLinks detached.1 hs1Found pinned q.id
          rw [syncEq] at sl
          dsimp only at sl
          have notAny : (peers localState s1).any (·.id == q.id) = false := by
            apply Bool.eq_false_iff.mpr
            intro yes
            obtain ⟨p1, hp1, id1p⟩ := List.any_eq_true.mp yes
            have p1Info := (mem_peers_iff hs1Mem).mp hp1
            obtain ⟨q0, hq0, _, idQ0, gQ0, _⟩ := session_of_roster wf.1.registry detRoster p1Info.1
            have qEq := registryId_inj Session.id wf.1.registry.sessionIds hq0 hq (idQ0.trans (beq_iff_eq.mp id1p))
            subst qEq
            apply notP
            refine (mem_peers_iff mem).mpr ⟨hq, ?_⟩
            rcases p1Info.2 with ⟨s1None, rfl⟩ | ⟨s1Some, p1Grp⟩
            · exact (qNeS (id1.symm.trans (beq_iff_eq.mp id1p)).symm).elim
            · exact Or.inr ⟨g1 ▸ s1Some, gQ0.trans (p1Grp.trans g1)⟩
          rw [notAny, (detProps.2 q.id qNeS).1, sessionLinks_of_mem wf.1.registry hq] at sl
          simpa using sl
        · intro p hp pNeS
          obtain ⟨p1, hp1, idP, genP⟩ := peerMap p hp
          have gBump := syncFrom_peer_generation detached.1 hs1Found hp1 (idP.symm ▸ pNeS) pinned
          rw [syncEq, idP, genP] at gBump
          dsimp only at gBump
          refine ⟨gBump, fun saved eqSid eqGen => ?_⟩
          obtain ⟨p', hp', gen'⟩ := Option.map_eq_some_iff.mp gBump
          have dead := liveTarget_none_of_generation (eqSid ▸ hp') (by omega)
          exact ⟨dead, fun inv => withLiveTarget_fallback dead⟩
        · intro saved eqSid eqBirth uniqueBirth
          obtain ⟨s', hs', l', _, b'⟩ := srcBirths
          have dead : liveTarget after saved = none := by
            rcases saved with ⟨target, sid, gen, birth⟩
            dsimp only at eqSid eqBirth
            subst sid; subst birth
            simp only [liveTarget, hs', bind, Option.bind]
            by_cases genEq : (s'.linkGeneration != gen) = true
            · simp [genEq]
            · simp only [genEq, Bool.false_eq_true, ite_false]
              have noneFound : s'.links.find? (fun link => linkBirth s' link.index == linkBirth s l.index) = none := by
                apply List.find?_eq_none.mpr
                intro x hx
                rw [l', l1] at hx
                obtain ⟨xIn, xNe⟩ := List.mem_filter.mp hx
                have xNe' : x.index ≠ l.index := by simpa using xNe
                have birthEq : linkBirth s' x.index = linkBirth s x.index := by
                  unfold linkBirth winlinkBirth
                  rw [b', b1, lookup_filter_ne s.linkBirths x.index l.index xNe']
                rw [birthEq]
                exact fun h => uniqueBirth x xIn xNe' (beq_iff_eq.mp h)
              simp [noneFound]
          exact ⟨dead, fun inv => withLiveTarget_fallback dead⟩

theorem detachLink_outcomes {st : State} {s : Session} {l : Winlink}
    {pin : Option Nat} {orphans : List Nat} (wf : Live st orphans)
    (mem : s ∈ st.sessions) (hl : l ∈ s.links)
    (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (detachLink st s l pin dispose) (fun a => Live a.1 orphans) DeferredOutside := by
  unfold detachLink
  by_cases only : s.links.length = 1
  · simpa [only] using destroyGroup_outcomes (s := s) wf pinned dispose contract
  · have notOnly : (s.links.length == 1) = false := Bool.eq_false_iff.mpr (fun h => only (beq_iff_eq.mp h))
    simp only [notOnly, Bool.false_eq_true, ite_false]
    have detached := detachedSlot_open wf mem hl only pinned
    cases localEq : detachedSlot st s l pin with
    | mk localState emitted =>
      rw [localEq] at detached
      have openAfter := syncFrom_open (sid := s.id) detached.1 pinned
      have membership := syncFrom_groupsOK detached.1 detached.2 s.id pinned
      dsimp only at openAfter membership ⊢
      cases syncEq : syncFrom localState s.id pin with
      | mk after synced =>
        rw [syncEq] at openAfter membership
        exact ⟨openAfter, membership⟩

end Tmuxspec.Server.Groups
