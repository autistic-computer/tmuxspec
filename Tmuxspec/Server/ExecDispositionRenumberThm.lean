import Tmuxspec.Server.ExecDispositionThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open Sessions (entryName)

set_option maxHeartbeats 3000000

abbrev RenumberVisits := List (State × Nat)

private def projectedRekey (g : Given) (rekey : Bool) (visits : RenumberVisits)
    (stage : State × List Groups.Event × Option Nat) : State × RenumberVisits :=
  if rekey then
    match stage.2.2 with
    | none => (stage.1, visits)
    | some sid => (Groups.renumberGroup g stage.1 sid, visits ++ [(stage.1, sid)])
  else (stage.1, visits)

private def projectWindowRemovalVisit (g : Given) (wid : Nat) (rekey : Bool)
    (dispose : Option Groups.Dispose) (acc : State × RenumberVisits) (candidate : Session) :
    Sessions.CommandM (State × RenumberVisits) :=
  (Groups.killWindowVisit wid (acc.1, []) candidate dispose).map (projectedRekey g rekey acc.2)

def windowLinkRemovals (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (dispose : Option Groups.Dispose) : Sessions.CommandM (State × RenumberVisits) :=
  st.sessions.foldlM (projectWindowRemovalVisit g wid rekey dispose) (st, [])

def renumberVisitsBlocked (g : Given) (visits : RenumberVisits) : Bool :=
  visits.any fun (st, sid) => Groups.blockedRenumber g st sid

def FirstBlockedRekey (g : Given) (visits : RenumberVisits) (index : Nat)
    (state : State) (sid : Nat) : Prop :=
  ∃ h : index < visits.length,
    visits[index] = (state, sid) ∧ Groups.blockedRenumber g state sid = true ∧
    ∀ earlier (before : earlier < index),
      let visit := visits[earlier]'(Nat.lt_trans before h)
      Groups.blockedRenumber g visit.1 visit.2 = false

theorem renumberVisitsBlocked_first_iff (g : Given) (visits : RenumberVisits) :
    renumberVisitsBlocked g visits = true ↔ ∃ index state sid, FirstBlockedRekey g visits index state sid := by
  let blocked : State × Nat → Bool := fun visit => Groups.blockedRenumber g visit.1 visit.2
  change visits.any blocked = true ↔ _
  rw [← List.findIdx?_isSome, Option.isSome_iff_exists]
  constructor
  · rintro ⟨index, found⟩
    obtain ⟨bound, hit, clear⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    exact ⟨index, visits[index].1, visits[index].2, bound, (Prod.eta _).symm, hit,
      fun earlier before => Bool.eq_false_iff.mpr (clear earlier before)⟩
  · rintro ⟨index, state, sid, bound, visit, hit, clear⟩
    refine ⟨index, List.findIdx?_eq_some_iff_getElem.mpr ⟨bound, ?_, ?_⟩⟩
    · change blocked visits[index] = true
      rw [visit]
      exact hit
    · intro earlier before
      exact Bool.eq_false_iff.mp (clear earlier before)

private def isRenumberMarker : Groups.Event → Bool
  | .hook name => bytes Groups.renumberFailure == bytes name
  | _ => false

def renumberMarker (events : List Groups.Event) : Bool := events.any isRenumberMarker

private theorem isRenumberMarker_name (event : Groups.Event) :
    (bytes Groups.renumberFailure == bytes event.name) = isRenumberMarker event := by
  cases event <;> try rfl
  case membership added _ _ _ => cases added <;> simp only [Groups.Event.name, isRenumberMarker] <;> decide +kernel
  case renamed session _ _ _ => cases session <;> simp only [Groups.Event.name, isRenumberMarker] <;> decide +kernel
  all_goals simp only [Groups.Event.name, isRenumberMarker] <;> decide +kernel

private theorem renumberMarker_name (events : List Groups.Event) :
    (events.map (bytes ∘ Groups.Event.name)).contains (bytes Groups.renumberFailure) = renumberMarker events := by
  simp only [renumberMarker, List.contains_eq_any_beq, List.any_map, Function.comp_def, isRenumberMarker_name]

private theorem renumberMarker_append (first rest : List Groups.Event) :
    renumberMarker (first ++ rest) = (renumberMarker first || renumberMarker rest) := List.any_append

private theorem renumberMarker_single : renumberMarker [.hook Groups.renumberFailure] = true := by
  decide +kernel

private theorem noMarker_drain (st : State) (sid : Nat) (kept : List Winlink) (pin : Option Nat) (links : List Winlink) :
    renumberMarker (Groups.drainLinks st sid kept pin links).2 = false := by
  induction links generalizing st with
  | nil => rfl
  | cons link rest ih =>
    rw [Groups.drainLinks]
    dsimp only
    rw [renumberMarker_append, renumberMarker_append, ih]
    split <;> split <;> split <;> rfl

private theorem noMarker_destroyMember (st : State) (s : Session) (pin : Option Nat) :
    renumberMarker (Groups.destroyMember st s pin).2 = false := by
  unfold Groups.destroyMember
  dsimp only
  rw [renumberMarker_append, renumberMarker_append, noMarker_drain]
  cases s.group <;> rfl

private theorem noMarker_selectSlot (st : State) (s : Session) (slot : Nat) :
    renumberMarker (Groups.selectSlot st s slot).2 = false := by
  unfold Groups.selectSlot
  split
  · split
    · rfl
    · cases Sessions.select st s slot with | mk next more => cases more; rfl
  · rfl

private theorem noMarker_syncOne (st : State) (src dst : Nat) (pin : Option Nat) :
    renumberMarker (Groups.syncOne st src dst pin).2 = false := by
  unfold Groups.syncOne
  split
  · rfl
  · split
    · rename_i source recipient _ _
      split
      · rfl
      · dsimp only
        have prepared : renumberMarker ((Groups.chooseOldCurrent source recipient).elim
            (st, []) (Groups.selectSlot st recipient)).2 = false := by
          cases Groups.chooseOldCurrent source recipient with
          | none => rfl
          | some i => exact noMarker_selectSlot st recipient i
        split
        · rw [renumberMarker_append, prepared, Bool.false_or]
          unfold Groups.rebuildPeer
          split
          · rfl
          · rw [renumberMarker_append, noMarker_drain, Bool.or_false]
            simp only [renumberMarker, List.any_map]
            apply List.any_eq_false.mpr
            intro l _
            change ¬ false = true
            decide
        · exact prepared
    · rfl

private theorem noMarker_syncFrom (st : State) (sid : Nat) (pin : Option Nat) :
    renumberMarker (Groups.syncFrom st sid pin).2 = false := by
  have loop (xs : List Session) (acc : State × List Groups.Event)
      (clean : renumberMarker acc.2 = false) :
      renumberMarker (xs.foldl (fun (state, events) peer =>
        let (state, emitted) := Groups.syncOne state sid peer.id pin
        (state, events ++ emitted)) acc).2 = false := by
    induction xs generalizing acc with
    | nil => exact clean
    | cons s rest ih =>
      rw [List.foldl_cons]
      apply ih
      dsimp only
      rw [renumberMarker_append, clean, noMarker_syncOne]
      rfl
  unfold Groups.syncFrom
  split
  · rfl
  · exact loop _ _ rfl

private theorem noMarker_detachedSlot (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    renumberMarker (Groups.detachedSlot st s l pin).2 = false := by
  unfold Groups.detachedSlot
  dsimp only
  generalize (if (Sessions.detach st s l pin).2.contains "session-window-changed" then
      (sessionById (Sessions.detach st s l pin).1 s.id).bind (fun live => linkAt live live.current)
    else none) = selected
  generalize ((Sessions.detach st s l pin).2.contains "window-closed") = closed
  cases selected <;> cases closed <;> simp [renumberMarker, isRenumberMarker]

private theorem renumberMarker_false_iff (events : List Groups.Event) :
    renumberMarker events = false ↔ ∀ e ∈ events, isRenumberMarker e = false := by
  simp [renumberMarker, List.any_eq_false]

private theorem markerSteps (g : Given) (pin : Option Nat) :
    Events.VisitSteps (Events.groupsSweep g pin) (fun _ => True) (fun e => isRenumberMarker e = false) where
  dispose st sid c n a e := Events.sessionDisposer_moved g st sid c n a e
  clear _ _ _ := trivial
  move _ _ _ _ _ _ _ := trivial
  detach _ _ _ _ _ := trivial
  exit _ _ _ _ _ := trivial
  recount _ _ := trivial
  close st s _ _ _ := by
    refine ⟨trivial, Events.all_append ((renumberMarker_false_iff _).mp (noMarker_destroyMember st s pin)) ?_⟩
    intro e mem
    split at mem
    · simp only [List.mem_singleton] at mem
      subst mem
      decide +kernel
    · simp at mem
  moved _ _ _ e mem := by
    simp only [Events.groupsSweep, List.mem_singleton] at mem
    subst mem
    decide +kernel
  marker e mem := by
    simp only [Events.groupsSweep, List.mem_singleton] at mem
    subst mem
    decide +kernel

private theorem noMarker_windowSessionDispose (g : Given) (deferExit : Bool) (st : State) (sid : Nat)
    (pin : Option Nat) : renumberMarker (windowSessionDispose g deferExit st sid pin).2 = false := by
  have visited := (Events.visitSession_holds (markerSteps g pin) st sid trivial).2
  have swept : renumberMarker (Events.windowDispositionSwept g deferExit st sid pin).2 = false := by
    unfold Events.windowDispositionSwept
    rcases out : Events.visitSession (Events.groupsSweep g pin) st sid with ⟨after, events⟩
    rw [out] at visited
    dsimp only at visited ⊢
    rw [renumberMarker_false_iff]
    refine Events.all_append visited ?_
    split
    · intro e mem
      simp only [List.mem_singleton] at mem
      subst mem
      decide +kernel
    · simp
  unfold windowSessionDispose
  rcases out : Events.windowDispositionSwept g deferExit st sid pin with ⟨next, events⟩
  rw [out] at swept
  dsimp only at swept ⊢
  rw [renumberMarker_append, swept, Bool.false_or]
  split
  · decide +kernel
  · rfl

private theorem noMarker_detachLink (g : Given) (deferExit : Bool) (st : State) (s : Session)
    (l : Winlink) (pin : Option Nat) :
    Sessions.Outcomes (Groups.detachLink st s l pin (some (windowSessionDispose g deferExit)))
      (fun out => renumberMarker out.2 = false) (fun _ => False) := by
  unfold Groups.detachLink
  split
  · unfold Groups.destroyGroup
    have one (state : State) (victim : Session) :
        Sessions.Outcomes (Groups.destroyCandidate pin state victim.id (some (windowSessionDispose g deferExit)))
          (fun out => renumberMarker out.2 = false) (fun _ => False) := by
      unfold Groups.destroyCandidate
      split
      · rename_i found _
        let stage := windowSessionDispose g deferExit state found.id pin
        have clean : renumberMarker stage.2 = false :=
          noMarker_windowSessionDispose g deferExit state found.id pin
        change renumberMarker (Groups.completeDisposition stage.1 stage.2 victim.id pin).2 = false
        unfold Groups.completeDisposition
        split
        · exact clean
        · simp only [renumberMarker_append, clean, noMarker_destroyMember, Bool.false_or]
      · rfl
    have loop (rows : List Session) (acc : State × List Groups.Event) (clean : renumberMarker acc.2 = false) :
        Sessions.Outcomes (rows.foldlM (fun (state, events) victim => do
          let (next, emitted) ← Groups.destroyCandidate pin state victim.id (some (windowSessionDispose g deferExit))
          return (next, events ++ emitted)) acc) (fun out => renumberMarker out.2 = false) (fun _ => False) := by
      induction rows generalizing acc with
      | nil => exact clean
      | cons v vs ih =>
        rw [List.foldlM_cons]
        exact ((one acc.1 v).map (Q := fun out : State × List Groups.Event => renumberMarker out.2 = false)
          fun out clear => by
            change renumberMarker (acc.2 ++ out.2) = false
            rw [renumberMarker_append, clean, clear]; rfl).bind fun out clear => ih out clear
    exact loop _ _ rfl
  · change renumberMarker ((Groups.detachedSlot st s l pin).2 ++
      (Groups.syncFrom (Groups.detachedSlot st s l pin).1 s.id pin).2) = false
    rw [renumberMarker_append, noMarker_detachedSlot, noMarker_syncFrom]
    rfl

private theorem noMarker_killHosted (g : Given) (deferExit : Bool) (wid sid : Nat)
    (pin : Option Nat) (fuel : Nat) (st : State) :
    Sessions.Outcomes (Groups.killHosted wid sid pin (some (windowSessionDispose g deferExit)) fuel st)
      (fun out => renumberMarker out.2 = false) (fun _ => False) := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    rw [Groups.killHosted]
    split
    · rename_i s _
      split
      · rename_i l _
        exact (noMarker_detachLink g deferExit st s l pin).bind fun out clean =>
          (ih out.1).map fun next clear => by
            change renumberMarker (out.2 ++ next.2) = false
            rw [renumberMarker_append, clean, clear]; rfl
      · rfl
    · rfl

private theorem killWindowVisit_history (wid : Nat) (st : State) (events : List Groups.Event)
    (candidate : Session) (dispose : Option Groups.Dispose) :
    Groups.killWindowVisit wid (st, events) candidate dispose =
      (Groups.killWindowVisit wid (st, []) candidate dispose).map
        (fun out => (out.1, events ++ out.2.1, out.2.2)) := by
  unfold Groups.killWindowVisit
  dsimp only
  split
  · rename_i s _
    split
    · simp [Except.map, pure, Except.pure]
    · cases Groups.killHosted wid s.id (some wid) dispose s.links.length st <;>
        simp [Except.map, bind, Except.bind, pure, Except.pure]
  · simp [Except.map, pure, Except.pure]

private theorem noMarker_killWindowVisit (g : Given) (deferExit : Bool) (wid : Nat) (st : State)
    (candidate : Session) :
    Sessions.Outcomes (Groups.killWindowVisit wid (st, []) candidate (some (windowSessionDispose g deferExit)))
      (fun out => renumberMarker out.2.1 = false) (fun _ => False) := by
  unfold Groups.killWindowVisit
  dsimp only
  split
  · rename_i s _
    split
    · rfl
    · exact (noMarker_killHosted g deferExit wid s.id (some wid) s.links.length st).map fun _ h => h
  · rfl

private theorem rekeyProjection_agrees (g : Given) (rekey : Bool) (st : State)
    (prior removed : List Groups.Event) (trigger : Option Nat) (visits : RenumberVisits)
    (clean : renumberMarker removed = false) (matched : renumberMarker prior = renumberVisitsBlocked g visits) :
    let expected := projectedRekey g rekey visits (st, removed, trigger)
    let actual := Groups.rekeyVisited g rekey (st, prior ++ removed, trigger)
    actual.1 = expected.1 ∧ renumberMarker actual.2 = renumberVisitsBlocked g expected.2 := by
  have marker : renumberMarker (prior ++ removed) = renumberVisitsBlocked g visits := by
    rw [renumberMarker_append, matched, clean, Bool.or_false]
  cases rekey with
  | false => simp [Groups.rekeyVisited, projectedRekey, marker]
  | true =>
    cases trigger with
    | none => simp [Groups.rekeyVisited, projectedRekey, marker]
    | some sid =>
      simp only [Groups.rekeyVisited, projectedRekey, Option.elim_some, Option.any_some, Bool.true_and, ite_true]
      refine ⟨trivial, ?_⟩
      rw [renumberMarker_append, marker]
      simp only [renumberVisitsBlocked, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      cases Groups.blockedRenumber g st sid <;> simp only [Bool.false_eq_true, ite_true, ite_false,
        renumberMarker_single, show renumberMarker [] = false from rfl]

theorem windowLinkRemovals_spec (g : Given) (st : State) (wid : Nat) (rekey deferExit : Bool) :
    match windowLinkRemovals g st wid rekey (some (windowSessionDispose g deferExit)),
        Groups.killWindowId g st wid rekey (some (windowSessionDispose g deferExit)) with
    | .ok (projected, visits), .ok (after, events) =>
      after = (Sessions.releaseWindow projected wid).1 ∧ renumberMarker events = renumberVisitsBlocked g visits
    | _, _ => False := by
  let dispose := some (windowSessionDispose g deferExit)
  let run : State × List Groups.Event → Session → Sessions.CommandM (State × List Groups.Event) :=
    fun acc s => (Groups.killWindowVisit wid acc s dispose).map (Groups.rekeyVisited g rekey)
  have loop (rows : List Session) (state : State) (events : List Groups.Event) (visits : RenumberVisits)
      (same : renumberMarker events = renumberVisitsBlocked g visits) :
      match rows.foldlM (projectWindowRemovalVisit g wid rekey dispose) (state, visits),
          rows.foldlM run (state, events) with
      | .ok (projected, visits), .ok (after, events) =>
        after = projected ∧ renumberMarker events = renumberVisitsBlocked g visits
      | _, _ => False := by
    induction rows generalizing state events visits with
    | nil => exact ⟨rfl, same⟩
    | cons s rest ih =>
      have clean := noMarker_killWindowVisit g deferExit wid state s
      change Sessions.Outcomes (Groups.killWindowVisit wid (state, []) s dispose) _ _ at clean
      cases stage : Groups.killWindowVisit wid (state, []) s dispose with
      | error e => rw [stage] at clean; exact False.elim clean
      | ok triple =>
        rw [stage] at clean
        obtain ⟨next, emitted, trigger⟩ := triple
        let a := projectedRekey g rekey visits (next, emitted, trigger)
        let b := Groups.rekeyVisited g rekey (next, events ++ emitted, trigger)
        have hp : projectWindowRemovalVisit g wid rekey dispose (state, visits) s = .ok a := by
          unfold projectWindowRemovalVisit
          dsimp only
          rw [stage]
          rfl
        have hr : run (state, events) s = .ok b := by
          unfold run
          rw [killWindowVisit_history, stage]
          rfl
        have eq := rekeyProjection_agrees g rekey next events emitted trigger visits clean same
        simp only [List.foldlM_cons, hp, hr, bind, Except.bind]
        change (match rest.foldlM (projectWindowRemovalVisit g wid rekey dispose) a,
          rest.foldlM run b with
          | .ok (projected, visits), .ok (after, events) => after = projected ∧
              renumberMarker events = renumberVisitsBlocked g visits
          | _, _ => False)
        have later := ih a.1 b.2 a.2 eq.2
        have ar : (a.1, a.2) = a := Prod.eta _
        have br : (a.1, b.2) = b := by rw [← eq.1]
        rw [ar, br] at later
        exact later
  have exactFold := loop st.sessions st [] [] rfl
  unfold windowLinkRemovals Groups.killWindowId
  cases projected : st.sessions.foldlM (projectWindowRemovalVisit g wid rekey dispose) (st, []) with
  | error e => simp [projected] at exactFold
  | ok projection =>
    obtain ⟨state, visits⟩ := projection
    cases ran : st.sessions.foldlM run (st, []) with
    | error e => simp [projected, ran] at exactFold
    | ok traversal =>
      obtain ⟨after, events⟩ := traversal
      simp only [projected, ran] at exactFold
      simp only [bind, Except.bind, pure, Except.pure]
      refine ⟨congrArg (fun s => (Sessions.releaseWindow s wid).1) exactFold.1, ?_⟩
      rw [renumberMarker_append, exactFold.2]
      split <;> simp [renumberMarker, isRenumberMarker]

theorem renumberVisitsBlocked_iff {g : Given} {visits : RenumberVisits}
    (enabled : g.guardGroupRenumber = true) : renumberVisitsBlocked g visits = true ↔
    ∃ visit ∈ visits, ∃ s, sessionById visit.1 visit.2 = some s ∧
      Sessions.optionNumber g visit.1 (.session visit.2) "renumber-windows" ≠ 0 ∧
      ∃ p ∈ Groups.peers visit.1 s, Sessions.renumberCollision g visit.1 p = true ∨
        Sessions.baseIndex g visit.1 p ≠ Sessions.baseIndex g visit.1 s := by
  unfold renumberVisitsBlocked
  rw [List.any_eq_true]
  constructor
  · rintro ⟨visit, mem, blocked⟩
    exact ⟨visit, mem, dispositionInputGuard_renumber blocked⟩
  · rintro ⟨visit, mem, s, found, on, peer, belongs, conflict⟩
    refine ⟨visit, mem, ?_⟩
    have bad : Groups.renumberConflict g visit.1 s = true := by
      apply List.any_eq_true.mpr
      refine ⟨peer, belongs, Bool.or_eq_true_iff.mpr ?_⟩
      simpa using conflict
    simp [Groups.blockedRenumber, enabled, found, on, bad]

private theorem windowLinkRemovals_withoutRekey (g : Given) (st : State) (wid : Nat)
    (dispose : Option Groups.Dispose) :
    Sessions.Outcomes (windowLinkRemovals g st wid false dispose) (fun plan => plan.2 = []) (fun _ => True) := by
  unfold windowLinkRemovals
  generalize st.sessions = rows
  induction rows generalizing st with
  | nil => rfl
  | cons s rest ih =>
    rw [List.foldlM_cons]
    cases ran : Groups.killWindowVisit wid (st, []) s dispose with
    | error e =>
      simp only [projectWindowRemovalVisit, ran, Except.map, bind, Except.bind]
      exact trivial
    | ok plan =>
      obtain ⟨next, events, trigger⟩ := plan
      simpa only [projectWindowRemovalVisit, ran, Except.map, bind, Except.bind, projectedRekey,
        Bool.false_eq_true, ite_false] using ih next

private theorem noMarker_killWindowId (g : Given) (deferExit : Bool) (st : State) (wid : Nat) :
    Sessions.Outcomes (Groups.killWindowId g st wid false (some (windowSessionDispose g deferExit)))
      (fun out => renumberMarker out.2 = false) (fun _ => True) := by
  let dispose := some (windowSessionDispose g deferExit)
  have spec := windowLinkRemovals_spec g st wid false deferExit
  have empty := windowLinkRemovals_withoutRekey g st wid dispose
  change (match windowLinkRemovals g st wid false dispose, Groups.killWindowId g st wid false dispose with
    | .ok (projected, visits), .ok (after, events) =>
      after = (Sessions.releaseWindow projected wid).1 ∧ renumberMarker events = renumberVisitsBlocked g visits
    | _, _ => False) at spec
  cases projected : windowLinkRemovals g st wid false dispose with
  | error e => simp [projected] at spec
  | ok projection =>
    obtain ⟨next, visits⟩ := projection
    rw [projected] at empty
    cases ran : Groups.killWindowId g st wid false dispose with
    | error e => exact trivial
    | ok out =>
      obtain ⟨after, events⟩ := out
      simp only [projected, ran] at spec
      change visits = [] at empty
      exact spec.2.trans (by rw [empty]; rfl)

private theorem noMarker_killGroupedOthers (g : Given) (deferExit : Bool) (inv : Invocation)
    (cmd : Parse.Cmd) (sid wid fuel : Nat) (st : State) (events : List Groups.Event)
    (clean : renumberMarker events = false) :
    Sessions.Outcomes (Sessions.killGroupedOthers g inv cmd sid wid (some (windowSessionDispose g deferExit))
      fuel st events) (fun out => renumberMarker out.2 = false) (fun _ => True) := by
  induction fuel generalizing st events with
  | zero => exact clean
  | succ fuel ih =>
    rw [Sessions.killGroupedOthers]
    split
    · rename_i s _
      cases filtered : ((s.links.filter (·.window != wid)).findSomeM? (fun link => do
          let matching ← Sessions.matchesFilter g st { inv with client := none }
            (Sessions.windowScope st s link) (Sessions.flag cmd 'f')
          return if matching then some link else none) : Sessions.CommandM (Option Winlink)) with
      | error e => simp only [filtered, bind, Except.bind]; exact trivial
      | ok target =>
        simp only [filtered, bind, Except.bind]
        cases target with
        | none => exact clean
        | some link =>
          exact (noMarker_killWindowId g deferExit st link.window).bind fun out next =>
            ih out.1 (events ++ out.2) (by rw [renumberMarker_append, clean, next]; rfl)
    · exact clean

private theorem noMarker_killProtectedAliases (g : Given) (deferExit : Bool) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (sid wid : Nat) (events : List Groups.Event) (clean : renumberMarker events = false) :
    Sessions.Outcomes (Sessions.killProtectedAliases g st inv cmd sid wid events (some (windowSessionDispose g deferExit)))
      (fun out => renumberMarker out.2 = false) (fun _ => True) := by
  unfold Sessions.killProtectedAliases
  split
  · rename_i s _
    let links := s.links.filter (·.window == wid)
    cases checked : links.mapM (fun l => Sessions.matchesFilter g st { inv with client := none }
        (Sessions.windowScope st s l) (Sessions.flag cmd 'f')) with
    | error e =>
      simp only [links, checked, bind, Except.bind]
      exact trivial
    | ok matching =>
      simp only [links, checked, bind, Except.bind]
      split
      · exact (noMarker_killWindowId g deferExit st wid).map fun out next => by
          change renumberMarker (events ++ out.2) = false
          rw [renumberMarker_append, clean, next]; rfl
      · exact clean
  · exact clean

def removedWindowState (g : Given) (deferExit : Bool) (st : State) (wid : Nat) : State :=
  (Sessions.releaseWindow (windowRemovalVisits g deferExit wid false (st.sessions.map Session.id) st).1 wid).1

theorem removedWindowState_eq (g : Given) (deferExit : Bool) (st : State) (wid : Nat) :
    (Groups.killWindowId g st wid false (some (windowSessionDispose g deferExit))).map Prod.fst =
      .ok (removedWindowState g deferExit st wid) := by
  have exactState := killWindowId_disposition g deferExit st wid false
  cases killed : Groups.killWindowId g st wid false (some (windowSessionDispose g deferExit)) with
  | error reason => simp [killed, Sessions.Outcomes] at exactState
  | ok result =>
    rw [killed] at exactState
    exact congrArg Except.ok exactState.1

def bulkOtherRemovals (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (deferExit : Bool) : Nat → State → Sessions.CommandM State
  | 0, st => .ok st
  | fuel + 1, st => do
    let some owner := sessionById st sid | return st
    let first ← (owner.links.filter (·.window != wid)).findSomeM? fun link => do
      let passes ← Sessions.matchesFilter g st { inv with client := none }
        (Sessions.windowScope st owner link) (Sessions.flag cmd 'f')
      return if passes then some link else none
    let some link := first | return st
    bulkOtherRemovals g inv cmd sid wid deferExit fuel (removedWindowState g deferExit st link.window)

def bulkProtectedRemoval (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (sid wid : Nat)
    (deferExit : Bool) (st : State) : Sessions.CommandM State := do
  let some owner := sessionById st sid | return st
  let aliases := owner.links.filter (·.window == wid)
  let selected ← aliases.mapM fun link =>
    Sessions.matchesFilter g st { inv with client := none }
      (Sessions.windowScope st owner link) (Sessions.flag cmd 'f')
  return if aliases.length > 1 && selected.contains true then removedWindowState g deferExit st wid else st

def bulkWindowLinkRemovals (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat) (deferExit : Bool) : Sessions.CommandM State := do
  let after ← bulkOtherRemovals g inv cmd s.id wid deferExit s.links.length st
  bulkProtectedRemoval g inv cmd s.id wid deferExit after

theorem bulkWindowLinkRemovals_eq (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (s : Session) (wid : Nat) (deferExit : Bool) :
    (Sessions.killGroupedAllPlan g st inv cmd s wid (some (windowSessionDispose g deferExit))).map Prod.fst =
      bulkWindowLinkRemovals g st inv cmd s wid deferExit := by
  let dispose := some (windowSessionDispose g deferExit)
  have other (fuel : Nat) (state : State) (events : List Groups.Event) :
      (Sessions.killGroupedOthers g inv cmd s.id wid dispose fuel state events).map Prod.fst =
        bulkOtherRemovals g inv cmd s.id wid deferExit fuel state := by
    induction fuel generalizing state events with
    | zero => rfl
    | succ fuel ih =>
      simp only [Sessions.killGroupedOthers, bulkOtherRemovals]
      cases found : sessionById state s.id with
      | none => rfl
      | some owner =>
        let first := (owner.links.filter (·.window != wid)).findSomeM? fun link => do
          let passes ← Sessions.matchesFilter g state { inv with client := none }
            (Sessions.windowScope state owner link) (Sessions.flag cmd 'f')
          return if passes then some link else none
        change Except.map Prod.fst (first >>= fun selection => match selection with
          | some link => Groups.killWindowId g state link.window false dispose >>= fun out =>
              Sessions.killGroupedOthers g inv cmd s.id wid dispose fuel out.1 (events ++ out.2)
          | _ => .ok (state, events)) =
          (first >>= fun selection => match selection with
            | some link => bulkOtherRemovals g inv cmd s.id wid deferExit fuel
                (removedWindowState g deferExit state link.window)
            | _ => .ok state)
        cases matched : first with
        | error reason => rfl
        | ok selection =>
          cases selection with
          | none => rfl
          | some link =>
            have ends := removedWindowState_eq g deferExit state link.window
            cases killed : Groups.killWindowId g state link.window false dispose with
            | error reason =>
              change (Groups.killWindowId g state link.window false dispose).map Prod.fst = _ at ends
              simp [killed, Except.map] at ends
            | ok result =>
              obtain ⟨next, emitted⟩ := result
              change (Groups.killWindowId g state link.window false dispose).map Prod.fst = _ at ends
              simp only [killed, Except.map, Except.ok.injEq] at ends
              simp only [Bind.bind, Except.bind, killed]
              simpa only [ends] using ih next (events ++ emitted)
  have retained (state : State) (events : List Groups.Event) :
      (Sessions.killProtectedAliases g state inv cmd s.id wid events dispose).map Prod.fst =
        bulkProtectedRemoval g inv cmd s.id wid deferExit state := by
    simp only [Sessions.killProtectedAliases, bulkProtectedRemoval]
    cases found : sessionById state s.id with
    | none => rfl
    | some owner =>
      let aliases := owner.links.filter (·.window == wid)
      let flags := aliases.mapM fun link => Sessions.matchesFilter g state { inv with client := none }
        (Sessions.windowScope state owner link) (Sessions.flag cmd 'f')
      change Except.map Prod.fst (flags >>= fun values =>
        if aliases.length > 1 && values.contains true then
          Groups.killWindowId g state wid false dispose >>= fun out => .ok (out.1, events ++ out.2)
        else .ok (state, events)) =
        (flags >>= fun values =>
          .ok (if aliases.length > 1 && values.contains true then removedWindowState g deferExit state wid else state))
      cases matching : flags with
      | error reason => rfl
      | ok values =>
        simp only [Bind.bind, Except.bind]
        by_cases selected : (decide (aliases.length > 1) && values.contains true) = true
        · simp only [selected, ite_true]
          have ends := removedWindowState_eq g deferExit state wid
          change (Groups.killWindowId g state wid false dispose).map Prod.fst = _ at ends
          cases killed : Groups.killWindowId g state wid false dispose with
          | error reason => simp [killed, Except.map] at ends
          | ok result =>
            simpa [killed, Except.map, Bind.bind, Except.bind, pure, Except.pure] using ends
        · simp only [selected, ite_false]
          rfl
  unfold Sessions.killGroupedAllPlan bulkWindowLinkRemovals
  change (Sessions.killGroupedOthers g inv cmd s.id wid dispose s.links.length st [] >>= _).map Prod.fst = _
  have start := other s.links.length st []
  rw [← start]
  cases ran : Sessions.killGroupedOthers g inv cmd s.id wid dispose s.links.length st [] with
  | error reason => rfl
  | ok result => exact retained result.1 result.2

theorem bulkWindowLinkRemovals_spec (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat) (deferExit : Bool) :
    ((Sessions.killGroupedAll g st inv cmd s wid (dispose := some (windowSessionDispose g deferExit))).toOption.any
      (fun step => step.events.contains (bytes Groups.renumberFailure))) =
      (s.links.length != 1 && (bulkWindowLinkRemovals g st inv cmd s wid deferExit).toOption.any
        (fun projected => projected.sessions.any (fun visit => Groups.blockedRenumber g projected visit.id))) := by
  have planClean : Sessions.Outcomes
      (Sessions.killGroupedAllPlan g st inv cmd s wid (some (windowSessionDispose g deferExit)))
      (fun out => renumberMarker out.2 = false) (fun _ => True) := by
    unfold Sessions.killGroupedAllPlan
    exact (noMarker_killGroupedOthers g deferExit inv cmd s.id wid s.links.length st [] rfl).bind
      fun out clean => noMarker_killProtectedAliases g deferExit out.1 inv cmd s.id wid out.2 clean
  rw [← bulkWindowLinkRemovals_eq]
  unfold Sessions.killGroupedAll
  by_cases one : s.links.length = 1
  · simp [one, Sessions.ok, pure, Except.pure, Except.toOption]
  · simp only [beq_iff_eq, one, ite_false]
    cases plan : Sessions.killGroupedAllPlan g st inv cmd s wid (some (windowSessionDispose g deferExit)) with
    | error e => simp [plan, Except.map, bind, Except.bind, Except.toOption]
    | ok out =>
      obtain ⟨projected, emitted⟩ := out
      rw [plan] at planClean
      simp only [plan, Except.map, bind, Except.bind, pure, Except.pure, Except.toOption, Option.any_some,
        Sessions.groupStep, Sessions.groupEventName, renumberMarker_name]
      rw [renumberMarker_append, planClean]
      cases projected.sessions.any (fun s => Groups.blockedRenumber g projected s.id) <;>
        simp [one, renumberMarker_single, show renumberMarker [] = false from rfl]


private theorem recalculateSizes_renumberMarker (g : Given) (step : Step) :
    (Sessions.recalculateSizes g step).status = step.status ∧
    (Sessions.recalculateSizes g step).events.contains (bytes Groups.renumberFailure) =
      step.events.contains (bytes Groups.renumberFailure) := by
  have loop (ids : List Nat) (raw : Step) :
      (ids.foldl (Sessions.recalculateWindow g) raw).status = raw.status ∧
      (ids.foldl (Sessions.recalculateWindow g) raw).events.contains (bytes Groups.renumberFailure) =
        raw.events.contains (bytes Groups.renumberFailure) := by
    induction ids generalizing raw with
    | nil => exact ⟨rfl, rfl⟩
    | cons id rest ih =>
      have next := ih (Sessions.recalculateWindow g raw id)
      rw [List.foldl_cons]
      refine ⟨next.1.trans (Sessions.recalculateWindow_status ..), next.2.trans ?_⟩
      unfold Sessions.recalculateWindow
      split
      · rfl
      · split
        · rfl
        · dsimp only
          split
          · rfl
          · simp only [List.contains_append]
            rw [show ([bytes "window-layout-changed", bytes "window-resized"]).contains
              (bytes Groups.renumberFailure) = false by decide +kernel, Bool.or_false]
  unfold Sessions.recalculateSizes
  split
  · exact loop _ _
  · exact ⟨rfl, rfl⟩

private theorem executeCommand_disposition_result {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step}
    (name : windowDispositionCommand (entryName cmd) = true)
    (ran : windowDispositionStep params full inv cmd = some step) :
    executeCommand params full inv cmd = publishDisposition full step := by
  let n := entryName cmd
  have routed : Maintenance.handled n = false ∧ (n == bytes "new-session") = false ∧
    (n == bytes "display-message") = false ∧ (match coverageFor n with
      | some .modelled | some (.partly _) =>
        !(isOptions n || isEnvironment n || isBuffer n || isClientCommand n || isKeys n)
      | _ => false) = true := by
    change windowDispositionCommand n = true at name
    simp only [windowDispositionCommand, List.map_cons, List.map_nil, List.contains_iff_mem,
      List.mem_cons, List.not_mem_nil, or_false] at name
    rcases name with eq | eq | eq | eq | eq | eq | eq <;> rw [eq] <;> decide +kernel
  obtain ⟨notMaintenance, notNew, notDisplay, route⟩ := routed
  unfold executeCommand
  dsimp only
  cases coverage : coverageFor n with
  | none => simp [coverage] at route
  | some row =>
    cases row with
    | outside reason => simp [coverage] at route
    | modelled | partly reason =>
      have off : (isOptions n || isEnvironment n || isBuffer n || isClientCommand n || isKeys n) = false := by
        cases tags : (isOptions n || isEnvironment n || isBuffer n || isClientCommand n || isKeys n)
        · rfl
        · simp [coverage, tags] at route
      simp only [Bool.or_eq_false_iff] at off
      obtain ⟨⟨⟨⟨options, environment⟩, buffer⟩, client⟩, keys⟩ := off
      simp only [routesToClients, show Maintenance.handled (entryName cmd) = false from notMaintenance,
        show (entryName cmd == bytes "display-message") = false from notDisplay,
        show isOptions (entryName cmd) = false from options,
        show isEnvironment (entryName cmd) = false from environment,
        show isBuffer (entryName cmd) = false from buffer,
        show isClientCommand (entryName cmd) = false from client,
        show (entryName cmd == bytes "new-session") = false from notNew,
        show isKeys (entryName cmd) = false from keys, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ite_false, ran]

private theorem disposition_ok_renumber_iff (full : Full) (raw : Step) (ok : raw.status = .ok) :
    validate (publishDisposition full
      (let renumber := raw.events.contains (bytes Groups.renumberFailure)
       let reentry := raw.events.contains (bytes Groups.reentrySweepFailure)
       let saved := raw.events.contains (bytes Groups.savedNextFailure)
       if renumber || reentry || saved || raw.events.contains (bytes Clients.walkSkipFailure) then
         Sessions.outside full.state (if renumber then Groups.renumberFailure
           else if reentry then Groups.reentrySweepFailure
           else if saved then Groups.savedNextFailure else Clients.walkSkipFailure)
       else raw)) = .outside (bytes Groups.renumberFailure) ↔
      raw.events.contains (bytes Groups.renumberFailure) = true := by
  have different : invariantReason ≠ bytes Groups.renumberFailure := by decide +kernel
  cases marker : raw.events.contains (bytes Groups.renumberFailure)
  · cases sweep : raw.events.contains (bytes Groups.reentrySweepFailure)
    · cases saved : raw.events.contains (bytes Groups.savedNextFailure)
      · cases walk : raw.events.contains (bytes Clients.walkSkipFailure)
        · simp only [Bool.false_or, Bool.false_eq_true, ite_false, iff_false]
          unfold publishDisposition
          rw [ok]
          simp only [ite_true]
          have ordinary (result : Result) : validate (.step result) ≠ .outside (bytes Groups.renumberFailure) := by
            simp only [validate]
            split <;> simp
          split
          · exact ordinary _
          · intro eq
            cases eq
        · simp only [Bool.false_or, Bool.false_eq_true, ite_false, ite_true, iff_false]
          have walkReason : familyReason (bytes Clients.walkSkipFailure) ≠ bytes Groups.renumberFailure := by
            decide +kernel
          simpa only [publishDisposition, validate, Sessions.outside, familyOutside, Outcome.outside.injEq] using walkReason
      · simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true, iff_false]
        have savedReason : familyReason (bytes Groups.savedNextFailure) ≠ bytes Groups.renumberFailure := by
          decide +kernel
        simpa only [publishDisposition, validate, Sessions.outside, familyOutside, Outcome.outside.injEq] using savedReason
    · simp only [Bool.or_true, Bool.true_or, Bool.false_eq_true, ite_false, ite_true, iff_false]
      have sweepReason : familyReason (bytes Groups.reentrySweepFailure) ≠ bytes Groups.renumberFailure := by
        decide +kernel
      simpa only [publishDisposition, validate, Sessions.outside, familyOutside, Outcome.outside.injEq] using sweepReason
  · simp only [Bool.true_or, ite_true, iff_true]
    simp [publishDisposition, validate, Sessions.outside, familyOutside, familyReason, Ne.symm different]


private theorem dispatch_disposition_renumber_iff {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {floating : Bool} {raw : Step}
    (parsed : prepare full argv = .ok cmd) (name : windowDispositionCommand (entryName cmd) = true)
    (targeted : windowDispositionTarget params full inv cmd = some floating)
    (ran : runWindowDispositionCore { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv cmd params.deferWindowSizes floating = some raw)
    (ok : raw.status = .ok) : dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      raw.events.contains (bytes Groups.renumberFailure) = true := by
  let step :=
    let renumber := raw.events.contains (bytes Groups.renumberFailure)
    let reentry := raw.events.contains (bytes Groups.reentrySweepFailure)
    let saved := raw.events.contains (bytes Groups.savedNextFailure)
    if renumber || reentry || saved || raw.events.contains (bytes Clients.walkSkipFailure) then
      Sessions.outside full.state (if renumber then Groups.renumberFailure
        else if reentry then Groups.reentrySweepFailure
        else if saved then Groups.savedNextFailure else Clients.walkSkipFailure)
    else raw
  have outcome : windowDispositionStep params full inv cmd = some step := by
    simp only [windowDispositionStep, targeted, bind, Option.bind, ite_false,
      runWindowDisposition, ran, Option.map_some, step]
  have direct := executeCommand_disposition_result name outcome
  have same : dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      validate (publishDisposition full step) = .outside (bytes Groups.renumberFailure) := by
    simp only [dispatch, dispatchCandidate, parsed, validate_outside_iff, execute_outside_iff, direct]
  rw [same]
  exact disposition_ok_renumber_iff full raw ok

private theorem dispatch_disposition_ne_renumber {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {floating : Bool} {raw : Step}
    (parsed : prepare full argv = .ok cmd) (name : windowDispositionCommand (entryName cmd) = true)
    (targeted : windowDispositionTarget params full inv cmd = some floating)
    (ran : runWindowDispositionCore { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv cmd params.deferWindowSizes floating = some raw)
    (clean : raw.events.contains (bytes Groups.renumberFailure) = false)
    (other : raw.status = .error ∨ ∃ reason, raw.status = .outside reason ∧
      familyReason reason ≠ bytes Groups.renumberFailure) :
    dispatch params full inv argv ≠ .outside (bytes Groups.renumberFailure) := by
  let step :=
    let renumber := raw.events.contains (bytes Groups.renumberFailure)
    let reentry := raw.events.contains (bytes Groups.reentrySweepFailure)
    let saved := raw.events.contains (bytes Groups.savedNextFailure)
    if renumber || reentry || saved || raw.events.contains (bytes Clients.walkSkipFailure) then
      Sessions.outside full.state (if renumber then Groups.renumberFailure
        else if reentry then Groups.reentrySweepFailure
        else if saved then Groups.savedNextFailure else Clients.walkSkipFailure)
    else raw
  have outcome : windowDispositionStep params full inv cmd = some step := by
    simp only [windowDispositionStep, targeted, bind, Option.bind, ite_false,
      runWindowDisposition, ran, Option.map_some, step]
  have direct := executeCommand_disposition_result name outcome
  have same : dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      validate (publishDisposition full step) = .outside (bytes Groups.renumberFailure) := by
    simp only [dispatch, dispatchCandidate, parsed, validate_outside_iff, execute_outside_iff, direct]
  rw [ne_eq, same]
  dsimp only [step]
  rw [clean]
  cases sweep : raw.events.contains (bytes Groups.reentrySweepFailure)
  · cases saved : raw.events.contains (bytes Groups.savedNextFailure)
    · cases walk : raw.events.contains (bytes Clients.walkSkipFailure)
      · simp only [Bool.false_or, Bool.false_eq_true, ite_false]
        rcases other with err | ⟨reason, out, diff⟩
        · unfold publishDisposition
          rw [err]
          dsimp only
          simp only [ite_true]
          have ordinary (result : Result) : validate (.step result) ≠ .outside (bytes Groups.renumberFailure) := by
            simp only [validate]
            split <;> simp
          split
          · exact ordinary _
          · intro eq
            cases eq
        · unfold publishDisposition
          rw [out]
          simpa only [validate, familyOutside, Outcome.outside.injEq] using diff
      · simp only [Bool.false_or, Bool.false_eq_true, ite_false, ite_true]
        have walkReason : familyReason (bytes Clients.walkSkipFailure) ≠ bytes Groups.renumberFailure := by
          decide +kernel
        simpa only [publishDisposition, validate, Sessions.outside, familyOutside, Outcome.outside.injEq] using walkReason
    · simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true]
      have savedReason : familyReason (bytes Groups.savedNextFailure) ≠ bytes Groups.renumberFailure := by
        decide +kernel
      simpa only [publishDisposition, validate, Sessions.outside, familyOutside, Outcome.outside.injEq] using savedReason
  · simp only [Bool.or_true, Bool.true_or, Bool.false_eq_true, ite_false, ite_true]
    have sweepReason : familyReason (bytes Groups.reentrySweepFailure) ≠ bytes Groups.renumberFailure := by
      decide +kernel
    simpa only [publishDisposition, validate, Sessions.outside, familyOutside, Outcome.outside.injEq] using sweepReason

def orderedRenumberVisits (g : Given) (wid : Nat) (deferExit : Bool) :
    List Nat → State → State × RenumberVisits
  | [], st => (st, [])
  | sid :: rest, st =>
    match sessionById st sid with
    | none => orderedRenumberVisits g wid deferExit rest st
    | some s =>
      if !s.links.any (·.window == wid) then orderedRenumberVisits g wid deferExit rest st
      else
        let postLinks := (hostedDispositionVisits g deferExit wid s.id (some wid) s.links.length st).1
        let after := orderedRenumberVisits g wid deferExit rest (Groups.renumberGroup g postLinks s.id)
        (after.1, (postLinks, s.id) :: after.2)

private theorem orderedRenumberVisits_eq (g : Given) (st : State) (wid : Nat) (deferExit : Bool) :
    windowLinkRemovals g st wid true (some (windowSessionDispose g deferExit)) =
      .ok (orderedRenumberVisits g wid deferExit (st.sessions.map Session.id) st) := by
  let dispose := some (windowSessionDispose g deferExit)
  have hosted (sid fuel : Nat) (state : State) :
      Sessions.Outcomes (Groups.killHosted wid sid (some wid) dispose fuel state)
        (fun next => next.1 = (hostedDispositionVisits g deferExit wid sid (some wid) fuel state).1)
        (fun _ => False) := by
    induction fuel generalizing state with
    | zero => rfl
    | succ fuel ih =>
      simp only [Groups.killHosted, hostedDispositionVisits]
      cases found : sessionById state sid with
      | none => rfl
      | some s =>
        dsimp only
        cases hit : s.links.find? (·.window == wid) with
        | none => rfl
        | some link =>
          exact (detachLink_disposition g deferExit state s link (some wid)).bind fun stage first =>
            (ih stage.1).map fun _ later => by
              change _ = (hostedDispositionVisits g deferExit wid sid (some wid)
                fuel (linkDispositionView g deferExit state s link (some wid)).1).1
              rw [← first.1]
              exact later
  have loop (rows : List Session) (state : State) (prior : RenumberVisits) :
      rows.foldlM (projectWindowRemovalVisit g wid true dispose) (state, prior) =
        .ok (let next := orderedRenumberVisits g wid deferExit (rows.map Session.id) state
          (next.1, prior ++ next.2)) := by
    induction rows generalizing state prior with
    | nil => simp [orderedRenumberVisits, Pure.pure, Except.pure]
    | cons row rest ih =>
      simp only [List.foldlM_cons, projectWindowRemovalVisit, Groups.killWindowVisit,
        List.map_cons, orderedRenumberVisits]
      cases found : sessionById state row.id with
      | none => exact ih state prior
      | some s =>
        dsimp only
        by_cases linked : (!s.links.any (·.window == wid)) = true
        · simpa only [linked, ite_true, Bind.bind, Except.bind, Pure.pure, Except.pure,
            Except.map, projectedRekey] using ih state prior
        · have stage := hosted s.id s.links.length state
          cases finished : Groups.killHosted wid s.id (some wid) dispose s.links.length state with
          | error reason => simp [finished, Sessions.Outcomes] at stage
          | ok out =>
            obtain ⟨after, ev⟩ := out
            rw [finished] at stage
            change after = (hostedDispositionVisits g deferExit wid s.id (some wid) s.links.length state).1 at stage
            simp only [linked, ite_false, finished, Bind.bind, Except.bind, Pure.pure, Except.pure,
              Except.map, projectedRekey, ite_true, Bool.false_eq_true]
            rw [ih, stage]
            dsimp only
            rw [List.append_assoc]
            rfl
  unfold windowLinkRemovals
  change st.sessions.foldlM (projectWindowRemovalVisit g wid true dispose) (st, []) = _
  simpa using loop st.sessions st []

def singleWindowRenumberInput (g : Given) (st : State) (wid : Nat) (deferExit : Bool) : Bool :=
  renumberVisitsBlocked g (orderedRenumberVisits g wid deferExit (st.sessions.map Session.id) st).2

private theorem singleWindowRenumberInput_eq (g : Given) (st : State) (wid : Nat) (deferExit : Bool) :
    singleWindowRenumberInput g st wid deferExit =
      (windowLinkRemovals g st wid true (some (windowSessionDispose g deferExit))).toOption.any
        (fun projected => renumberVisitsBlocked g projected.2) := by
  rw [orderedRenumberVisits_eq]
  rfl

theorem dispatch_killWindow_renumber_iff {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {target : Find.FindState} {wid : Nat}
    (parsed : prepare full argv = .ok cmd) (name : entryName cmd = bytes "kill-window")
    (targeted : windowDispositionTarget params full inv cmd = some false)
    (all : Sessions.has cmd 'a' = false) (filter : Sessions.has cmd 'f' = false)
    (resolved : Sessions.resolve { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv (Sessions.flag cmd 't') .window = .ok target) (window : target.window = some wid) :
    let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
    dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      singleWindowRenumberInput g full.state wid params.deferWindowSizes = true := by
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let d := params.deferWindowSizes
  let dispose := some (windowSessionDispose g d)
  have spec := windowLinkRemovals_spec g full.state wid true d
  cases projected : windowLinkRemovals g full.state wid true dispose with
  | error err => simp [dispose, projected] at spec
  | ok linkPlan =>
    obtain ⟨next, visits⟩ := linkPlan
    cases ran : Groups.killWindowId g full.state wid true dispose with
    | error err => simp [dispose, projected, ran] at spec
    | ok output =>
      obtain ⟨after, effects⟩ := output
      change (match windowLinkRemovals g full.state wid true dispose, Groups.killWindowId g full.state wid true dispose with
        | .ok (projected, visits), .ok (after, events) => after = (Sessions.releaseWindow projected wid).1 ∧
          renumberMarker events = renumberVisitsBlocked g visits
        | _, _ => False) at spec
      simp only [projected, ran] at spec
      have command : windowDispositionCommand (entryName cmd) = true := by rw [name]; decide +kernel
      let raw := Sessions.recalculateSizes g (Sessions.groupStep after effects)
      have effect := recalculateSizes_renumberMarker g (Sessions.groupStep after effects)
      have body : runWindowDispositionCore g full.state inv cmd d false = some raw := by
        have spelling : Panes.textOf (entryName cmd) = "kill-window" := by rw [name]; decide +kernel
        have inputGuard : dispositionInputGuard g full.state inv cmd = none := by simp [dispositionInputGuard, spelling]
        have targetedWindow : Sessions.require full.state target.window = .ok wid := by simp [Sessions.require, window]
        change Sessions.resolve g full.state inv (Sessions.flag cmd 't') .window = .ok target at resolved
        simp [runWindowDispositionCore, spelling, inputGuard, Sessions.killGroupedWindow, resolved,
          all, filter, targetedWindow, dispose, ran, Sessions.finish, Sessions.atomicOutside, Sessions.groupStep,
          bind, Except.bind, pure, Except.pure, raw]
      rw [dispatch_disposition_renumber_iff parsed command targeted body effect.1]
      change raw.events.contains (bytes Groups.renumberFailure) = true ↔ _
      rw [effect.2]
      simp only [Sessions.groupStep, Sessions.groupEventName, renumberMarker_name]
      rw [spec.2]
      rw [singleWindowRenumberInput_eq]
      change _ ↔ (windowLinkRemovals g full.state wid true dispose).toOption.any _ = true
      rw [projected]
      rfl


theorem dispatch_killWindowAll_renumber_iff {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {target : Find.FindState} {wid : Nat}
    {owner : Session} {projected : State}
    (parsed : prepare full argv = .ok cmd) (name : entryName cmd = bytes "kill-window")
    (targeted : windowDispositionTarget params full inv cmd = some false)
    (all : Sessions.has cmd 'a' = true)
    (resolved : Sessions.resolve { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv (Sessions.flag cmd 't') .window = .ok target) (window : target.window = some wid)
    (session : Sessions.resolvedSession full.state target = .ok owner)
    (removals : bulkWindowLinkRemovals { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv cmd owner wid params.deferWindowSizes = .ok projected) :
    let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
    dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      owner.links.length ≠ 1 ∧ ∃ index sid,
        FirstBlockedRekey g (projected.sessions.map fun s => (projected, s.id)) index projected sid := by
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let d := params.deferWindowSizes
  let dispose := some (windowSessionDispose g d)
  have command : windowDispositionCommand (entryName cmd) = true := by rw [name]; decide +kernel
  have spelling : Panes.textOf (entryName cmd) = "kill-window" := by rw [name]; decide +kernel
  have inputGuard : dispositionInputGuard g full.state inv cmd = none := by simp [dispositionInputGuard, spelling]
  have targetedWindow : Sessions.require full.state target.window = .ok wid := by simp [Sessions.require, window]
  change Sessions.resolve g full.state inv (Sessions.flag cmd 't') .window = .ok target at resolved
  change bulkWindowLinkRemovals g full.state inv cmd owner wid d = .ok projected at removals
  have spec := bulkWindowLinkRemovals_spec g full.state inv cmd owner wid d
  rw [removals] at spec
  have exactBody : ∃ step, Sessions.killGroupedAll g full.state inv cmd owner wid (dispose := dispose) = .ok step ∧
      step.status = .ok := by
    unfold Sessions.killGroupedAll
    by_cases one : owner.links.length = 1
    · simp [one, Sessions.ok, pure, Except.pure]
    · have plan : ∃ emitted,
        Sessions.killGroupedAllPlan g full.state inv cmd owner wid dispose = .ok (projected, emitted) := by
        rw [← bulkWindowLinkRemovals_eq] at removals
        cases resolved : Sessions.killGroupedAllPlan g full.state inv cmd owner wid dispose with
        | error e =>
          change (Sessions.killGroupedAllPlan g full.state inv cmd owner wid dispose).map Prod.fst = _ at removals
          simp [resolved, Except.map] at removals
        | ok plan =>
          obtain ⟨state, events⟩ := plan
          change (Sessions.killGroupedAllPlan g full.state inv cmd owner wid dispose).map Prod.fst = _ at removals
          simp [resolved, Except.map] at removals
          exact ⟨events, by subst state; rfl⟩
      obtain ⟨events, plan⟩ := plan
      simp [one, plan, bind, Except.bind, pure, Except.pure, Sessions.groupStep]
  obtain ⟨step, ran, ok⟩ := exactBody
  change (Sessions.killGroupedAll g full.state inv cmd owner wid (dispose := dispose)).toOption.any _ = _ at spec
  simp only [ran, Except.toOption, Option.any_some] at spec
  let raw := Sessions.recalculateSizes g step
  have effect := recalculateSizes_renumberMarker g step
  have played : Sessions.killGroupedAll g full.state inv cmd owner wid
      (dispose := some (windowSessionDispose g d)) = .ok step := ran
  have body : runWindowDispositionCore g full.state inv cmd d false = some raw := by
    simp [runWindowDispositionCore, spelling, inputGuard, Sessions.killGroupedWindow, resolved,
      all, targetedWindow, session, played, Sessions.finish, Sessions.atomicOutside, ok,
      bind, Except.bind, pure, Except.pure, raw]
  rw [dispatch_disposition_renumber_iff parsed command targeted body (effect.1.trans ok)]
  change raw.events.contains (bytes Groups.renumberFailure) = true ↔ _
  rw [effect.2, spec, Bool.and_eq_true]
  simp only [bne_iff_ne]
  have scan : projected.sessions.any (fun s => Groups.blockedRenumber g projected s.id) =
      renumberVisitsBlocked g (projected.sessions.map fun s => (projected, s.id)) := by
    simp [renumberVisitsBlocked, Function.comp_def]
  rw [scan, renumberVisitsBlocked_first_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨index, state, sid, bound, visit, hit, clear⟩
    have same : state = projected := by
      have first := congrArg Prod.fst visit
      simp only [List.getElem_map] at first
      exact first.symm
    subst state
    exact ⟨index, sid, bound, visit, hit, clear⟩
  · rintro ⟨index, sid, first⟩
    exact ⟨index, projected, sid, first⟩


private theorem projectedWindowKill (g : Given) (st : State) (wid : Nat) (deferExit : Bool) :
    let dispose := some (windowSessionDispose g deferExit)
    ∃ projected visits after events,
      windowLinkRemovals g st wid true dispose = .ok (projected, visits) ∧
      Groups.killWindowId g st wid true dispose = .ok (after, events) ∧
      after = (Sessions.releaseWindow projected wid).1 ∧
      renumberMarker events = singleWindowRenumberInput g st wid deferExit := by
  let dispose := some (windowSessionDispose g deferExit)
  have spec := windowLinkRemovals_spec g st wid true deferExit
  change (match windowLinkRemovals g st wid true dispose, Groups.killWindowId g st wid true dispose with
    | .ok (projected, visits), .ok (after, events) => after = (Sessions.releaseWindow projected wid).1 ∧
      renumberMarker events = renumberVisitsBlocked g visits
    | _, _ => False) at spec
  cases projected : windowLinkRemovals g st wid true dispose with
  | error err => simp [projected] at spec
  | ok plan =>
    obtain ⟨next, visits⟩ := plan
    cases ran : Groups.killWindowId g st wid true dispose with
    | error err => simp [projected, ran] at spec
    | ok out =>
      obtain ⟨after, events⟩ := out
      simp only [projected, ran] at spec
      have input : singleWindowRenumberInput g st wid deferExit = renumberVisitsBlocked g visits := by
        rw [singleWindowRenumberInput_eq]
        change (windowLinkRemovals g st wid true dispose).toOption.any _ = _
        rw [projected]
        rfl
      exact ⟨next, visits, after, events, projected, ran, spec.1, spec.2.trans input.symm⟩

theorem killPaneGrouped_renumberInput {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {target : Find.FindState} {w : Window} {id : Nat} (deferExit : Bool)
    (resolved : resolveTarget g st inv (Panes.flag cmd 't') .pane {} = .found target)
    (window : Panes.targetWindow st target = some w) (pane : target.pane = some id)
    (live : (paneIn w id).isSome = true) (last : w.panes.length = 1)
    (all : Panes.has cmd 'a' = false) (filter : Panes.has cmd 'f' = false) :
    let raw := Panes.killPaneGrouped (some (windowSessionDispose g deferExit)) g st inv cmd
    raw.status = .ok ∧ raw.events.contains (bytes Groups.renumberFailure) =
      singleWindowRenumberInput g st w.id deferExit := by
  obtain ⟨_, _, after, events, _, killed, _, exactMarker⟩ := projectedWindowKill g st w.id deferExit
  have available : (paneIn w id).isNone = false := by cases h : paneIn w id <;> simp_all
  simp only [Panes.killPaneGrouped, Panes.withWindow, Panes.withTarget, resolved, window, pane,
    available, last, all, filter, killed, Bool.not_true, Bool.not_false, Bool.false_and,
    Bool.false_eq_true, beq_self_eq_true, ite_false, ite_true]
  refine ⟨trivial, ?_⟩
  rw [List.contains_append, renumberMarker_name, exactMarker]
  split
  · rw [show ([bytes "after-kill-pane"]).contains (bytes Groups.renumberFailure) = false by decide +kernel,
      Bool.or_false]
  · exact Bool.or_false _

theorem dispatch_killPane_renumber_iff {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {target : Find.FindState} {w : Window} {id : Nat}
    (parsed : prepare full argv = .ok cmd) (name : entryName cmd = bytes "kill-pane")
    (targeted : windowDispositionTarget params full inv cmd = some false)
    (unzoomed : Panes.zoomFastPath full.state cmd = true)
    (resolved : resolveTarget { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv (Panes.flag cmd 't') .pane {} = .found target)
    (window : Panes.targetWindow full.state target = some w) (pane : target.pane = some id)
    (live : (paneIn w id).isSome = true) (last : w.panes.length = 1)
    (all : Panes.has cmd 'a' = false) (filter : Panes.has cmd 'f' = false) :
    let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
    dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      singleWindowRenumberInput g full.state w.id params.deferWindowSizes = true := by
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let d := params.deferWindowSizes
  let raw := Panes.killPaneGrouped (some (windowSessionDispose g d)) g full.state inv cmd
  have facts := killPaneGrouped_renumberInput d resolved window pane live last all filter
  have tag : windowDispositionCommand (entryName cmd) = true := by rw [name]; decide +kernel
  have spelling : Panes.textOf (entryName cmd) = "kill-pane" := by rw [name]; decide +kernel
  have paneName : Panes.textOf (Panes.entryName cmd) = "kill-pane" := by simpa only [panes_entryName_eq] using spelling
  have body : runWindowDispositionCore g full.state inv cmd d false = some raw := by
    simp [runWindowDispositionCore, dispositionInputGuard, spelling, Panes.paneTransition,
      Panes.isZoomToggle, paneName, Panes.paneRunArgs, Panes.completePaneStep, Panes.decoratePaneStep,
      unzoomed, Panes.finish, show raw.status = .ok from facts.1, raw]
  rw [dispatch_disposition_renumber_iff parsed tag targeted body facts.1]
  exact Iff.of_eq (congrArg (· = true) facts.2)


def transferLinkRemovalStart (st : State) (cmd : Parse.Cmd) (target : Find.FindState)
    (dst : Window) (source : Pane) : State × List Groups.Event × Option Nat :=
  let base := Panes.clearPaneMark st source.id
  if Panes.has cmd 'd' then (base, [], none)
  else match target.session >>= sessionById base with
  | none => (base, [], none)
  | some s =>
    match ((target.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
        (fun () => s.links.find? (·.window == dst.id)) with
    | none => (base, [], none)
    | some link =>
      let selected := Groups.selectSlot base s link.index
      (selected.1, selected.2, some s.id)

private theorem transferLinkRemovalStart_noMarker (st : State) (cmd : Parse.Cmd)
    (target : Find.FindState) (dst : Window) (source : Pane) :
    renumberMarker (transferLinkRemovalStart st cmd target dst source).2.1 = false := by
  unfold transferLinkRemovalStart
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact noMarker_selectSlot ..

def transferRenumberVisits (g : Given) (st : State) (cmd : Parse.Cmd) (target : Find.FindState)
    (src dst : Window) (source : Pane) (deferExit : Bool) : RenumberVisits :=
  let pre := (transferLinkRemovalStart st cmd target dst source).1
  (orderedRenumberVisits g src.id deferExit (pre.sessions.map Session.id) pre).2

def transferRenumberInput (g : Given) (st : State) (cmd : Parse.Cmd) (target : Find.FindState)
    (src dst : Window) (source : Pane) (deferExit : Bool) : Bool :=
  renumberVisitsBlocked g (transferRenumberVisits g st cmd target src dst source deferExit)

def transferRemovalFinishes (g : Given) (st : State) (cmd : Parse.Cmd) (target : Find.FindState)
    (src dst : Window) (source : Pane) (deferExit : Bool) : Bool :=
  let chosen := (transferLinkRemovalStart st cmd target dst source).1
  let dispose := some (windowSessionDispose g deferExit)
  (windowLinkRemovals g chosen src.id true dispose).toOption.any fun view =>
    let final := (Sessions.releaseWindow view.1 src.id).1
    (windowById final src.id).isNone && (windowById final dst.id).isSome &&
      (st.options.panes.find? (·.id == source.id)).isSome

theorem transferPaneGrouped_renumberInput (g : Given) (st : State) (cmd : Parse.Cmd) (t : Find.FindState)
    (src dst : Window) (source : Pane) (target : Nat) (after : Layout) (deferExit : Bool)
    (different : src.id ≠ dst.id) (last : src.panes.length = 1) :
    let dispose := some (windowSessionDispose g deferExit)
    let finishes := transferRemovalFinishes g st cmd t src dst source deferExit
    let raw := Panes.transferPaneGrouped g st cmd t src dst source target after dispose
    (raw.status == .ok) = finishes ∧
      raw.events.contains (bytes Groups.renumberFailure) =
        (finishes && transferRenumberInput g st cmd t src dst source deferExit) := by
  let chosen := transferLinkRemovalStart st cmd t dst source
  let dispose := some (windowSessionDispose g deferExit)
  obtain ⟨projected, visits, afterKill, emitted, projectedEq, killed, same, markers⟩ :=
    projectedWindowKill g chosen.1 src.id deferExit
  have clean := transferLinkRemovalStart_noMarker st cmd t dst source
  cases started : chosen with
  | mk initial history =>
    rcases history with ⟨beforeEvents, targetSid⟩
    simp only [started] at projectedEq killed markers
    change renumberMarker chosen.2.1 = false at clean
    rw [started] at clean
    change renumberMarker beforeEvents = false at clean
    have distinct : (src.id == dst.id) = false := by simp [different]
    have singleton : (src.panes.length != 1) = false := by rw [last]; decide +kernel
    simp only [Panes.transferPaneGrouped, Id.run, pure, distinct, singleton,
      Bool.false_eq_true, Bool.false_or, ite_false, transferRemovalFinishes]
    conv in (occs := *) (Groups.killWindowId g _ src.id true _) =>
      arg 2
      change chosen.1
      rw [started]
    try conv in (occs := *) (windowLinkRemovals g _ src.id true _) =>
      arg 2
      change chosen.1
      rw [started]
    simp only [projectedEq, killed, Except.toOption, Option.any_some]
    rw [← same]
    have atStart : transferRenumberInput g st cmd t src dst source deferExit =
        singleWindowRenumberInput g initial src.id deferExit := by
      unfold transferRenumberInput transferRenumberVisits
      rw [show transferLinkRemovalStart st cmd t dst source = (initial, beforeEvents, targetSid) from started]
      rfl
    rw [atStart, ← markers]
    have layoutNotes : ([bytes "window-layout-changed"]).contains (bytes Groups.renumberFailure) = false := by decide +kernel
    have moveNotes : ([bytes "pane-moved"]).contains (bytes Groups.renumberFailure) = false := by decide +kernel
    have focusNotes : ([bytes "window-pane-changed"]).contains (bytes Groups.renumberFailure) = false := by decide +kernel
    have selectionNotes : renumberMarker chosen.2.1 = false := by rw [started]; exact clean
    have headNotes : ((["window-layout-changed"] ++
        (if !Panes.transferKeepsFocus cmd dst source.id && dst.focus.active != source.id then ["window-pane-changed"] else [])).map bytes).contains
        (bytes Groups.renumberFailure) = false := by
      simp only [List.map_append, List.contains_append, List.map_cons, List.map_nil, layoutNotes, Bool.false_or]
      split <;> simp only [List.map_cons, List.map_nil, focusNotes, List.contains_nil]
    have outsideStatus : ∀ r : Bytes, ((Status.outside r) == Status.ok) = false := fun _ => rfl
    cases alive : windowById afterKill src.id <;>
      cases present : windowById afterKill dst.id <;>
      cases saved : st.options.panes.find? (·.id == source.id) <;>
      simp only [alive, present, saved, Panes.silentError, Panes.outside, outsideStatus, Option.isNone_none, Option.isNone_some,
        Option.isSome_none, Option.isSome_some, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_false, ite_true, List.contains_append, renumberMarker_name, clean,
        layoutNotes, moveNotes, headNotes, Bool.false_or, Bool.or_false, List.contains_nil] <;>
      try first | exact ⟨rfl, trivial⟩ | exact ⟨trivial, trivial⟩
    all_goals
      conv in (renumberMarker (if Panes.has cmd 'd' then _ else _).2.1) =>
        change renumberMarker chosen.2.1
        rw [selectionNotes]
      simp only [Bool.false_or]
      exact ⟨rfl, trivial⟩

theorem dispatch_transferPane_renumber_iff {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {sourceTargetState destTargetState : Find.FindState} {src dst : Window}
    {source : Pane} {target : Nat} {size : Option Size} {after : Layout}
    (parsed : prepare full argv = .ok cmd)
    (name : entryName cmd = bytes "join-pane" ∨ entryName cmd = bytes "move-pane")
    (targeted : windowDispositionTarget params full inv cmd = some false)
    (unzoomed : Panes.zoomFastPath full.state cmd = true)
    (flags : entryName cmd = bytes "move-pane" → Panes.has cmd 'M' = false ∧
      ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (Panes.has cmd) = false)
    (sourceTarget : resolveTarget { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv (Panes.flag cmd 's') .pane { defaultMarked := true } = .found sourceTargetState)
    (destTarget : resolveTarget { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv (Panes.flag cmd 't') .pane {} = .found destTargetState)
    (srcFound : Panes.targetWindow full.state sourceTargetState = some src)
    (dstFound : Panes.targetWindow full.state destTargetState = some dst)
    (paneFound : (sourceTargetState.pane >>= paneIn src) = some source) (targetFound : destTargetState.pane = some target)
    (differentPanes : source.id ≠ target) (differentWindows : src.id ≠ dst.id) (last : src.panes.length = 1)
    (sizeFound : let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
      Panes.splitSize g full.state inv cmd destTargetState (Panes.splitReference g full.state dst cmd target) = some (.ok size))
    (space : Panes.splitHasSpace { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state dst cmd target = true)
    (layout : ({ dst.layout with next := full.state.nextPane, paneOrder := some dst.layout.paneIds }).exec
      (Panes.splitCommand cmd target size)
      (Panes.scrollbarExtra { givenForCommand params full inv cmd with guardGroupRenumber := true } full.state dst) = .done after)
    (finishes : transferRemovalFinishes { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state cmd destTargetState src dst source params.deferWindowSizes = true) :
    let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
    dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      Panes.scrollbarExtraReady g full.state dst target = true ∧
      transferRenumberInput g full.state cmd destTargetState src dst source params.deferWindowSizes = true := by
  dsimp only
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let d := params.deferWindowSizes
  have tag : windowDispositionCommand (entryName cmd) = true := by
    rcases name with eq | eq <;> rw [eq] <;> decide +kernel
  by_cases hsb : Panes.scrollbarExtraReady g full.state dst target = true
  · simp only [hsb, g, true_and]
    let raw := Panes.transferPaneGrouped g full.state cmd destTargetState src dst source target after
      (some (windowSessionDispose g d))
    have facts := transferPaneGrouped_renumberInput g full.state cmd destTargetState src dst source target after d differentWindows last
    change (raw.status == .ok) = _ ∧ raw.events.contains (bytes Groups.renumberFailure) = _ at facts
    rw [finishes] at facts
    have ok : raw.status = .ok := by
      have status := facts.1
      cases h : raw.status with
      | ok => rfl
      | error => rw [h] at status; contradiction
      | outside reason => rw [h] at status; contradiction
    have execute (move : Bool) (moveMark : (move && Panes.has cmd 'M') = false)
        (moveFlags : (move && ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (Panes.has cmd)) = false) :
        Panes.joinOrMoveGrouped move (some (windowSessionDispose g d)) g full.state inv cmd = raw := by
      change resolveTarget g full.state inv (Panes.flag cmd 's') .pane { defaultMarked := true } = _ at sourceTarget
      change resolveTarget g full.state inv (Panes.flag cmd 't') .pane {} = _ at destTarget
      change Panes.splitSize g full.state inv cmd destTargetState (Panes.splitReference g full.state dst cmd target) = _ at sizeFound
      change Panes.splitHasSpace g full.state dst cmd target = _ at space
      change ({ dst.layout with next := full.state.nextPane, paneOrder := some dst.layout.paneIds }).exec
        (Panes.splitCommand cmd target size) (Panes.scrollbarExtra g full.state dst) = .done after at layout
      simp only [Panes.joinOrMoveGrouped, Panes.withTarget, Panes.withWindow, sourceTarget,
        destTarget, dstFound, srcFound, paneFound, targetFound, moveMark, moveFlags,
        Bool.false_eq_true, ite_false, show (source.id == target) = false by simp [differentPanes],
        sizeFound, hsb, space, Bool.not_true, layout, Id.run, pure, raw]
    have body : runWindowDispositionCore g full.state inv cmd d false = some raw := by
      rcases name with eq | eq
      · have spelling : Panes.textOf (entryName cmd) = "join-pane" := by rw [eq]; decide +kernel
        have paneName : Panes.textOf (Panes.entryName cmd) = "join-pane" := by simpa only [panes_entryName_eq] using spelling
        simp [runWindowDispositionCore, dispositionInputGuard, spelling, Panes.paneTransition, Panes.isZoomToggle,
          paneName, Panes.paneRunArgs, Panes.completePaneStep, Panes.decoratePaneStep,
          unzoomed, Panes.finish, execute false rfl rfl, ok]
      · have spelling : Panes.textOf (entryName cmd) = "move-pane" := by rw [eq]; decide +kernel
        have paneName : Panes.textOf (Panes.entryName cmd) = "move-pane" := by simpa only [panes_entryName_eq] using spelling
        have options := flags eq
        simp [runWindowDispositionCore, dispositionInputGuard, spelling, Panes.paneTransition, Panes.isZoomToggle,
          paneName, Panes.paneRunArgs, Panes.completePaneStep, Panes.decoratePaneStep,
          unzoomed, Panes.finish, execute true options.1 options.2, ok]
    rw [dispatch_disposition_renumber_iff parsed tag targeted body ok]
    have effects : raw.events.contains (bytes Groups.renumberFailure) =
        transferRenumberInput g full.state cmd destTargetState src dst source d := by
      simpa only [Bool.true_and] using facts.2
    exact Iff.of_eq (congrArg (· = true) effects)
  · have hsbF : Panes.scrollbarExtraReady g full.state dst target = false := Bool.eq_false_iff.mpr hsb
    simp only [hsbF, g, Bool.false_eq_true, false_and, iff_false]
    let outStep : Step := { state := full.state, status := .outside (bytes ScrollbarGeometry.missingReason) }
    have execute (move : Bool) (moveMark : (move && Panes.has cmd 'M') = false)
        (moveFlags : (move && ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (Panes.has cmd)) = false) :
        Panes.joinOrMoveGrouped move (some (windowSessionDispose g d)) g full.state inv cmd =
          Panes.outside full.state ScrollbarGeometry.missingReason := by
      change resolveTarget g full.state inv (Panes.flag cmd 's') .pane { defaultMarked := true } = _ at sourceTarget
      change resolveTarget g full.state inv (Panes.flag cmd 't') .pane {} = _ at destTarget
      change Panes.splitSize g full.state inv cmd destTargetState (Panes.splitReference g full.state dst cmd target) = _ at sizeFound
      simp only [Panes.joinOrMoveGrouped, Panes.withTarget, Panes.withWindow, sourceTarget,
        destTarget, dstFound, srcFound, paneFound, targetFound, moveMark, moveFlags,
        Bool.false_eq_true, ite_false, show (source.id == target) = false by simp [differentPanes],
        sizeFound, hsbF, Bool.not_false, ite_true, Id.run, pure]
    have body : runWindowDispositionCore g full.state inv cmd d false = some outStep := by
      rcases name with eq | eq
      · have spelling : Panes.textOf (entryName cmd) = "join-pane" := by rw [eq]; decide +kernel
        have paneName : Panes.textOf (Panes.entryName cmd) = "join-pane" := by simpa only [panes_entryName_eq] using spelling
        simp [runWindowDispositionCore, dispositionInputGuard, spelling, Panes.paneTransition, Panes.isZoomToggle,
          paneName, Panes.paneRunArgs, Panes.completePaneStep, Panes.decoratePaneStep,
          unzoomed, Panes.finish, Panes.outside, execute false rfl rfl, outStep]
      · have spelling : Panes.textOf (entryName cmd) = "move-pane" := by rw [eq]; decide +kernel
        have paneName : Panes.textOf (Panes.entryName cmd) = "move-pane" := by simpa only [panes_entryName_eq] using spelling
        have options := flags eq
        simp [runWindowDispositionCore, dispositionInputGuard, spelling, Panes.paneTransition, Panes.isZoomToggle,
          paneName, Panes.paneRunArgs, Panes.completePaneStep, Panes.decoratePaneStep,
          unzoomed, Panes.finish, Panes.outside, execute true options.1 options.2, outStep]
    exact dispatch_disposition_ne_renumber parsed tag targeted body rfl
      (Or.inr ⟨bytes ScrollbarGeometry.missingReason, rfl, by decide +kernel⟩)

theorem dispatch_unlinkWindow_renumber_clear {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {target : Find.FindState} {s : Session} {link : Winlink}
    (parsed : prepare full argv = .ok cmd) (name : entryName cmd = bytes "unlink-window")
    (targeted : windowDispositionTarget params full inv cmd = some false)
    (resolved : Sessions.resolve { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv (Sessions.flag cmd 't') .window = .ok target)
    (session : Sessions.resolvedSession full.state target = .ok s)
    (resolvedLink : Sessions.resolvedLink full.state s target = .ok link)
    (allowed : (!Sessions.has cmd 'k' && Sessions.linkCount full.state link.window == (Groups.peers full.state s).length) = false) :
    dispatch params full inv argv ≠ .outside (bytes Groups.renumberFailure) := by
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let d := params.deferWindowSizes
  let dispose := some (windowSessionDispose g d)
  have tag : windowDispositionCommand (entryName cmd) = true := by rw [name]; decide +kernel
  have spelling : Panes.textOf (entryName cmd) = "unlink-window" := by rw [name]; decide +kernel
  change Sessions.resolve g full.state inv (Sessions.flag cmd 't') .window = .ok target at resolved
  have spec := noMarker_detachLink g d full.state s link none
  change Sessions.Outcomes (Groups.detachLink full.state s link none dispose)
    (fun out => renumberMarker out.2 = false) (fun _ => False) at spec
  cases detached : Groups.detachLink full.state s link none dispose with
  | error failed => simp [detached, Sessions.Outcomes] at spec
  | ok out =>
    obtain ⟨next, emitted⟩ := out
    rw [detached] at spec
    let raw := Sessions.recalculateSizes g (Sessions.groupStep next emitted)
    have effect := recalculateSizes_renumberMarker g (Sessions.groupStep next emitted)
    have body : runWindowDispositionCore g full.state inv cmd d false = some raw := by
      simp [runWindowDispositionCore, dispositionInputGuard, spelling, Sessions.unlinkGroupedWindow,
        resolved, session, resolvedLink, allowed, detached, dispose, Sessions.finish, Sessions.atomicOutside,
        Sessions.groupStep, bind, Except.bind, pure, Except.pure, raw]
    intro rejected
    have marker := (dispatch_disposition_renumber_iff parsed tag targeted body effect.1).mp rejected
    change raw.events.contains (bytes Groups.renumberFailure) = true at marker
    rw [effect.2] at marker
    simp only [Sessions.groupStep, Sessions.groupEventName, renumberMarker_name] at marker
    exact Bool.ne_true_of_eq_false spec marker

theorem killMixed_renumberInput {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {target : Find.FindState} {w : Window} {id : Nat} (deferExit : Bool)
    (resolved : resolveTarget g st inv (Panes.flag cmd 't') .pane {} = .found target)
    (window : Panes.targetWindow st target = some w) (pane : target.pane = some id)
    (live : (paneIn w id).isSome = true) (last : w.panes.length = 1)
    (all : Panes.has cmd 'a' = false) (filter : Panes.has cmd 'f' = false) :
    let raw := Panes.killMixed g st inv cmd target w id (some (windowSessionDispose g deferExit))
    raw.status = .ok ∧ raw.events.contains (bytes Groups.renumberFailure) =
      singleWindowRenumberInput g st w.id deferExit := by
  simpa only [Panes.killMixed, Id.run, pure, filter, Bool.false_and, Bool.false_eq_true, ite_false,
    beq_iff_eq, last, ite_true, Panes.killPaneForGroups, Option.isSome_some, Bool.true_or] using
    killPaneGrouped_renumberInput deferExit resolved window pane live last all filter

private theorem noMarker_selectGroupedLink (st : State) (sid idx : Nat) (force detached : Bool) :
    renumberMarker (Sessions.selectGroupedLink st sid idx force detached).2 = false := by
  unfold Sessions.selectGroupedLink
  split
  · cases ((sessionById st sid).bind fun s => linkAt s idx) <;> rfl
  · split
    · rfl
    · split
      · rfl
      · exact noMarker_selectSlot ..

private theorem noMarker_attachGroupedLink (st : State) (src dst : Session) (link : Winlink)
    (idx : Nat) (detached : Bool) :
    renumberMarker (Sessions.attachGroupedLink st src dst link idx detached).2 = false := by
  unfold Sessions.attachGroupedLink
  dsimp only
  simp only [renumberMarker_append, noMarker_syncFrom, noMarker_selectGroupedLink, Bool.or_false]
  change (renumberMarker (Sessions.publishGroupedLink st dst link idx).2 || false) = false
  rw [Bool.or_false]
  unfold Sessions.publishGroupedLink Sessions.replacedLinkEvents
  cases linkAt dst idx with
  | none => rfl
  | some l =>
    cases closed : (Sessions.dropLink st dst l).2.2.contains "window-closed" <;>
      simp [closed, renumberMarker, isRenumberMarker]

private theorem noMarker_detachRelocatedLink (g : Given) (deferExit : Bool) (st : State)
    (sid : Nat) (link : Winlink) (move : Bool) :
    Sessions.Outcomes (Sessions.detachRelocatedLink st sid link move (some (windowSessionDispose g deferExit)))
      (fun out => renumberMarker out.2 = false) (fun _ => True) := by
  unfold Sessions.detachRelocatedLink
  split
  · rfl
  · unfold Sessions.require
    cases sessionById st sid with
    | none => exact trivial
    | some src =>
      simp only [bind, Except.bind]
      cases (linkAt src link.index).filter (·.window == link.window) with
      | none => exact trivial
      | some live =>
        exact (noMarker_detachLink g deferExit st src live none).mono
          (fun _ clear => clear) (fun _ _ => trivial)

theorem groupRelocationPlan_noRenumberMarker (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (source : Find.FindState) (move deferExit : Bool) :
    Sessions.Outcomes (Sessions.groupRelocationPlan g st inv cmd source move (some (windowSessionDispose g deferExit)))
      (fun out => renumberMarker out.2.2 = false) (fun _ => True) := by
  have pass {α : Type} (x : Sessions.CommandM α) : Sessions.Outcomes x (fun _ => True) (fun _ => True) := by
    cases x <;> trivial
  unfold Sessions.groupRelocationPlan
  apply (pass _).bind
  intro src _
  apply (pass _).bind
  intro link _
  apply (pass _).bind
  intro target _
  apply (pass _).bind
  intro dst _
  apply (pass _).bind
  rintro ⟨state, dst, idx, link⟩ _
  dsimp only
  by_cases grouped : Sessions.sameGroup src dst = true
  · simp only [grouped, ite_true]; exact trivial
  · simp only [grouped]
    cases idx.orElse (fun () => Sessions.vacancy dst (Sessions.baseIndex g state dst) true) with
    | none => exact trivial
    | some index =>
      dsimp only
      by_cases equal : (linkAt dst index).any (·.window == link.window) = true
      · simp only [equal, ite_true]; exact trivial
      · simp only [equal]
        by_cases blocked : ((linkAt dst index).isSome && !Sessions.has cmd 'k') = true
        · simp only [blocked, ite_true]; exact trivial
        · simp only [blocked]
          have attached := noMarker_attachGroupedLink state src dst link index (Sessions.has cmd 'd')
          cases ran : Sessions.attachGroupedLink state src dst link index (Sessions.has cmd 'd') with
          | mk after events =>
            rw [ran] at attached
            apply (noMarker_detachRelocatedLink g deferExit after src.id link move).bind
            rintro ⟨_, emitted⟩ clear
            change renumberMarker (events ++ emitted) = false
            rw [renumberMarker_append, attached, clear]
            rfl

theorem dispatch_moveWindow_renumber_clear {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {source : Find.FindState} {st : State} {sid : Nat}
    {events : List Groups.Event}
    (parsed : prepare full argv = .ok cmd) (name : entryName cmd = bytes "move-window")
    (targeted : windowDispositionTarget params full inv cmd = some false)
    (guard : dispositionMoveWindowUnsafe { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv cmd = false)
    (renumber : Sessions.has cmd 'r' = false)
    (resolved : Sessions.resolve { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv (Sessions.flag cmd 's') .window = .ok source)
    (relocate : let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
      Sessions.groupRelocationPlan g full.state inv cmd source true (some (windowSessionDispose g params.deferWindowSizes)) =
        .ok (st, sid, events)) :
    dispatch params full inv argv ≠ .outside (bytes Groups.renumberFailure) := by
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let d := params.deferWindowSizes
  have tag : windowDispositionCommand (entryName cmd) = true := by rw [name]; decide +kernel
  have spelling : Panes.textOf (entryName cmd) = "move-window" := by rw [name]; decide +kernel
  change dispositionMoveWindowUnsafe g full.state inv cmd = false at guard
  change Sessions.resolve g full.state inv (Sessions.flag cmd 's') .window = .ok source at resolved
  change Sessions.groupRelocationPlan g full.state inv cmd source true (some (windowSessionDispose g d)) = _ at relocate
  have noMarker := groupRelocationPlan_noRenumberMarker g full.state inv cmd source true d
  rw [relocate] at noMarker
  let next := if Sessions.has cmd 's' then st else Groups.renumberLocalIf g st sid
  let raw := Sessions.recalculateSizes g (Sessions.groupStep next events)
  have effect := recalculateSizes_renumberMarker g (Sessions.groupStep next events)
  have ok : raw.status = .ok := effect.1
  have body : runWindowDispositionCore g full.state inv cmd d false = some raw := by
    simp only [runWindowDispositionCore, dispositionInputGuard, spelling, Bool.false_and, Bool.true_and,
      guard, Bool.false_eq_true, ite_false, Sessions.relocateGroupedWindow, resolved, renumber,
      relocate, bind, Except.bind, pure, Except.pure, Sessions.finish, Sessions.atomicOutside, Sessions.groupStep]
    change some (Sessions.commandBoundary full.state cmd raw) = some raw
    simp [Sessions.commandBoundary, ok]
  intro rejected
  have marker := (dispatch_disposition_renumber_iff parsed tag targeted body ok).mp rejected
  change raw.events.contains (bytes Groups.renumberFailure) = true at marker
  rw [effect.2] at marker
  simp only [Sessions.groupStep, Sessions.groupEventName, renumberMarker_name] at marker
  exact Bool.ne_true_of_eq_false noMarker marker

theorem breakExistingGrouped_noRenumberMarker (g : Given) (original st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (src dst : Session) (sourceIndex index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes) (deferExit : Bool) :
    (Panes.breakExistingGrouped g original st inv cmd src dst sourceIndex index w p name
      (some (windowSessionDispose g deferExit))).events.contains (bytes Groups.renumberFailure) = false := by
  unfold Panes.breakExistingGrouped
  simp only [Id.run, Pure.pure]
  by_cases grouped : Sessions.sameGroup src dst = true
  · simp only [grouped, ite_true]; rfl
  · simp only [grouped, Bool.false_eq_true, ite_false]
    cases linkAt dst index with
    | some old => rfl
    | none =>
      cases (sessionById st src.id).bind (fun s => linkAt s sourceIndex) with
      | none => rfl
      | some oldLink =>
        by_cases wrong : (oldLink.window != w.id) = true
        · simp only [wrong, ite_true]; rfl
        · simp only [wrong, Bool.false_eq_true, ite_false]
          let link : Winlink := ⟨index, w.id⟩
          let added := Sessions.insertLink dst link
          let synced := Groups.syncFrom (replaceSession st added) added.id
          let marked := Panes.relinkPaneMark synced.1 src.id added.id sourceIndex index
          let select := if Panes.has cmd 'd' then (marked, []) else
            match sessionById marked added.id with
            | some live => Groups.selectSlot marked live index
            | none => (marked, [])
          let before := match name with
            | none => select.1
            | some name => Panes.setNumber (replaceWindow select.1 { w with name }) (.window w.id) "automatic-rename" 0
          have syncClear : renumberMarker synced.2 = false := noMarker_syncFrom ..
          have selectClear : renumberMarker select.2 = false := by
            dsimp only [select]
            split
            · rfl
            · split
              · exact noMarker_selectSlot ..
              · rfl
          conv in (sessionById _ src.id) =>
            arg 1
            change before
          conv in (occs := *) (Groups.detachLink _ _ _ _ _) =>
            arg 1
            change before
          cases sessionById before src.id with
          | none => rfl
          | some owner =>
            dsimp only
            cases linkAt owner sourceIndex with
            | none => rfl
            | some live =>
              dsimp only
              have marker := noMarker_detachLink g deferExit before owner live none
              cases detached : Groups.detachLink before owner live none (some (windowSessionDispose g deferExit)) with
              | error failed => rw [detached] at marker; exact False.elim marker
              | ok out =>
                obtain ⟨next, events⟩ := out
                rw [detached] at marker
                have clean : renumberMarker events = false := marker
                dsimp only
                cases sessionById next added.id with
                | none => rfl
                | some dest =>
                  dsimp only
                  cases dest.links.find? (·.window == w.id) with
                  | none => rfl
                  | some finalLink =>
                    dsimp only
                    have moveClear : ([bytes "pane-moved"]).contains (bytes Groups.renumberFailure) = false := by decide +kernel
                    have notesClear : (([Groups.Event.linked added.id link] ++ synced.2 ++ select.2 ++ events).map
                        (bytes ∘ Groups.Event.name) ++ [bytes "pane-moved"]).contains (bytes Groups.renumberFailure) = false := by
                      simp only [List.contains_append, renumberMarker_name, renumberMarker_append,
                        syncClear, selectClear, clean, moveClear, Bool.or_false]
                      rfl
                    unfold Panes.printResult
                    split
                    · split
                      · rfl
                      · exact notesClear
                    · exact notesClear

theorem dispatch_breakPane_renumber_clear {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {source target : Find.FindState} {w : Window} {p : Pane}
    {src dst adjusted : Session} {st : State} {old index : Nat} {requested : Option Nat}
    (parsed : prepare full argv = .ok cmd) (name : entryName cmd = bytes "break-pane")
    (targeted : windowDispositionTarget params full inv cmd = some false)
    (unzoomed : Panes.zoomFastPath full.state cmd = true)
    (guard : dispositionBreakUnsafe { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv cmd = false)
    (plain : Panes.has cmd 'W' = false) (last : w.panes.length = 1)
    (fromTarget : resolveTarget { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv (Panes.flag cmd 's') .pane {} = .found source)
    (toTarget : resolveTarget { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv (Panes.flag cmd 't') .window { windowIndex := true } = .found target)
    (window : Panes.targetWindow full.state source = some w)
    (pane : (source.pane >>= paneIn w) = some p)
    (fromSession : (source.session >>= sessionById full.state) = some src)
    (toSession : (target.session >>= sessionById full.state) = some dst)
    (validName : ((Panes.flag cmd 'n').isSome && ((Panes.flag cmd 'n').bind Panes.cleanTitle).isNone) = false)
    (indices : Panes.breakIndexGrouped full.state dst source target cmd = some (st, adjusted, old, requested))
    (slot : let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
      requested.orElse (fun () => Sessions.vacancy adjusted (Sessions.baseIndex g st adjusted) true) = some index)
    (ok : let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
      (Panes.breakExistingGrouped g full.state st inv cmd src adjusted old index w p ((Panes.flag cmd 'n').bind Panes.cleanTitle)
        (some (windowSessionDispose g params.deferWindowSizes))).status = .ok) :
    dispatch params full inv argv ≠ .outside (bytes Groups.renumberFailure) := by
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let d := params.deferWindowSizes
  let title := (Panes.flag cmd 'n').bind Panes.cleanTitle
  let raw := Panes.breakExistingGrouped g full.state st inv cmd src adjusted old index w p title (some (windowSessionDispose g d))
  change raw.status = .ok at ok
  change dispositionBreakUnsafe g full.state inv cmd = false at guard
  change resolveTarget g full.state inv (Panes.flag cmd 's') .pane {} = .found source at fromTarget
  change resolveTarget g full.state inv (Panes.flag cmd 't') .window { windowIndex := true } = .found target at toTarget
  change requested.orElse (fun () => Sessions.vacancy adjusted (Sessions.baseIndex g st adjusted) true) = some index at slot
  change ((Panes.flag cmd 'n').isSome && (Panes.flag cmd 'n' >>= Panes.cleanTitle).isNone) = false at validName
  have tag : windowDispositionCommand (entryName cmd) = true := by rw [name]; decide +kernel
  have spelling : Panes.textOf (entryName cmd) = "break-pane" := by rw [name]; decide +kernel
  have paneName : Panes.textOf (Panes.entryName cmd) = "break-pane" := by simpa only [panes_entryName_eq] using spelling
  have execute : Panes.breakPaneGrouped (some (windowSessionDispose g d)) g full.state inv cmd = raw := by
    simp only [Panes.breakPaneGrouped, Panes.withTarget, Id.run, Pure.pure, fromTarget, toTarget,
      plain, Bool.false_eq_true, ite_false, window, pane, fromSession, toSession, validName, indices, slot,
      beq_iff_eq, last, ite_true, raw, title]
    rfl
  have body : runWindowDispositionCore g full.state inv cmd d false = some raw := by
    simp [runWindowDispositionCore, dispositionInputGuard, spelling, guard, Panes.paneTransition, Panes.isZoomToggle,
      paneName, Panes.paneRunArgs, Panes.completePaneStep, Panes.decoratePaneStep, unzoomed, Panes.finish, execute, ok]
  intro rejected
  have marker := (dispatch_disposition_renumber_iff parsed tag targeted body ok).mp rejected
  exact Bool.ne_true_of_eq_false (breakExistingGrouped_noRenumberMarker g full.state st inv cmd src adjusted old index w p title d) marker

theorem dispatch_killMixed_renumber_iff {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {target : Find.FindState} {w : Window} {id : Nat} {layout : Floating.Layout}
    (parsed : prepare full argv = .ok cmd) (name : entryName cmd = bytes "kill-pane")
    (targeted : windowDispositionTarget params full inv cmd = some true)
    (safe : floatingUnsafeReason { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv cmd = none)
    (floating : w.floating = some layout)
    (resolved : let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
      resolveTarget (Panes.floatingTargetGiven g full.state cmd) full.state inv (Panes.flag cmd 't') .pane {} = .found target)
    (window : Panes.targetWindow full.state target = some w) (pane : target.pane = some id)
    (live : (paneIn w id).isSome = true) (last : w.panes.length = 1)
    (all : Panes.has cmd 'a' = false) (filter : Panes.has cmd 'f' = false) :
    let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
    dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      singleWindowRenumberInput (Panes.floatingTargetGiven g full.state cmd) full.state w.id params.deferWindowSizes = true := by
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let f := Panes.floatingTargetGiven g full.state cmd
  let d := params.deferWindowSizes
  have protects : windowSessionDispose g d = windowSessionDispose f d := rfl
  let raw := Panes.killMixed f full.state inv cmd target w id (some (windowSessionDispose f d))
  change resolveTarget f full.state inv (Panes.flag cmd 't') .pane {} = .found target at resolved
  change floatingUnsafeReason g full.state inv cmd = none at safe
  have facts := killMixed_renumberInput d resolved window pane live last all filter
  have tag : windowDispositionCommand (entryName cmd) = true := by rw [name]; decide +kernel
  have spelling : Panes.textOf (entryName cmd) = "kill-pane" := by rw [name]; decide +kernel
  have paneName : Panes.textOf (Panes.entryName cmd) = "kill-pane" := by simpa only [panes_entryName_eq] using spelling
  have zoom : Panes.zoomTarget f full.state inv cmd 't' .pane = some (target, w) := by
    simp [Panes.zoomTarget, resolved, window, bind, Option.bind, pure]
  have body : runWindowDispositionCore g full.state inv cmd d true = some raw := by
    have transition : Panes.floatTransition g full.state inv cmd (some (windowSessionDispose g d)) = some raw := by
      simp [Panes.floatTransition, paneName, show Panes.zoomTarget (Panes.floatingTargetGiven g full.state cmd)
        full.state inv cmd 't' .pane = some (target, w) from zoom, floating, pane, raw, protects, bind, Option.bind]
      rfl
    simp [runWindowDispositionCore, dispositionInputGuard, spelling, safe, Panes.runFloatingUnchecked,
      transition, Panes.finishFloating, paneName, Panes.finish, show raw.status = .ok from facts.1]
  rw [dispatch_disposition_renumber_iff parsed tag targeted body facts.1]
  exact Iff.of_eq (congrArg (· = true) facts.2)

private theorem zoomSizeEvents_noRenumberMarker (g : Given) (st : State) (old new : Window)
    (unfitted : Option Nat) :
    (Panes.zoomSizeEvents g st old new unfitted).contains (bytes Groups.renumberFailure) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨p, _, line⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hit)
  split at line <;> dsimp only at line <;> split at line
  all_goals first
    | exact (by decide +kernel : bytes "pane-resized" ≠ bytes Groups.renumberFailure) (Option.some.inj line)
    | cases line

private theorem leaveZoomEvents_noRenumberMarker (g : Given) (st : State) (w : Window) :
    (Panes.leaveZoomEvents g st w).contains (bytes Groups.renumberFailure) = false := by
  unfold Panes.leaveZoomEvents
  split
  · rw [List.contains_append, zoomSizeEvents_noRenumberMarker]
    decide +kernel
  · rfl

private theorem enterZoomEvents_noRenumberMarker (g : Given) (st : State) (old new : Window)
    (unfitted : Option Nat) :
    (Panes.enterZoomEvents g st old new unfitted).contains (bytes Groups.renumberFailure) = false := by
  unfold Panes.enterZoomEvents
  rw [List.contains_append, zoomSizeEvents_noRenumberMarker]
  decide +kernel

def mixedTransferWindow (g : Given) (st : State) (w : Window) : Window :=
  if w.floating.isSome then Panes.mixedUnzoom w (Panes.floatLayoutOf g st w) else Panes.unzoom w

def mixedTransferState (g : Given) (st : State) (src dst : Window) : State :=
  replaceWindow (replaceWindow st (mixedTransferWindow g st dst)) (mixedTransferWindow g st src)

def mixedTransferDestination (g : Given) (st : State) (dst : Window) : Floating.Layout :=
  (mixedTransferWindow g st dst).floating.getD (Panes.floatLayoutOf g st dst)

theorem joinMixed_renumberInput (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (src dst : Window) (source : Pane) (id : Nat) (deferExit : Bool)
    (distinct : src.id ≠ dst.id) (different : source.id ≠ id) (last : src.panes.length = 1)
    (plainId : (mixedTransferWindow g st src).id = src.id)
    (plainDst : (mixedTransferWindow g st dst).id = dst.id)
    (plainPanes : (mixedTransferWindow g st src).panes = src.panes)
    (modal : ((Panes.floatLayoutOf g st src).modal == some source.id ||
      (Panes.floatLayoutOf g st dst).modal == some id) = false)
    (tiled : (mixedTransferDestination g st dst).root.isFloat id = false)
    (full : Panes.has cmd 'f' = false)
    {size : Option Size} {splitRoot : Floating.Tree}
    (sizeFound : Panes.splitSize g (mixedTransferState g st src dst) inv cmd target
      ((((mixedTransferDestination g st dst).root.lookup id).map
        (fun (rect, _) => Floating.dimension rect (Panes.axis cmd))).getD 0) = some (.ok size))
    (splitFound : (mixedTransferDestination g st dst).root.splitTiled id st.nextPane
      (Panes.axis cmd) (Panes.has cmd 'b') size = some splitRoot)
    (ok : (Panes.joinMixed g st inv cmd target src dst source id
      (some (windowSessionDispose g deferExit))).status = .ok) :
    (Panes.joinMixed g st inv cmd target src dst source id
      (some (windowSessionDispose g deferExit))).events.contains (bytes Groups.renumberFailure) =
      transferRenumberInput g (mixedTransferState g st src dst) cmd target
        (mixedTransferWindow g st src) (mixedTransferWindow g st dst) source deferExit := by
  let origin := mixedTransferWindow g st src
  let dest := mixedTransferWindow g st dst
  let base := mixedTransferState g st src dst
  let backing := Panes.addFloatingSlot dest st.nextPane
    (Layout.insertPane id st.nextPane (Panes.has cmd 'b') dest.layout.paneIds)
  let dispose := some (windowSessionDispose g deferExit)
  let transfer := Panes.transferPaneGrouped g base cmd target origin dest source id backing dispose
  have bare : Panes.transferPaneForGroups g (mixedTransferState g st src dst) cmd target
      (mixedTransferWindow g st src) (mixedTransferWindow g st dst) source id
      (Panes.addFloatingSlot (mixedTransferWindow g st dst) st.nextPane
        (Layout.insertPane id st.nextPane (Panes.has cmd 'b') (mixedTransferWindow g st dst).layout.paneIds))
      (some (windowSessionDispose g deferExit)) = transfer := by
    simp only [Panes.transferPaneForGroups, Option.isSome_some, Bool.true_or, ite_true]
    rfl
  have distinctWindows : origin.id ≠ dest.id := by simpa only [origin, dest, plainId, plainDst] using distinct
  have sourceLast : origin.panes.length = 1 := by simpa only [origin, plainPanes] using last
  have report := transferPaneGrouped_renumberInput g base cmd target origin dest source id backing
    deferExit distinctWindows sourceLast
  change (transfer.status == .ok) = _ ∧ transfer.events.contains (bytes Groups.renumberFailure) = _ at report
  have originDiff : (src.id == dst.id) = false := by simp [distinct]
  have paneDiff : (source.id == id) = false := by simp [different]
  have originEq : (if src.floating.isSome then Panes.mixedUnzoom src (Panes.floatLayoutOf g st src)
      else Panes.unzoom src) = mixedTransferWindow g st src := rfl
  have destEq : (if dst.floating.isSome then Panes.mixedUnzoom dst (Panes.floatLayoutOf g st dst)
      else Panes.unzoom dst) = mixedTransferWindow g st dst := rfl
  have baseEq : replaceWindow (replaceWindow st (mixedTransferWindow g st dst)) (mixedTransferWindow g st src) =
      mixedTransferState g st src dst := rfl
  have layoutEq : (mixedTransferWindow g st dst).floating.getD (Panes.floatLayoutOf g st dst) =
      mixedTransferDestination g st dst := rfl
  unfold Panes.joinMixed at ok ⊢
  simp only [Id.run, Pure.pure, modal, Bool.false_eq_true, ite_false, originDiff, paneDiff,
    Panes.mixedSplitReference, originEq, destEq, baseEq, layoutEq,
    tiled, full, sizeFound] at ok ⊢
  rw [destEq] at ok ⊢
  by_cases hsb : Panes.scrollbarExtraReady g (mixedTransferState g st src dst)
      (mixedTransferWindow g st dst) id = true
  · simp only [hsb, Bool.not_true, Bool.false_eq_true, ite_false] at ok ⊢
    simp only [Panes.reserveMixedTile, full, Bool.false_eq_true, ite_false] at ok ⊢
    by_cases hnarrow : (Panes.axis cmd == .lr &&
        decide ((((mixedTransferDestination g st dst).root.lookup id).map (fun x => x.1.w)).getD 0 <
          max 3 (2 + Panes.scrollbarExtra g (mixedTransferState g st src dst)
            (mixedTransferWindow g st dst) id))) = true
    · simp [hnarrow, Panes.message] at ok
    simp only [hnarrow, Bool.false_eq_true, ite_false, splitFound, bare] at ok ⊢
    have success : (transfer.status == .ok) = true := by
      cases status : transfer.status <;> simp [status, Id.run, Pure.pure] at ok ⊢
    simp only [bne, success, Bool.not_true, Bool.false_eq_true, ite_false] at ok ⊢
    rw [success] at report
    cases present : windowById transfer.state dst.id with
    | none => simp [present, Panes.silentError] at ok
    | some live =>
      simp only [present, Id.run, Pure.pure, List.contains_append, leaveZoomEvents_noRenumberMarker,
        Bool.false_or, List.nil_append]
      simpa only [report.1.symm, Bool.true_and] using report.2
  · simp [hsb, Panes.outside] at ok

theorem decorateTransfer_renumberInput (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (raw : Step) (name : Panes.textOf (Panes.entryName cmd) = "join-pane" ∨
      Panes.textOf (Panes.entryName cmd) = "move-pane") (ok : raw.status = .ok)
    (normal : (Panes.zoomPlan (Panes.zoomTargetGiven g st cmd) st inv cmd).suppress = false) :
    let decorated := Panes.decoratePaneStep g st inv cmd raw
    decorated.status = .ok ∧
      decorated.events.contains (bytes Groups.renumberFailure) = raw.events.contains (bytes Groups.renumberFailure) := by
  have clean {α : Type} (xs : List α) (f : α → List Bytes)
      (none : ∀ x, (f x).contains (bytes Groups.renumberFailure) = false) :
      (xs.flatMap f).contains (bytes Groups.renumberFailure) = false := by
    induction xs with
    | nil => rfl
    | cons row rest ih => simp only [List.flatMap_cons, List.contains_append, none, ih, Bool.false_or]
  unfold Panes.decoratePaneStep
  split
  · exact ⟨ok, rfl⟩
  · let engine := Panes.zoomTargetGiven g st cmd
    let plan := Panes.zoomPlan engine st inv cmd
    let next := Panes.zoomResultState engine plan raw.state none
      (raw.state.keptRects.filter (!st.keptRects.contains ·))
    have cycleClean : (plan.cycle.flatMap fun w => Panes.leaveZoomEvents engine st w ++
        Panes.enterZoomEvents engine st (Panes.unzoom w) (Panes.zoom engine st (Panes.unzoom w))).contains
        (bytes Groups.renumberFailure) = false :=
      clean _ _ fun w => by rw [List.contains_append, leaveZoomEvents_noRenumberMarker,
        enterZoomEvents_noRenumberMarker]; rfl
    have leaveClean := clean plan.leave (Panes.leaveZoomEvents engine st) (leaveZoomEvents_noRenumberMarker engine st)
    have enterClean : (plan.resume.flatMap fun id => ((windowById next id).filter (·.zoom.isSome)).toList.flatMap
        (fun w => Panes.enterZoomEvents engine next (Panes.unzoom w) w none)).contains
        (bytes Groups.renumberFailure) = false :=
      clean _ _ fun _ => clean _ _ fun w => enterZoomEvents_noRenumberMarker engine next (Panes.unzoom w) w none
    have place (name : String) (other : name ≠ "split-window") (resize : name ≠ "resize-window")
        (enter : List Bytes) (absent : enter.contains (bytes Groups.renumberFailure) = false) :
        (Panes.placeZoomEvents name raw.events enter).contains (bytes Groups.renumberFailure) =
          raw.events.contains (bytes Groups.renumberFailure) := by
      unfold Panes.placeZoomEvents
      by_cases empty : enter.isEmpty = true
      · simp [empty]
      · simp only [empty, beq_iff_eq, other, resize, Bool.false_eq_true, ite_false,
          List.contains_append, absent, Bool.or_false]
    have facts : Panes.textOf (Panes.entryName cmd) ≠ "split-window" ∧
        Panes.textOf (Panes.entryName cmd) ≠ "resize-window" := by
      rcases name with eq | eq <;> rw [eq] <;> decide +kernel
    change (Panes.finishZoomPlan engine st inv cmd plan raw).status = .ok ∧ _
    have different : (Panes.textOf (Panes.entryName cmd) == "split-window") = false := by simp [facts.1]
    have noSuppress : plan.suppress = false := normal
    simp only [Panes.finishZoomPlan, ok, normal, noSuppress, Bool.false_eq_true, ite_false, bne, beq_self_eq_true,
      Bool.not_true, Bool.and_false, ite_true, different, Bool.false_and, Id.run, Pure.pure]
    refine ⟨by first | rfl | trivial, ?_⟩
    rw [List.contains_append, List.contains_append]
    change ((plan.cycle.flatMap _).contains _ || (plan.leave.flatMap _).contains _ ||
      (Panes.placeZoomEvents _ raw.events (plan.resume.flatMap _)).contains _) = _
    rw [cycleClean, leaveClean, place _ facts.1 facts.2 _ enterClean]
    rfl

theorem dispatch_mixedTransfer_renumber_iff {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {g engine : Given} {target : Find.FindState}
    {src dst : Window} {source : Pane} {id : Nat} {size : Option Size} {root : Floating.Tree}
    (parsed : prepare full argv = .ok cmd)
    (name : entryName cmd = bytes "join-pane" ∨ entryName cmd = bytes "move-pane")
    (routed : windowDispositionTarget params full inv cmd = some true)
    (given : g = { givenForCommand params full inv cmd with guardGroupRenumber := true })
    (_floats : engine = Panes.floatingTargetGiven g full.state cmd)
    (safe : floatingUnsafeReason g full.state inv cmd = none)
    (traversed : Panes.floatTransition g full.state inv cmd
        (some (windowSessionDispose g params.deferWindowSizes)) =
      some (Panes.joinMixed engine full.state inv cmd target src dst source id
        (some (windowSessionDispose engine params.deferWindowSizes))))
    (distinct : src.id ≠ dst.id) (different : source.id ≠ id) (last : src.panes.length = 1)
    (plainSrc : (mixedTransferWindow engine full.state src).id = src.id)
    (plainDst : (mixedTransferWindow engine full.state dst).id = dst.id)
    (plainPanes : (mixedTransferWindow engine full.state src).panes = src.panes)
    (modal : ((Panes.floatLayoutOf engine full.state src).modal == some source.id ||
      (Panes.floatLayoutOf engine full.state dst).modal == some id) = false)
    (tiled : (mixedTransferDestination engine full.state dst).root.isFloat id = false)
    (whole : Panes.has cmd 'f' = false)
    (sizeFound : Panes.splitSize engine (mixedTransferState engine full.state src dst) inv cmd target
      ((((mixedTransferDestination engine full.state dst).root.lookup id).map
        (fun (rect, _) => Floating.dimension rect (Panes.axis cmd))).getD 0) = some (.ok size))
    (splitFound : (mixedTransferDestination engine full.state dst).root.splitTiled id full.state.nextPane
      (Panes.axis cmd) (Panes.has cmd 'b') size = some root)
    (ok : (Panes.joinMixed engine full.state inv cmd target src dst source id
      (some (windowSessionDispose engine params.deferWindowSizes))).status = .ok) :
    dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      ∃ index state sid, FirstBlockedRekey engine
        (transferRenumberVisits engine (mixedTransferState engine full.state src dst) cmd target
          (mixedTransferWindow engine full.state src) (mixedTransferWindow engine full.state dst)
          source params.deferWindowSizes) index state sid := by
  rw [given] at safe traversed
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let d := params.deferWindowSizes
  let raw := Panes.joinMixed engine full.state inv cmd target src dst source id (some (windowSessionDispose engine d))
  have tag : windowDispositionCommand (entryName cmd) = true := by
    rcases name with eq | eq <;> rw [eq] <;> decide +kernel
  have body : runWindowDispositionCore g full.state inv cmd d true = some raw := by
    change floatingUnsafeReason g full.state inv cmd = none at safe
    change Panes.floatTransition g full.state inv cmd (some (windowSessionDispose g d)) = some raw at traversed
    rcases name with eq | eq
    all_goals
      have spelling : Panes.textOf (entryName cmd) = "join-pane" ∨
          Panes.textOf (entryName cmd) = "move-pane" := by rw [eq]; decide +kernel
      rcases spelling with spelling | spelling <;>
        simp [runWindowDispositionCore, dispositionInputGuard, spelling, safe, Panes.runFloatingUnchecked,
          traversed, Panes.finishFloating, Panes.finish, show raw.status = .ok from ok]
  rw [dispatch_disposition_renumber_iff parsed tag routed body ok]
  rw [joinMixed_renumberInput engine full.state inv cmd target src dst source id d distinct different last
    plainSrc plainDst plainPanes modal tiled whole sizeFound splitFound ok]
  exact renumberVisitsBlocked_first_iff _ _

theorem dispatch_zoomedTransfer_renumber_iff {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd args : Parse.Cmd} {engine : Given} {target : Find.FindState}
    {src dst : Window} {source : Pane} {targetPane : Nat} {layout : Layout}
    (parsed : prepare full argv = .ok cmd)
    (name : entryName cmd = bytes "join-pane" ∨ entryName cmd = bytes "move-pane")
    (routed : windowDispositionTarget params full inv cmd = some false)
    (prepared : let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
      Panes.paneRunArgs g full.state inv cmd = (engine, args))
    (sameDisposal : let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
      windowSessionDispose g params.deferWindowSizes = windowSessionDispose engine params.deferWindowSizes)
    (placement : Panes.joinOrMoveGrouped (entryName cmd == bytes "move-pane")
        (some (windowSessionDispose engine params.deferWindowSizes)) engine full.state inv args =
      Panes.transferPaneGrouped engine full.state args target src dst source targetPane layout
        (some (windowSessionDispose engine params.deferWindowSizes)))
    (normal : let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
      (Panes.zoomPlan (Panes.zoomTargetGiven g full.state cmd) full.state inv cmd).suppress = false)
    (different : src.id ≠ dst.id) (last : src.panes.length = 1)
    (finishes : transferRemovalFinishes engine full.state args target src dst source params.deferWindowSizes = true) :
    dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      ∃ index state sid, FirstBlockedRekey engine
        (transferRenumberVisits engine full.state args target src dst source params.deferWindowSizes)
        index state sid := by
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let d := params.deferWindowSizes
  let raw := Panes.transferPaneGrouped engine full.state args target src dst source targetPane layout
    (some (windowSessionDispose engine d))
  let decorated := Panes.decoratePaneStep g full.state inv cmd raw
  have tag : windowDispositionCommand (entryName cmd) = true := by
    rcases name with eq | eq <;> rw [eq] <;> decide +kernel
  have spelling : Panes.textOf (Panes.entryName cmd) = "join-pane" ∨
      Panes.textOf (Panes.entryName cmd) = "move-pane" := by
    rw [← panes_entryName_eq]
    rcases name with eq | eq <;> rw [eq] <;> decide +kernel
  have facts := transferPaneGrouped_renumberInput engine full.state args target src dst source targetPane layout
    d different last
  change (raw.status == .ok) = _ ∧ raw.events.contains (bytes Groups.renumberFailure) = _ at facts
  rw [finishes] at facts
  have ok : raw.status = .ok := beq_iff_eq.mp facts.1
  have preserved := decorateTransfer_renumberInput g full.state inv cmd raw spelling ok normal
  change decorated.status = .ok ∧ _ at preserved
  have body : runWindowDispositionCore g full.state inv cmd d false = some decorated := by
    change Panes.paneRunArgs g full.state inv cmd = (engine, args) at prepared
    change windowSessionDispose g d = windowSessionDispose engine d at sameDisposal
    rcases name with eq | eq
    · have stated : Panes.textOf (entryName cmd) = "join-pane" := by rw [eq]; decide +kernel
      have paneName : Panes.textOf (Panes.entryName cmd) = "join-pane" := by simpa only [panes_entryName_eq] using stated
      have exec : Panes.joinOrMoveGrouped false (some (windowSessionDispose engine d)) engine full.state inv args = raw := by
        have nameTest : (entryName cmd == bytes "move-pane") = false := by rw [eq]; decide +kernel
        simpa only [nameTest] using placement
      simp [runWindowDispositionCore, dispositionInputGuard, stated, paneName, sameDisposal, Panes.paneTransition,
        Panes.isZoomToggle, prepared, Panes.completePaneStep, Panes.finish, ok, exec, decorated]
    · have stated : Panes.textOf (entryName cmd) = "move-pane" := by rw [eq]; decide +kernel
      have paneName : Panes.textOf (Panes.entryName cmd) = "move-pane" := by simpa only [panes_entryName_eq] using stated
      have exec : Panes.joinOrMoveGrouped true (some (windowSessionDispose engine d)) engine full.state inv args = raw := by
        have nameTest : (entryName cmd == bytes "move-pane") = true := by rw [eq]; decide +kernel
        simpa only [nameTest] using placement
      simp [runWindowDispositionCore, dispositionInputGuard, stated, paneName, sameDisposal, Panes.paneTransition,
        Panes.isZoomToggle, prepared, Panes.completePaneStep, Panes.finish, ok, exec, decorated]
  rw [dispatch_disposition_renumber_iff parsed tag routed body preserved.1, preserved.2]
  rw [show raw.events.contains (bytes Groups.renumberFailure) =
    transferRenumberInput engine full.state args target src dst source d by
    simpa only [Bool.true_and] using facts.2]
  exact renumberVisitsBlocked_first_iff _ _

def LastPaneRemovalReady (g : Given) (st : State) (cmd : Parse.Cmd) (target : Find.FindState)
    (src dst : Window) (source : Pane) (deferExit : Bool) : Prop :=
  let selected := (transferLinkRemovalStart st cmd target dst source).1
  ∃ view, windowLinkRemovals g selected src.id true (some (windowSessionDispose g deferExit)) = .ok view ∧
    let released := (Sessions.releaseWindow view.1 src.id).1
    windowById released src.id = none ∧
    (∃ live, windowById released dst.id = some live) ∧
    (∃ saved, st.options.panes.find? (·.id == source.id) = some saved)

theorem transferRemovalFinishes_iff (g : Given) (st : State) (cmd : Parse.Cmd) (target : Find.FindState)
    (src dst : Window) (source : Pane) (deferExit : Bool) :
    transferRemovalFinishes g st cmd target src dst source deferExit = true ↔
      LastPaneRemovalReady g st cmd target src dst source deferExit := by
  unfold transferRemovalFinishes LastPaneRemovalReady
  dsimp only
  cases removed : windowLinkRemovals g (transferLinkRemovalStart st cmd target dst source).1
      src.id true (some (windowSessionDispose g deferExit)) with
  | error _ => simp [Except.toOption]
  | ok view =>
    simp only [Except.toOption, Option.any_some, Except.ok.injEq, exists_eq_left',
      Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none, and_assoc]

private theorem replaceWindow_present {st : State} {w : Window}
    (present : ∃ old, windowById st w.id = some old) :
    (windowById (replaceWindow st w) w.id).isSome = true := by
  obtain ⟨old, found⟩ := present
  have oldMem : old ∈ st.windows := List.mem_of_find?_eq_some found
  have oldId : old.id = w.id := beq_iff_eq.mp (List.find?_some (p := fun row : Window => row.id == w.id) found)
  unfold windowById
  apply List.find?_isSome.mpr
  refine ⟨w, ?_, by simp⟩
  exact List.mem_map.mpr ⟨old, oldMem, by simp [oldId]⟩

private theorem transferPaneGrouped_destination_of_ready (g : Given) (st : State) (cmd : Parse.Cmd)
    (target : Find.FindState) (src dst : Window) (source : Pane) (id : Nat) (layout : Layout)
    (deferExit : Bool) (distinct : src.id ≠ dst.id) (last : src.panes.length = 1)
    (ready : LastPaneRemovalReady g st cmd target src dst source deferExit) :
    (windowById (Panes.transferPaneGrouped g st cmd target src dst source id layout
      (some (windowSessionDispose g deferExit))).state dst.id).isSome = true := by
  let pre := (transferLinkRemovalStart st cmd target dst source).1
  obtain ⟨view, visits, after, events, projected, killed, released, _⟩ :=
    projectedWindowKill g pre src.id deferExit
  obtain ⟨actual, ran, gone, ⟨live, found⟩, ⟨saved, savedPane⟩⟩ := ready
  change windowLinkRemovals g pre src.id true (some (windowSessionDispose g deferExit)) = _ at ran
  rw [projected] at ran
  cases ran
  rw [← released] at gone found
  have liveId : live.id = dst.id := beq_iff_eq.mp (List.find?_some (p := fun row : Window => row.id == dst.id) found)
  have distinctTest : (src.id == dst.id) = false := by simp [distinct]
  have lastTest : (src.panes.length != 1) = false := by simp [last]
  simp only [Panes.transferPaneGrouped, distinctTest, lastTest, Bool.false_or, Bool.false_eq_true, ite_false,
    Id.run, Pure.pure]
  conv in (occs := *) (Groups.killWindowId g _ src.id true _) =>
    arg 2
    change pre
  simp only [killed, gone, found, savedPane, Option.isSome_none, Bool.false_eq_true, ite_false]
  generalize draftEq : Panes.transferLayoutPane live _ source id (Panes.has cmd 'b') = draft
  have draftId : draft.id = dst.id := by rw [← draftEq]; exact liveId
  have kept {mid : State} {w : Window} (idEq : w.id = dst.id) (same : mid.windows = after.windows) :
      (windowById (replaceWindow mid w) dst.id).isSome = true := by
    rw [← idEq]
    apply replaceWindow_present
    refine ⟨live, ?_⟩
    unfold windowById
    rw [same, idEq]
    exact found
  cases keepFocus : Panes.transferKeepsFocus cmd dst source.id with
  | true => exact kept draftId rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    unfold Panes.activate
    split <;> exact kept draftId rfl

theorem joinMixed_ok_of_ready (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (src dst : Window) (source : Pane) (id : Nat) (deferExit : Bool)
    (distinct : src.id ≠ dst.id) (different : source.id ≠ id) (last : src.panes.length = 1)
    (plainSrc : (mixedTransferWindow g st src).id = src.id)
    (plainDst : (mixedTransferWindow g st dst).id = dst.id)
    (plainPanes : (mixedTransferWindow g st src).panes = src.panes)
    (modal : ((Panes.floatLayoutOf g st src).modal == some source.id ||
      (Panes.floatLayoutOf g st dst).modal == some id) = false)
    (tiled : (mixedTransferDestination g st dst).root.isFloat id = false)
    (whole : Panes.has cmd 'f' = false) {size : Option Size} {root : Floating.Tree}
    (sizeFound : Panes.splitSize g (mixedTransferState g st src dst) inv cmd target
      ((((mixedTransferDestination g st dst).root.lookup id).map
        (fun (r, _) => Floating.dimension r (Panes.axis cmd))).getD 0) = some (.ok size))
    (sbReady : Panes.scrollbarExtraReady g (mixedTransferState g st src dst)
      (mixedTransferWindow g st dst) id = true)
    (reserved : Panes.reserveMixedTile g (mixedTransferState g st src dst)
      (mixedTransferWindow g st dst) cmd (mixedTransferDestination g st dst).root id st.nextPane size = some root)
    (ready : LastPaneRemovalReady g (mixedTransferState g st src dst) cmd target
      (mixedTransferWindow g st src) (mixedTransferWindow g st dst) source deferExit) :
    (Panes.joinMixed g st inv cmd target src dst source id (some (windowSessionDispose g deferExit))).status = .ok := by
  let origin := mixedTransferWindow g st src
  let dest := mixedTransferWindow g st dst
  let base := mixedTransferState g st src dst
  let backing := Panes.addFloatingSlot dest st.nextPane
    (Layout.insertPane id st.nextPane (Panes.has cmd 'b') dest.layout.paneIds)
  let dispose := some (windowSessionDispose g deferExit)
  let transfer := Panes.transferPaneGrouped g base cmd target origin dest source id backing dispose
  have distinctWindows : origin.id ≠ dest.id := by simpa only [origin, dest, plainSrc, plainDst] using distinct
  have sourceLast : origin.panes.length = 1 := by simpa only [origin, plainPanes] using last
  have finishes := (transferRemovalFinishes_iff g base cmd target origin dest source deferExit).mpr ready
  have facts := (transferPaneGrouped_renumberInput g base cmd target origin dest source id backing
    deferExit distinctWindows sourceLast).1
  change (transfer.status == .ok) = _ at facts
  rw [finishes] at facts
  have okay : transfer.status = .ok := beq_iff_eq.mp facts
  have present := transferPaneGrouped_destination_of_ready g base cmd target origin dest source id backing
    deferExit distinctWindows sourceLast ready
  change (windowById transfer.state dest.id).isSome = true at present
  rw [show dest.id = dst.id from plainDst] at present
  have bare : Panes.transferPaneForGroups g base cmd target origin dest source id backing
      (some (windowSessionDispose g deferExit)) = transfer := rfl
  have originDiff : (src.id == dst.id) = false := by simp [distinct]
  have paneDiff : (source.id == id) = false := by simp [different]
  have originEq : (if src.floating.isSome then Panes.mixedUnzoom src (Panes.floatLayoutOf g st src)
      else Panes.unzoom src) = origin := rfl
  have destEq : (if dst.floating.isSome then Panes.mixedUnzoom dst (Panes.floatLayoutOf g st dst)
      else Panes.unzoom dst) = dest := rfl
  have baseEq : replaceWindow (replaceWindow st dest) origin = base := rfl
  have layoutEq : dest.floating.getD (Panes.floatLayoutOf g st dst) = mixedTransferDestination g st dst := rfl
  have backedEq : Panes.addFloatingSlot dest st.nextPane
      (Layout.insertPane id st.nextPane (Panes.has cmd 'b') dest.layout.paneIds) = backing := rfl
  obtain ⟨live, found⟩ := Option.isSome_iff_exists.mp present
  have sizeAtBase : Panes.splitSize g base inv cmd target
      ((((mixedTransferDestination g st dst).root.lookup id).map
        (fun (r, _) => Floating.dimension r (Panes.axis cmd))).getD 0) = some (.ok size) := sizeFound
  have sbAtBase : Panes.scrollbarExtraReady g base dest id = true := sbReady
  have reservedAtBase : Panes.reserveMixedTile g base dest cmd (mixedTransferDestination g st dst).root
      id st.nextPane size = some root := reserved
  simp only [Panes.joinMixed, Id.run, Pure.pure, modal, Bool.false_eq_true, ite_false, originDiff, paneDiff,
    Panes.mixedSplitReference, originEq, destEq, baseEq, layoutEq,
    tiled, whole, sizeAtBase]
  rw [destEq, sbAtBase]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, reservedAtBase, backedEq, bare, okay, bne,
    beq_self_eq_true, found]

theorem floatTransition_eq_joinMixed_of_targets {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {scope target : Find.FindState} {src dst : Window} {source : Pane} {deferExit : Bool}
    (name : Panes.textOf (Panes.entryName cmd) = "join-pane" ∨ Panes.textOf (Panes.entryName cmd) = "move-pane")
    (flags : Panes.textOf (Panes.entryName cmd) = "move-pane" →
      Panes.has cmd 'M' = false ∧ Panes.floatMoveFlags.any (Panes.has cmd) = false)
    (sourceTarget : Panes.zoomTarget (Panes.floatingTargetGiven g st cmd) st inv cmd 's' .pane { defaultMarked := true } =
      some (scope, src))
    (destTarget : Panes.zoomTarget (Panes.floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (target, dst))
    (pane : (scope.pane >>= paneIn src) = some source)
    (mixed : (src.floating.isNone && dst.floating.isNone) = false) :
    let engine := Panes.floatingTargetGiven g st cmd
    Panes.floatTransition g st inv cmd (some (windowSessionDispose g deferExit)) =
      some (Panes.joinMixed engine st inv cmd target src dst source (target.pane.getD dst.focus.active)
        (some (windowSessionDispose engine deferExit))) := by
  have floating : ¬ (src.floating = none ∧ dst.floating = none) := by
    rintro ⟨origin, destination⟩
    simp [origin, destination] at mixed
  have same : windowSessionDispose g deferExit =
      windowSessionDispose (Panes.floatingTargetGiven g st cmd) deferExit := rfl
  change scope.pane.bind (paneIn src) = some source at pane
  rcases name with join | move
  · simp [Panes.floatTransition, join, sourceTarget, destTarget, pane, floating, same, Bind.bind, Pure.pure]
  · obtain ⟨noMouse, noFloatMove⟩ := flags move
    simp [Panes.floatTransition, move, sourceTarget, destTarget, pane, floating, same, noMouse, noFloatMove, Bind.bind, Pure.pure]

theorem joinOrMoveGrouped_eq_transfer_of_split {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {scope target : Find.FindState} {src dst : Window} {source : Pane} {id : Nat}
    {size : Option Size} {layout : Layout} {move : Bool} {dispose : Option Groups.Dispose}
    (mark : (move && Panes.has cmd 'M') = false)
    (flags : (move && ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (Panes.has cmd)) = false)
    (sourceTarget : resolveTarget g st inv (Panes.flag cmd 's') .pane { defaultMarked := true } = .found scope)
    (destTarget : resolveTarget g st inv (Panes.flag cmd 't') .pane {} = .found target)
    (srcFound : Panes.targetWindow st scope = some src) (dstFound : Panes.targetWindow st target = some dst)
    (sourceFound : (scope.pane >>= paneIn src) = some source) (targetFound : target.pane = some id)
    (different : source.id ≠ id)
    (sizeFound : Panes.splitSize g st inv cmd target (Panes.splitReference g st dst cmd id) = some (.ok size))
    (sbReady : Panes.scrollbarExtraReady g st dst id = true)
    (space : Panes.splitHasSpace g st dst cmd id = true)
    (split : ({ dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds }).exec
      (Panes.splitCommand cmd id size) (Panes.scrollbarExtra g st dst) = .done layout) :
    Panes.joinOrMoveGrouped move dispose g st inv cmd =
      Panes.transferPaneGrouped g st cmd target src dst source id layout dispose := by
  have differentTest : (source.id == id) = false := by simp [different]
  simp only [Panes.joinOrMoveGrouped, Panes.withTarget, Panes.withWindow, sourceTarget, destTarget, dstFound, srcFound, sourceFound,
    targetFound, mark, flags, Bool.false_eq_true, ite_false, differentTest, sizeFound, sbReady, space, Bool.not_true,
    split, Id.run, Pure.pure]

theorem dispatch_mixedTransfer_renumber_iff_of_input {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {scope target : Find.FindState}
    {src dst : Window} {source : Pane} {size : Option Size} {root : Floating.Tree}
    (parsed : prepare full argv = .ok cmd)
    (name : entryName cmd = bytes "join-pane" ∨ entryName cmd = bytes "move-pane")
    (routed : windowDispositionTarget params full inv cmd = some true) :
    let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
    let engine := Panes.floatingTargetGiven g full.state cmd
    let id := target.pane.getD dst.focus.active
    let origin := mixedTransferWindow engine full.state src
    let destination := mixedTransferWindow engine full.state dst
    let base := mixedTransferState engine full.state src dst
    let geometry := mixedTransferDestination engine full.state dst
    (entryName cmd = bytes "move-pane" → Panes.has cmd 'M' = false ∧
      Panes.floatMoveFlags.any (Panes.has cmd) = false) →
    floatingUnsafeReason g full.state inv cmd = none →
    Panes.zoomTarget engine full.state inv cmd 's' .pane { defaultMarked := true } = some (scope, src) →
    Panes.zoomTarget engine full.state inv cmd 't' .pane = some (target, dst) →
    (scope.pane >>= paneIn src) = some source →
    (src.floating.isNone && dst.floating.isNone) = false →
    src.id ≠ dst.id → source.id ≠ id → src.panes.length = 1 →
    ((Panes.floatLayoutOf engine full.state src).modal == some source.id ||
      (Panes.floatLayoutOf engine full.state dst).modal == some id) = false →
    geometry.root.isFloat id = false → Panes.has cmd 'f' = false →
    Panes.splitSize engine base inv cmd target
      (((geometry.root.lookup id).map (fun (r, _) => Floating.dimension r (Panes.axis cmd))).getD 0) = some (.ok size) →
    geometry.root.splitTiled id full.state.nextPane (Panes.axis cmd) (Panes.has cmd 'b') size = some root →
    LastPaneRemovalReady engine base cmd target origin destination source params.deferWindowSizes →
    (dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      Panes.scrollbarExtraReady engine base destination id = true ∧
      (Panes.axis cmd == .lr &&
        decide ((((geometry.root.lookup id).map (fun x => x.1.w)).getD 0 <
          max 3 (2 + Panes.scrollbarExtra engine base destination id)))) = false ∧
      ∃ index state sid, FirstBlockedRekey engine
        (transferRenumberVisits engine base cmd target origin destination source params.deferWindowSizes) index state sid) := by
  intro g engine id origin destination base geometry flags safe sourceTarget destTarget pane mixed distinct different last
    modal tiled whole sizeFound splitFound ready
  have spelling : Panes.textOf (Panes.entryName cmd) = "join-pane" ∨
      Panes.textOf (Panes.entryName cmd) = "move-pane" := by
    rw [← panes_entryName_eq]
    rcases name with eq | eq <;> rw [eq] <;> decide +kernel
  have tag : windowDispositionCommand (entryName cmd) = true := by
    rcases name with eq | eq <;> rw [eq] <;> decide +kernel
  have moveFlags (isMove : Panes.textOf (Panes.entryName cmd) = "move-pane") :=
    flags (by
      rcases name with join | move
      · have notMove : Panes.textOf (Panes.entryName cmd) ≠ "move-pane" := by
          rw [← panes_entryName_eq, join]
          decide +kernel
        exact (notMove isMove).elim
      · exact move)
  have traversed := floatTransition_eq_joinMixed_of_targets (deferExit := params.deferWindowSizes)
    spelling moveFlags sourceTarget destTarget pane mixed
  have plainId (w : Window) : (mixedTransferWindow engine full.state w).id = w.id := by
    unfold mixedTransferWindow
    split
    · exact Panes.mixedUnzoom_id _ _
    · rfl
  have plainPanes : origin.panes = src.panes := by
    change (mixedTransferWindow engine full.state src).panes = _
    unfold mixedTransferWindow
    split
    · exact Panes.mixedUnzoom_panes _ _
    · rfl
  have originDiff : (src.id == dst.id) = false := by simp [distinct]
  have paneDiff : (source.id == id) = false := by simp [different]
  have originEq : (if src.floating.isSome then Panes.mixedUnzoom src (Panes.floatLayoutOf engine full.state src)
      else Panes.unzoom src) = origin := rfl
  have destEq : (if dst.floating.isSome then Panes.mixedUnzoom dst (Panes.floatLayoutOf engine full.state dst)
      else Panes.unzoom dst) = destination := rfl
  have baseEq : replaceWindow (replaceWindow full.state destination) origin = base := rfl
  have layoutEq : destination.floating.getD (Panes.floatLayoutOf engine full.state dst) = geometry := rfl
  have sizeAtBase : Panes.splitSize engine base inv cmd target
      (((geometry.root.lookup id).map (fun (r, _) => Floating.dimension r (Panes.axis cmd))).getD 0) =
      some (.ok size) := sizeFound
  have dispGuard : dispositionInputGuard g full.state inv cmd = none := by
    rcases name with eq | eq
    · have sp : Panes.textOf (entryName cmd) = "join-pane" := by rw [eq]; decide +kernel
      simp [dispositionInputGuard, sp]
    · have sp : Panes.textOf (entryName cmd) = "move-pane" := by rw [eq]; decide +kernel
      simp [dispositionInputGuard, sp]
  by_cases hsb : Panes.scrollbarExtraReady engine base destination id = true
  · by_cases hnarrow : (Panes.axis cmd == .lr &&
        decide ((((geometry.root.lookup id).map (fun x => x.1.w)).getD 0 <
          max 3 (2 + Panes.scrollbarExtra engine base destination id)))) = true
    · simp only [hsb, true_and, hnarrow, Bool.true_eq_false, false_and, iff_false]
      have resNone : Panes.reserveMixedTile engine base destination cmd geometry.root id full.state.nextPane size = none := by
        simp only [Panes.reserveMixedTile, whole, Bool.false_eq_true, ite_false, hnarrow, ite_true]
      let raw := Panes.joinMixed engine full.state inv cmd target src dst source id
        (some (windowSessionDispose engine params.deferWindowSizes))
      have rawEq : raw = { Panes.message base (bytes "size or position no space for a new pane") with
          events := Panes.leaveZoomEvents engine full.state dst ++ Panes.leaveZoomEvents engine full.state src } := by
        simp only [raw, Panes.joinMixed, Id.run, Pure.pure, modal, Bool.false_eq_true, ite_false, originDiff, paneDiff,
          Panes.mixedSplitReference, originEq, destEq, baseEq, layoutEq, tiled, whole, sizeAtBase]
        rw [destEq, hsb]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, resNone]
      let finished := Panes.finishFloating full.state (Panes.textOf (Panes.entryName cmd)) raw
      have body : runWindowDispositionCore g full.state inv cmd params.deferWindowSizes true = some finished := by
        have entrySpell : Panes.textOf (entryName cmd) = "join-pane" ∨ Panes.textOf (entryName cmd) = "move-pane" := by
          simpa only [panes_entryName_eq] using spelling
        rcases entrySpell with eq | eq <;>
          simp [runWindowDispositionCore, dispGuard, eq, Panes.runFloatingUnchecked, safe, traversed, finished, raw, engine, id]
      have errStatus : finished.status = .error := by
        simp only [finished, Panes.finishFloating, Panes.finish, rawEq, Panes.message]
        split <;> rfl
      have cleanEv : finished.events.contains (bytes Groups.renumberFailure) = false := by
        have notErr : ([bytes "command-error"]).contains (bytes Groups.renumberFailure) = false := by decide +kernel
        simp only [finished, Panes.finishFloating, Panes.finish, rawEq, Panes.message]
        split <;>
          simp only [List.contains_append, leaveZoomEvents_noRenumberMarker, Bool.false_or, notErr]
      exact dispatch_disposition_ne_renumber parsed tag routed body cleanEv (Or.inl errStatus)
    · have hasSpace : (Panes.axis cmd == .lr &&
          decide ((((geometry.root.lookup id).map (fun x => x.1.w)).getD 0 <
            max 3 (2 + Panes.scrollbarExtra engine base destination id)))) = false := Bool.eq_false_iff.mpr hnarrow
      simp only [hsb, hasSpace, true_and]
      have reserved : Panes.reserveMixedTile engine base destination cmd geometry.root id full.state.nextPane size = some root := by
        simp only [Panes.reserveMixedTile, whole, Bool.false_eq_true, ite_false, hasSpace, splitFound]
      have ok := joinMixed_ok_of_ready engine full.state inv cmd target src dst source id params.deferWindowSizes
        distinct different last (plainId src) (plainId dst) plainPanes modal tiled whole sizeFound hsb reserved ready
      exact dispatch_mixedTransfer_renumber_iff parsed name routed rfl rfl safe traversed distinct different last
        (plainId src) (plainId dst) plainPanes modal tiled whole sizeFound splitFound ok
  · have hsbF : Panes.scrollbarExtraReady engine base destination id = false := Bool.eq_false_iff.mpr hsb
    simp only [hsbF, Bool.false_eq_true, false_and, iff_false]
    let raw := Panes.joinMixed engine full.state inv cmd target src dst source id
      (some (windowSessionDispose engine params.deferWindowSizes))
    have rawEq : raw = Panes.outside full.state ScrollbarGeometry.missingReason := by
      simp only [raw, Panes.joinMixed, Id.run, Pure.pure, modal, Bool.false_eq_true, ite_false, originDiff, paneDiff,
        Panes.mixedSplitReference, originEq, destEq, baseEq, layoutEq, tiled, whole, sizeAtBase]
      rw [destEq, hsbF]
      simp only [Bool.not_false, ite_true]
    let finished := Panes.finishFloating full.state (Panes.textOf (Panes.entryName cmd)) raw
    have body : runWindowDispositionCore g full.state inv cmd params.deferWindowSizes true = some finished := by
      have entrySpell : Panes.textOf (entryName cmd) = "join-pane" ∨ Panes.textOf (entryName cmd) = "move-pane" := by
        simpa only [panes_entryName_eq] using spelling
      rcases entrySpell with eq | eq <;>
        simp [runWindowDispositionCore, dispGuard, eq, Panes.runFloatingUnchecked, safe, traversed, finished, raw, engine, id]
    have outStatus : finished.status = .outside (bytes ScrollbarGeometry.missingReason) := by
      simp [finished, Panes.finishFloating, Panes.finish, rawEq, Panes.outside]
    have cleanEv : finished.events.contains (bytes Groups.renumberFailure) = false := by
      simp [finished, Panes.finishFloating, Panes.finish, rawEq, Panes.outside]
    exact dispatch_disposition_ne_renumber parsed tag routed body cleanEv
      (Or.inr ⟨bytes ScrollbarGeometry.missingReason, outStatus, by decide +kernel⟩)

theorem dispatch_zoomedTransfer_renumber_iff_of_input {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {scope target : Find.FindState}
    {src dst : Window} {source : Pane} {id : Nat} {size : Option Size} {layout : Layout}
    (parsed : prepare full argv = .ok cmd)
    (name : entryName cmd = bytes "join-pane" ∨ entryName cmd = bytes "move-pane")
    (routed : windowDispositionTarget params full inv cmd = some false) :
    let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
    let engine := (Panes.paneRunArgs g full.state inv cmd).1
    let args := (Panes.paneRunArgs g full.state inv cmd).2
    ((entryName cmd == bytes "move-pane") && Panes.has args 'M') = false →
    ((entryName cmd == bytes "move-pane") && ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (Panes.has args)) = false →
    resolveTarget engine full.state inv (Panes.flag args 's') .pane { defaultMarked := true } = .found scope →
    resolveTarget engine full.state inv (Panes.flag args 't') .pane {} = .found target →
    Panes.targetWindow full.state scope = some src →
    Panes.targetWindow full.state target = some dst →
    (scope.pane >>= paneIn src) = some source →
    target.pane = some id →
    source.id ≠ id → src.id ≠ dst.id → src.panes.length = 1 →
    Panes.splitSize engine full.state inv args target (Panes.splitReference engine full.state dst args id) = some (.ok size) →
    Panes.splitHasSpace engine full.state dst args id = true →
    ({ dst.layout with next := full.state.nextPane, paneOrder := some dst.layout.paneIds }).exec
      (Panes.splitCommand args id size) (Panes.scrollbarExtra engine full.state dst) = .done layout →
    (Panes.zoomPlan (Panes.zoomTargetGiven g full.state cmd) full.state inv cmd).suppress = false →
    LastPaneRemovalReady engine full.state args target src dst source params.deferWindowSizes →
    (dispatch params full inv argv = .outside (bytes Groups.renumberFailure) ↔
      Panes.scrollbarExtraReady engine full.state dst id = true ∧
      ∃ index state sid, FirstBlockedRekey engine
        (transferRenumberVisits engine full.state args target src dst source params.deferWindowSizes) index state sid) := by
  intro g engine args mark flags sourceTarget destTarget srcFound dstFound sourceFound targetFound different distinct last
    sizeFound space split normal ready
  have prepared : Panes.paneRunArgs g full.state inv cmd = (engine, args) := (Prod.eta _).symm
  have catalog : g.catalog = engine.catalog := by
    change g.catalog = (Panes.paneRunArgs g full.state inv cmd).1.catalog
    unfold Panes.paneRunArgs
    split
    · rfl
    · split <;> rfl
  have sameDisposal : windowSessionDispose g params.deferWindowSizes =
      windowSessionDispose engine params.deferWindowSizes := by
    unfold windowSessionDispose Events.windowDispositionSwept Events.groupsSweep Clients.destroysUnattached
      Clients.sessionDisposer Clients.sessionDisposition Clients.eligibleUnattached Sessions.optionNumber
    rw [catalog]
  by_cases hsb : Panes.scrollbarExtraReady engine full.state dst id = true
  · simp only [hsb, true_and]
    have placement := joinOrMoveGrouped_eq_transfer_of_split
      (dispose := some (windowSessionDispose engine params.deferWindowSizes))
      mark flags sourceTarget destTarget srcFound dstFound sourceFound targetFound different sizeFound hsb space split
    have finishes := (transferRemovalFinishes_iff engine full.state args target src dst source
      params.deferWindowSizes).mpr ready
    exact dispatch_zoomedTransfer_renumber_iff parsed name routed prepared sameDisposal placement normal
      distinct last finishes
  · have hsbF : Panes.scrollbarExtraReady engine full.state dst id = false := Bool.eq_false_iff.mpr hsb
    simp only [hsbF, Bool.false_eq_true, false_and, iff_false]
    have differentTest : (source.id == id) = false := by simp [different]
    have execOut : Panes.joinOrMoveGrouped (entryName cmd == bytes "move-pane")
        (some (windowSessionDispose engine params.deferWindowSizes)) engine full.state inv args =
        Panes.outside full.state ScrollbarGeometry.missingReason := by
      simp only [Panes.joinOrMoveGrouped, Panes.withTarget, Panes.withWindow, sourceTarget, destTarget,
        dstFound, srcFound, sourceFound, targetFound, mark, flags, Bool.false_eq_true, ite_false,
        differentTest, sizeFound, hsbF, Bool.not_false, ite_true, Id.run, Pure.pure]
    have tag : windowDispositionCommand (entryName cmd) = true := by
      rcases name with eq | eq <;> rw [eq] <;> decide +kernel
    have noReject : (Panes.zoomPlan (Panes.zoomTargetGiven g full.state cmd) full.state inv cmd).rejectFloat = false := by
      rcases name with eq | eq
      · have pn : Panes.textOf (Panes.entryName cmd) = "join-pane" := by rw [← panes_entryName_eq, eq]; decide +kernel
        simp [Panes.zoomPlan, pn, Id.run, Pure.pure]
        repeat' first | rfl | split
      · have pn : Panes.textOf (Panes.entryName cmd) = "move-pane" := by rw [← panes_entryName_eq, eq]; decide +kernel
        simp [Panes.zoomPlan, pn, Id.run, Pure.pure]
        repeat' first | rfl | split
    let outStep : Step := { state := full.state, status := .outside (bytes ScrollbarGeometry.missingReason) }
    have body : runWindowDispositionCore g full.state inv cmd params.deferWindowSizes false = some outStep := by
      rcases name with eq | eq
      · have spelling : Panes.textOf (entryName cmd) = "join-pane" := by rw [eq]; decide +kernel
        have paneName : Panes.textOf (Panes.entryName cmd) = "join-pane" := by simpa only [panes_entryName_eq] using spelling
        have notMove : (entryName cmd == bytes "move-pane") = false := by rw [eq]; decide +kernel
        rw [notMove] at execOut
        simp [runWindowDispositionCore, dispositionInputGuard, spelling, Panes.paneTransition, Panes.isZoomToggle,
          paneName, prepared, Panes.completePaneStep, Panes.decoratePaneStep, Panes.finishZoomPlan, noReject,
          sameDisposal, Panes.finish, Panes.outside, execOut, outStep]
      · have spelling : Panes.textOf (entryName cmd) = "move-pane" := by rw [eq]; decide +kernel
        have paneName : Panes.textOf (Panes.entryName cmd) = "move-pane" := by simpa only [panes_entryName_eq] using spelling
        have isMove : (entryName cmd == bytes "move-pane") = true := by rw [eq]; decide +kernel
        rw [isMove] at execOut
        simp [runWindowDispositionCore, dispositionInputGuard, spelling, Panes.paneTransition, Panes.isZoomToggle,
          paneName, prepared, Panes.completePaneStep, Panes.decoratePaneStep, Panes.finishZoomPlan, noReject,
          sameDisposal, Panes.finish, Panes.outside, execOut, outStep]
    exact dispatch_disposition_ne_renumber parsed tag routed body rfl
      (Or.inr ⟨bytes ScrollbarGeometry.missingReason, rfl, by decide +kernel⟩)

end Tmuxspec.Server.Exec
