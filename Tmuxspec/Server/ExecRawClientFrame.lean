import Tmuxspec.Server.ExecDispositionThm
import Tmuxspec.Server.ClientsDispositionThm
import Tmuxspec.Server.SessionsWfThm

namespace Tmuxspec.Server.Exec.RawClientFrame

open Sessions (CommandM Outcomes)

abbrev Keeps (before after : State) : Prop :=
  (after.clients.map Client.created).Sublist (before.clients.map Client.created) ∧
    before.clock ≤ after.clock

theorem Keeps.refl (st : State) : Keeps st st :=
  ⟨List.Sublist.refl _, Nat.le_refl _⟩

theorem Keeps.trans {a b c : State} (first : Keeps a b) (last : Keeps b c) : Keeps a c :=
  ⟨last.1.trans first.1, Nat.le_trans first.2 last.2⟩

theorem Keeps.identity {before after : State} (frame : Keeps before after)
    (identity : Clients.ClientIdentityWF before) : Clients.ClientIdentityWF after := by
  refine ⟨frame.1.nodup identity.distinct, ?_⟩
  intro client found
  have stamped := frame.1.subset (List.mem_map_of_mem (f := Client.created) found)
  obtain ⟨old, member, same⟩ := List.mem_map.mp stamped
  rw [← same]
  exact Nat.le_trans (identity.bounded old member) frame.2

abbrev StepKeeps (st : State) (step : Step) : Prop :=
  Keeps st step.state

abbrev CommandKeeps {α : Type} (st : State) (result : CommandM α) (state : α → State) : Prop :=
  Outcomes result (fun value => Keeps st (state value)) (StepKeeps st)

abbrev DoesNotChangeClientIdentity {α : Type} (st : State) (result : CommandM α) : Prop :=
  Outcomes result (fun _ => True) (StepKeeps st)

theorem commandKeeps_trans {α : Type} {a b : State} {run : CommandM α} {state : α → State}
    (before : Keeps a b) (after : CommandKeeps b run state) : CommandKeeps a run state :=
  after.mono (fun _ h => before.trans h) (fun _ h => before.trans h)

theorem commandError_trans {α : Type} {a b : State} {run : CommandM α} {P : α → Prop}
    (before : Keeps a b) (after : Outcomes run P (StepKeeps b)) : Outcomes run P (StepKeeps a) :=
  after.mono (fun _ h => h) (fun _ h => before.trans h)

theorem commandKeeps_ok {α : Type} {st : State} {result : CommandM α} {state : α → State}
    {value : α} (kept : CommandKeeps st result state) (ran : result = .ok value) :
    Keeps st (state value) := by
  rw [ran] at kept
  exact kept

theorem commandKeeps_error {α : Type} {st : State} {result : CommandM α} {state : α → State}
    {failed : Step} (kept : CommandKeeps st result state) (ran : result = .error failed) :
    StepKeeps st failed := by
  rw [ran] at kept
  exact kept

theorem ordinaryFailure_keeps {st : State} {e : Step} (ordinary : Sessions.OrdinaryFailure st e) :
    StepKeeps st e := by
  rcases ordinary with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact Keeps.refl st

theorem finish_keeps {st : State} {run : CommandM Step} (h : CommandKeeps st run Step.state) :
    StepKeeps st (Sessions.finish run) :=
  Sessions.finish_outcomes h

theorem atomicOutside_keeps {st : State} {step : Step} (h : StepKeeps st step) :
    StepKeeps st (Sessions.atomicOutside st step) := by
  unfold Sessions.atomicOutside
  split
  · exact Keeps.refl st
  · exact h

theorem commandBoundary_keeps {st : State} {cmd : Parse.Cmd} {step : Step} (h : StepKeeps st step) :
    StepKeeps st (Sessions.commandBoundary st cmd step) := by
  unfold Sessions.commandBoundary
  split
  · exact Keeps.refl st
  · split
    · exact h
    · exact Keeps.refl st
  · exact h

theorem select_keeps (st : State) (s : Session) (index : Nat) : Keeps st (Sessions.select st s index).1 := by
  unfold Sessions.select
  split
  · exact Keeps.refl st
  · exact ⟨List.Sublist.refl _, Nat.le_succ _⟩

theorem recalculateWindow_keeps (g : Given) (step : Step) (id : Nat) :
    Keeps step.state (Sessions.recalculateWindow g step id).state := by
  unfold Sessions.recalculateWindow
  split
  · exact Keeps.refl step.state
  · split
    · exact Keeps.refl step.state
    · dsimp only
      split <;> exact Keeps.refl step.state

theorem recalculateSizes_keeps (g : Given) (step : Step) :
    Keeps step.state (Sessions.recalculateSizes g step).state := by
  have fold (ids : List Nat) (step : Step) :
      Keeps step.state (ids.foldl (Sessions.recalculateWindow g) step).state := by
    induction ids generalizing step with
    | nil => exact Keeps.refl _
    | cons id rest ih => exact (recalculateWindow_keeps g step id).trans (ih _)
  unfold Sessions.recalculateSizes
  split
  · exact fold _ _
  · exact Keeps.refl _

theorem releaseWindow_keeps (st : State) (id : Nat) (pin : Option Nat) :
    Keeps st (Sessions.releaseWindow st id pin).1 := by
  unfold Sessions.releaseWindow
  split <;> exact Keeps.refl st

theorem destroySession_keeps (st : State) (s : Session) (pin : Option Nat) :
    Keeps st (Sessions.destroySession st s pin).1 := by
  unfold Sessions.destroySession
  generalize Sessions.sessionLinkOrder s = links
  have fold (pending : List Winlink) (start : State × List String) :
      Keeps start.1 (pending.foldl (fun (state, events) link =>
        let linkedLater := (links.dropWhile (·.index != link.index)).drop 1
        let linkPin := if linkedLater.any (·.window == link.window) then some link.window else pin
        let (state, close) := Sessions.releaseWindow state link.window linkPin
        (state, events ++ ["window-unlinked"] ++ close)) start).1 := by
    induction pending generalizing start with
    | nil => exact Keeps.refl _
    | cons link rest ih =>
      obtain ⟨state, events⟩ := start
      exact (releaseWindow_keeps state link.window _).trans (ih _)
  exact fold links _

theorem dropLink_keeps (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    Keeps st (Sessions.dropLink st s l pin).1 := by
  unfold Sessions.dropLink
  exact releaseWindow_keeps _ _ _

theorem detach_keeps (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    Keeps st (Sessions.detach st s l pin).1 := by
  unfold Sessions.detach
  split
  · exact destroySession_keeps st s pin
  · let picked := if s.current == l.index then
        match ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true).filter (· != l.index) with
        | some idx => Sessions.select st s idx
        | none => (st, s, [])
      else (st, s, [])
    have live : Keeps st picked.1 := by
      unfold picked
      split
      · split
        · exact select_keeps _ _ _
        · exact Keeps.refl _
      · exact Keeps.refl _
    exact live.trans (dropLink_keeps picked.1 picked.2.1 l pin)

theorem renumber_keeps (g : Given) (st : State) (s : Session) :
    Keeps st (Sessions.renumber g st s) := by
  unfold Sessions.renumber
  dsimp only
  split <;> exact Keeps.refl st

theorem renumberIf_keeps (g : Given) (st : State) (id : Nat) : Keeps st (Sessions.renumberIf g st id) := by
  unfold Sessions.renumberIf
  split
  · split
    · exact renumber_keeps _ _ _
    · exact Keeps.refl _
  · exact Keeps.refl _

theorem disposeSessionClients_keeps (g : Given) (st : State) (sid : Nat) (deferExit : Bool) :
    Keeps st (Clients.disposeSessionClients g st sid deferExit).1 := by
  let edit := fun c => Clients.afterDisposition sid deferExit c (Clients.dispositionAction g st sid c)
  have preserves (old c : Client) (chosen : edit old = some c) : c.created = old.created := by
    unfold edit at chosen
    cases action : Clients.dispositionAction g st sid old with
    | keep | move _ => simp [action, Clients.afterDisposition] at chosen; cases chosen; rfl
    | exit =>
      cases deferExit <;> simp [action, Clients.afterDisposition] at chosen
      cases chosen
      rfl
  have sub (xs : List Client) :
      ((xs.filterMap edit).map Client.created).Sublist (xs.map Client.created) := by
    induction xs with
    | nil => exact .slnil
    | cons head tail ih =>
      cases chosen : edit head with
      | none => simpa [chosen] using ih.cons head.created
      | some next => simpa [chosen, preserves _ _ chosen] using ih.cons_cons head.created
  have clock (moves : List (Client × Nat)) (state : State) :
      state.clock ≤ (moves.foldl (fun state (_, id) => Clients.touchDispositionSession state id) state).clock := by
    induction moves generalizing state with
    | nil => exact Nat.le_refl _
    | cons row rest ih =>
      obtain ⟨client, target⟩ := row
      exact Nat.le_trans (Nat.le_succ _) (ih (Clients.touchDispositionSession state target))
  refine ⟨?_, ?_⟩
  · rw [(Clients.dispositionEdits g st sid deferExit).1]
    exact sub _
  · unfold Clients.disposeSessionClients
    dsimp only
    exact clock _ (Clients.recount { st with clients := Clients.dispositionClients g st sid deferExit })

abbrev DisposeKeeps (dispose : Option Groups.Dispose) : Prop :=
  match dispose with
  | none => True
  | some dispose => ∀ st sid pin, Keeps st (dispose st sid pin).1

theorem fold_keeps {α β : Type} (rows : List α) (state : β → State) (edit : β → α → β)
    (preserves : ∀ acc row, Keeps (state acc) (state (edit acc row))) (initial : β) :
    Keeps (state initial) (state (rows.foldl edit initial)) := by
  induction rows generalizing initial with
  | nil => exact Keeps.refl _
  | cons row rest ih => exact (preserves initial row).trans (ih _)

theorem foldM_keeps {α β : Type} (rows : List α) (state : β → State)
    (edit : β → α → CommandM β) (preserves : ∀ acc row, CommandKeeps (state acc) (edit acc row) state)
    (initial : β) : CommandKeeps (state initial) (rows.foldlM edit initial) state := by
  induction rows generalizing initial with
  | nil => exact Keeps.refl _
  | cons row rest ih =>
    exact (preserves initial row).bind fun after h => commandKeeps_trans h (ih after)

theorem ordinary_outcomes_keeps {α : Type} {st : State} {run : CommandM α} {P : α → Prop}
    (h : Outcomes run P (Sessions.OrdinaryFailure st)) :
    Outcomes run P (StepKeeps st) :=
  h.mono (fun _ valid => valid) (fun _ fail => ordinaryFailure_keeps fail)

theorem selectSlot_keeps (st : State) (s : Session) (index : Nat) :
    Keeps st (Groups.selectSlot st s index).1 := by
  unfold Groups.selectSlot
  split
  · split
    · exact Keeps.refl _
    · exact select_keeps st s index
  · exact Keeps.refl _

theorem drainLinks_keeps (st : State) (sid : Nat) (kept : List Winlink) (pin : Option Nat)
    (links : List Winlink) : Keeps st (Groups.drainLinks st sid kept pin links).1 := by
  induction links generalizing st with
  | nil => exact Keeps.refl _
  | cons link rest ih =>
    rw [Groups.drainLinks]
    exact (releaseWindow_keeps st link.window _).trans (ih _)

theorem rebuildPeer_keeps (st : State) (source recipient : Session) (pin : Option Nat) :
    Keeps st (Groups.rebuildPeer st source recipient pin).1 := by
  unfold Groups.rebuildPeer
  split
  · exact Keeps.refl _
  · exact drainLinks_keeps _ _ _ _ _

theorem syncOne_keeps (st : State) (src dst : Nat) (pin : Option Nat) :
    Keeps st (Groups.syncOne st src dst pin).1 := by
  unfold Groups.syncOne
  split
  · exact Keeps.refl _
  · split
    · rename_i source recipient _ _
      split
      · exact Keeps.refl _
      · have selected : Keeps st
            (((Groups.chooseOldCurrent source recipient).elim (st, []) (Groups.selectSlot st recipient)).1) := by
          cases Groups.chooseOldCurrent source recipient with
          | none => exact Keeps.refl _
          | some index => exact selectSlot_keeps st recipient index
        dsimp only
        split
        · exact selected.trans (rebuildPeer_keeps _ _ _ _)
        · exact selected
    · exact Keeps.refl _

theorem syncFrom_keeps (st : State) (sid : Nat) (pin : Option Nat := none) :
    Keeps st (Groups.syncFrom st sid pin).1 := by
  unfold Groups.syncFrom
  split
  · exact Keeps.refl _
  · rename_i owner _
    refine fold_keeps (Groups.peers st owner) Prod.fst (fun (state, events) peer =>
      let (next, emitted) := Groups.syncOne state sid peer.id pin
      (next, events ++ emitted)) ?_ (st, [])
    rintro ⟨state, events⟩ peer
    exact syncOne_keeps state sid peer.id pin

theorem syncTo_keeps (st : State) (sid : Nat) : Keeps st (Groups.syncTo st sid).1 := by
  unfold Groups.syncTo
  split
  · exact Keeps.refl _
  · split
    · exact Keeps.refl _
    · exact syncOne_keeps _ _ _ _

theorem destroyMember_keeps (st : State) (s : Session) (pin : Option Nat) :
    Keeps st (Groups.destroyMember st s pin).1 :=
  drainLinks_keeps _ _ _ _ _

private theorem keeps_of_created {a b : State}
    (same : b.clients.map Client.created = a.clients.map Client.created) (clock : a.clock ≤ b.clock) :
    Keeps a b :=
  ⟨same ▸ List.Sublist.refl _, clock⟩

private theorem keepsSteps (g : Given) (pin : Option Nat) (st0 : State) :
    Events.VisitSteps (Events.groupsSweep g pin) (Keeps st0) (fun _ => True) where
  dispose st sid c n a e := Events.sessionDisposer_moved g st sid c n a e
  clear _ _ before :=
    before.trans (keeps_of_created ((List.map_map ..).trans (List.map_congr_left fun _ _ => rfl)) (Nat.le_refl _))
  move st i c _ here _ before :=
    before.trans (keeps_of_created (Events.map_set_of_getElem? Client.created st.clients i c _ here rfl)
      (Nat.le_succ _))
  detach st i c here before :=
    before.trans (keeps_of_created (Events.map_set_of_getElem? Client.created st.clients i c _ here rfl)
      (Nat.le_refl _))
  exit st i c here before :=
    before.trans (keeps_of_created (Events.map_set_of_getElem? Client.created st.clients i c _ here rfl)
      (Nat.le_refl _))
  recount _ before := before.trans (keeps_of_created rfl (Nat.le_refl _))
  close st s _ _ before := ⟨before.trans (destroyMember_keeps st s pin), fun _ _ => trivial⟩
  moved _ _ _ _ _ := trivial
  marker _ _ := trivial

theorem windowSessionDispose_keeps (g : Given) (deferExit : Bool) :
    DisposeKeeps (some (windowSessionDispose g deferExit)) := by
  intro st sid pin
  have visited := (Events.visitSession_holds (keepsSteps g pin st) st sid
    (keeps_of_created ((List.map_map ..).trans (List.map_congr_left fun _ _ => rfl)) (Nat.le_refl _))).1
  have swept : Keeps st (Events.windowDispositionSwept g deferExit st sid pin).1 := by
    unfold Events.windowDispositionSwept
    rcases out : Events.visitSession (Events.groupsSweep g pin) st sid with ⟨after, events⟩
    rw [out] at visited
    dsimp only at visited ⊢
    have strand : (Events.strandClients after sid).clients.map Client.created =
        after.clients.map Client.created :=
      (List.map_map ..).trans (List.map_congr_left fun c _ => by
        by_cases here : c.session = some sid <;> simp [here, Clients.sessionExit])
    exact visited.trans ⟨((Events.retireClients_sublist _ _ _).map Client.created).trans
      (strand ▸ List.Sublist.refl _), Nat.le_refl _⟩
  let next := (Events.windowDispositionSwept g deferExit st sid pin).1
  have finish : Keeps next (Clients.finishDisposition next) := by
    constructor
    · simp only [Clients.finishDisposition, Clients.recount, List.map_map, Function.comp_def]
      exact List.Sublist.refl _
    · exact Nat.le_refl _
  exact swept.trans finish

theorem destroyCandidate_keeps (pin : Option Nat) (st : State) (victim : Nat)
    (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    CommandKeeps st (Groups.destroyCandidate pin st victim dispose) Prod.fst := by
  unfold Groups.destroyCandidate
  cases sessionById st victim with
  | none => exact Keeps.refl _
  | some s =>
    cases dispose with
    | none =>
      dsimp only
      split
      · exact Keeps.refl _
      · exact destroyMember_keeps _ _ _
    | some dispose =>
      have first := safe st s.id pin
      dsimp only [Groups.completeDisposition]
      split
      · exact first
      · exact first.trans (destroyMember_keeps _ _ _)

theorem destroyGroup_keeps (st : State) (s : Session) (pin : Option Nat)
    (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    CommandKeeps st (Groups.destroyGroup st s pin dispose) Prod.fst := by
  unfold Groups.destroyGroup
  apply foldM_keeps (state := Prod.fst)
  intro acc row
  exact (destroyCandidate_keeps pin acc.1 row.id dispose safe).bind fun pair earlier => earlier

theorem detachedSlot_keeps (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    Keeps st (Groups.detachedSlot st s l pin).1 := by
  unfold Groups.detachedSlot
  dsimp only
  generalize (if (Sessions.detach st s l pin).2.contains "session-window-changed" then
    (sessionById (Sessions.detach st s l pin).1 s.id).bind (fun live => linkAt live live.current)
    else none) = selected
  cases selected <;> exact detach_keeps _ _ _ _

theorem detachLink_keeps (st : State) (s : Session) (l : Winlink) (pin : Option Nat)
    (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    CommandKeeps st (Groups.detachLink st s l pin dispose) Prod.fst := by
  unfold Groups.detachLink
  split
  · exact destroyGroup_keeps _ _ _ _ safe
  · exact (detachedSlot_keeps st s l pin).trans (syncFrom_keeps _ _ _)

theorem renumberOne_keeps (g : Given) (st : State) (s : Session) :
    Keeps st (Groups.renumberOne g st s) := by
  unfold Groups.renumberOne
  dsimp only
  split
  · exact Keeps.refl _
  · split <;> exact renumber_keeps _ _ _

theorem renumberLocalIf_keeps (g : Given) (st : State) (sid : Nat) :
    Keeps st (Groups.renumberLocalIf g st sid) := by
  unfold Groups.renumberLocalIf
  split
  · exact Keeps.refl _
  · split
    · exact renumberOne_keeps _ _ _
    · exact Keeps.refl _

theorem renumberGroup_keeps (g : Given) (st : State) (sid : Nat) :
    Keeps st (Groups.renumberGroup g st sid) := by
  unfold Groups.renumberGroup
  split
  · exact Keeps.refl _
  · split
    · exact Keeps.refl _
    · exact fold_keeps _ id _ (renumberOne_keeps g) _

theorem killHosted_keeps (wid sid : Nat) (pin : Option Nat) (dispose : Option Groups.Dispose)
    (safe : DisposeKeeps dispose) (fuel : Nat) (st : State) :
    CommandKeeps st (Groups.killHosted wid sid pin dispose fuel st) Prod.fst := by
  induction fuel generalizing st with
  | zero => exact Keeps.refl _
  | succ fuel ih =>
    rw [Groups.killHosted]
    cases found : sessionById st sid with
    | none =>
      simp only [found]
      exact Keeps.refl _
    | some s =>
      simp only [found]
      split
      · rename_i link _
        refine (detachLink_keeps st s link pin dispose safe).bind fun pair former => ?_
        exact (commandKeeps_trans former (ih pair.1)).bind fun _ final => final
      · exact Keeps.refl _

theorem killWindowVisit_keeps (wid : Nat) (acc : State × List Groups.Event) (s : Session)
    (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    CommandKeeps acc.1 (Groups.killWindowVisit wid acc s dispose) Prod.fst := by
  unfold Groups.killWindowVisit
  dsimp only
  split
  · rename_i live found
    split
    · exact Keeps.refl _
    · exact (killHosted_keeps wid live.id (some wid) dispose safe live.links.length acc.1).bind
        fun _ ready => ready
  · exact Keeps.refl _

theorem rekeyVisited_keeps (g : Given) (renumber : Bool) (stage : State × List Groups.Event × Option Nat) :
    Keeps stage.1 (Groups.rekeyVisited g renumber stage).1 := by
  unfold Groups.rekeyVisited
  dsimp only
  split
  · cases stage.2.2
    · exact Keeps.refl _
    · exact renumberGroup_keeps _ _ _
  · exact Keeps.refl _

theorem groupKillWindowId_keeps (g : Given) (st : State) (wid : Nat) (renumber : Bool)
    (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    CommandKeeps st (Groups.killWindowId g st wid renumber dispose) Prod.fst := by
  unfold Groups.killWindowId
  have loop (acc : State × List Groups.Event) (row : Session) :
      CommandKeeps acc.1 ((Groups.killWindowVisit wid acc row dispose).map (Groups.rekeyVisited g renumber)) Prod.fst :=
    (killWindowVisit_keeps wid acc row dispose safe).map (fun stage ready => ready.trans (rekeyVisited_keeps g renumber stage))
  exact (foldM_keeps st.sessions Prod.fst _ loop (st, [])).bind fun pair ready =>
    ready.trans (releaseWindow_keeps pair.1 wid none)

end Tmuxspec.Server.Exec.RawClientFrame
