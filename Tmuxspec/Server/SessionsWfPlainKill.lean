import Tmuxspec.Server.SessionsWfPlainState
import Tmuxspec.Server.SessionsWfKillCommand

namespace Tmuxspec.Server.Sessions

def SafeAutomaticRenumber (g : Given) (st : State) : Prop :=
  AutomaticRenumberOff g st ∨ DistinctSessionWindows st

instance (g : Given) (st : State) : Decidable (SafeAutomaticRenumber g st) :=
  inferInstanceAs (Decidable (AutomaticRenumberOff g st ∨ DistinctSessionWindows st))

theorem SafeAutomaticRenumber.detach {g : Given} {st : State} {s : Session} {l : Winlink}
    {pin : Option Nat} (h : SafeAutomaticRenumber g st) (member : s ∈ st.sessions) :
    SafeAutomaticRenumber g (Sessions.detach st s l pin).1 :=
  h.imp (fun off => off.retained (detach_retains st s l pin)) (fun nd => detach_distinct nd member)

theorem SafeAutomaticRenumber.renumberIf {g : Given} {st : State} {id : Nat}
    (h : SafeAutomaticRenumber g st) : SafeAutomaticRenumber g (Sessions.renumberIf g st id) := by
  rcases h with off | nd
  · exact Or.inl (off.retained (renumberIf_retains g st id))
  · exact Or.inr (renumberIf_distinct nd)

theorem renumberCollision_distinct {g : Given} {st : State} {s : Session}
    (reg : RegistryWF st) (member : s ∈ st.sessions) (h : DistinctSessionWindows st) :
    renumberCollision g st s = false := by
  simp [renumberCollision, windowHistory_nodup (reg.sessionsValid s member).lastWindows.1 (h s member)]

theorem SafeAutomaticRenumber.noCollision {g : Given} {st : State} {id : Nat}
    (h : SafeAutomaticRenumber g st) (reg : RegistryWF st) (opts : OptionsMatch st) : renumberIfCollision g st id = false := by
  rcases h with off | nd
  · exact renumberIfCollision_inactive off opts
  · unfold renumberIfCollision
    cases got : sessionById st id with
    | none => rfl
    | some s => simp [renumberCollision_distinct reg (session_lookup got).1 nd]

theorem releaseWindow_distinct {st : State} {wid : Nat} {pin : Option Nat} (h : DistinctSessionWindows st) :
    DistinctSessionWindows (releaseWindow st wid pin).1 := by
  intro a ha
  exact h a ((releaseWindow_sessions st wid pin) ▸ ha)

theorem SafeAutomaticRenumber.releaseWindow {g : Given} {st : State} {wid : Nat} {pin : Option Nat}
    (h : SafeAutomaticRenumber g st) : SafeAutomaticRenumber g (Sessions.releaseWindow st wid pin).1 :=
  h.imp (fun off => off.retained (releaseWindow_retains st wid pin)) releaseWindow_distinct

theorem killFromSession_safeAutomatic {g : Given} {acc : State × List String} {s : Session} {wid : Nat}
    (h : SafeAutomaticRenumber g acc.1) : SafeAutomaticRenumber g (killFromSession s wid acc).1 := by
  unfold killFromSession
  induction s.links generalizing acc with
  | nil => exact h
  | cons l ls ih =>
    rw [List.foldl_cons]
    apply ih
    rcases acc with ⟨state, events⟩
    dsimp only
    by_cases victim : (l.window != wid) = true
    · simp only [victim, ite_true]
      exact h
    · simp only [victim]
      cases found : sessionById state s.id with
      | none => exact h
      | some actual =>
        simp only [Bool.false_eq_true, ite_false]
        exact h.detach (l := l) (pin := some wid) (session_lookup found).1

theorem killWindowId_safeAutomatic {g : Given} {st : State} {wid : Nat} {rekey : Bool}
    (h : SafeAutomaticRenumber g st) : SafeAutomaticRenumber g (killWindowId g st wid rekey).1 := by
  unfold killWindowId
  let visit := fun (acc : State × List String) (s : Session) =>
    let (state, events) := killFromSession s wid acc
    (if rekey then renumberIf g state s.id else state, events)
  have folded (ss : List Session) (acc : State × List String)
      (h : SafeAutomaticRenumber g acc.1) : SafeAutomaticRenumber g (ss.foldl visit acc).1 := by
    induction ss generalizing acc with
    | nil => exact h
    | cons s ss ih =>
      rw [List.foldl_cons]
      apply ih
      have stage := killFromSession_safeAutomatic (s := s) (wid := wid) h
      cases finished : killFromSession s wid acc with
      | mk state events =>
        rw [finished] at stage
        cases rekey with
        | false => simpa [visit, finished] using stage
        | true => simpa [visit, finished] using stage.renumberIf (id := s.id)
  exact (folded (sessionsLinking st wid) (st, []) h).releaseWindow

theorem renumberFold_noCollision (g : Given) (ss : List Session) (st : State)
    (wf : WellFormed st) (h : SafeAutomaticRenumber g st) :
    renumberFoldCollision g ss st = false := by
  induction ss generalizing st with
  | nil => rfl
  | cons s ss ih =>
    have safe := h.noCollision (id := s.id) wf.toRegistryWF wf.optionsMatch
    have next := (renumberIf_open (OpenWF.of_wellFormed wf []) safe).1.close
    simp only [renumberFoldCollision, safe, Bool.false_or]
    exact ih _ next h.renumberIf

theorem killWindowFold_noCollision (g : Given) (wid : Nat) (ss : List Session)
    (acc : State × List String) (wf : OpenWF acc.1 [wid])
    (unique : (ss.map Session.id).Nodup)
    (member : ∀ s ∈ ss, s ∈ acc.1.sessions)
    (free : ∀ s ∈ ss, s.links.all (·.window == wid) = true → dispositionNeeded acc.1 s = false)
    (h : SafeAutomaticRenumber g acc.1) :
    killWindowFoldCollision g wid true ss acc = false := by
  induction ss generalizing acc with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨unused, tail⟩ := List.nodup_cons.mp unique
    have killed := killFromSession_open s wid acc wf (member s (by simp)) (free s (by simp))
    let stage := killFromSession s wid acc
    have stageSafe := killFromSession_safeAutomatic (s := s) (wid := wid) h
    have safe := stageSafe.noCollision (id := s.id) killed.1.registry killed.1.options
    have rekeyed := renumberIf_open killed.1 safe
    let next : State × List String := (renumberIf g stage.1 s.id, stage.2)
    have stable := killed.2.1.trans rekeyed.2.1
    have clients : next.1.clients = acc.1.clients := rekeyed.2.2.trans killed.2.2
    have rest : killWindowFoldCollision g wid true ss next = false := by
      apply ih next rekeyed.1 tail _ _ stageSafe.renumberIf
      · intro a ha
        have ne : a.id ≠ s.id := fun eq => unused (eq ▸ List.mem_map_of_mem (f := Session.id) ha)
        exact (stable a ne).mpr (member a (List.mem_cons_of_mem _ ha))
      · intro a ha all
        unfold dispositionNeeded
        rw [clients]
        exact free a (List.mem_cons_of_mem _ ha) all
    change (renumberIfCollision g stage.1 s.id || killWindowFoldCollision g wid true ss next) = false
    exact Bool.or_eq_false_iff.mpr ⟨safe, rest⟩

theorem killWindowId_noCollision (g : Given) (st : State) (wid : Nat)
    (wf : WellFormed st) (free : CanRemoveWindow st wid) (h : SafeAutomaticRenumber g st) :
    killWindowIdCollision g st wid true = false := by
  apply killWindowFold_noCollision g wid _ (st, []) (OpenWF.of_wellFormed wf [wid])
  · exact (List.filter_sublist.map _).nodup wf.sessionIds
  · exact fun s hs => (List.mem_filter.mp hs).1
  · exact free
  · exact h

theorem killOthers_safeAutomatic (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (sid wid : Nat)
    (fuel : Nat) (st : State) (events : List String) (h : SafeAutomaticRenumber g st) :
    Outcomes (killOthers g inv cmd sid wid fuel st events) (fun a => SafeAutomaticRenumber g a.1)
      DeferredOutside := by
  induction fuel generalizing st events with
  | zero => exact h
  | succ fuel ih =>
    rw [killOthers]
    split
    next s found =>
      refine (outcomes_findSomeM (f := fun link : Winlink => do
        let matching ← matchesFilter g st { inv with client := none } (windowScope st s link) (flag cmd 'f')
        return if matching then some link else none) _ ?_).bind ?_
      · intro link
        refine (matchesFilter_deferred ..).bind fun matching _ => ?_
        cases matching <;> trivial
      · intro hit _
        cases hit with
        | none => exact h
        | some l =>
          exact (canKill_outcomes st l.window).bind fun _ _ => ih _ _ (killWindowId_safeAutomatic h)
    · exact h

theorem removeProtectedLinks_safeAutomatic (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (st : State) (events : List String) (h : SafeAutomaticRenumber g st) :
    Outcomes (removeProtectedLinks g inv cmd sid wid st events) (fun a => SafeAutomaticRenumber g a.1)
      DeferredOutside := by
  unfold removeProtectedLinks
  split
  · exact h
  next s found =>
    refine (outcomes_mapM _ (fun link =>
      matchesFilter_deferred g st { inv with client := none } (windowScope st s link) (flag cmd 'f'))).bind fun matching _ => ?_
    split
    · exact (canKill_outcomes st wid).bind fun _ _ => killWindowId_safeAutomatic h
    · exact h

theorem killCommandCollision_noCollision (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (h : SafeAutomaticRenumber g st) :
    killCommandCollision g st inv cmd = false := by
  unfold killCommandCollision
  cases found : resolve g st inv (flag cmd 't') .window with
  | error e => simp [bind, Except.bind, Except.toOption]
  | ok target =>
    simp only [bind, Except.bind]
    by_cases invalid : (has cmd 'f' && !has cmd 'a') = true
    · simp [invalid, pure, Except.pure, Except.toOption]
    · simp only [invalid]
      by_cases one : (!has cmd 'a') = true
      · simp only [one, ite_true]
        cases got : require st target.window with
        | error e => simp [Except.toOption]
        | ok wid =>
          simp only
          cases allowed : canKill st wid with
          | error e => simp [Except.toOption]
          | ok _ =>
            simp only [pure, Except.pure, Except.toOption]
            have facts := canKill_outcomes st wid
            rw [allowed] at facts
            exact killWindowId_noCollision g st wid wf facts h
      · simp only [one]
        cases got : resolvedSession st target with
        | error e => simp [Except.toOption]
        | ok s =>
          simp only
          cases gotLink : resolvedLink st s target with
          | error e => simp [Except.toOption]
          | ok l =>
            simp only
            by_cases only : (s.links.length == 1) = true
            · simp [only, pure, Except.pure, Except.toOption]
            · simp only [only]
              cases killed : killOthers g inv cmd s.id l.window s.links.length st [] with
              | error e => simp [Except.toOption]
              | ok out =>
                rcases out with ⟨state, events⟩
                simp only
                have midWf := killOthers_wf g inv cmd s.id l.window s.links.length st [] wf
                have midSafe := killOthers_safeAutomatic g inv cmd s.id l.window s.links.length st [] h
                rw [killed] at midWf midSafe
                cases kept : removeProtectedLinks g inv cmd s.id l.window state events with
                | error e => simp [Except.toOption]
                | ok out =>
                  rcases out with ⟨final, _⟩
                  simp only [pure, Except.pure, Except.toOption]
                  have finalWf := removeProtectedLinks_wf g inv cmd s.id l.window state events midWf
                  have finalSafe := removeProtectedLinks_safeAutomatic g inv cmd s.id l.window state events midSafe
                  rw [kept] at finalWf finalSafe
                  exact renumberFold_noCollision g final.sessions final finalWf finalSafe

end Tmuxspec.Server.Sessions
