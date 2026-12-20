import Tmuxspec.Server.GroupsCreationThm

namespace Tmuxspec.Server.Groups

open Sessions
open Parse (bytes)

theorem createPlainSession_live (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Option Session) (name winName : Option Bytes) (before : Live st)
    (available : ∀ n, name = some n → sessionByName st n = none) :
    Outcomes (createSession g st inv cmd target name winName) (fun step => Live step.state)
      (fun e => Live (atomicOutside st e).state) := by
  unfold createSession
  refine ((sessionDirectories_outcomes g st inv cmd target).mono
    (fun _ h => h) (fun _ e => creationFailure_live before e)).bind fun ⟨sessionPath, panePath⟩ _ => ?_
  refine ((sessionDimensions_outcomes g st cmd inv).mono
    (fun _ h => h) (fun _ e => creationFailure_live before e)).bind fun size _ => ?_
  let environment := newSessionEnvironment g st inv cmd
  have spawn (id : Nat) (n : Bytes) (fresh : st.nextSession ≤ id) (unused : sessionByName st n = none) :
      let (grown, s) := allocateSession st id n size sessionPath environment
      Outcomes (do
        let (grown, s, l, events) ←
          (spawnWindow g grown s (newSessionWindowRequest g st inv cmd panePath winName (positionals cmd))).mapError
            fun failed => {failed with state := discardSessionTree failed.state id}
        let (change, attached) := Clients.attachNewSession g grown inv cmd s.id
        let grown := change.state
        let atLink := fromLink grown s l
        let step := ok grown (events ++ ["session-created"] ++ attached ++ ["after-new-session"])
        printNewSessionResult g st inv cmd (windowScope grown s l)
          {step with current := if has cmd 'd' then none else some atLink})
        (fun step => Live step.state) (fun e => Live (atomicOutside st e).state) := by
    dsimp only
    refine (groupsOK_releaseNewSession g st id n size sessionPath before.1.close before.2 fresh unused
      cmd winName (positionals cmd) environment inv panePath).bind fun ⟨_, s, _, _⟩ live => ?_
    exact (printNewSessionResult_outcomes ..).mono
      (fun _ h => h.1.symm ▸ attachNewSession_live live g inv cmd s.id) (fun _ later => by
      obtain ⟨_, _, rfl⟩ := later
      exact before)
  cases name with
  | none => exact spawn _ _ (freshName_spec st).1 (freshName_spec st).2
  | some n => exact spawn _ n (Nat.le_refl _) (available n rfl)

theorem createSessionIfFresh_live (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (name winName : Option Bytes) (before : Live st) :
    Outcomes (createSessionIfFresh g st inv cmd target name winName) (fun step => Live step.state)
      (fun e => Live (atomicOutside st e).state) := by
  have ready : ∀ name, (∀ n, name = some n → sessionByName st n = none) →
      Outcomes (do
        if has cmd 't' then throw (outside st "new-session -t session group")
        let client := inv.client.bind (st.clients[·]?)
        if !has cmd 'd' && client.any (!·.control) then throw (outside st "attach terminal")
        createSession g st inv cmd (target.session.bind (sessionById st)) name winName)
        (fun step => Live step.state) (fun e => Live (atomicOutside st e).state) := by
    intro name available
    let client := inv.client.bind (st.clients[·]?)
    by_cases targetFlag : has cmd 't' = true
    · simp only [targetFlag, ite_true]
      exact before
    · simp only [targetFlag]
      by_cases attached : (!has cmd 'd' && client.any (!·.control)) = true
      · simp only [client] at attached
        simp only [attached, ite_true]
        exact before
      · simp only [client] at attached
        simp only [attached]
        exact createPlainSession_live g st inv cmd _ name winName before available
  cases name with
  | none =>
    unfold createSessionIfFresh
    by_cases attach : (has cmd 'A' && (target.session.bind (sessionById st)).isSome) = true
    · simp only [attach, ite_true]
      exact before
    · simp only [attach]
      exact ready none (by simp)
  | some n =>
    unfold createSessionIfFresh
    by_cases attach : (has cmd 'A' && (sessionByName st n).isSome) = true
    · simp only [attach, ite_true]
      exact before
    · simp only [attach]
      cases found : sessionByName st n with
      | none =>
        simp only [Option.isSome_none]
        exact ready (some n) (by intro other eq; cases eq; exact found)
      | some existing =>
        simp only [Option.isSome_some]
        exact before

theorem newPlainSession_live (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (before : Live st) : Live (newSession g st inv cmd).state := by
  unfold newSession
  apply finishCreation_live before
  refine ((resolve_outcomes g st inv (flag cmd 't') .session {canFail := true}).mono
    (fun _ h => h) (fun _ h => creationFailure_live before h)).bind fun target _ => ?_
  by_cases incompatible : (has cmd 't' && (!(positionals cmd).isEmpty || has cmd 'n')) = true
  · simp only [incompatible, ite_true]
    exact before
  · simp only [incompatible]
    refine ((useName_outcomes ..).mono (fun _ h => h) (fun _ h => creationFailure_live before h)).bind fun winName _ => ?_
    refine ((useName_outcomes ..).mono (fun _ h => h) (fun _ h => creationFailure_live before h)).bind fun name _ => ?_
    exact createSessionIfFresh_live g st inv cmd target name winName before

theorem createPlainSession_synchronizes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Option Session) (name winName : Option Bytes) (before : Live st) (sync : Synchronized st)
    (available : ∀ n, name = some n → sessionByName st n = none) :
    Outcomes (createSession g st inv cmd target name winName)
      (fun step => Live step.state ∧ Synchronized step.state)
      (fun e => Live (atomicOutside st e).state ∧ Synchronized (atomicOutside st e).state) := by
  have fail : ∀ e, OrdinaryFailure st e →
      Live (atomicOutside st e).state ∧ Synchronized (atomicOutside st e).state := by
    intro e oe
    rcases oe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨before, sync⟩
    · exact ⟨before, sync⟩
  unfold createSession
  refine ((sessionDirectories_outcomes g st inv cmd target).mono (fun _ h => h) fail).bind fun ⟨sessionPath, panePath⟩ _ => ?_
  refine ((sessionDimensions_outcomes g st cmd inv).mono (fun _ h => h) fail).bind fun size _ => ?_
  let environment := newSessionEnvironment g st inv cmd
  have spawn (id : Nat) (n : Bytes) (fresh : st.nextSession ≤ id) (unused : sessionByName st n = none) :
      let (grown, s) := allocateSession st id n size sessionPath environment
      Outcomes (do
        let (grown, s, l, events) ←
          (spawnWindow g grown s (newSessionWindowRequest g st inv cmd panePath winName (positionals cmd))).mapError
            fun failed => {failed with state := discardSessionTree failed.state id}
        let (change, attached) := Clients.attachNewSession g grown inv cmd s.id
        let grown := change.state
        let atLink := fromLink grown s l
        let step := ok grown (events ++ ["session-created"] ++ attached ++ ["after-new-session"])
        printNewSessionResult g st inv cmd (windowScope grown s l)
          {step with current := if has cmd 'd' then none else some atLink})
        (fun step => Live step.state ∧ Synchronized step.state)
        (fun e => Live (atomicOutside st e).state ∧ Synchronized (atomicOutside st e).state) := by
    dsimp only
    have hSpawn : Outcomes
        ((spawnWindow g (allocateSession st id n size sessionPath environment).1
            (allocateSession st id n size sessionPath environment).2
            (newSessionWindowRequest g st inv cmd panePath winName (positionals cmd))).mapError
          fun failed => {failed with state := discardSessionTree failed.state id})
        (fun a => Live a.1 ∧ Synchronized a.1)
        (fun e => Live (atomicOutside st e).state ∧ Synchronized (atomicOutside st e).state) :=
      (releaseNewSession_spec g st id n size sessionPath before.1.close before.2 sync fresh unused
        cmd winName (positionals cmd) environment inv panePath).mono
        (fun a h => by
          obtain ⟨liveA, hById, _, _, hGrp, _, _, _, _, _, _, hSyncOther, _⟩ := h
          refine ⟨liveA, ?_⟩
          intro x hx y hy named same
          have xNe : x.id ≠ id := by
            intro eq
            have eqX := registryId_inj Session.id liveA.1.registry.sessionIds hx (session_lookup hById).1
              (eq.trans (session_lookup hById).2.symm)
            rw [eqX, hGrp] at named; cases named
          have yNe : y.id ≠ id := by
            intro eq
            have eqY := registryId_inj Session.id liveA.1.registry.sessionIds hy (session_lookup hById).1
              (eq.trans (session_lookup hById).2.symm)
            rw [eqY, hGrp] at same; rw [same] at named; cases named
          exact hSyncOther x hx y hy xNe yNe named same)
        (fun _ h => ⟨h.1, h.2.1⟩)
    refine hSpawn.bind fun ⟨_, s, _, _⟩ okState => ?_
    exact (printNewSessionResult_outcomes ..).mono (fun _ h => h.1.symm ▸
      ⟨attachNewSession_live okState.1 g inv cmd s.id, attachNewSession_synchronized okState.2 g inv cmd s.id⟩)
      (fun _ later => by
      obtain ⟨_, _, rfl⟩ := later
      exact ⟨before, sync⟩)
  cases name with
  | none => exact spawn _ _ (freshName_spec st).1 (freshName_spec st).2
  | some n => exact spawn _ n (Nat.le_refl _) (available n rfl)

theorem createSessionIfFresh_synchronizes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (name winName : Option Bytes) (before : Live st) (sync : Synchronized st) :
    Outcomes (createSessionIfFresh g st inv cmd target name winName)
      (fun step => Live step.state ∧ Synchronized step.state)
      (fun e => Live (atomicOutside st e).state ∧ Synchronized (atomicOutside st e).state) := by
  have ready : ∀ name, (∀ n, name = some n → sessionByName st n = none) →
      Outcomes (do
        if has cmd 't' then throw (outside st "new-session -t session group")
        let client := inv.client.bind (st.clients[·]?)
        if !has cmd 'd' && client.any (!·.control) then throw (outside st "attach terminal")
        createSession g st inv cmd (target.session.bind (sessionById st)) name winName)
        (fun step => Live step.state ∧ Synchronized step.state)
        (fun e => Live (atomicOutside st e).state ∧ Synchronized (atomicOutside st e).state) := by
    intro name available
    let client := inv.client.bind (st.clients[·]?)
    by_cases targetFlag : has cmd 't' = true
    · simp only [targetFlag, ite_true]; exact ⟨before, sync⟩
    · simp only [targetFlag]
      by_cases attached : (!has cmd 'd' && client.any (!·.control)) = true
      · simp only [client] at attached; simp only [attached, ite_true]; exact ⟨before, sync⟩
      · simp only [client] at attached; simp only [attached]
        exact createPlainSession_synchronizes g st inv cmd _ name winName before sync available
  cases name with
  | none =>
    unfold createSessionIfFresh
    by_cases attach : (has cmd 'A' && (target.session.bind (sessionById st)).isSome) = true
    · simp only [attach, ite_true]; exact ⟨before, sync⟩
    · simp only [attach]; exact ready none (by simp)
  | some n =>
    unfold createSessionIfFresh
    by_cases attach : (has cmd 'A' && (sessionByName st n).isSome) = true
    · simp only [attach, ite_true]; exact ⟨before, sync⟩
    · simp only [attach]
      cases found : sessionByName st n with
      | none =>
        simp only [Option.isSome_none]
        exact ready (some n) (by intro other eq; cases eq; exact found)
      | some existing =>
        simp only [Option.isSome_some]; exact ⟨before, sync⟩

theorem newPlainSession_synchronizes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (before : Live st) (sync : Synchronized st) :
    Live (newSession g st inv cmd).state ∧ Synchronized (newSession g st inv cmd).state := by
  have fail : ∀ e, OrdinaryFailure st e →
      Live (atomicOutside st e).state ∧ Synchronized (atomicOutside st e).state := by
    intro e oe
    rcases oe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨before, sync⟩
    · exact ⟨before, sync⟩
  have fin : ∀ x : CommandM Step,
      Outcomes x (fun step => Live step.state ∧ Synchronized step.state)
        (fun e => Live (atomicOutside st e).state ∧ Synchronized (atomicOutside st e).state) →
      Live (atomicOutside st (finish x)).state ∧ Synchronized (atomicOutside st (finish x)).state := by
    intro x hx
    cases x with
    | error e => exact hx
    | ok step =>
      change Live step.state ∧ Synchronized step.state at hx
      cases hs : step.status with
      | ok => simpa [finish, atomicOutside, hs] using hx
      | error => simpa [finish, atomicOutside, hs] using hx
      | outside _ => simpa [finish, atomicOutside, hs] using ⟨before, sync⟩
  unfold newSession
  apply fin
  refine ((resolve_outcomes g st inv (flag cmd 't') .session {canFail := true}).mono
    (fun _ h => h) fail).bind fun target _ => ?_
  by_cases incompatible : (has cmd 't' && (!(positionals cmd).isEmpty || has cmd 'n')) = true
  · simp only [incompatible, ite_true]; exact ⟨before, sync⟩
  · simp only [incompatible]
    refine ((useName_outcomes ..).mono (fun _ h => h) fail).bind fun winName _ => ?_
    refine ((useName_outcomes ..).mono (fun _ h => h) fail).bind fun name _ => ?_
    exact createSessionIfFresh_synchronizes g st inv cmd target name winName before sync

end Tmuxspec.Server.Groups
