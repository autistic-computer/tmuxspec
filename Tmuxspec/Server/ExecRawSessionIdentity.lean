import Tmuxspec.Server.ExecRawClientFrame
import Tmuxspec.Server.ExecReadOnlyThm
import Tmuxspec.Server.GroupsCreationThm

namespace Tmuxspec.Server.Exec.RawClientFrame

open Parse (bytes)
open Sessions

local macro "session_reads" : tactic =>
  `(tactic| repeat' first
    | refine (ordinary_outcomes_keeps (resolve_outcomes _ _ _ _ _ _)).bind fun _ _ => ?_
    | refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun _ _ => ?_
    | refine (ordinary_outcomes_keeps (resolvedLink_outcomes ..)).bind fun _ _ => ?_
    | refine (ordinary_outcomes_keeps (require_outcomes ..)).bind fun _ _ => ?_
    | refine (ordinary_outcomes_keeps (nameArgument_outcomes ..)).bind fun _ _ => ?_
    | refine (ordinary_outcomes_keeps (useName_outcomes ..)).bind fun _ _ => ?_
    | refine (ordinary_outcomes_keeps (expandDirectory_outcomes ..)).bind fun _ _ => ?_
    | refine (ordinary_outcomes_keeps (sessionDimensions_outcomes _ _ _ _)).bind fun _ _ => ?_
    | refine (ordinary_outcomes_keeps (sessionDirectories_outcomes _ _ _ _ _)).bind fun ⟨_, _⟩ _ => ?_
    | refine (ordinary_outcomes_keeps (existingWindow_outcomes ..)).bind fun ⟨_, _⟩ _ => ?_
    | refine (ordinary_outcomes_keeps (matchesFilter_outcomes ..)).bind fun _ _ => ?_)

private theorem printSession_keeps (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (target : Find.FindState)
    (step : Step) (template : String) :
    CommandKeeps step.state (printResult g inv cmd target step template) Step.state := by
  unfold printResult
  split
  · exact Keeps.refl _
  · split
    · exact Keeps.refl _
    · exact ordinaryFailure_keeps (Or.inr ⟨_, rfl⟩)

private theorem printNewSession_keeps (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (step : Step) :
    CommandKeeps step.state (printNewSessionResult g original inv cmd target step) Step.state := by
  unfold printNewSessionResult
  split
  · exact Keeps.refl _
  · exact printSession_keeps ..

private theorem victim_keeps (st : State) (s : Session) (victim : Option Winlink) :
    Keeps st (victim.elim (st, s, []) (dropLink st s)).1 := by
  cases victim
  · exact Keeps.refl _
  · exact dropLink_keeps _ _ _ _

private theorem publishWindow_keeps (st : State) (s : Session) (w : Window) (id : Nat) (named : Bool) :
    Keeps st (publishWindow st s w id named) := by
  unfold publishWindow
  try dsimp only
  split <;> exact Keeps.refl st

theorem spawnWindow_keeps (g : Given) (st : State) (s : Session) (request : SpawnRequest) :
    CommandKeeps st (spawnWindow g st s request) Prod.fst := by
  cases pick : spawnIndex g st s request with
  | none =>
    unfold spawnWindow
    change request.index.orElse (fun () => vacancy s (baseIndex g st s) true) = none at pick
    simp only [pick]
    exact Keeps.refl st
  | some index =>
    cases used : (linkAt s index).isSome && !request.overwrite with
    | true =>
      unfold spawnWindow
      change request.index.orElse (fun () => vacancy s (baseIndex g st s) true) = some index at pick
      simp only [pick, used, ite_true]
      exact Keeps.refl st
    | false =>
      rw [spawnWindow_at pick used]
      let slot := prepareSlot st s index
      let ready := spawnReserved slot.1
      have prepared : Keeps st slot.1 := victim_keeps _ _ _
      have advanced : Keeps st ready :=
        prepared.trans ⟨List.Sublist.refl _, Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)⟩
      unfold spawnAtSlot
      by_cases forked : spawnForkFails g slot.1 request = true
      · simp only [show spawnForkFails g (prepareSlot st s index).1 request = true from forked, ite_true]
        exact advanced
      · simp only [show ¬ spawnForkFails g (prepareSlot st s index).1 request = true from forked, ite_false]
        let active := (freshActivePoint ready).2
        let link : Winlink := ⟨index, slot.1.nextWindow⟩
        let row := if spawnDirect s index then
            { insertLink slot.2.1 link with current := index } else insertLink slot.2.1 link
        let w := makeWindow g active slot.2.1 request slot.1.nextWindow slot.1.nextPane ready.nextActivePoint
        let state := publishWindow active row w slot.1.nextPane request.name.isSome
        have published : Keeps st state := advanced.trans (publishWindow_keeps _ _ _ _ _)
        by_cases detached : request.detached = true
        · simp only [detached, ite_true]
          exact published
        · simp only [detached, ite_false]
          exact published.trans (select_keeps state row index)

private theorem allocateSession_keeps (st : State) (id : Nat) (name : Bytes)
    (size : Option Bytes) (cwd : Bytes) (env : List (Bytes × Option Bytes × Bool)) :
    Keeps st (allocateSession st id name size cwd env).1 := by
  cases size <;> unfold allocateSession <;> dsimp [tick, putOption] <;>
    exact ⟨List.Sublist.refl _, Nat.le_succ _⟩

private theorem mapDiscard_keeps (g : Given) (st : State) (s : Session) (req : SpawnRequest) (id : Nat) :
    CommandKeeps st
      ((spawnWindow g st s req).mapError fun failed => { failed with state := discardSessionTree failed.state id })
      Prod.fst := by
  have raw := spawnWindow_keeps g st s req
  cases picked : spawnWindow g st s req <;> rw [picked] at raw <;> exact raw

private theorem createSession_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Option Session) (name winName : Option Bytes) :
    CommandKeeps st (createSession g st inv cmd target name winName) Step.state := by
  unfold createSession
  refine (ordinary_outcomes_keeps (sessionDirectories_outcomes g st inv cmd target)).bind fun ⟨cwd, path⟩ _ => ?_
  refine (ordinary_outcomes_keeps (sessionDimensions_outcomes g st cmd inv)).bind fun size _ => ?_
  let named := match name with
    | some n => ((freshSession st).1, n)
    | none => freshName st
  let spawned := allocateSession st named.1 named.2 size cwd (newSessionEnvironment g st inv cmd)
  have allocated : Keeps st spawned.1 := allocateSession_keeps st named.1 named.2
    size cwd (newSessionEnvironment g st inv cmd)
  dsimp only
  refine (commandKeeps_trans allocated
    (mapDiscard_keeps g spawned.1 spawned.2 (newSessionWindowRequest g st inv cmd path winName (positionals cmd)) named.1)).bind
    fun ⟨mid, session, link, events⟩ created => ?_
  obtain ⟨clients, clock⟩ := Clients.attachNewSession_identity g mid inv cmd session.id
  have attached : Keeps mid (Clients.attachNewSession g mid inv cmd session.id).1.state :=
    ⟨clients.symm ▸ List.Sublist.refl _, clock⟩
  exact commandKeeps_trans (created.trans attached) (printNewSession_keeps ..)

private theorem createSessionIfFresh_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (name winName : Option Bytes) :
    CommandKeeps st (createSessionIfFresh g st inv cmd target name winName) Step.state := by
  have ready (name : Option Bytes) : CommandKeeps st (do
      if has cmd 't' then throw (outside st "new-session -t session group")
      let client := inv.client.bind (st.clients[·]?)
      if !has cmd 'd' && client.any (!·.control) then throw (outside st "attach terminal")
      createSession g st inv cmd (target.session.bind (sessionById st)) name winName) Step.state := by
    split
    · exact Keeps.refl st
    · dsimp only
      split
      · exact Keeps.refl st
      · exact createSession_keeps ..
  cases name with
  | none =>
    unfold createSessionIfFresh
    by_cases attach : (has cmd 'A' && (target.session.bind (sessionById st)).isSome) = true
    · simp only [attach, ite_true]
      exact Keeps.refl st
    · simp only [attach]
      exact ready none
  | some n =>
    unfold createSessionIfFresh
    by_cases attach : (has cmd 'A' && (sessionByName st n).isSome) = true
    · simp only [attach, ite_true]
      exact Keeps.refl st
    · simp only [attach]
      cases found : sessionByName st n with
      | none =>
        simp only [Option.isSome_none]
        exact ready (some n)
      | some _ =>
        simp only [Option.isSome_some]
        exact Keeps.refl st

private theorem newSession_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (newSession g st inv cmd) := by
  unfold newSession
  apply atomicOutside_keeps
  apply finish_keeps
  refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 't') .session { canFail := true })).bind
    fun target _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · session_reads
    exact createSessionIfFresh_keeps ..

theorem shuffle_keeps (st : State) (s : Session) (anchor : Option Winlink) (before : Bool)
    {out : State × Session × Nat × (Nat → Nat)}
    (ran : shuffle st s anchor before = some out) : Keeps st out.1 := by
  unfold shuffle at ran
  obtain ⟨link, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  try dsimp only at ran
  split at ran
  · contradiction
  · obtain ⟨free, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · contradiction
    · cases ran
      exact Keeps.refl st

private theorem newSlot_keeps (st : State) (s : Session) (anchor : Option Winlink)
    (idx : Option Nat) (cmd : Parse.Cmd) :
    Keeps st (if has cmd 'a' || has cmd 'b' then
      match shuffle st s anchor (has cmd 'b') with
      | some (st, s, index, _) => (st, s, some index)
      | none => (st, s, idx)
      else (st, s, idx) : State × Session × Option Nat).1 := by
  split
  · split
    · rename_i next row index rekey ran
      exact shuffle_keeps _ _ _ _ ran
    · exact Keeps.refl _
  · exact Keeps.refl _

private theorem newWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (newWindow g st inv cmd) := by
  unfold newWindow
  apply atomicOutside_keeps
  apply finish_keeps
  refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true })).bind fun target _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun s _ => ?_
    refine (ordinary_outcomes_keeps (useName_outcomes ..)).bind fun name _ => ?_
    refine (ordinary_outcomes_keeps (existingWindow_outcomes ..)).bind fun ⟨link, scanned⟩ _ => ?_
    cases link with
    | some l =>
      try dsimp only
      split
      · exact Keeps.refl _
      · exact (select_keeps st s l.index).trans (recalculateSizes_keeps _ _)
    | none =>
      try dsimp only
      split
      · exact Keeps.refl _
      · refine (ordinary_outcomes_keeps (expandDirectory_outcomes ..)).bind fun path _ => ?_
        let slot := if has cmd 'a' || has cmd 'b' then
          match shuffle st s (if scanned then none else target.link.bind (fun l => linkAt s l.index))
              (has cmd 'b') with
          | some (next, row, index, _) => (next, row, some index)
          | none => (st, s, targetIndex target)
          else (st, s, targetIndex target)
        have prepared : Keeps st slot.1 := newSlot_keeps st s _ _ cmd
        refine (commandKeeps_trans prepared (spawnWindow_keeps ..)).bind
          fun ⟨mid, selected, link, events⟩ changed => ?_
        exact commandKeeps_trans changed (printSession_keeps ..)

private theorem navigationRaw_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) (name : Bytes) :
    StepKeeps st (navigationRaw g st inv cmd name) := by
  unfold navigationRaw
  apply finish_keeps
  refine (ordinary_outcomes_keeps (resolve_outcomes _ _ _ _ _ _)).bind fun target _ => ?_
  refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun s _ => ?_
  try dsimp only
  split
  · split
    · exact select_keeps _ _ _
    · exact Keeps.refl _
  · refine (ordinary_outcomes_keeps (resolvedLink_outcomes ..)).bind fun l _ => ?_
    split
    · cases found : lastIndex s with
      | none => exact Keeps.refl st
      | some index => exact select_keeps st s index
    · exact select_keeps st s l.index

private theorem navigation_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) (name : Bytes) :
    StepKeeps st (navigation g st inv cmd name) := by
  unfold navigation
  refine Keeps.trans ?_ (recalculateSizes_keeps _ _)
  have raw := navigationRaw_keeps g st inv cmd name
  unfold navigationAlerts
  split
  · cases ((navigationRaw g st inv cmd name).current.bind (·.window)) <;> exact raw
  · exact raw

private theorem renameSession_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (renameSession g st inv cmd) := by
  unfold renameSession
  apply finish_keeps
  session_reads
  try dsimp only
  split
  · exact Keeps.refl _
  · split <;> exact Keeps.refl _

private theorem renameWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (renameWindow g st inv cmd) := by
  unfold renameWindow
  apply finish_keeps
  session_reads
  exact Keeps.refl st

theorem attachLink_keeps (st : State) (dst : Session) (l : Winlink) (detached force : Bool) :
    Keeps st (attachLink st dst l detached force).1 := by
  unfold attachLink
  try dsimp only
  split
  · exact ⟨List.Sublist.refl _, Nat.le_succ _⟩
  · split
    · exact Keeps.refl _
    · exact select_keeps _ _ _

theorem installMark_keeps {st next : State} (earlier : Keeps st next) (mark : Option TrackedMark) :
    Keeps st (installMark next mark) := by
  cases mark
  · exact earlier
  · unfold installMark Sessions.rememberMark
    try dsimp only
    split <;> exact earlier

private theorem swapWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (swapWindow g st inv cmd) := by
  unfold swapWindow
  refine Keeps.trans ?_ (recalculateSizes_keeps _ _)
  unfold swapWindowRaw
  apply finish_keeps
  refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 's') .window { defaultMarked := true })).bind fun source _ => ?_
  refine (ordinary_outcomes_keeps (resolve_outcomes _ _ _ _ _ _)).bind fun target _ => ?_
  refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun src _ => ?_
  refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun dst _ => ?_
  refine (ordinary_outcomes_keeps (resolvedLink_outcomes ..)).bind fun l _ => ?_
  refine (ordinary_outcomes_keeps (resolvedLink_outcomes ..)).bind fun r _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · split
    · exact Keeps.refl _
    · split
      · exact Keeps.refl _
      · split
        · have swap : Keeps st { swapBindings st src l dst r with marked := none } := Keeps.refl st
          exact installMark_keeps swap _
        · refine (ordinary_outcomes_keeps (require_outcomes ..)).bind fun row _ => ?_
          have selected := select_keeps { swapBindings st src l dst r with marked := none } row r.index
          try dsimp only
          split
          · exact installMark_keeps selected _
          · refine (ordinary_outcomes_keeps (require_outcomes ..)).bind fun row _ => ?_
            exact installMark_keeps (selected.trans (select_keeps _ _ _)) _

private theorem unlinkWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (unlinkWindow g st inv cmd) := by
  unfold unlinkWindow
  refine Keeps.trans ?_ (recalculateSizes_keeps _ _)
  unfold unlinkWindowRaw
  apply finish_keeps
  refine (ordinary_outcomes_keeps (resolve_outcomes _ _ _ _ _ _)).bind fun target _ => ?_
  refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun s _ => ?_
  refine (ordinary_outcomes_keeps (resolvedLink_outcomes ..)).bind fun l _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · split
    · exact Keeps.refl _
    · split
      · exact Keeps.refl _
      · exact detach_keeps _ _ _ _

private theorem killSession_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (killSession g st inv cmd) := by
  unfold killSession
  apply atomicOutside_keeps
  apply finish_keeps
  refine (ordinary_outcomes_keeps (resolve_outcomes _ _ _ _ _ _)).bind fun target _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun s _ => ?_
    try dsimp only
    split
    · exact Keeps.refl _
    · split
      · exact Keeps.refl _
      · refine (foldM_keeps _ Prod.fst _ ?_ (st, [])).bind fun _ frame => frame
        intro acc row
        refine (ordinary_outcomes_keeps (matchesFilter_outcomes ..)).bind fun matching _ => ?_
        try dsimp only
        split
        · exact Keeps.refl _
        · split
          · exact Keeps.refl _
          · split
            · exact Keeps.refl _
            · exact destroySession_keeps _ _ _

private theorem killFromSession_keeps (s : Session) (wid : Nat) (acc : State × List String) :
    Keeps acc.1 (killFromSession s wid acc).1 := by
  unfold killFromSession
  apply fold_keeps (state := Prod.fst)
  rintro ⟨st, events⟩ link
  try dsimp only
  split
  · exact Keeps.refl _
  · split
    · exact Keeps.refl _
    · exact detach_keeps _ _ _ _

private theorem killWindowId_keeps (g : Given) (st : State) (wid : Nat) (rekey : Bool) :
    Keeps st (killWindowId g st wid rekey).1 := by
  unfold killWindowId
  refine Keeps.trans (fold_keeps _ Prod.fst _ ?_ (st, [])) (releaseWindow_keeps _ _ _)
  intro acc s
  try dsimp only
  split
  · exact (killFromSession_keeps s wid acc).trans (renumberIf_keeps _ _ _)
  · exact killFromSession_keeps s wid acc

private theorem canKill_keeps (st : State) (wid : Nat) : DoesNotChangeClientIdentity st (canKill st wid) :=
  by
    unfold canKill
    generalize sessionsLinking st wid = rows
    induction rows with
    | nil => trivial
    | cons row rest ih =>
      rw [List.forIn_cons]
      by_cases grouped : row.group.isSome = true
      · simp only [grouped, ite_true, bind, Except.bind]
        exact Keeps.refl st
      · by_cases clients : (row.links.all (·.window == wid) && dispositionNeeded st row) = true
        · simp only [grouped, clients, ite_true, bind, Except.bind]
          exact Keeps.refl st
        · simpa only [grouped, clients, Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind] using ih

private theorem filterFirst_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (links : List Winlink) :
    DoesNotChangeClientIdentity st
      (links.findSomeM? fun l => do
        let yes ← matchesFilter g st { inv with client := none } (windowScope st s l) (flag cmd 'f')
        return if yes then some l else none) :=
  outcomes_findSomeM links fun l =>
    (ordinary_outcomes_keeps (matchesFilter_outcomes ..)).bind fun _ _ => by split <;> trivial

private theorem filterLinks_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (links : List Winlink) :
    DoesNotChangeClientIdentity st
      (links.mapM fun l => matchesFilter g st { inv with client := none } (windowScope st s l) (flag cmd 'f')) :=
  outcomes_mapM links fun _ => ordinary_outcomes_keeps (matchesFilter_outcomes ..)

private theorem killOthers_keeps (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (sid wid fuel : Nat)
    (st : State) (events : List String) :
    CommandKeeps st (killOthers g inv cmd sid wid fuel st events) Prod.fst := by
  induction fuel generalizing st events with
  | zero => exact Keeps.refl _
  | succ fuel ih =>
    rw [killOthers]
    split
    · refine (filterFirst_keeps ..).bind fun found _ => ?_
      cases found
      · exact Keeps.refl _
      · exact (canKill_keeps ..).bind fun _ _ =>
          commandKeeps_trans (killWindowId_keeps g st _ false) (ih _ _)
    · exact Keeps.refl _

private theorem killWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (killWindow g st inv cmd) := by
  unfold killWindow killWindowRaw
  refine Keeps.trans (atomicOutside_keeps (finish_keeps ?_)) (recalculateSizes_keeps _ _)
  refine (ordinary_outcomes_keeps (resolve_outcomes _ _ _ _ _ _)).bind fun target _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · split
    · refine (ordinary_outcomes_keeps (require_outcomes ..)).bind fun wid _ => ?_
      exact (canKill_keeps st wid).bind fun _ _ => killWindowId_keeps _ _ _ _
    · refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun s _ => ?_
      refine (ordinary_outcomes_keeps (resolvedLink_outcomes ..)).bind fun link _ => ?_
      try dsimp only
      split
      · exact Keeps.refl _
      · refine (killOthers_keeps ..).bind fun ⟨mid, events⟩ removed => ?_
        have rekey (state : State) (before : Keeps st state) :=
          before.trans (fold_keeps state.sessions id (fun state row => renumberIf g state row.id)
            (fun state row => renumberIf_keeps g state row.id) state)
        split
        · exact rekey mid removed
        · rename_i row found
          refine (commandError_trans removed (filterLinks_keeps g mid inv cmd row _)).bind fun matching _ => ?_
          split
          · refine (commandError_trans removed (canKill_keeps mid link.window)).bind fun _ _ => ?_
            exact rekey _ (removed.trans (killWindowId_keeps g mid link.window false))
          · exact rekey mid removed

private theorem relocationSlot_keeps (st : State) (src dst : Session) (l : Winlink)
    (target : Find.FindState) (cmd : Parse.Cmd) :
    CommandKeeps st (relocationSlot st src dst l target cmd) Prod.fst := by
  unfold relocationSlot
  split
  · let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    change CommandKeeps st (match shuffle st dst anchor (has cmd 'b') with
      | some (state, shifted, i, key) =>
        pure (state, shifted, some i, if src.id == dst.id then { l with index := key l.index } else l)
      | _ => throw (failure st none)) Prod.fst
    cases placed : shuffle st dst anchor (has cmd 'b') with
    | none => exact Keeps.refl st
    | some out =>
      obtain ⟨state, shifted, i, key⟩ := out
      exact shuffle_keeps _ _ _ _ (out := (state, shifted, i, key)) placed
  · exact Keeps.refl st

private theorem relocateBindings_keeps (st : State) (src dst : Session) (l : Winlink) (idx : Nat)
    (cmd : Parse.Cmd) :
    Keeps st (relocateBindings st src dst l idx cmd).1 := by
  unfold relocateBindings prepareSlot
  let slot := (linkAt dst idx).elim (st, dst, []) (dropLink st dst)
  have ready := victim_keeps st dst (linkAt dst idx)
  exact installMark_keeps (ready.trans (attachLink_keeps slot.1 slot.2.1 _ _ _)) _

private theorem afterRelocation_keeps (st : State) (src : Session) (l : Winlink) (move : Bool) :
    CommandKeeps st (afterRelocation st src l move) Prod.fst := by
  unfold afterRelocation
  split
  · refine (ordinary_outcomes_keeps (require_outcomes ..)).bind fun s _ => ?_
    try dsimp only
    split
    · exact Keeps.refl _
    · exact detach_keeps _ _ _ _
  · exact Keeps.refl _

private theorem relocationBody_keeps (g : Given) (st : State) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (l : Winlink) (target : Find.FindState) :
    CommandKeeps st (relocationBody g st cmd move src dst l target) Prod.fst := by
  unfold relocationBody
  refine (relocationSlot_keeps ..).bind fun ⟨mid, row, slot, link⟩ ready => ?_
  try dsimp only
  split
  · exact ready
  · split
    · rename_i index _
      try dsimp only
      split
      · exact ready
      · split
        · exact ready
        · split
          · exact ready
          · exact (commandKeeps_trans (ready.trans (relocateBindings_keeps mid src row link index cmd))
                (afterRelocation_keeps ..)).bind fun _ finished => finished
    · exact ready

private theorem relocate_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) : StepKeeps st (relocate g st inv cmd move) := by
  unfold relocate relocateRaw
  refine Keeps.trans (atomicOutside_keeps (finish_keeps ?_)) (recalculateSizes_keeps _ _)
  refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 's') .window)).bind fun source _ => ?_
  by_cases rekey : (move && has cmd 'r') = true
  · simp only [rekey, ite_true]
    refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 't') .session
        { quiet := true })).bind fun target _ => ?_
    refine (ordinary_outcomes_keeps (resolvedSession_outcomes st target)).bind fun dst _ => ?_
    exact renumber_keeps g st dst
  · simp only [rekey, ite_false]
    refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun src _ => ?_
    refine (ordinary_outcomes_keeps (resolvedLink_outcomes ..)).bind fun link _ => ?_
    refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true })).bind fun target _ => ?_
    refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun dst _ => ?_
    change Outcomes (relocateWithSlot g st cmd move src dst link target) _ _
    rw [relocateWithSlot_eq]
    refine (relocationBody_keeps ..).bind fun ⟨next, events⟩ result => ?_
    try dsimp only
    split
    · exact result
    · exact result.trans (renumberIf_keeps _ _ _)

private theorem command_keeps {name : Bytes} {exec : Sessions.Executor} (chosen : command name = some exec)
    (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : StepKeeps st (exec g st inv cmd) := by
  unfold command at chosen
  try dsimp only at chosen
  obtain ⟨row, picked, rfl⟩ := Option.map_eq_some_iff.mp chosen
  have member := List.mem_of_find?_eq_some picked
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact newSession_keeps ..
  · exact killSession_keeps ..
  · exact renameSession_keeps ..
  · change Keeps st (hasSession g st inv cmd).state
    rw [hasSession_raw_frame]
    exact Keeps.refl st
  · exact newWindow_keeps ..
  · exact killWindow_keeps ..
  · exact renameWindow_keeps ..
  · exact navigation_keeps g st inv cmd _
  · exact navigation_keeps g st inv cmd _
  · exact navigation_keeps g st inv cmd _
  · exact navigation_keeps g st inv cmd _
  · exact relocate_keeps g st inv cmd true
  · exact relocate_keeps g st inv cmd false
  · exact unlinkWindow_keeps ..
  · exact swapWindow_keeps ..
  · change Keeps st (listSessions g st inv cmd).state
    rw [listSessions_raw_frame]
    exact Keeps.refl st
  · change Keeps st (listWindows g st inv cmd).state
    rw [listWindows_raw_frame]
    exact Keeps.refl st
  · exact Keeps.refl _
  · exact Keeps.refl _

theorem groupUnlink_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (render : GroupEventRenderer) (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    StepKeeps st (unlinkGroupedWindow g st inv cmd render dispose) := by
  unfold unlinkGroupedWindow
  refine Keeps.trans (atomicOutside_keeps (finish_keeps ?_)) (recalculateSizes_keeps _ _)
  session_reads
  try dsimp only
  split
  · exact Keeps.refl _
  · exact (detachLink_keeps _ _ _ _ _ safe).bind fun _ ready => ready

private theorem killGroupedOthers_keeps (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose)
    (fuel : Nat) (st : State) (events : List Groups.Event) :
    CommandKeeps st (killGroupedOthers g inv cmd sid wid dispose fuel st events) Prod.fst := by
  induction fuel generalizing st events with
  | zero => exact Keeps.refl _
  | succ fuel ih =>
    rw [killGroupedOthers]
    split
    · refine (filterFirst_keeps ..).bind fun found _ => ?_
      cases found
      · exact Keeps.refl _
      · refine (groupKillWindowId_keeps _ _ _ _ _ safe).bind fun ⟨next, emitted⟩ ready => ?_
        exact commandKeeps_trans ready (ih _ _)
    · exact Keeps.refl _

private theorem killProtectedAliases_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (events : List Groups.Event) (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    CommandKeeps st (killProtectedAliases g st inv cmd sid wid events dispose) Prod.fst := by
  unfold killProtectedAliases
  split
  · refine (filterLinks_keeps ..).bind fun matching _ => ?_
    try dsimp only
    split
    · exact (groupKillWindowId_keeps _ _ _ _ _ safe).bind fun _ ready => ready
    · exact Keeps.refl _
  · exact Keeps.refl _

private theorem killGroupedAll_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat) (render : GroupEventRenderer)
    (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    CommandKeeps st (killGroupedAll g st inv cmd s wid render dispose) Step.state := by
  unfold killGroupedAll killGroupedAllPlan
  split
  · exact Keeps.refl _
  · refine ((killGroupedOthers_keeps _ _ _ _ _ _ safe _ _ _).bind
        fun ⟨_, _⟩ ready => commandKeeps_trans ready (killProtectedAliases_keeps _ _ _ _ _ _ _ _ safe)).bind
        fun ⟨next, events⟩ ready => ?_
    exact ready.trans (fold_keeps next.sessions id (fun st row => Groups.renumberGroup g st row.id)
      (fun st row => renumberGroup_keeps g st row.id) next)

theorem groupKill_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (render : GroupEventRenderer) (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    StepKeeps st (killGroupedWindow g st inv cmd render dispose) := by
  unfold killGroupedWindow
  refine Keeps.trans (atomicOutside_keeps (finish_keeps ?_)) (recalculateSizes_keeps _ _)
  refine (ordinary_outcomes_keeps (resolve_outcomes _ _ _ _ _ _)).bind fun target _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · refine (ordinary_outcomes_keeps (require_outcomes ..)).bind fun wid _ => ?_
    try dsimp only
    split
    · exact (groupKillWindowId_keeps g st wid true dispose safe).bind fun _ ready => ready
    · exact (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun row _ =>
        killGroupedAll_keeps g st inv cmd row wid render dispose safe

theorem shuffleLinks_keeps (st : State) (s : Session) (anchor : Option Winlink) (before : Bool)
    {out : State × Session × Nat × (Nat → Nat)}
    (ran : Groups.shuffleLinks st s anchor before = some out) : Keeps st out.1 := by
  unfold Groups.shuffleLinks at ran
  obtain ⟨⟨mid, row, index, key⟩, shuffled, final⟩ := Option.bind_eq_some_iff.mp ran
  cases final
  exact shuffle_keeps st s anchor before (out := (mid, row, index, key)) shuffled

private theorem groupLinkSlot_keeps (st : State) (src dst : Session) (link : Winlink)
    (target : Find.FindState) (cmd : Parse.Cmd) :
    CommandKeeps st (groupLinkSlot st src dst link target cmd) Prod.fst := by
  unfold groupLinkSlot
  split
  · let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    change CommandKeeps st (match Groups.shuffleLinks st dst anchor (has cmd 'b') with
      | some (state, shifted, i, key) =>
        pure (state, shifted, some i, if src.id == dst.id then { link with index := key link.index } else link)
      | _ => throw (failure st none)) Prod.fst
    cases placed : Groups.shuffleLinks st dst anchor (has cmd 'b') with
    | none => exact Keeps.refl st
    | some out =>
      obtain ⟨state, shifted, i, key⟩ := out
      exact shuffleLinks_keeps _ _ _ _ (out := (state, shifted, i, key)) placed
  · exact Keeps.refl st

private theorem selectGroupedLink_keeps (st : State) (sid index : Nat) (force detached : Bool) :
    Keeps st (selectGroupedLink st sid index force detached).1 := by
  unfold selectGroupedLink
  split
  · exact ⟨List.Sublist.refl _, Nat.le_succ _⟩
  · split
    · exact Keeps.refl _
    · split
      · exact Keeps.refl _
      · exact selectSlot_keeps _ _ _

private theorem attachGroupedLink_keeps (st : State) (src dst : Session) (link : Winlink) (index : Nat)
    (detached : Bool) : Keeps st (attachGroupedLink st src dst link index detached).1 := by
  unfold attachGroupedLink
  let published := (publishGroupedLink st dst link index).1
  have first : Keeps st published := victim_keeps st dst (linkAt dst index)
  have second := first.trans (syncFrom_keeps published dst.id)
  exact (installMark_keeps second _).trans (selectGroupedLink_keeps _ _ _ _ _)

private theorem detachRelocatedLink_keeps (st : State) (sid : Nat) (link : Winlink) (move : Bool)
    (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    CommandKeeps st (detachRelocatedLink st sid link move dispose) Prod.fst := by
  unfold detachRelocatedLink
  split
  · exact Keeps.refl _
  · session_reads
    exact detachLink_keeps _ _ _ _ _ safe

private theorem groupRelocationPlan_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (source : Find.FindState) (move : Bool) (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    CommandKeeps st (groupRelocationPlan g st inv cmd source move dispose) Prod.fst := by
  unfold groupRelocationPlan
  refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun src _ => ?_
  refine (ordinary_outcomes_keeps (resolvedLink_outcomes st src source)).bind fun l _ => ?_
  refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 't') .window
    { windowIndex := true })).bind fun target _ => ?_
  refine (ordinary_outcomes_keeps (resolvedSession_outcomes st target)).bind fun dst _ => ?_
  refine (groupLinkSlot_keeps ..).bind fun ⟨mid, dst, slot, link⟩ ready => ?_
  try dsimp only
  split
  · exact ready
  · split
    · rename_i index _
      try dsimp only
      split
      · exact ready
      · split
        · exact ready
        · exact (commandKeeps_trans (ready.trans (attachGroupedLink_keeps mid src dst link index _))
              (detachRelocatedLink_keeps _ _ _ _ _ safe)).bind fun _ finished => finished
    · exact ready

theorem groupRelocate_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) (move : Bool)
    (render : GroupEventRenderer) (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    StepKeeps st (relocateGroupedWindow g st inv cmd move render dispose) := by
  unfold relocateGroupedWindow
  refine Keeps.trans (atomicOutside_keeps (finish_keeps ?_)) (recalculateSizes_keeps _ _)
  refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 's') .window)).bind fun source _ => ?_
  try dsimp only
  split
  · refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 't') .session
        { quiet := true })).bind fun target _ => ?_
    refine (ordinary_outcomes_keeps (resolvedSession_outcomes st target)).bind fun dst _ => ?_
    exact renumberOne_keeps g st dst
  · refine (groupRelocationPlan_keeps g st inv cmd source move dispose safe).bind
        fun ⟨mid, sid, events⟩ ready => ?_
    try dsimp only
    split
    · exact ready
    · exact ready.trans (renumberLocalIf_keeps _ _ _)

private theorem appendMemberId_keeps (st : State) (sid : Nat) (name : Bytes) :
    Keeps st (Groups.appendMemberId st sid name).1 := by
  unfold Groups.appendMemberId
  cases sessionById st sid with
  | none => exact Keeps.refl _
  | some row =>
    simp only [Option.elim_some, Groups.appendMember]
    split <;> exact Keeps.refl _

private theorem joinSessionGroup_keeps (st : State) (sid : Nat) (group : GroupTarget) :
    Keeps st (joinSessionGroup st sid group).1 := by
  unfold joinSessionGroup
  let first := group.initialMember.elim (st, []) fun member =>
    Groups.appendMemberId st member group.name
  have joined : Keeps st first.1 := by
    unfold first
    cases group.initialMember
    · exact Keeps.refl _
    · exact appendMemberId_keeps _ _ _
  let second := Groups.appendMemberId first.1 sid group.name
  let synced := Groups.syncTo second.1 sid
  have prepared := (joined.trans (appendMemberId_keeps first.1 sid group.name)).trans
    (syncTo_keeps second.1 sid)
  have selected : Keeps synced.1
      (((sessionById synced.1 sid).bind fun s =>
        s.links.head?.map fun l => Groups.selectSlot synced.1 s l.index).getD (synced.1, [])).1 := by
    cases found : sessionById synced.1 sid with
    | none => exact Keeps.refl _
    | some row =>
      simp only [found, Option.bind_some]
      cases head : row.links.head? with
      | none => exact Keeps.refl _
      | some link => exact selectSlot_keeps synced.1 row link.index
  exact prepared.trans selected

private theorem createGroupedSession_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (group : GroupTarget) (id : Nat) (name : Bytes) (size : Option Bytes) (render : GroupEventRenderer)
    (target : Option Session) :
    CommandKeeps st (createGroupedSession g st inv cmd group id name size render target) Step.state := by
  unfold createGroupedSession
  refine (ordinary_outcomes_keeps (sessionDirectories_outcomes g st inv cmd target)).bind fun ⟨cwd, path⟩ _ => ?_
  have allocated := allocateSession_keeps st id name size cwd (newSessionEnvironment g st inv cmd)
  refine (commandKeeps_trans allocated (mapDiscard_keeps ..)).bind fun ⟨mid, session, link, events⟩ spawned => ?_
  dsimp only
  have joined := joinSessionGroup_keeps mid id group
  generalize joinEq : joinSessionGroup mid id group = pair at joined ⊢
  obtain ⟨next, joinedEvents⟩ := pair
  dsimp only
  have sync : Keeps st next := spawned.trans joined
  refine (commandError_trans sync (ordinary_outcomes_keeps (require_outcomes next (sessionById next id)))).bind
    fun selected _ => ?_
  refine (commandError_trans sync (ordinary_outcomes_keeps (require_outcomes next (linkAt selected selected.current)))).bind
    fun live _ => ?_
  obtain ⟨clients, clock⟩ := Clients.attachNewSession_identity g next inv cmd id
  have attached : Keeps next (Clients.attachNewSession g next inv cmd id).1.state :=
    ⟨clients.symm ▸ List.Sublist.refl _, clock⟩
  exact commandKeeps_trans (sync.trans attached) (printNewSession_keeps ..)

private theorem groupCreationOptions_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (targetArg : Bytes) (target : Find.FindState) (name : Option Bytes) (render : GroupEventRenderer) :
    CommandKeeps st (groupCreationOptions g st inv cmd targetArg target name render) Step.state := by
  unfold groupCreationOptions
  refine (ordinary_outcomes_keeps (Groups.groupTarget_outcomes ..)).bind fun group _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · refine (ordinary_outcomes_keeps (sessionDimensions_outcomes g st cmd inv)).bind fun size _ => ?_
    exact createGroupedSession_keeps ..

private theorem newGroupedSession_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (arg : Bytes) : StepKeeps st (newGroupedSession g st inv cmd arg) := by
  unfold newGroupedSession
  refine atomicOutside_keeps (finish_keeps ?_)
  refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (some arg) .session { canFail := true })).bind fun target _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · refine (ordinary_outcomes_keeps (useName_outcomes ..)).bind fun name _ => ?_
    refine (ordinary_outcomes_keeps (Groups.checkGroupedSessionName_outcomes ..)).bind fun _ _ => ?_
    exact groupCreationOptions_keeps ..

private theorem killGroupedSession_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (killGroupedSession g st inv cmd) := by
  unfold killGroupedSession
  refine atomicOutside_keeps (finish_keeps ?_)
  refine (ordinary_outcomes_keeps (resolve_outcomes _ _ _ _ _ _)).bind fun target _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun row _ => ?_
    try dsimp only
    split
    · exact Keeps.refl _
    · split
      · exact (destroyGroup_keeps st row none none trivial).bind fun _ ready => ready
      · refine (foldM_keeps _ Prod.fst _ ?_ (st, [])).bind fun _ ready => ready
        intro acc s
        refine (ordinary_outcomes_keeps (matchesFilter_outcomes ..)).bind fun _ _ => ?_
        try dsimp only
        split
        · exact Keeps.refl _
        · exact (destroyCandidate_keeps none acc.1 s.id none trivial).bind fun _ ready => ready

private theorem groupedNewSlot_keeps (st : State) (s : Session) (target : Find.FindState)
    (cmd : Parse.Cmd) (scanned : Bool) :
    Keeps st (groupedNewSlot st s target cmd scanned).1 := by
  unfold groupedNewSlot
  try dsimp only
  split
  · split
    · rename_i next row index key ran
      exact shuffleLinks_keeps _ _ _ _ ran
    · exact Keeps.refl _
  · exact Keeps.refl _

private theorem groupedSpawnMetadata_keeps (st : State) (s : Session) (index : Option Nat) (overwrite : Bool) :
    Keeps st (groupedSpawnMetadata st s index overwrite).1 := by
  unfold groupedSpawnMetadata
  split <;> exact Keeps.refl _

private theorem prepareGroupedSpawn_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (target : Find.FindState) (name : Option Bytes) (scanned : Bool) (path : Option Bytes) :
    Keeps st (prepareGroupedSpawn g st inv cmd s target name scanned path).1 :=
  (groupedNewSlot_keeps st s target cmd scanned).trans (groupedSpawnMetadata_keeps _ _ _ _)

private theorem finishGroupedSpawn_keeps (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (st : State) (s : Session) (link : Winlink) (events : List Groups.Event) (render : GroupEventRenderer) :
    CommandKeeps st (finishGroupedSpawn g original inv cmd st s link events render) Step.state :=
  commandKeeps_trans (syncFrom_keeps st s.id) (printSession_keeps ..)

private theorem spawnGroupedWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (target : Find.FindState) (name : Option Bytes) (scanned : Bool) (render : GroupEventRenderer) :
    CommandKeeps st (spawnGroupedWindow g st inv cmd s target name scanned render) Step.state := by
  unfold spawnGroupedWindow
  refine (ordinary_outcomes_keeps (expandDirectory_outcomes ..)).bind fun path _ => ?_
  have ready := prepareGroupedSpawn_keeps g st inv cmd s target name scanned path
  refine (commandKeeps_trans ready (spawnWindow_keeps ..)).bind fun ⟨mid, row, link, events⟩ spawned => ?_
  exact commandKeeps_trans spawned (finishGroupedSpawn_keeps ..)

private theorem newGroupedWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (newGroupedWindow g st inv cmd) := by
  unfold newGroupedWindow
  refine atomicOutside_keeps (finish_keeps ?_)
  refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true })).bind fun target _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun row _ => ?_
    unfold newGroupedWindowBody
    refine (ordinary_outcomes_keeps (useName_outcomes ..)).bind fun name _ => ?_
    refine (ordinary_outcomes_keeps (existingWindow_outcomes ..)).bind fun ⟨link, scanned⟩ _ => ?_
    cases link with
    | none => exact spawnGroupedWindow_keeps ..
    | some link =>
      try dsimp only
      split
      · exact Keeps.refl _
      · exact (selectSlot_keeps st row link.index).trans (recalculateSizes_keeps _ _)

private theorem groupedSwapSelection_keeps {st swapped : State} (before : Keeps st swapped)
    (src dst : Session) (l r : Winlink) (selectBoth : Bool) :
    CommandKeeps st (groupedSwapSelection st swapped src dst l r selectBoth) Prod.fst := by
  unfold groupedSwapSelection
  split
  · exact before
  · refine (ordinary_outcomes_keeps (require_outcomes ..)).bind fun row _ => ?_
    have selected := before.trans (selectSlot_keeps swapped row r.index)
    try dsimp only
    split
    · exact selected
    · refine (ordinary_outcomes_keeps (require_outcomes ..)).bind fun _ _ => ?_
      exact selected.trans (selectSlot_keeps _ _ _)

private theorem swapGroupedWindow_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    StepKeeps st (swapGroupedWindow g st inv cmd) := by
  unfold swapGroupedWindow
  refine Keeps.trans (finish_keeps ?_) (recalculateSizes_keeps _ _)
  refine (ordinary_outcomes_keeps (resolve_outcomes g st inv (flag cmd 's') .window { defaultMarked := true })).bind fun source _ => ?_
  refine (ordinary_outcomes_keeps (resolve_outcomes _ _ _ _ _ _)).bind fun target _ => ?_
  refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun src _ => ?_
  refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun dst _ => ?_
  refine (ordinary_outcomes_keeps (resolvedLink_outcomes st src source)).bind fun l _ => ?_
  refine (ordinary_outcomes_keeps (resolvedLink_outcomes st dst target)).bind fun r _ => ?_
  try dsimp only
  split
  · exact Keeps.refl _
  · split
    · exact Keeps.refl _
    · have swap : Keeps st { swapBindings st src l dst r with marked := none } := Keeps.refl st
      refine (groupedSwapSelection_keeps swap src dst l r (has cmd 'd')).bind fun ⟨mid, selected⟩ frame => ?_
      try dsimp only
      let mark := (trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩)
      have first := (installMark_keeps frame mark).trans (syncFrom_keeps (installMark mid mark) src.id)
      split
      · exact first
      · exact first.trans (syncFrom_keeps _ dst.id)

private theorem navigateGrouped_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) : StepKeeps st (navigateGrouped g st inv cmd name) := by
  unfold navigateGrouped
  split
  · refine Keeps.trans (finish_keeps ?_) (recalculateSizes_keeps _ _)
    refine (ordinary_outcomes_keeps (resolve_outcomes _ _ _ _ _ _)).bind fun target _ => ?_
    refine (ordinary_outcomes_keeps (resolvedSession_outcomes ..)).bind fun row _ => ?_
    try dsimp only
    split
    · exact selectSlot_keeps _ _ _
    · exact Keeps.refl _
  · refine Keeps.trans ?_ (recalculateSizes_keeps _ _)
    let raw := navigationRaw g st inv cmd name
    have ready := navigationRaw_keeps g st inv cmd name
    try dsimp only
    split
    · let kind := if name == bytes "select-window" then Find.FindType.window else .session
      let target := (resolve g st inv (flag cmd 't') kind).toOption
      let wid := target.bind (fun t => t.session.bind (sessionById raw.state)) |>.bind fun s =>
        (linkAt s s.current).map Winlink.window
      change Keeps st (wid.elim raw.state (Groups.clearAlertsOn raw.state))
      cases wid <;> exact ready
    · exact ready

private theorem groupCommand_keeps {name : Bytes} {step : Step}
    (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (ran : groupCommand name g st inv cmd = some step) : StepKeeps st step := by
  unfold groupCommand at ran
  split at ran
  · obtain ⟨arg, _, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact newGroupedSession_keeps ..
  · split at ran
    · contradiction
    · split at ran
      · cases ran; exact newGroupedWindow_keeps ..
      · split at ran
        · cases ran; exact killGroupedSession_keeps ..
        · split at ran
          · cases ran; exact groupKill_keeps _ _ _ _ _ none trivial
          · split at ran
            · cases ran; exact groupUnlink_keeps _ _ _ _ _ none trivial
            · split at ran
              · cases ran; exact groupRelocate_keeps _ _ _ _ false _ none trivial
              · split at ran
                · cases ran; exact groupRelocate_keeps _ _ _ _ true _ none trivial
                · split at ran
                  · cases ran; exact swapGroupedWindow_keeps ..
                  · split at ran
                    · cases ran; exact navigateGrouped_keeps ..
                    · contradiction

theorem sessionFamily_keeps {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {check : Bool} {step : Step}
    (ran : (if check then runWithGroups g st inv cmd else runSessionUnchecked g st inv cmd) = some step) :
    StepKeeps st step := by
  cases check
  · simp only [Bool.false_eq_true, ite_false, runSessionUnchecked] at ran
    split at ran
    · rename_i raw picked
      cases ran
      exact atomicOutside_keeps (groupCommand_keeps g st inv cmd picked)
    · obtain ⟨run, picked, rfl⟩ := Option.map_eq_some_iff.mp ran
      exact commandBoundary_keeps (command_keeps picked g st inv cmd)
  · simp only [ite_true, runWithGroups_eq] at ran
    split at ran
    · rename_i raw picked
      cases ran
      split
      · exact Keeps.refl _
      · exact atomicOutside_keeps (groupCommand_keeps g st inv cmd picked)
    · unfold Sessions.run at ran
      obtain ⟨run, picked, rfl⟩ := Option.map_eq_some_iff.mp ran
      unfold checkedStep
      have original := commandBoundary_keeps (cmd := cmd) (command_keeps picked g st inv cmd)
      unfold checkStep
      try dsimp only
      split
      · exact original
      · exact Keeps.refl _

end Tmuxspec.Server.Exec.RawClientFrame
