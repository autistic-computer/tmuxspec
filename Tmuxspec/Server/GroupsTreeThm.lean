import Tmuxspec.Server.GroupsTreeCoreThm
import Tmuxspec.Server.GroupsSelectionThm
import Tmuxspec.Server.GroupsCreationThm
import Tmuxspec.Server.GroupsKillThm
import Tmuxspec.Server.SessionsWfThm

namespace Tmuxspec.Server.Groups

open Sessions
open WinlinkTree
open Parse (bytes)

theorem initial_treesValid (g : Given) (startup : Options.Startup) :
    TreesValid (initial g startup) :=
  ⟨(fun _ h => nomatch h), initial_winlinkTreesOK g startup⟩

theorem attachNewSession_trees {st : State} (valid : TreesValid st) (g : Given)
    (inv : Invocation) (cmd : Parse.Cmd) (sid : Nat) :
    TreesValid (Clients.attachNewSession g st inv cmd sid).1.state := by
  obtain ⟨edit, frame, fields⟩ := attachNewSession_metadata g st inv cmd sid
  have source (s : Session) (mem : s ∈ (Clients.attachNewSession g st inv cmd sid).1.state.sessions) :
      ∃ old ∈ st.sessions, s = edit old := by
    rw [frame] at mem
    obtain ⟨old, present, equal⟩ := List.mem_map.mp mem
    exact ⟨old, present, equal.symm⟩
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨old, hold, rfl⟩ := source s hs
    rw [fields]
    exact valid.1 old hold
  · intro s hs
    obtain ⟨old, hold, rfl⟩ := source s hs
    rw [fields]
    exact valid.2 old hold

theorem newGroupedSession_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (targetArg : Bytes) (valid : TreesValid st) :
    TreesValid (newGroupedSession g st inv cmd targetArg).state := by
  unfold newGroupedSession
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (some targetArg) .session { canFail := true }).mono
    (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
  by_cases bad : (!(positionals cmd).isEmpty || has cmd 'n') = true
  · simp only [bad, ite_true]
    exact valid
  · simp only [bad, Bool.false_eq_true, ite_false]
    refine ((useName_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun name _ => ?_
    refine ((checkGroupedSessionName_outcomes st cmd target name).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun () _ => ?_
    unfold groupCreationOptions
    refine ((groupTarget_outcomes st targetArg target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun group _ => ?_
    by_cases attach : (!has cmd 'd' && (inv.client.bind (st.clients[·]?)).any (!·.control)) = true
    · simp only [attach, ite_true]
      exact valid
    · simp only [attach, Bool.false_eq_true, ite_false]
      refine ((sessionDimensions_outcomes g st cmd inv).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun size _ => ?_
      unfold createGroupedSession
      refine ((sessionDirectories_outcomes g st inv cmd (target.session.bind (sessionById st))).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun ⟨sessionPath, panePath⟩ _ => ?_
      have alloc := allocateSession_trees valid (name.elim (prefixedName st group.stem) (st.nextSession, ·)).1
        (name.elim (prefixedName st group.stem) (st.nextSession, ·)).2 size sessionPath (newSessionEnvironment g st inv cmd)
      dsimp only
      cases allocEq : allocateSession st (name.elim (prefixedName st group.stem) (st.nextSession, ·)).1
          (name.elim (prefixedName st group.stem) (st.nextSession, ·)).2 size sessionPath (newSessionEnvironment g st inv cmd) with
      | mk st1 s1 =>
        rw [allocEq] at alloc
        have sp := spawnWindow_trees g (newSessionWindowRequest g st inv cmd panePath) alloc.1 alloc.2
        have spMap : Outcomes ((spawnWindow g st1 s1 (newSessionWindowRequest g st inv cmd panePath)).mapError
            fun failed => { failed with state := discardSessionTree failed.state (name.elim (prefixedName st group.stem) (st.nextSession, ·)).1 })
            (fun a => TreesValid a.1) (fun e => TreesValid (atomicOutside st e).state) := by
          cases eq : spawnWindow g st1 s1 (newSessionWindowRequest g st inv cmd panePath) with
          | ok a => rw [eq] at sp; exact sp
          | error e =>
            rw [eq] at sp
            exact atomicOutside_trees valid (treesValid_of_sessions rfl (treesValid_remove sp _))
        refine spMap.bind fun ⟨st2, _, _, _⟩ ok2 => ?_
        have joined := joinSessionGroup_trees ok2 (name.elim (prefixedName st group.stem) (st.nextSession, ·)).1 group
        cases jEq : joinSessionGroup st2 (name.elim (prefixedName st group.stem) (st.nextSession, ·)).1 group with
        | mk st3 ev3 =>
          rw [jEq] at joined
          refine ((require_outcomes st3 _).mono (fun _ h => h) (fun _ h => by
            rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
            · exact joined
            · exact valid)).bind fun s3 _ => ?_
          refine ((require_outcomes st3 _).mono (fun _ h => h) (fun _ h => by
            rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
            · exact joined
            · exact valid)).bind fun l3 _ => ?_
          exact (printNewSessionResult_outcomes ..).mono (fun _ h => h.1.symm ▸ attachNewSession_trees joined g inv cmd _)
            (fun _ h => deferredOutside_trees valid h)

theorem newGroupedWindow_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (newGroupedWindow g st inv cmd).state := by
  unfold newGroupedWindow
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true }).mono
    (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
  by_cases badEmpty : (has cmd 'E' && !(positionals cmd).isEmpty && positionals cmd != [[]]) = true
  · simp only [badEmpty, ite_true]
    exact valid
  · simp only [badEmpty, Bool.false_eq_true, ite_false]
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun s mem => ?_
    unfold newGroupedWindowBody
    refine ((useName_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun name _ => ?_
    refine ((existingWindow_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun ⟨existing, scanned⟩ _ => ?_
    cases existing with
    | some link =>
      dsimp only
      by_cases det : has cmd 'd' = true
      · simp only [det, ite_true]
        exact valid
      · simp only [det, Bool.false_eq_true, ite_false]
        exact recalculateSizes_trees g (selectSlot_trees valid mem link.index)
    | none =>
      unfold spawnGroupedWindow
      refine ((expandDirectory_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun path _ => ?_
      have slot : let (a, b, _) := groupedNewSlot st s target cmd scanned
          TreesValid a ∧ b ∈ a.sessions := by
        unfold groupedNewSlot
        by_cases sh : (has cmd 'a' || has cmd 'b') = true
        · simp only [sh, ite_true]
          cases eq : shuffleLinks st s (if scanned then none else target.link.bind fun l => linkAt s l.index) (has cmd 'b') with
          | none => exact ⟨valid, mem⟩
          | some plan =>
            rcases plan with ⟨a, b, _, _⟩
            have h := shuffleLinks_trees valid mem eq
            exact ⟨h.1, h.2.1⟩
        · simp only [sh, Bool.false_eq_true, ite_false]
          exact ⟨valid, mem⟩
      have prep : let (a, b, _) := prepareGroupedSpawn g st inv cmd s target name scanned path
          TreesValid a ∧ b ∈ a.sessions := by
        unfold prepareGroupedSpawn
        cases gEq : groupedNewSlot st s target cmd scanned with
        | mk st1 rest =>
          rcases rest with ⟨s1, idx1⟩
          rw [gEq] at slot
          unfold groupedSpawnMetadata
          by_cases hk : has cmd 'k' = true
          · simp only [hk, ite_true]
            exact ⟨treesValid_replace slot.1 (slot.1.1 s1 slot.2) (sessionTreeOK_of_same (slot.1.2 s1 slot.2) rfl rfl),
              replaceSession_member slot.2 rfl⟩
          · simp only [hk, Bool.false_eq_true, ite_false]
            exact slot
      cases pEq : prepareGroupedSpawn g st inv cmd s target name scanned path with
      | mk prepared rest =>
        rcases rest with ⟨old, rq⟩
        rw [pEq] at prep
        refine ((spawnWindow_trees g rq prep.1 prep.2).mono (fun _ h => h)
          (fun _ h => atomicOutside_trees valid h)).bind fun ⟨st2, s2, l2, _⟩ ok2 => ?_
        unfold finishGroupedSpawn
        have synced := syncFrom_trees ok2 s2.id
        exact (printResult_outcomes ..).mono (fun _ h => h.1.symm ▸ synced)
          (fun _ h => deferredOutside_trees valid h)

theorem killGroupedSession_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (killGroupedSession g st inv cmd).state := by
  unfold killGroupedSession
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (flag cmd 't') .session).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
  by_cases badF : (has cmd 'f' && (!has cmd 'a' || has cmd 'C')) = true
  · simp only [badF, ite_true]
    exact valid
  · simp only [badF, Bool.false_eq_true, ite_false]
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun s mem => ?_
    by_cases hc : has cmd 'C' = true
    · simp only [hc, ite_true]
      exact treesValid_replace valid (valid.1 s mem) (sessionTreeOK_of_same (valid.2 s mem) rfl rfl)
    · simp only [hc, Bool.false_eq_true, ite_false]
      by_cases hg : (!has cmd 'a' && has cmd 'g') = true
      · simp only [hg, ite_true]
        exact ((destroyGroup_trees valid s).mono (fun _ h => h) (fun _ h => deferredOutside_trees valid h)).bind
          fun _ h => h
      · simp only [hg, Bool.false_eq_true, ite_false]
        have loop (cs : List Session) (acc : State × List Event) (h : TreesValid acc.1) :
            Outcomes (cs.foldlM (fun (state, events) victim => do
              let matching ← matchesFilter g state {} (sessionScope victim) (flag cmd 'f')
              if !matching then return (state, events)
              let (state, emitted) ← destroyCandidate none state victim.id
              return (state, events ++ emitted)) acc) (fun a => TreesValid a.1) DeferredOutside := by
          induction cs generalizing acc with
          | nil => exact h
          | cons c rest ih =>
            rw [List.foldlM_cons]
            rcases acc with ⟨state, events⟩
            have step : Outcomes (do
                let matching ← matchesFilter g state {} (sessionScope c) (flag cmd 'f')
                if !matching then return (state, events)
                let (state, emitted) ← destroyCandidate none state c.id
                return (state, events ++ emitted)) (fun a => TreesValid a.1) DeferredOutside := by
              refine (matchesFilter_deferred g state {} (sessionScope c) (flag cmd 'f')).bind fun matching _ => ?_
              cases matching with
              | false =>
                simp only [Bool.not_false, ite_true]
                exact h
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ite_false]
                exact (destroyCandidate_trees h none c.id).bind fun ⟨next, _⟩ ok => ok
            exact step.bind fun next ok => ih next ok
        exact ((loop _ (st, []) valid).mono (fun _ h => h) (fun _ h => deferredOutside_trees valid h)).bind
          fun _ h => h

theorem killHosted_trees (wid sid : Nat) (pin : Option Nat) (fuel : Nat) (st : State)
    (valid : TreesValid st) (dispose : Option Dispose := none)
    (contract : DisposeContract dispose := by trivial) :
    Outcomes (killHosted wid sid pin dispose fuel st) (fun a => TreesValid a.1) DeferredOutside := by
  induction fuel generalizing st with
  | zero => exact valid
  | succ fuel ih =>
    rw [killHosted]
    cases found : sessionById st sid with
    | none => simp only; exact valid
    | some s =>
      simp only
      cases link : s.links.find? (·.window == wid) with
      | none => simp only; exact valid
      | some l =>
        simp only
        refine (detachLink_trees valid (session_lookup found).1 l pin dispose contract).bind fun ⟨next, _⟩ ok => ?_
        exact (ih next ok).bind fun ⟨after, _⟩ ok2 => ok2

theorem killWindowVisit_trees (wid : Nat) (acc : State × List Event) (candidate : Session)
    (valid : TreesValid acc.1) :
    Outcomes (killWindowVisit wid acc candidate) (fun a => TreesValid a.1) DeferredOutside := by
  rcases acc with ⟨state, events⟩
  unfold killWindowVisit
  dsimp only
  cases found : sessionById state candidate.id with
  | none => exact valid
  | some s =>
    by_cases hasLink : (s.links.any (·.window == wid)) = true
    · simp only [hasLink, Bool.not_true, Bool.false_eq_true, ite_false]
      exact (killHosted_trees wid s.id (some wid) s.links.length state valid).bind fun ⟨_, _⟩ ok => ok
    · simp only [hasLink, Bool.not_false, ite_true]
      exact valid

theorem killWindowId_group_trees (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (valid : TreesValid st) :
    Outcomes (Groups.killWindowId g st wid rekey) (fun a => TreesValid a.1) DeferredOutside := by
  unfold Groups.killWindowId
  have loop (cs : List Session) (acc : State × List Event) (h : TreesValid acc.1) :
      Outcomes (cs.foldlM (fun acc s => (killWindowVisit wid acc s).map (rekeyVisited g rekey)) acc)
        (fun a => TreesValid a.1) DeferredOutside := by
    induction cs generalizing acc with
    | nil => exact h
    | cons c rest ih =>
      rw [List.foldlM_cons]
      have v := killWindowVisit_trees wid acc c h
      cases eq : killWindowVisit wid acc c with
      | error e =>
        have de : DeferredOutside e := by simpa [eq, Outcomes] using v
        simpa [eq, Except.map, bind, Except.bind, Outcomes] using de
      | ok stage =>
        simp only [eq, Outcomes] at v
        apply ih
        unfold rekeyVisited
        cases rekey with
        | false => exact v
        | true =>
          cases stage.2.2 with
          | none => exact v
          | some sid => exact renumberGroup_trees g v sid
  exact (loop st.sessions (st, []) valid).bind fun ⟨after, _⟩ ok => releaseWindow_trees ok wid

theorem killGroupedOthers_trees (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid fuel : Nat) (st : State) (events : List Event) (valid : TreesValid st) :
    Outcomes (killGroupedOthers g inv cmd sid wid none fuel st events)
      (fun a => TreesValid a.1) DeferredOutside := by
  induction fuel generalizing st events with
  | zero => exact valid
  | succ fuel ih =>
    rw [killGroupedOthers]
    cases sessionById st sid with
    | none => exact valid
    | some s =>
      refine (findSomeM_outcomes _ _ (fun _ =>
        (matchesFilter_deferred ..).map fun _ _ => trivial)).bind fun hit _ => ?_
      cases hit with
      | none => exact valid
      | some link =>
        exact (killWindowId_group_trees g st link.window false valid).bind fun ⟨next, emitted⟩ ok =>
          ih next (events ++ emitted) ok

theorem killGroupedAllPlan_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat) (valid : TreesValid st) :
    Outcomes (killGroupedAllPlan g st inv cmd s wid)
      (fun a => TreesValid a.1) DeferredOutside := by
  unfold killGroupedAllPlan
  refine (killGroupedOthers_trees g inv cmd s.id wid s.links.length st [] valid).bind fun ⟨st1, ev1⟩ ok1 => ?_
  unfold killProtectedAliases
  cases hs : sessionById st1 s.id with
  | none => simp only [hs]; exact ok1
  | some s1 =>
    simp only [hs]
    refine (mapM_outcomes _ _ (fun _ => matchesFilter_deferred ..)).bind fun matching _ => ?_
    by_cases cond : ((s1.links.filter (·.window == wid)).length > 1 && matching.contains true) = true
    · simp only [cond, ite_true]
      exact (killWindowId_group_trees g st1 wid false ok1).bind fun ⟨_, _⟩ ok => ok
    · simp only [cond, Bool.false_eq_true, ite_false]
      exact ok1

theorem killGroupedWindow_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (killGroupedWindow g st inv cmd).state := by
  unfold killGroupedWindow
  apply recalculateSizes_trees g
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (flag cmd 't') .window).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
  by_cases badF : (has cmd 'f' && !has cmd 'a') = true
  · simp only [badF, ite_true]
    exact valid
  · simp only [badF, Bool.false_eq_true, ite_false]
    refine ((require_outcomes st target.window).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun wid _ => ?_
    by_cases ha : (!has cmd 'a') = true
    · simp only [ha, ite_true]
      exact ((killWindowId_group_trees g st wid true valid).mono (fun _ h => h)
        (fun _ h => deferredOutside_trees valid h)).bind fun _ ok => ok
    · simp only [ha, Bool.false_eq_true, ite_false]
      refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun s _ => ?_
      unfold killGroupedAll
      by_cases one : (s.links.length == 1) = true
      · simp only [one, ite_true]
        exact valid
      · simp only [one, Bool.false_eq_true, ite_false]
        refine ((killGroupedAllPlan_trees g st inv cmd s wid valid).mono (fun _ h => h)
          (fun _ h => deferredOutside_trees valid h)).bind fun ⟨st2, _⟩ ok2 => ?_
        have foldAll (cs : List Session) (state : State) (h : TreesValid state) :
            TreesValid (cs.foldl (fun state s => renumberGroup g state s.id) state) := by
          induction cs generalizing state with
          | nil => exact h
          | cons c rest ih => exact ih _ (renumberGroup_trees g h c.id)
        exact foldAll st2.sessions st2 ok2

theorem unlinkGroupedWindow_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (unlinkGroupedWindow g st inv cmd).state := by
  unfold unlinkGroupedWindow
  apply recalculateSizes_trees g
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (flag cmd 't') .window).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun s mem => ?_
  refine ((resolvedLink_outcomes st s target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun l _ => ?_
  by_cases keep : (!has cmd 'k' && linkCount st l.window == (peers st s).length) = true
  · simp only [keep, ite_true]
    exact valid
  · simp only [keep, Bool.false_eq_true, ite_false]
    exact ((detachLink_trees valid mem l).mono (fun _ h => h) (fun _ h => deferredOutside_trees valid h)).bind fun _ ok => ok

theorem publishGroupedLink_trees {st : State} {dst : Session} (valid : TreesValid st)
    (hd : dst ∈ st.sessions) (link : Winlink) (idx : Nat) :
    TreesValid (publishGroupedLink st dst link idx).1 := by
  unfold publishGroupedLink
  have prep : TreesValid ((linkAt dst idx).elim (st, dst, []) (dropLink st dst)).1 ∧
      ((linkAt dst idx).elim (st, dst, []) (dropLink st dst)).2.1.links.Pairwise (fun a b => a.index < b.index) ∧
      SessionTreeOK ((linkAt dst idx).elim (st, dst, []) (dropLink st dst)).2.1 ∧
      linkAt ((linkAt dst idx).elim (st, dst, []) (dropLink st dst)).2.1 idx = none := by
    cases hit : linkAt dst idx with
    | none => exact ⟨valid, valid.1 dst hd, valid.2 dst hd, hit⟩
    | some victim =>
      have h := dropLink_trees valid hd victim none
      have eq := (link_lookup hit).2
      exact ⟨h.1, h.2.1, h.2.2.1, eq ▸ h.2.2.2.1⟩
  dsimp only
  cases eq : (linkAt dst idx).elim (st, dst, []) (dropLink st dst) with
  | mk st1 rest =>
    rcases rest with ⟨dst1, removed⟩
    rw [eq] at prep
    have fresh : ∀ x ∈ dst1.links, x.index ≠ idx := find_none_key (key := Winlink.index) prep.2.2.2
    have insOrd := insertLink_ordered (l := ⟨idx, link.window⟩) prep.2.1 fresh
    have insTree := insertLink_treeOK (l := ⟨idx, link.window⟩) prep.2.1 fresh prep.2.2.1
    by_cases rep : (linkAt dst idx).isSome = true
    · simp only [rep, ite_true]
      exact treesValid_replace prep.1 insOrd (sessionTreeOK_of_same insTree rfl rfl)
    · simp only [rep, Bool.false_eq_true, ite_false]
      exact treesValid_replace prep.1 insOrd insTree

theorem selectGroupedLink_trees {st : State} (valid : TreesValid st) (sid idx : Nat) (force detached : Bool) :
    TreesValid (selectGroupedLink st sid idx force detached).1 := by
  unfold selectGroupedLink
  by_cases f : force = true
  · simp only [f, ite_true]
    exact treesValid_of_sessions rfl valid
  · simp only [f, Bool.false_eq_true, ite_false]
    by_cases d : detached = true
    · simp only [d, ite_true]
      exact valid
    · simp only [d, Bool.false_eq_true, ite_false]
      cases found : sessionById st sid with
      | none => exact valid
      | some s => exact selectSlot_trees valid (session_lookup found).1 idx

theorem attachGroupedLink_trees {st : State} {src dst : Session} (valid : TreesValid st)
    (hd : dst ∈ st.sessions) (link : Winlink) (idx : Nat) (detached : Bool) :
    TreesValid (attachGroupedLink st src dst link idx detached).1 := by
  unfold attachGroupedLink
  dsimp only
  have p := publishGroupedLink_trees valid hd link idx
  have s := syncFrom_trees p dst.id
  have m := installMark_trees s ((trackedMark (syncFrom (publishGroupedLink st dst link idx).1 dst.id).1).map
    (retargetMark ⟨src.id, link.index⟩ ⟨dst.id, idx⟩))
  exact selectGroupedLink_trees m dst.id idx ((linkAt dst idx).isSome && dst.current == idx) detached

theorem groupRelocationPlan_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (source : Find.FindState) (move : Bool) (valid : TreesValid st) :
    Outcomes (groupRelocationPlan g st inv cmd source move)
      (fun a => TreesValid a.1) (fun e => TreesValid (atomicOutside st e).state) := by
  unfold groupRelocationPlan
  refine ((resolvedSession_outcomes st source).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun src _ => ?_
  refine ((resolvedLink_outcomes st src source).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun link _ => ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true }).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun dst hd => ?_
  have slot : Outcomes (groupLinkSlot st src dst link target cmd)
      (fun a => TreesValid a.1 ∧ a.2.1 ∈ a.1.sessions) (fun e => TreesValid (atomicOutside st e).state) := by
    unfold groupLinkSlot
    by_cases sh : (has cmd 'a' || has cmd 'b') = true
    · simp only [sh, ite_true]
      cases eq : shuffleLinks st dst ((target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current) (has cmd 'b') with
      | none => exact valid
      | some plan =>
        rcases plan with ⟨st1, dst1, _, _⟩
        have h := shuffleLinks_trees valid hd eq
        exact ⟨h.1, h.2.1⟩
    · simp only [sh, Bool.false_eq_true, ite_false]
      exact ⟨valid, hd⟩
  refine slot.bind fun ⟨st1, dst1, idx1, link1⟩ ok1 => ?_
  by_cases same : sameGroup src dst1 = true
  · simp only [same, ite_true]
    exact atomicOutside_trees valid ok1.1
  · simp only [same, Bool.false_eq_true, ite_false]
    cases idx1.orElse (fun () => vacancy dst1 (baseIndex g st1 dst1) true) with
    | none => exact atomicOutside_trees valid ok1.1
    | some idx =>
      by_cases sameWin : ((linkAt dst1 idx).any (·.window == link1.window)) = true
      · simp only [sameWin, ite_true]
        exact atomicOutside_trees valid ok1.1
      · simp only [sameWin, Bool.false_eq_true, ite_false]
        by_cases inUse : ((linkAt dst1 idx).isSome && !has cmd 'k') = true
        · simp only [inUse, ite_true]
          exact atomicOutside_trees valid ok1.1
        · simp only [inUse, Bool.false_eq_true, ite_false]
          have att := attachGroupedLink_trees (src := src) ok1.1 ok1.2 link1 idx (has cmd 'd')
          cases aEq : attachGroupedLink st1 src dst1 link1 idx (has cmd 'd') with
          | mk st2 _ =>
            rw [aEq] at att
            have det : Outcomes (detachRelocatedLink st2 src.id link1 move)
                (fun a => TreesValid a.1) (fun e => TreesValid (atomicOutside st e).state) := by
              unfold detachRelocatedLink
              by_cases notMove : (!move) = true
              · simp only [notMove, ite_true]
                exact att
              · simp only [notMove, Bool.false_eq_true, ite_false]
                cases sFound : sessionById st2 src.id with
                | none => exact atomicOutside_trees valid att
                | some src2 =>
                  dsimp only [require, bind, Except.bind]
                  cases lFound : (linkAt src2 link1.index).filter (·.window == link1.window) with
                  | none => exact atomicOutside_trees valid att
                  | some live =>
                    exact (detachLink_trees att (session_lookup sFound).1 live).mono
                      (fun _ h => h) (fun _ h => deferredOutside_trees valid h)
            exact det.bind fun ⟨st3, _⟩ ok3 => ok3

theorem relocateGroupedWindow_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) (valid : TreesValid st) :
    TreesValid (relocateGroupedWindow g st inv cmd move).state := by
  unfold relocateGroupedWindow
  apply recalculateSizes_trees g
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (flag cmd 's') .window).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun source _ => ?_
  by_cases ren : (move && has cmd 'r') = true
  · simp only [ren, ite_true]
    refine ((resolve_outcomes g st inv (flag cmd 't') .session { quiet := true }).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun dst _ => ?_
    exact renumberOne_trees g valid dst
  · simp only [ren, Bool.false_eq_true, ite_false]
    refine (groupRelocationPlan_trees g st inv cmd source move valid).bind fun ⟨st3, sid, _⟩ ok3 => ?_
    by_cases hasS : has cmd 's' = true
    · simp only [hasS, ite_true]
      exact ok3
    · simp only [hasS, Bool.false_eq_true, ite_false]
      exact renumberLocalIf_trees g ok3 sid

theorem swapGroupedWindow_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (swapGroupedWindow g st inv cmd).state := by
  unfold swapGroupedWindow
  apply recalculateSizes_trees g
  refine finish_outcomes (P := fun step => TreesValid step.state) ?_
  refine ((resolve_outcomes g st inv (flag cmd 's') .window { defaultMarked := true }).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun source _ => ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .window).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st source).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun src _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun dst _ => ?_
  refine ((resolvedLink_outcomes st src source).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun l _ => ?_
  refine ((resolvedLink_outcomes st dst target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun r _ => ?_
  by_cases grouped : sameGroup src dst = true
  · simp only [grouped, ite_true]
    exact valid
  · simp only [grouped, Bool.false_eq_true, ite_false]
    by_cases same : (l.window == r.window) = true
    · simp only [same, ite_true]
      exact valid
    · simp only [same, Bool.false_eq_true, ite_false]
      have sw : TreesValid { swapBindings st src l dst r with marked := none } :=
        treesValid_of_sessions rfl (swapBindings_trees valid src dst l r)
      have sel : Outcomes (groupedSwapSelection st { swapBindings st src l dst r with marked := none } src dst l r (has cmd 'd'))
          (fun a => TreesValid a.1) (fun e => TreesValid e.state) := by
        unfold groupedSwapSelection
        by_cases det : (!has cmd 'd') = true
        · simp only [det, ite_true]
          exact sw
        · simp only [det, Bool.false_eq_true, ite_false]
          refine ((require_outcomes st _).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun s1 h1 => ?_
          have ok1 := selectSlot_trees sw (session_lookup h1).1 r.index
          by_cases sameS : (src.id == dst.id) = true
          · simp only [sameS, ite_true]
            exact ok1
          · simp only [sameS, Bool.false_eq_true, ite_false]
            refine ((require_outcomes st _).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun s2 h2 => ?_
            exact selectSlot_trees ok1 (session_lookup h2).1 l.index
      refine sel.bind fun ⟨st1, _⟩ ok1 => ?_
      have m := installMark_trees ok1 ((trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩))
      have f1 := syncFrom_trees m src.id
      cases fEq : syncFrom (installMark st1 ((trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩))) src.id with
      | mk st2 _ =>
        rw [fEq] at f1
        by_cases sameS : (src.id == dst.id) = true
        · simp only [sameS, ite_true]
          exact f1
        · simp only [sameS, Bool.false_eq_true, ite_false]
          exact syncFrom_trees f1 dst.id

theorem navigationRaw_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) (valid : TreesValid st) : TreesValid (navigationRaw g st inv cmd name).state := by
  unfold navigationRaw
  refine finish_outcomes (P := fun step => TreesValid step.state) ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') (if name == bytes "select-window" then .window else .session)).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun s mem => ?_
  by_cases rel : ((name == bytes "next-window" || has cmd 'n') || (name == bytes "previous-window" || has cmd 'p') || (name == bytes "last-window" || has cmd 'l')) = true
  · simp only [rel, ite_true]
    cases (if (name == bytes "next-window" || has cmd 'n') || (name == bytes "previous-window" || has cmd 'p') then
        nextIndex s (!(name == bytes "next-window" || has cmd 'n')) (has cmd 'a')
        else lastIndex s).filter (· != s.current) with
    | none => exact valid
    | some idx => exact (select_trees valid mem idx).1
  · simp only [rel, Bool.false_eq_true, ite_false]
    refine ((resolvedLink_outcomes st s target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun l _ => ?_
    by_cases tog : (has cmd 'T' && l.index == s.current) = true
    · simp only [tog, ite_true]
      cases lastIndex s with
      | none => exact valid
      | some idx => exact (select_trees valid mem idx).1
    · simp only [tog, Bool.false_eq_true, ite_false]
      exact (select_trees valid mem l.index).1

theorem navigation_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) (valid : TreesValid st) : TreesValid (navigation g st inv cmd name).state := by
  unfold navigation
  apply recalculateSizes_trees
  have raw := navigationRaw_trees g st inv cmd name valid
  unfold navigationAlerts
  split
  · cases ((navigationRaw g st inv cmd name).current.bind (·.window)) with
    | none => exact raw
    | some wid => exact clearAlertsOn_trees raw wid
  · exact raw

theorem navigateGrouped_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) (valid : TreesValid st) : TreesValid (navigateGrouped g st inv cmd name).state := by
  unfold navigateGrouped
  by_cases alert : (has cmd 'a' && (name == bytes "next-window" || name == bytes "previous-window")) = true
  · simp only [alert, ite_true]
    apply recalculateSizes_trees g
    refine finish_outcomes (P := fun step => TreesValid step.state) ?_
    refine ((resolve_outcomes g st inv (flag cmd 't') .session).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun target _ => ?_
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun s mem => ?_
    cases ((nextIndex s (!(name == bytes "next-window")) true).filter (· != s.current)) with
    | none => exact valid
    | some index => exact selectSlot_trees valid mem index
  · simp only [alert, Bool.false_eq_true, ite_false]
    apply recalculateSizes_trees g
    have raw := navigationRaw_trees g st inv cmd name valid
    by_cases chg : ((navigationRaw g st inv cmd name).events.contains (bytes "session-window-changed")) = true
    · simp only [chg, ite_true]
      cases ((resolve g st inv (flag cmd 't') (if name == bytes "select-window" then Find.FindType.window else .session)).toOption.bind
        (fun t => t.session.bind (sessionById (navigationRaw g st inv cmd name).state)) |>.bind fun s =>
        (linkAt s s.current).map Winlink.window) with
      | none => exact raw
      | some wid => exact clearAlertsOn_trees raw wid
    · simp only [chg, Bool.false_eq_true, ite_false]
      exact raw

theorem groupCommand_trees {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (valid : TreesValid st)
    (ran : groupCommand (entryName cmd) g st inv cmd = some step) : TreesValid step.state := by
  unfold groupCommand at ran
  by_cases h1 : (entryName cmd == bytes "new-session") = true
  · simp only [h1, ite_true] at ran
    cases t : flag cmd 't' with
    | none => simp [t] at ran
    | some arg =>
      simp only [t, Option.map_some, Option.some.injEq] at ran
      exact ran ▸ newGroupedSession_trees g st inv cmd arg valid
  · simp only [h1, Bool.false_eq_true, ite_false] at ran
    by_cases h2 : (!st.sessions.any (·.group.isSome)) = true
    · simp [h2] at ran
    · simp only [h2, Bool.false_eq_true, ite_false] at ran
      by_cases h3 : (entryName cmd == bytes "new-window") = true
      · simp only [h3, ite_true, Option.some.injEq] at ran
        exact ran ▸ newGroupedWindow_trees g st inv cmd valid
      · simp only [h3, Bool.false_eq_true, ite_false] at ran
        by_cases h4 : (entryName cmd == bytes "kill-session") = true
        · simp only [h4, ite_true, Option.some.injEq] at ran
          exact ran ▸ killGroupedSession_trees g st inv cmd valid
        · simp only [h4, Bool.false_eq_true, ite_false] at ran
          by_cases h5 : (entryName cmd == bytes "kill-window") = true
          · simp only [h5, ite_true, Option.some.injEq] at ran
            exact ran ▸ killGroupedWindow_trees g st inv cmd valid
          · simp only [h5, Bool.false_eq_true, ite_false] at ran
            by_cases h6 : (entryName cmd == bytes "unlink-window") = true
            · simp only [h6, ite_true, Option.some.injEq] at ran
              exact ran ▸ unlinkGroupedWindow_trees g st inv cmd valid
            · simp only [h6, Bool.false_eq_true, ite_false] at ran
              by_cases h7 : (entryName cmd == bytes "link-window") = true
              · simp only [h7, ite_true, Option.some.injEq] at ran
                exact ran ▸ relocateGroupedWindow_trees g st inv cmd false valid
              · simp only [h7, Bool.false_eq_true, ite_false] at ran
                by_cases h8 : (entryName cmd == bytes "move-window") = true
                · simp only [h8, ite_true, Option.some.injEq] at ran
                  exact ran ▸ relocateGroupedWindow_trees g st inv cmd true valid
                · simp only [h8, Bool.false_eq_true, ite_false] at ran
                  by_cases h9 : (entryName cmd == bytes "swap-window") = true
                  · simp only [h9, ite_true, Option.some.injEq] at ran
                    exact ran ▸ swapGroupedWindow_trees g st inv cmd valid
                  · simp only [h9, Bool.false_eq_true, ite_false] at ran
                    by_cases h10 : ((["select-window", "next-window", "previous-window", "last-window"].map bytes).contains (entryName cmd)) = true
                    · simp only [h10, ite_true, Option.some.injEq] at ran
                      exact ran ▸ navigateGrouped_trees g st inv cmd (entryName cmd) valid
                    · simp only [h10, Bool.false_eq_true, ite_false] at ran
                      cases ran

theorem createSession_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Option Session) (name winName : Option Bytes) (valid : TreesValid st) :
    Outcomes (createSession g st inv cmd target name winName)
      (fun step => TreesValid step.state) (fun e => TreesValid (atomicOutside st e).state) := by
  unfold createSession
  refine ((sessionDirectories_outcomes g st inv cmd target).mono (fun _ h => h)
    (fun _ h => ordinaryFailure_trees valid h)).bind fun ⟨sessionPath, panePath⟩ _ => ?_
  refine ((sessionDimensions_outcomes g st cmd inv).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun size _ => ?_
  let pair := match name with
    | some n => ((freshSession st).1, n)
    | none => freshName st
  have alloc := allocateSession_trees valid pair.1 pair.2 size sessionPath (newSessionEnvironment g st inv cmd)
  dsimp only
  cases allocEq : allocateSession st pair.1 pair.2 size sessionPath (newSessionEnvironment g st inv cmd) with
  | mk st1 s1 =>
    rw [allocEq] at alloc
    have sp := spawnWindow_trees g (newSessionWindowRequest g st inv cmd panePath winName (positionals cmd)) alloc.1 alloc.2
    have spMap : Outcomes ((spawnWindow g st1 s1 (newSessionWindowRequest g st inv cmd panePath winName (positionals cmd))).mapError
        fun failed => { failed with state := discardSessionTree failed.state pair.1 })
        (fun a => TreesValid a.1) (fun e => TreesValid (atomicOutside st e).state) := by
      cases eq : spawnWindow g st1 s1 (newSessionWindowRequest g st inv cmd panePath winName (positionals cmd)) with
      | ok a => rw [eq] at sp; exact sp
      | error e =>
        rw [eq] at sp
        exact atomicOutside_trees valid (treesValid_of_sessions rfl (treesValid_remove sp _))
    refine spMap.bind fun ⟨st2, s, _, _⟩ ok2 => ?_
    exact (printNewSessionResult_outcomes ..).mono (fun _ h => h.1.symm ▸ attachNewSession_trees ok2 g inv cmd s.id)
      (fun _ h => deferredOutside_trees valid h)

theorem newSession_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (newSession g st inv cmd).state := by
  unfold newSession
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (flag cmd 't') .session { canFail := true }).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
  by_cases bad : (has cmd 't' && (!(positionals cmd).isEmpty || has cmd 'n')) = true
  · simp only [bad, ite_true]
    exact valid
  · simp only [bad, Bool.false_eq_true, ite_false]
    refine ((useName_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun winName _ => ?_
    refine ((useName_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun name _ => ?_
    unfold createSessionIfFresh
    dsimp only
    cases name with
    | none =>
      by_cases attA : (has cmd 'A' && (target.session.bind (sessionById st)).isSome) = true
      · simp only [attA, ite_true]
        exact valid
      · simp only [attA, Bool.false_eq_true, ite_false]
        by_cases ht : has cmd 't' = true
        · simp only [ht, ite_true]
          exact valid
        · simp only [ht, Bool.false_eq_true, ite_false]
          by_cases attach : (!has cmd 'd' && (inv.client.bind (st.clients[·]?)).any (!·.control)) = true
          · simp only [attach, ite_true]
            exact valid
          · simp only [attach, Bool.false_eq_true, ite_false]
            exact createSession_trees g st inv cmd _ none winName valid
    | some n =>
      by_cases attA : (has cmd 'A' && (sessionByName st n).isSome) = true
      · simp only [attA, ite_true]
        exact valid
      · simp only [attA, Bool.false_eq_true, ite_false]
        by_cases dup : (sessionByName st n).isSome = true
        · simp only [dup, ite_true]
          exact valid
        · simp only [dup, Bool.false_eq_true, ite_false]
          by_cases ht : has cmd 't' = true
          · simp only [ht, ite_true]
            exact valid
          · simp only [ht, Bool.false_eq_true, ite_false]
            by_cases attach : (!has cmd 'd' && (inv.client.bind (st.clients[·]?)).any (!·.control)) = true
            · simp only [attach, ite_true]
              exact valid
            · simp only [attach, Bool.false_eq_true, ite_false]
              exact createSession_trees g st inv cmd _ (some n) winName valid

theorem killSession_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (killSession g st inv cmd).state := by
  unfold killSession
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (flag cmd 't') .session).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
  by_cases badF : (has cmd 'f' && (!has cmd 'a' || has cmd 'C')) = true
  · simp only [badF, ite_true]
    exact valid
  · simp only [badF, Bool.false_eq_true, ite_false]
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun s _ => ?_
    by_cases hc : has cmd 'C' = true
    · simp only [hc, ite_true]
      exact valid
    · simp only [hc, Bool.false_eq_true, ite_false]
      by_cases hg : (has cmd 'g' && !has cmd 'a' && s.group.isSome) = true
      · simp only [hg, ite_true]
        exact valid
      · simp only [hg, Bool.false_eq_true, ite_false]
        have loop (cs : List Session) (acc : State × List String) (h : TreesValid acc.1) :
            Outcomes (cs.foldlM (fun (state, events) candidate => do
              let matching ← matchesFilter g state {} (sessionScope candidate) (flag cmd 'f')
              if !matching then return (state, events)
              if dispositionNeeded state candidate then
                throw (outside state "kill-session client disposition")
              if candidate.group.isSome then throw (outside state "kill-session session group")
              let (state, emitted) := destroySession state candidate
              return (state, events ++ emitted)) acc) (fun a => TreesValid a.1) DeferredOutside := by
          induction cs generalizing acc with
          | nil => exact h
          | cons c rest ih =>
            rw [List.foldlM_cons]
            rcases acc with ⟨state, events⟩
            have step : Outcomes (do
                let matching ← matchesFilter g state {} (sessionScope c) (flag cmd 'f')
                if !matching then return (state, events)
                if dispositionNeeded state c then
                  throw (outside state "kill-session client disposition")
                if c.group.isSome then throw (outside state "kill-session session group")
                let (state, emitted) := destroySession state c
                return (state, events ++ emitted)) (fun a => TreesValid a.1) DeferredOutside := by
              refine (matchesFilter_deferred g state {} (sessionScope c) (flag cmd 'f')).bind fun matching _ => ?_
              cases matching with
              | false =>
                simp only [Bool.not_false, ite_true]
                exact h
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ite_false]
                by_cases disp : dispositionNeeded state c = true
                · simp only [disp, ite_true]
                  exact ⟨_, _, rfl⟩
                · simp only [disp, Bool.false_eq_true, ite_false]
                  by_cases grp : c.group.isSome = true
                  · simp only [grp, ite_true]
                    exact ⟨_, _, rfl⟩
                  · simp only [grp, Bool.false_eq_true, ite_false]
                    exact destroySession_trees h c
            exact step.bind fun next ok => ih next ok
        exact ((loop _ (st, []) valid).mono (fun _ h => h) (fun _ h => deferredOutside_trees valid h)).bind fun _ ok => ok

theorem renameSession_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (renameSession g st inv cmd).state := by
  unfold renameSession
  refine finish_outcomes (P := fun step => TreesValid step.state) ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .session).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun s mem => ?_
  refine ((nameArgument_outcomes ..).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun name _ => ?_
  by_cases unchanged : (name == s.name) = true
  · simp only [unchanged, ite_true]
    exact valid
  · simp only [unchanged, Bool.false_eq_true, ite_false]
    by_cases taken : (sessionByName st name).isSome = true
    · simp only [taken, ite_true]
      exact valid
    · simp only [taken, Bool.false_eq_true, ite_false]
      exact treesValid_insert (treesValid_remove valid s.id) (valid.1 s mem)
        (sessionTreeOK_of_same (valid.2 s mem) rfl rfl)

theorem newWindow_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (newWindow g st inv cmd).state := by
  unfold newWindow
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true }).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
  by_cases badEmpty : (has cmd 'E' && !(positionals cmd).isEmpty && positionals cmd != [[]]) = true
  · simp only [badEmpty, ite_true]
    exact valid
  · simp only [badEmpty, Bool.false_eq_true, ite_false]
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun s mem => ?_
    refine ((useName_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun name _ => ?_
    refine ((existingWindow_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun ⟨existing, scanned⟩ _ => ?_
    cases existing with
    | some link =>
      dsimp only
      by_cases det : has cmd 'd' = true
      · simp only [det, ite_true]
        exact valid
      · simp only [det, Bool.false_eq_true, ite_false]
        exact recalculateSizes_trees g (select_trees valid mem link.index).1
    | none =>
      by_cases grp : s.group.isSome = true
      · simp only [grp, ite_true]
        exact valid
      · simp only [grp, Bool.false_eq_true, ite_false]
        refine ((expandDirectory_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun path _ => ?_
        have finishSpawn (st1 : State) (s1 : Session) (idx1 : Option Nat)
            (v1 : TreesValid st1) (m1 : s1 ∈ st1.sessions) :
            Outcomes (do
              let (st2, s2, link, events) ← spawnWindow g st1 s1 (newWindowRequest g st st1 inv cmd s1 idx1 name path)
              let atLink := fromLink st2 s2 link
              let step := ok st2 (events ++ ["after-new-window"])
              let current := if !has cmd 'd' || s2.current == link.index then some atLink else none
              let step := { step with current }
              printResult g (withTargetClient g st inv) cmd atLink step "#{session_name}:#{window_index}.#{pane_index}")
              (fun step => TreesValid step.state) (fun e => TreesValid (atomicOutside st e).state) := by
          refine ((spawnWindow_trees g _ v1 m1).mono (fun _ h => h)
            (fun _ h => atomicOutside_trees valid h)).bind fun ⟨st2, _, _, _⟩ ok2 => ?_
          exact (printResult_outcomes ..).mono (fun _ h => h.1.symm ▸ ok2)
            (fun _ h => deferredOutside_trees valid h)
        by_cases sh : (has cmd 'a' || has cmd 'b') = true
        · simp only [sh, ite_true]
          cases eq : shuffle st s (if scanned then none else target.link.bind fun l => linkAt s l.index) (has cmd 'b') with
          | none =>
            exact finishSpawn st s (targetIndex target) valid mem
          | some plan =>
            rcases plan with ⟨a, b, idx1, _⟩
            have h := shuffle_trees valid mem eq
            exact finishSpawn a b (some idx1) h.1 h.2.1
        · simp only [sh, Bool.false_eq_true, ite_false]
          exact finishSpawn st s (targetIndex target) valid mem

theorem killFromSession_trees (s : Session) (wid : Nat) (acc : State × List String)
    (valid : TreesValid acc.1) : TreesValid (killFromSession s wid acc).1 := by
  unfold killFromSession
  induction s.links generalizing acc with
  | nil => exact valid
  | cons l rest ih =>
    rw [List.foldl_cons]
    apply ih
    rcases acc with ⟨state, events⟩
    dsimp only
    by_cases neq : (l.window != wid) = true
    · simp only [neq, ite_true]
      exact valid
    · simp only [neq, Bool.false_eq_true, ite_false]
      cases found : sessionById state s.id with
      | none => exact valid
      | some actual => exact detach_trees valid (session_lookup found).1 l (some wid)

theorem killWindowId_plain_trees (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (valid : TreesValid st) : TreesValid (Sessions.killWindowId g st wid rekey).1 := by
  unfold Sessions.killWindowId
  have loop (ss : List Session) (acc : State × List String) (h : TreesValid acc.1) :
      TreesValid (ss.foldl (fun acc s =>
        let (st, events) := killFromSession s wid acc
        (if rekey then renumberIf g st s.id else st, events)) acc).1 := by
    induction ss generalizing acc with
    | nil => exact h
    | cons s rest ih =>
      rw [List.foldl_cons]
      apply ih
      have k := killFromSession_trees s wid acc h
      cases eq : killFromSession s wid acc with
      | mk state _ =>
        rw [eq] at k
        cases rekey with
        | false => exact k
        | true => exact renumberIf_trees g k s.id
  exact releaseWindow_trees (loop _ (st, []) valid) wid

theorem killOthers_plain_trees (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid fuel : Nat) (st : State) (events : List String) (valid : TreesValid st) :
    Outcomes (killOthers g inv cmd sid wid fuel st events) (fun a => TreesValid a.1) DeferredOutside := by
  induction fuel generalizing st events with
  | zero => exact valid
  | succ fuel ih =>
    rw [killOthers]
    cases sessionById st sid with
    | none => exact valid
    | some s =>
      refine (findSomeM_outcomes _ _ (fun _ =>
        (matchesFilter_deferred ..).map fun _ _ => trivial)).bind fun hit _ => ?_
      cases hit with
      | none => exact valid
      | some link =>
        exact (canKill_outcomes st link.window).bind fun _ _ =>
          ih _ _ (killWindowId_plain_trees g st link.window false valid)

theorem killWindow_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (killWindow g st inv cmd).state := by
  unfold killWindow killWindowRaw
  apply recalculateSizes_trees g
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (flag cmd 't') .window).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
  by_cases badF : (has cmd 'f' && !has cmd 'a') = true
  · simp only [badF, ite_true]
    exact valid
  · simp only [badF, Bool.false_eq_true, ite_false]
    by_cases ha : (!has cmd 'a') = true
    · simp only [ha, ite_true]
      refine ((require_outcomes st target.window).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun wid _ => ?_
      exact ((canKill_outcomes st wid).mono (fun _ h => h) (fun _ h => deferredOutside_trees valid h)).bind
        fun _ _ => killWindowId_plain_trees g st wid true valid
    · simp only [ha, Bool.false_eq_true, ite_false]
      refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun s _ => ?_
      refine ((resolvedLink_outcomes st s target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun l _ => ?_
      by_cases one : (s.links.length == 1) = true
      · simp only [one, ite_true]
        exact valid
      · simp only [one, Bool.false_eq_true, ite_false]
        refine ((killOthers_plain_trees g inv cmd s.id l.window s.links.length st [] valid).mono (fun _ h => h)
          (fun _ h => deferredOutside_trees valid h)).bind fun ⟨st1, ev1⟩ ok1 => ?_
        have loop (ss : List Session) (state : State) (h : TreesValid state) :
            TreesValid (ss.foldl (fun state s => renumberIf g state s.id) state) := by
          induction ss generalizing state with
          | nil => exact h
          | cons s rest ih => exact ih _ (renumberIf_trees g h s.id)
        cases sessionById st1 s.id with
        | none => exact loop st1.sessions st1 ok1
        | some s1 =>
          refine ((mapM_outcomes _ _ (fun _ => matchesFilter_deferred ..)).mono (fun _ h => h)
            (fun _ h => deferredOutside_trees valid h)).bind fun matching _ => ?_
          by_cases cond : ((s1.links.filter (·.window == l.window)).length > 1 && matching.contains true) = true
          · simp only [cond, ite_true]
            refine ((canKill_outcomes st1 l.window).mono (fun _ h => h) (fun _ h => deferredOutside_trees valid h)).bind fun _ _ => ?_
            exact loop _ _ (killWindowId_plain_trees g st1 l.window false ok1)
          · simp only [cond, Bool.false_eq_true, ite_false]
            exact loop st1.sessions st1 ok1

theorem attachLink_trees {st : State} {dst : Session} {l : Winlink} (valid : TreesValid st)
    (hd : dst ∈ st.sessions) (absent : linkAt dst l.index = none) (detached force : Bool) :
    TreesValid (attachLink st dst l detached force).1 := by
  unfold attachLink
  have fresh : ∀ x ∈ dst.links, x.index ≠ l.index := find_none_key (key := Winlink.index) absent
  have ord := insertLink_ordered (l := l) (valid.1 dst hd) fresh
  have tree := insertLink_treeOK (l := l) (valid.1 dst hd) fresh (valid.2 dst hd)
  have mid := treesValid_replace valid ord tree
  have mem : insertLink dst l ∈ (replaceSession st (insertLink dst l)).sessions :=
    replaceSession_member hd rfl
  by_cases f : force = true
  · simp only [f, ite_true]
    exact treesValid_of_sessions rfl (treesValid_replace mid ord (sessionTreeOK_of_same tree rfl rfl))
  · simp only [f, Bool.false_eq_true, ite_false]
    by_cases d : detached = true
    · simp only [d, ite_true]
      exact mid
    · simp only [d, Bool.false_eq_true, ite_false]
      exact (select_trees mid mem l.index).1

theorem relocate_body_trees (g : Given) (st st1 : State) (cmd : Parse.Cmd) (move : Bool)
    (src dst1 : Session) (idx1 : Option Nat) (link1 : Winlink)
    (valid : TreesValid st) (ok1 : TreesValid st1) (hd1 : dst1 ∈ st1.sessions) :
    Outcomes (do
      if sameGroup src dst1 then throw (error st1 "sessions are grouped")
      let base := baseIndex g st1 dst1
      let some idx := idx1.orElse (fun () => vacancy dst1 base true)
        | throw (failure st1 (some (bytes "index in use: -" ++ numbered (base + 1))))
      let victim := linkAt dst1 idx
      if victim.any (·.window == link1.window) then
        throw (failure st1 (some (bytes "same index: " ++ numbered idx)))
      if victim.isSome && !has cmd 'k' then
        throw (failure st1 (some (bytes "index in use: " ++ numbered idx)))
      if dst1.group.isSome || (move && src.group.isSome) then
        throw (outside st1 "move/link-window session group")
      let force := victim.isSome && dst1.current == idx
      let (st2, dst2, removed) := victim.elim (st1, dst1, []) (dropLink st1 dst1)
      let newLink : Winlink := ⟨idx, link1.window⟩
      let (st3, _, selected) := attachLink st2 dst2 newLink (has cmd 'd') force
      let st3 := transferMark st3 src link1 dst2 idx
      let (st4, detached) ← if move then do
        let src' ← require st3 (sessionById st3 src.id)
        if src'.links.length == 1 && dispositionNeeded st3 src' then
          throw (outside st3 "move-window client disposition")
        pure (detach st3 src' link1)
        else pure (st3, [])
      let st4 := if has cmd 's' then st4 else renumberIf g st4 src.id
      return ok st4 (removed ++ ["window-linked"] ++ selected ++ detached))
      (fun step => TreesValid step.state) (fun e => TreesValid (atomicOutside st e).state) := by
  by_cases sameG : sameGroup src dst1 = true
  · simp only [sameG, ite_true]
    exact atomicOutside_trees valid ok1
  · simp only [sameG, Bool.false_eq_true, ite_false]
    cases idx1.orElse (fun () => vacancy dst1 (baseIndex g st1 dst1) true) with
    | none => exact atomicOutside_trees valid ok1
    | some idx =>
      by_cases sameWin : ((linkAt dst1 idx).any (·.window == link1.window)) = true
      · simp only [sameWin, ite_true]
        exact atomicOutside_trees valid ok1
      · simp only [sameWin, Bool.false_eq_true, ite_false]
        by_cases inUse : ((linkAt dst1 idx).isSome && !has cmd 'k') = true
        · simp only [inUse, ite_true]
          exact atomicOutside_trees valid ok1
        · simp only [inUse, Bool.false_eq_true, ite_false]
          by_cases anyG : (dst1.group.isSome || (move && src.group.isSome)) = true
          · simp only [anyG, ite_true]
            exact valid
          · simp only [anyG, Bool.false_eq_true, ite_false]
            have prep : TreesValid ((linkAt dst1 idx).elim (st1, dst1, []) (dropLink st1 dst1)).1 ∧
                ((linkAt dst1 idx).elim (st1, dst1, []) (dropLink st1 dst1)).2.1 ∈
                  ((linkAt dst1 idx).elim (st1, dst1, []) (dropLink st1 dst1)).1.sessions ∧
                linkAt ((linkAt dst1 idx).elim (st1, dst1, []) (dropLink st1 dst1)).2.1 idx = none := by
              cases hit : linkAt dst1 idx with
              | none => exact ⟨ok1, hd1, hit⟩
              | some victim =>
                have h := dropLink_trees ok1 hd1 victim none
                have eq := (link_lookup hit).2
                exact ⟨h.1, h.2.2.2.2, eq ▸ h.2.2.2.1⟩
            cases pEq : (linkAt dst1 idx).elim (st1, dst1, []) (dropLink st1 dst1) with
            | mk st2 rest =>
              rcases rest with ⟨dst2, _⟩
              rw [pEq] at prep
              have att := attachLink_trees (l := ⟨idx, link1.window⟩) prep.1 prep.2.1 prep.2.2 (has cmd 'd')
                ((linkAt dst1 idx).isSome && dst1.current == idx)
              cases aEq : attachLink st2 dst2 ⟨idx, link1.window⟩ (has cmd 'd')
                  ((linkAt dst1 idx).isSome && dst1.current == idx) with
              | mk st3 _ =>
                rw [aEq] at att
                have tr := installMark_trees att ((trackedMark st3).map (retargetMark ⟨src.id, link1.index⟩ ⟨dst2.id, idx⟩))
                have fin (st4 : State) (ok4 : TreesValid st4) :
                    TreesValid (if has cmd 's' then st4 else renumberIf g st4 src.id) := by
                  by_cases hasS : has cmd 's' = true
                  · simp only [hasS, ite_true]; exact ok4
                  · simp only [hasS, Bool.false_eq_true, ite_false]; exact renumberIf_trees g ok4 src.id
                cases move with
                | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  exact fin _ tr
                | true =>
                  simp only [ite_true]
                  cases found : sessionById (transferMark st3 src link1 dst2 idx) src.id with
                  | none =>
                    simp only [require]
                    exact atomicOutside_trees valid tr
                  | some src' =>
                    simp only [require, bind, Except.bind]
                    by_cases disp : (src'.links.length == 1 && dispositionNeeded (transferMark st3 src link1 dst2 idx) src') = true
                    · simp only [disp, ite_true]
                      exact valid
                    · simp only [disp, Bool.false_eq_true, ite_false]
                      exact fin _ (detach_trees tr (session_lookup found).1 link1)

theorem relocate_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) (move : Bool)
    (valid : TreesValid st) : TreesValid (relocate g st inv cmd move).state := by
  unfold relocate relocateRaw
  apply recalculateSizes_trees g
  apply finishAtomic_trees valid
  refine ((resolve_outcomes g st inv (flag cmd 's') .window).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun source _ => ?_
  by_cases ren : (move && has cmd 'r') = true
  · simp only [ren, ite_true]
    refine ((resolve_outcomes g st inv (flag cmd 't') .session { quiet := true }).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun dst _ => ?_
    exact renumber_trees g valid dst
  · simp only [ren, Bool.false_eq_true, ite_false]
    refine ((resolvedSession_outcomes st source).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun src _ => ?_
    refine ((resolvedLink_outcomes st src source).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun link _ => ?_
    refine ((resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true }).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun target _ => ?_
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => ordinaryFailure_trees valid h)).bind fun dst hd => ?_
    by_cases sh : (has cmd 'a' || has cmd 'b') = true
    · simp only [sh, ite_true]
      cases eq : shuffle st dst ((target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current) (has cmd 'b') with
      | none =>
        exact valid
      | some plan =>
        rcases plan with ⟨st1, dst1, idx1, rekey⟩
        have h := shuffle_trees valid hd eq
        exact relocate_body_trees g st st1 cmd move src dst1 (some idx1)
          (if src.id == dst.id then { link with index := rekey link.index } else link) valid h.1 h.2.1
    · simp only [sh, Bool.false_eq_true, ite_false]
      exact relocate_body_trees g st st cmd move src dst (targetIndex target) link valid valid hd

theorem unlinkWindow_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (unlinkWindow g st inv cmd).state := by
  unfold unlinkWindow unlinkWindowRaw
  apply recalculateSizes_trees g
  refine finish_outcomes (P := fun step => TreesValid step.state) ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .window).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun s mem => ?_
  refine ((resolvedLink_outcomes st s target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun l _ => ?_
  by_cases grp : s.group.isSome = true
  · simp only [grp, ite_true]
    exact valid
  · simp only [grp, Bool.false_eq_true, ite_false]
    by_cases keep : (!has cmd 'k' && linkCount st l.window == 1) = true
    · simp only [keep, ite_true]
      exact valid
    · simp only [keep, Bool.false_eq_true, ite_false]
      by_cases disp : (s.links.length == 1 && dispositionNeeded st s) = true
      · simp only [disp, ite_true]
        exact valid
      · simp only [disp, Bool.false_eq_true, ite_false]
        exact detach_trees valid mem l

theorem swapWindow_trees (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (valid : TreesValid st) : TreesValid (swapWindow g st inv cmd).state := by
  unfold swapWindow swapWindowRaw
  apply recalculateSizes_trees g
  refine finish_outcomes (P := fun step => TreesValid step.state) ?_
  refine ((resolve_outcomes g st inv (flag cmd 's') .window { defaultMarked := true }).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun source _ => ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .window).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st source).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun src _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun dst _ => ?_
  refine ((resolvedLink_outcomes st src source).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun l _ => ?_
  refine ((resolvedLink_outcomes st dst target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun r _ => ?_
  by_cases sameG : sameGroup src dst = true
  · simp only [sameG, ite_true]
    exact valid
  · simp only [sameG, Bool.false_eq_true, ite_false]
    by_cases sameW : (l.window == r.window) = true
    · simp only [sameW, ite_true]
      exact valid
    · simp only [sameW, Bool.false_eq_true, ite_false]
      by_cases anyG : touchesGroup [src, dst] = true
      · simp only [anyG, ite_true]
        exact valid
      · simp only [anyG, Bool.false_eq_true, ite_false]
        have sw : TreesValid { swapBindings st src l dst r with marked := none } :=
          treesValid_of_sessions rfl (swapBindings_trees valid src dst l r)
        by_cases det : (!has cmd 'd') = true
        · simp only [det, ite_true]
          exact installMark_trees sw ((trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩))
        · simp only [det, Bool.false_eq_true, ite_false]
          refine ((require_outcomes st _).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun s1 h1 => ?_
          have sel1 := select_trees sw (session_lookup h1).1 r.index
          cases eq1 : select { swapBindings st src l dst r with marked := none } s1 r.index with
          | mk st1 _ =>
            rw [eq1] at sel1
            by_cases sameS : (src.id == dst.id) = true
            · simp only [sameS, ite_true]
              exact installMark_trees sel1.1 ((trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩))
            · simp only [sameS, Bool.false_eq_true, ite_false]
              refine ((require_outcomes st _).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid)).bind fun s2 h2 => ?_
              have sel2 := select_trees sel1.1 (session_lookup h2).1 l.index
              cases eq2 : select st1 s2 l.index with
              | mk st2 _ =>
                rw [eq2] at sel2
                exact installMark_trees sel2.1 ((trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩))

theorem command_trees {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {exec : Executor} (valid : TreesValid st) (chosen : command (entryName cmd) = some exec) :
    TreesValid (exec g st inv cmd).state := by
  unfold command at chosen
  dsimp only at chosen
  obtain ⟨row, picked, rfl⟩ := Option.map_eq_some_iff.mp chosen
  have mem := (find_some_key (key := commandNameOf) picked).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact newSession_trees g st inv cmd valid
  · exact killSession_trees g st inv cmd valid
  · exact renameSession_trees g st inv cmd valid
  · exact treesValid_of_sessions (hasSession_sessions g st inv cmd) valid
  · exact newWindow_trees g st inv cmd valid
  · exact killWindow_trees g st inv cmd valid
  · exact treesValid_of_sessions (renameWindow_sessions g st inv cmd) valid
  · exact navigation_trees g st inv cmd (bytes "select-window") valid
  · exact navigation_trees g st inv cmd (bytes "next-window") valid
  · exact navigation_trees g st inv cmd (bytes "previous-window") valid
  · exact navigation_trees g st inv cmd (bytes "last-window") valid
  · exact relocate_trees g st inv cmd true valid
  · exact relocate_trees g st inv cmd false valid
  · exact unlinkWindow_trees g st inv cmd valid
  · exact swapWindow_trees g st inv cmd valid
  · exact treesValid_of_sessions (listSessions_sessions g st inv cmd) valid
  · exact treesValid_of_sessions (listWindows_sessions g st inv cmd) valid
  · exact valid
  · exact valid

theorem checkedStep_trees {st : State} {cmd : Parse.Cmd} {rawStep : Step}
    (valid : TreesValid st) (stepValid : TreesValid rawStep.state) :
    TreesValid (checkedStep st cmd rawStep).state := by
  have bound : TreesValid (commandBoundary st cmd rawStep).state := by
    unfold commandBoundary
    cases status : rawStep.status with
    | ok => exact stepValid
    | outside _ => exact valid
    | error =>
      by_cases ch : errorChangesState cmd rawStep = true
      · simp only [ch, ite_true]
        exact stepValid
      · simp only [ch, Bool.false_eq_true, ite_false]
        exact valid
  rw [checkedStep_eq]
  by_cases ok : (boundaryFault (commandBoundary st cmd rawStep) ||
      @decide (WellFormed (commandBoundary st cmd rawStep).state)
        (decideState (commandBoundary st cmd rawStep).state)) = true
  · simp only [ok, ite_true]
    exact bound
  · simp only [ok, Bool.false_eq_true, ite_false]
    exact valid

theorem raw_treesValid {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (valid : TreesValid st) : TreesValid (raw g st inv cmd).state := by
  cases chosen : command (entryName cmd) with
  | none => simpa [raw, chosen, outside] using valid
  | some exec => simpa [raw, chosen] using command_trees valid chosen

theorem run_treesValid {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (valid : TreesValid st) (ran : run g st inv cmd = some step) :
    TreesValid step.state := by
  cases chosen : command (entryName cmd) with
  | none => simp [run, chosen] at ran
  | some exec =>
    have eq : checkedStep st cmd (exec g st inv cmd) = step := by simpa [run, chosen] using ran
    exact eq ▸ checkedStep_trees valid (command_trees valid chosen)

theorem rawWithGroups_treesValid {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (valid : TreesValid st) (ran : rawWithGroups g st inv cmd = some step) :
    TreesValid step.state := by
  unfold rawWithGroups at ran
  dsimp only at ran
  cases routed : groupCommand (entryName cmd) g st inv cmd with
  | some groupStep =>
    rw [routed] at ran
    exact Option.some.inj ran ▸ groupCommand_trees valid routed
  | none =>
    rw [routed] at ran
    obtain ⟨exec, chosen, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact command_trees valid chosen

theorem runWithGroups_treesValid {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (valid : TreesValid st) (ran : runWithGroups g st inv cmd = some step) :
    TreesValid step.state := by
  rw [runWithGroups_eq] at ran
  cases routed : groupCommand (entryName cmd) g st inv cmd with
  | some groupStep =>
    rw [routed] at ran
    have eq := Option.some.inj ran
    rw [← eq]
    by_cases fault : boundaryFault groupStep = true
    · simp only [fault, ite_true]
      exact valid
    · simp only [fault, Bool.false_eq_true, ite_false]
      exact atomicOutside_trees valid (groupCommand_trees valid routed)
  | none =>
    rw [routed] at ran
    exact run_treesValid valid ran

theorem raw_winlinkTreesOK {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (wf : WellFormed st) (trees : WinlinkTreesOK st) :
    WinlinkTreesOK (raw g st inv cmd).state :=
  (raw_treesValid (TreesValid.of_wellFormed wf trees)).2

theorem run_winlinkTreesOK {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : WellFormed st) (trees : WinlinkTreesOK st)
    (ran : run g st inv cmd = some step) : WinlinkTreesOK step.state :=
  (run_treesValid (TreesValid.of_wellFormed wf trees) ran).2

theorem rawWithGroups_winlinkTreesOK {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : WellFormed st) (trees : WinlinkTreesOK st)
    (ran : rawWithGroups g st inv cmd = some step) : WinlinkTreesOK step.state :=
  (rawWithGroups_treesValid (TreesValid.of_wellFormed wf trees) ran).2

theorem runWithGroups_winlinkTreesOK {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : WellFormed st) (trees : WinlinkTreesOK st)
    (ran : runWithGroups g st inv cmd = some step) : WinlinkTreesOK step.state :=
  (runWithGroups_treesValid (TreesValid.of_wellFormed wf trees) ran).2

theorem runWithGroups_liveWinlinkTree_no_rebuild {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (valid : TreesValid st)
    (ran : runWithGroups g st inv cmd = some step) :
    ∀ s ∈ step.state.sessions, ∃ t, s.winlinkTree = some t ∧ liveWinlinkTree s = t ∧
      t.inorder = s.links.map Winlink.index ∧ ∃ n, t.RB n ∧ t.red = false :=
  fun s hs => liveWinlinkTree_no_rebuild ((runWithGroups_treesValid valid ran).2 s hs)

theorem run_liveWinlinkTree_no_rebuild {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (valid : TreesValid st)
    (ran : run g st inv cmd = some step) :
    ∀ s ∈ step.state.sessions, ∃ t, s.winlinkTree = some t ∧ liveWinlinkTree s = t ∧
      t.inorder = s.links.map Winlink.index ∧ ∃ n, t.RB n ∧ t.red = false :=
  fun s hs => liveWinlinkTree_no_rebuild ((run_treesValid valid ran).2 s hs)

end Tmuxspec.Server.Groups
