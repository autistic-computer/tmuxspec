import Tmuxspec.Server.GroupsCommandsThm
import Tmuxspec.Server.SessionsWfRead

namespace Tmuxspec.Server.Groups

open Sessions
open Parse (bytes)

theorem finishLive {x : CommandM Step} {st : State} (before : Live st)
    (proof : Outcomes x (fun step => Live step.state) (OrdinaryFailure st)) :
    Live (finish x).state := by
  cases x with
  | ok step => exact proof
  | error e => rcases proof with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact before

theorem renameSession_groups (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (groups : GroupsOK st) : GroupsOK (renameSession g st inv cmd).state := by
  unfold renameSession
  refine finish_outcomes (P := fun step => GroupsOK step.state) ?_
  refine ((resolve_outcomes ..).mono (fun _ h => h) ?_).bind fun target _ => ?_
  · intro _ h
    rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact groups
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) ?_).bind fun s member => ?_
  · intro _ h
    rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact groups
  refine ((nameArgument_outcomes ..).mono (fun _ h => h) ?_).bind fun name _ => ?_
  · intro _ h
    rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact groups
  by_cases unchanged : (name == s.name) = true
  · simp only [unchanged, ite_true]
    exact groups
  · simp only [unchanged]
    by_cases duplicate : (sessionByName st name).isSome = true
    · simp only [duplicate, ite_true]
      exact groups
    · simp only [duplicate]
      apply groups.of_roster_subset
      intro row present
      dsimp only [ok, roster] at present
      obtain ⟨a, ha, rowEq⟩ := List.mem_map.mp present
      have p : (insertSession (removeSession st s.id) { s with name }).sessions.Perm
          ({ s with name } :: (removeSession st s.id).sessions) := insertOrdered_perm _ _ _
      rcases List.mem_cons.mp (p.mem_iff.mp ha) with changed | prior
      · subst a row
        exact List.mem_map.mpr ⟨s, member, rfl⟩
      · exact List.mem_map.mpr ⟨a, (List.mem_filter.mp prior).1, rowEq⟩

theorem renameGroupedSession_preserves (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : WellFormed st) (groups : GroupsOK st) :
    WellFormed (renameSession g st inv cmd).state ∧ GroupsOK (renameSession g st inv cmd).state :=
  ⟨(renameSession_preserved g st inv cmd wf).1, renameSession_groups g st inv cmd groups⟩

theorem ordinaryFailure_sessions {st : State} {step : Step} (h : OrdinaryFailure st step) :
    step.state.sessions = st.sessions := by
  rcases h with ⟨msg, events, rfl⟩ | ⟨reason, rfl⟩ <;> rfl

theorem renameWindow_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (renameWindow g st inv cmd).state.sessions = st.sessions := by
  unfold renameWindow
  refine finish_outcomes (P := fun step => step.state.sessions = st.sessions) ?_
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_sessions h)).bind
    fun target _ => ?_
  refine ((require_outcomes st (target.window.bind (windowById st))).mono
    (fun _ h => h) (fun _ h => ordinaryFailure_sessions h)).bind fun w _ => ?_
  exact ((nameArgument_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_sessions h)).bind
    fun _ _ => rfl

theorem renameGroupedWindow_preserves (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : WellFormed st) (groups : GroupsOK st) :
    WellFormed (renameWindow g st inv cmd).state ∧ GroupsOK (renameWindow g st inv cmd).state := by
  refine ⟨(renameWindow_preserved g st inv cmd wf).1, ?_⟩
  unfold GroupsOK
  rw [renameWindow_sessions]
  exact groups

theorem hasSession_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (hasSession g st inv cmd).state.sessions = st.sessions := by
  unfold hasSession
  refine finish_outcomes (P := fun step => step.state.sessions = st.sessions) ?_
  exact ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_sessions h)).bind fun _ _ => rfl

theorem listSessions_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (listSessions g st inv cmd).state.sessions = st.sessions := by
  unfold listSessions
  refine finish_outcomes (P := fun step => step.state.sessions = st.sessions) ?_
  refine ((sortOrder_outcomes st cmd).mono (fun _ h => h) (fun _ h => ordinaryFailure_sessions h)).bind
    fun order _ => ?_
  refine ((listFormatRows_outcomes g st inv cmd _ _ _ _
    (fun _ => outcomes_filterMapM _ (fun (s, i) => printRow_outcomes g st inv cmd _ i _))).mono (fun _ h => h)
    (fun _ h => ordinaryFailure_sessions h)).bind fun _ _ => ?_
  rfl

theorem listWindows_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (listWindows g st inv cmd).state.sessions = st.sessions := by
  unfold listWindows
  refine finish_outcomes (P := fun step => step.state.sessions = st.sessions) ?_
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => ordinaryFailure_sessions h)).bind
    fun target _ => ?_
  refine ((sortOrder_outcomes st cmd).mono (fun _ h => h) (fun _ h => ordinaryFailure_sessions h)).bind
    fun order _ => ?_
  by_cases allSessions : has cmd 'a' = true
  · simp only [allSessions, ite_true, pure, Except.pure, bind, Except.bind]
    refine ((listFormatRows_outcomes g st inv cmd _ _ _ _
      (fun _ => outcomes_filterMapM _ (fun _ => printRow_outcomes g st inv cmd _ _ _))).mono
      (fun _ h => h) (fun _ h => ordinaryFailure_sessions h)).bind fun _ _ => ?_
    rfl
  · simp only [allSessions]
    refine (((resolvedSession_outcomes st target).map (f := fun s => [s]) (Q := fun _ => True) fun _ _ => trivial).mono
      (fun _ h => h) (fun _ h => ordinaryFailure_sessions h)).bind fun sessions _ => ?_
    refine ((listFormatRows_outcomes g st inv cmd _ _ _ _
      (fun _ => outcomes_filterMapM _ (fun _ => printRow_outcomes g st inv cmd _ _ _))).mono (fun _ h => h)
      (fun _ h => ordinaryFailure_sessions h)).bind fun _ _ => ?_
    rfl

theorem select_live {st : State} {s : Session} {idx : Nat} (h : Live st)
    (member : s ∈ st.sessions) (found : ∃ l ∈ s.links, l.index = idx) : Live (select st s idx).1 := by
  refine live_nil (select_wellFormed h.1.close member found) (h.2.of_roster_subset ?_)
  intro row present
  unfold select at present
  split at present
  · exact present
  · rename_i different
    have changed : idx ≠ s.current := fun e => different (beq_iff_eq.mpr e)
    change row ∈ roster (replaceSession st (selectIndex s idx (some (st.nextWindow, st.clock + 1)))) at present
    rw [roster_replace h.1.registry member (by simp [selectIndex, changed, membership])] at present
    exact present

theorem navigationRaw_live (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) (before : Live st) : Live (navigationRaw g st inv cmd name).state := by
  unfold navigationRaw
  apply finishLive before
  refine (resolve_outcomes ..).bind fun target _ => ?_
  refine (resolvedSession_outcomes st target).bind fun s mem => ?_
  have valid := before.1.registry.sessionsValid s mem
  let next := name == bytes "next-window" || has cmd 'n'
  let prev := name == bytes "previous-window" || has cmd 'p'
  let last := name == bytes "last-window" || has cmd 'l'
  let i := if next || prev then nextIndex s (!next) (has cmd 'a') else lastIndex s
  have eqN : (name == bytes "next-window" || has cmd 'n') = next := rfl
  have eqP : (name == bytes "previous-window" || has cmd 'p') = prev := rfl
  have eqL : (name == bytes "last-window" || has cmd 'l') = last := rfl
  dsimp only
  rw [eqN, eqP, eqL]
  by_cases travel : (next || prev || last) = true
  · simp only [travel, ite_true]
    have eqI : (if next || prev then nextIndex s (!next) (has cmd 'a')
      else lastIndex s) = i := rfl
    rw [eqI]
    cases found : i.filter (· != s.current) with
    | none => exact Or.inl ⟨_, _, rfl⟩
    | some idx =>
      have eq := (Option.filter_eq_some_iff.mp found).1
      have hit : ∃ l ∈ s.links, l.index = idx := by
        dsimp only [i] at eq
        split at eq
        · exact nextIndex_link eq
        · exact lastIndex_link valid eq
      exact select_live before mem hit
  · simp only [travel]
    refine (resolvedLink_outcomes st s target).bind fun l hl => ?_
    by_cases toggle : (has cmd 'T' && l.index == s.current) = true
    · simp only [toggle, ite_true]
      cases last : lastIndex s with
      | none => exact Or.inl ⟨_, _, rfl⟩
      | some idx => exact select_live before mem (lastIndex_link valid last)
    · simp only [toggle]
      exact select_live before mem ⟨l, hl, rfl⟩

theorem selectSlot_preserves_live {st : State} {s : Session} (before : Live st)
    (member : s ∈ st.sessions) (idx : Nat) : Live (selectSlot st s idx).1 :=
  ⟨selectSlot_open before.1 member idx, before.2.of_roster_subset (fun {_} present => by
    rwa [roster_selectSlot before.1.registry member idx] at present)⟩

theorem clearOptionalAlerts_live {st : State} (selected : Live st) (wid : Option Nat) :
    Live (wid.elim st (clearAlertsOn st)) := by
  cases wid with
  | none => exact selected
  | some wid =>
    exact ⟨clearAlertsOn_open selected.1 wid, selected.2.of_roster_subset (fun {_} present => by
      simpa using present)⟩

theorem navigateGrouped_preserves (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (name : Bytes) (wf : WellFormed st) (groups : GroupsOK st) :
    WellFormed (navigateGrouped g st inv cmd name).state ∧
      GroupsOK (navigateGrouped g st inv cmd name).state := by
  let before := live_nil wf groups
  have after : Live (navigateGrouped g st inv cmd name).state := by
    unfold navigateGrouped
    split
    · apply recalculateSizes_live
      apply finishLive before
      refine (resolve_outcomes ..).bind fun target _ => ?_
      refine (resolvedSession_outcomes st target).bind fun s member => ?_
      dsimp only
      split
      · rename_i index _
        exact selectSlot_preserves_live before member index
      · exact Or.inl ⟨_, _, rfl⟩
    · apply recalculateSizes_live
      have selected := navigationRaw_live g st inv cmd name before
      dsimp only
      split
      · exact clearOptionalAlerts_live selected _
      · exact selected
  exact ⟨after.1.close, after.2⟩

theorem finishSync {x : CommandM Step} {st : State} (before : Synchronized st)
    (proof : Outcomes x (fun step => Synchronized step.state) (OrdinaryFailure st)) :
    Synchronized (finish x).state := by
  cases x with
  | ok step => exact proof
  | error e => rcases proof with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact before

theorem pairwise_snd_lt_perm_eq {α : Type} {xs ys : List (α × Nat)}
    (h1 : xs.Pairwise (fun a b => a.2 < b.2)) (h2 : ys.Pairwise (fun a b => a.2 < b.2))
    (perm : xs.Perm ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact List.Perm.nil_eq perm
  | cons x xs ih =>
    cases ys with
    | nil => exact (List.cons_ne_nil x xs (List.Perm.nil_eq perm.symm).symm).elim
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h1
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h2
      have xIn : x ∈ y :: ys := perm.subset List.mem_cons_self
      have yIn : y ∈ x :: xs := perm.symm.subset List.mem_cons_self
      have xy : x = y := by
        rcases List.mem_cons.mp xIn with rfl | hx'
        · rfl
        · rcases List.mem_cons.mp yIn with rfl | hy'
          · rfl
          · have lt1 := hy x hx'
            have lt2 := hx y hy'
            omega
      subst xy
      exact congrArg (x :: ·) (ih hxs hys perm.cons_inv)

theorem members_pairwise_pos (st : State) (gname : Bytes) :
    (members st gname).Pairwise (fun a b => a.groupPosition ≤ b.groupPosition) := by
  unfold members
  have loop (xs : List Session) :
      (xs.foldr (insertOrdered fun a b => a.groupPosition ≤ b.groupPosition) []).Pairwise
        (fun a b => a.groupPosition ≤ b.groupPosition) := by
    induction xs with
    | nil => exact List.Pairwise.nil
    | cons s rest ih =>
      exact insertOrdered_pairwise (fun a b : Session => a.groupPosition ≤ b.groupPosition)
        Nat.le_trans ih (fun b _ => Nat.le_total s.groupPosition b.groupPosition)
  exact loop _

theorem members_strict_pos {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (groups : GroupsOK st) (gname : Bytes) :
    (members st gname).Pairwise (fun a b => a.groupPosition < b.groupPosition) := by
  have weak := members_pairwise_pos st gname
  have idsNodup : ((members st gname).map Session.id).Nodup :=
    ((members_perm st gname).map Session.id).nodup_iff.mpr
      ((List.filter_sublist.map Session.id).nodup ids)
  have loop : ∀ (ls : List Session),
      ls.Pairwise (fun a b => a.groupPosition ≤ b.groupPosition) →
      (ls.map Session.id).Nodup →
      (∀ a ∈ ls, a ∈ st.sessions ∧ a.group = some gname) →
      ls.Pairwise (fun a b => a.groupPosition < b.groupPosition) := by
    intro ls hw hn hmem
    induction ls with
    | nil => exact List.Pairwise.nil
    | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hw
      obtain ⟨notIn, restNodup⟩ := List.nodup_cons.mp hn
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih hrest restNodup (fun c hc => hmem c (List.mem_cons_of_mem _ hc))⟩
      have le := ha b hb
      have aInfo := hmem a List.mem_cons_self
      have bInfo := hmem b (List.mem_cons_of_mem _ hb)
      have idNe : a.id ≠ b.id := fun eq => notIn (eq ▸ List.mem_map_of_mem hb)
      have posNe := groups a aInfo.1 b bInfo.1 idNe (by simp [aInfo.2]) (aInfo.2.trans bInfo.2.symm)
      omega
  exact loop (members st gname) weak idsNodup (fun a ha => mem_members.mp ha)

theorem renameSession_synchronized (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sync : Synchronized st) : Synchronized (renameSession g st inv cmd).state := by
  unfold renameSession
  refine finishSync sync ?_
  refine (resolve_outcomes ..).bind fun target _ => ?_
  refine (resolvedSession_outcomes st target).bind fun s member => ?_
  refine (nameArgument_outcomes ..).bind fun name _ => ?_
  by_cases unchanged : (name == s.name) = true
  · simp only [unchanged, ite_true]
    exact sync
  · simp only [unchanged, Bool.false_eq_true, ite_false]
    by_cases duplicate : (sessionByName st name).isSome = true
    · simp only [duplicate, ite_true]
      exact Or.inl ⟨_, _, rfl⟩
    · simp only [duplicate, Bool.false_eq_true, ite_false]
      apply synchronized_of_groupLinks_subset sync
      intro a ha
      have p : (insertSession (removeSession st s.id) { s with name }).sessions.Perm
          ({ s with name } :: (removeSession st s.id).sessions) := insertOrdered_perm _ _ _
      rcases List.mem_cons.mp (p.mem_iff.mp ha) with rfl | prior
      · exact ⟨s, member, rfl, rfl⟩
      · exact ⟨a, (List.mem_filter.mp prior).1, rfl, rfl⟩

theorem renameSession_in_group (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st) :
    let after := (renameSession g st inv cmd).state
    WellFormed after ∧ GroupsOK after ∧ Synchronized after ∧
      (∀ sid, groupOf after sid = groupOf st sid) ∧
      (∀ sid, sessionLinks after sid = sessionLinks st sid) ∧
      (∀ gname, (members after gname).map Session.id = (members st gname).map Session.id) := by
  have wfAfter := (renameSession_preserved g st inv cmd wf).1
  have grpAfter := renameSession_groups g st inv cmd groups
  have syncAfter := renameSession_synchronized g st inv cmd sync
  have extra :
      (∀ sid, groupOf (renameSession g st inv cmd).state sid = groupOf st sid) ∧
      (∀ sid, sessionLinks (renameSession g st inv cmd).state sid = sessionLinks st sid) ∧
      (∀ gname, (members (renameSession g st inv cmd).state gname).map Session.id = (members st gname).map Session.id) := by
    unfold renameSession
    refine finish_outcomes (P := fun step =>
      (∀ sid, groupOf step.state sid = groupOf st sid) ∧
      (∀ sid, sessionLinks step.state sid = sessionLinks st sid) ∧
      (∀ gname, (members step.state gname).map Session.id = (members st gname).map Session.id)) ?_
    have unchanged : (∀ sid, groupOf st sid = groupOf st sid) ∧
        (∀ sid, sessionLinks st sid = sessionLinks st sid) ∧
        (∀ gname, (members st gname).map Session.id = (members st gname).map Session.id) :=
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact unchanged)).bind fun target _ => ?_
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact unchanged)).bind fun s member => ?_
    refine ((nameArgument_outcomes ..).mono (fun _ h => h) (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact unchanged)).bind fun name _ => ?_
    by_cases sameName : (name == s.name) = true
    · simp only [sameName, ite_true]; exact unchanged
    · simp only [sameName, Bool.false_eq_true, ite_false]
      by_cases dup : (sessionByName st name).isSome = true
      · simp only [dup, ite_true]; exact unchanged
      · simp only [dup, Bool.false_eq_true, ite_false]
        let after := insertSession (removeSession st s.id) { s with name }
        have perm : after.sessions.Perm ({ s with name } :: (removeSession st s.id).sessions) :=
          insertOrdered_perm _ _ _
        have rmPerm : st.sessions.Perm (s :: (removeSession st s.id).sessions) := by
          have hErase : (removeSession st s.id).sessions = st.sessions.erase s := by
            have loop : ∀ (xs : List Session), (xs.map Session.id).Nodup → s ∈ xs →
                xs.filter (·.id != s.id) = xs.erase s := by
              intro xs nd hm
              induction xs with
              | nil => contradiction
              | cons hd tl ih =>
                obtain ⟨notIn, tlNd⟩ := List.nodup_cons.mp nd
                by_cases eq : hd = s
                · subst eq
                  have noS : tl.filter (·.id != hd.id) = tl := by
                    apply List.filter_eq_self.mpr
                    intro x hx
                    have neq : x.id ≠ hd.id := fun e => notIn (e ▸ List.mem_map_of_mem hx)
                    simp [neq]
                  simp [List.erase_cons_head, noS]
                · have hm' : s ∈ tl := (List.mem_cons.mp hm).resolve_left (Ne.symm eq)
                  have neq : hd.id ≠ s.id := fun e => notIn (e ▸ List.mem_map_of_mem hm')
                  have beqF : (hd == s) = false := beq_false_of_ne eq
                  have bneT : (hd.id != s.id) = true := by simp [neq]
                  simp [beqF, bneT, ih tlNd hm']
            exact loop st.sessions wf.sessionIds member
          rw [hErase]
          exact List.perm_cons_erase member
        have mapRow {α : Type} (f : Session → α) (hf : f { s with name } = f s) :
            (after.sessions.map f).Perm (st.sessions.map f) := by
          have p1 : (after.sessions.map f).Perm (f { s with name } :: (removeSession st s.id).sessions.map f) :=
            perm.map f
          rw [hf] at p1
          exact p1.trans (rmPerm.symm.map f)
        have idsA : (after.sessions.map Session.id).Nodup :=
          (mapRow Session.id rfl).nodup_iff.mpr wf.sessionIds
        have grpA : GroupsOK after := groups.of_roster_subset (mapRow membership rfl).subset
        have lookupRel (sid : Nat) :
            (sessionById after sid = none ∧ sessionById st sid = none) ∨
            (∃ a b, sessionById after sid = some a ∧ sessionById st sid = some b ∧
              a.group = b.group ∧ a.links = b.links) := by
          cases ha : sessionById after sid with
          | none =>
            left
            refine ⟨rfl, List.find?_eq_none.mpr fun x hx => ?_⟩
            have noA := find_none_key (key := Session.id) ha
            have xIn : x.id ∈ after.sessions.map Session.id :=
              (mapRow Session.id rfl).mem_iff.mpr (List.mem_map_of_mem hx)
            obtain ⟨y, hy, yId⟩ := List.mem_map.mp xIn
            simp [yId.symm, noA y hy]
          | some a =>
            right
            have aInfo := session_lookup ha
            rcases List.mem_cons.mp (perm.mem_iff.mp aInfo.1) with rfl | prior
            · obtain ⟨b, hb⟩ := find_key_exists (key := Session.id) ⟨s, member, aInfo.2⟩
              have same := registryId_inj Session.id wf.sessionIds (session_lookup hb).1 member
                ((session_lookup hb).2.trans aInfo.2.symm)
              subst b
              exact ⟨{ s with name }, s, rfl, hb, rfl, rfl⟩
            · have aMem : a ∈ st.sessions := (List.mem_filter.mp prior).1
              obtain ⟨b, hb⟩ := find_key_exists (key := Session.id) ⟨a, aMem, aInfo.2⟩
              have same := registryId_inj Session.id wf.sessionIds (session_lookup hb).1 aMem
                ((session_lookup hb).2.trans aInfo.2.symm)
              subst b
              exact ⟨a, a, rfl, hb, rfl, rfl⟩
        refine ⟨fun sid => ?_, fun sid => ?_, fun gname => ?_⟩
        · change groupOf after sid = groupOf st sid
          rcases lookupRel sid with ⟨h1, h2⟩ | ⟨a, b, h1, h2, gEq, _⟩
          · simp [groupOf, h1, h2]
          · simp [groupOf, h1, h2, gEq]
        · change sessionLinks after sid = sessionLinks st sid
          rcases lookupRel sid with ⟨h1, h2⟩ | ⟨a, b, h1, h2, _, lEq⟩
          · simp [sessionLinks, h1, h2]
          · simp [sessionLinks, h1, h2, lEq]
        · change (members after gname).map Session.id = (members st gname).map Session.id
          let proj (x : Session) : Nat × Nat := (x.id, x.groupPosition)
          have p1 : ((members after gname).map proj).Pairwise (fun a b => a.2 < b.2) :=
            List.pairwise_map.mpr (members_strict_pos idsA grpA gname)
          have p2 : ((members st gname).map proj).Pairwise (fun a b => a.2 < b.2) :=
            List.pairwise_map.mpr (members_strict_pos wf.sessionIds groups gname)
          have filtPerm : ((after.sessions.filter (·.group == some gname)).map proj).Perm
              ((st.sessions.filter (·.group == some gname)).map proj) := by
            have pf1 : (after.sessions.filter (·.group == some gname)).Perm
                (({ s with name } :: (removeSession st s.id).sessions).filter (·.group == some gname)) :=
              perm.filter _
            have pf2 : (st.sessions.filter (·.group == some gname)).Perm
                ((s :: (removeSession st s.id).sessions).filter (·.group == some gname)) :=
              rmPerm.filter _
            have mid : ((({ s with name } :: (removeSession st s.id).sessions).filter (·.group == some gname)).map proj) =
                (((s :: (removeSession st s.id).sessions).filter (·.group == some gname)).map proj) := by
              simp only [List.filter_cons]
              cases (s.group == some gname) <;> rfl
            exact (pf1.map proj).trans (mid ▸ (pf2.symm.map proj))
          have mPerm : ((members after gname).map proj).Perm ((members st gname).map proj) :=
            ((members_perm after gname).map proj).trans (filtPerm.trans ((members_perm st gname).symm.map proj))
          have eqPairs := pairwise_snd_lt_perm_eq p1 p2 mPerm
          have eqIds := congrArg (List.map Prod.fst) eqPairs
          simpa [proj, List.map_map, Function.comp_def] using eqIds
  exact ⟨wfAfter, grpAfter, syncAfter, extra.1, extra.2.1, extra.2.2⟩

theorem renameWindow_synchronized (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sync : Synchronized st) : Synchronized (renameWindow g st inv cmd).state :=
  synchronized_of_sessions (renameWindow_sessions g st inv cmd) sync

theorem select_synchronized {st : State} {s : Session} {idx : Nat} (sync : Synchronized st)
    (member : s ∈ st.sessions) : Synchronized (select st s idx).1 := by
  unfold select
  by_cases same : (idx == s.current) = true
  · simp only [same, ite_true]; exact sync
  · simp only [same, Bool.false_eq_true, ite_false]
    apply synchronized_of_sessions rfl
    apply synchronized_replace_sameLinks sync member <;> simp [selectIndex, same]

theorem selectSlot_synchronized {st : State} {s : Session} (sync : Synchronized st)
    (member : s ∈ st.sessions) (idx : Nat) : Synchronized (selectSlot st s idx).1 := by
  unfold selectSlot
  cases linkAt s idx with
  | none => exact sync
  | some link =>
    by_cases same : (idx == s.current) = true
    · simp only [same, ite_true]; exact sync
    · simp only [same, Bool.false_eq_true, ite_false]
      apply synchronized_of_groupLinks_subset (select_synchronized (idx := idx) sync member)
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact ⟨x, hx, rfl, rfl⟩

theorem clearOptionalAlerts_synchronized {st : State} (sync : Synchronized st) (wid : Option Nat) :
    Synchronized (wid.elim st (clearAlertsOn st)) := by
  cases wid with
  | none => exact sync
  | some wid =>
    apply synchronized_of_groupLinks_subset sync
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact ⟨x, hx, rfl, rfl⟩

theorem navigationRaw_synchronized (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) (sync : Synchronized st) : Synchronized (navigationRaw g st inv cmd name).state := by
  unfold navigationRaw
  apply finishSync sync
  refine (resolve_outcomes ..).bind fun target _ => ?_
  refine (resolvedSession_outcomes st target).bind fun s mem => ?_
  by_cases travel : ((name == bytes "next-window" || has cmd 'n') || (name == bytes "previous-window" || has cmd 'p') ||
      (name == bytes "last-window" || has cmd 'l')) = true
  · simp only [travel, ite_true]
    cases (if (name == bytes "next-window" || has cmd 'n') || (name == bytes "previous-window" || has cmd 'p') then
        nextIndex s (!(name == bytes "next-window" || has cmd 'n')) (has cmd 'a')
        else lastIndex s).filter (· != s.current) with
    | none => exact Or.inl ⟨_, _, rfl⟩
    | some idx => exact select_synchronized sync mem
  · simp only [travel, Bool.false_eq_true, ite_false]
    refine (resolvedLink_outcomes st s target).bind fun l _ => ?_
    by_cases toggle : (has cmd 'T' && l.index == s.current) = true
    · simp only [toggle, ite_true]
      cases lastIndex s with
      | none => exact Or.inl ⟨_, _, rfl⟩
      | some idx => exact select_synchronized sync mem
    · simp only [toggle, Bool.false_eq_true, ite_false]
      exact select_synchronized sync mem

theorem navigateGrouped_synchronizes (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (name : Bytes) (sync : Synchronized st) :
    Synchronized (navigateGrouped g st inv cmd name).state := by
  unfold navigateGrouped
  by_cases alert : (has cmd 'a' && (name == bytes "next-window" || name == bytes "previous-window")) = true
  · simp only [alert, ite_true]
    apply recalculateSizes_synchronized
    apply finishSync sync
    refine (resolve_outcomes ..).bind fun target _ => ?_
    refine (resolvedSession_outcomes st target).bind fun s member => ?_
    cases ((nextIndex s (!(name == bytes "next-window")) true).filter (· != s.current)) with
    | none => exact Or.inl ⟨_, _, rfl⟩
    | some index => exact selectSlot_synchronized sync member index
  · simp only [alert, Bool.false_eq_true, ite_false]
    apply recalculateSizes_synchronized
    have selected := navigationRaw_synchronized g st inv cmd name sync
    by_cases chg : ((navigationRaw g st inv cmd name).events.contains (bytes "session-window-changed")) = true
    · simp only [chg, ite_true]
      exact clearOptionalAlerts_synchronized selected _
    · simp only [chg, Bool.false_eq_true, ite_false]
      exact selected

end Tmuxspec.Server.Groups
