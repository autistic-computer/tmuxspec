import Tmuxspec.Server.GroupsPlainSessionThm
import Tmuxspec.Server.GroupsRelocationThm
import Tmuxspec.Server.GroupsKillThm
import Tmuxspec.Server.SessionsWfThm
import Tmuxspec.Server.SessionsWfPlainKill

namespace Tmuxspec.Server.Groups

open Sessions
open Parse (bytes)

def GroupedInputException (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Prop :=
  (entryName cmd = bytes "new-session" ∧
    ∃ targetArg, flag cmd 't' = some targetArg ∧ NewSessionGroupCollision g st inv targetArg) ∨
  (entryName cmd = bytes "new-window" ∧ GroupedNewWindowForkException g st cmd) ∨
  (entryName cmd = bytes "link-window" ∧ RelocationInputException g st inv cmd false) ∨
  (entryName cmd = bytes "move-window" ∧ RelocationInputException g st inv cmd true) ∨
  (entryName cmd = bytes "kill-window" ∧ ¬ SafeGroupedKill { g with guardGroupRenumber := false } st)

theorem groupsOK_of_sessions {a b : State} (same : b.sessions = a.sessions)
    (groups : GroupsOK a) : GroupsOK b := by
  unfold GroupsOK
  rw [same]
  exact groups

theorem boundaryFault_of_wellFormed {step : Step} (wf : WellFormed step.state) :
    boundaryFault step = false := by
  unfold boundaryFault
  have h1 : step.state.sessions.any (fun s => !decide s.lastWindows.Nodup) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨s, hs, bad⟩ := List.any_eq_true.mp h
    have nd := (wf.sessionsValid s hs).lastWindows.1
    simp [nd] at bad
  have h2 : step.state.sessions.any (fun s => (linkAt s s.current).isNone) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨s, hs, noneL⟩ := List.any_eq_true.mp h
    obtain ⟨l, hl, eq⟩ := (wf.sessionsValid s hs).currentLink
    obtain ⟨x, hx⟩ := find_key_exists (key := Winlink.index) ⟨l, hl, eq⟩
    have la : linkAt s s.current = some x := hx
    simp [la] at noneL
  simp [h1, h2]

theorem currentReplacementFork_implies_forkException {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} (hit : currentReplacementFork g st inv cmd = true) :
    GroupedNewWindowForkException g st cmd := by
  unfold currentReplacementFork at hit
  cases res : resolve g st inv (flag cmd 't') .window { windowIndex := true } with
  | error e => simp [res, bind, Except.bind, Except.toOption] at hit
  | ok target =>
    by_cases emp : (has cmd 'E' || positionals cmd == [[]]) = true
    · simp [res, emp, bind, Except.bind, pure, Except.pure, Except.toOption] at hit
    · have notEmp : !(has cmd 'E' || positionals cmd == [[]]) = true := by
        cases h : (has cmd 'E' || positionals cmd == [[]]) <;> simp [h] at emp ⊢
      have req := currentReplacementFork_required hit
      exact ⟨Or.inl req.1, notEmp, req.2⟩

theorem explicitRenumberCollision_of_distinct (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : WellFormed st) (distinct : DistinctSessionWindows st) :
    explicitRenumberCollision g st inv cmd = false := by
  unfold explicitRenumberCollision
  by_cases hr : (!has cmd 'r') = true
  · simp [hr, pure, Except.pure, Except.toOption]
  · simp only [hr]
    cases resolve g st inv (flag cmd 's') .window with
    | error _ => simp [bind, Except.bind, Except.toOption]
    | ok _ =>
      simp only [bind, Except.bind]
      cases resolve g st inv (flag cmd 't') .session { quiet := true } with
      | error _ => simp [Except.toOption]
      | ok target =>
        simp only
        cases hDst : resolvedSession st target with
        | error _ => simp [Except.toOption]
        | ok dst =>
          have mem := resolvedSession_outcomes st target
          rw [hDst] at mem
          simp only [pure, Except.pure, Except.toOption]
          have hSafe : (WindowHistory dst).Nodup :=
            windowHistory_nodup (wf.sessionsValid dst mem).lastWindows.1 (distinct dst mem)
          simp [renumberCollision, hSafe]

theorem explicitRenumberCollision_has_r {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (hit : explicitRenumberCollision g st inv cmd = true) : has cmd 'r' = true := by
  unfold explicitRenumberCollision at hit
  cases hr : has cmd 'r' with
  | true => rfl
  | false => simp [hr, pure, Except.pure, Except.toOption] at hit

theorem implicitRelocationCollision_flags {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {move : Bool} (hit : implicitRelocationCollision g st inv cmd move = true) :
    has cmd 's' = false ∧ (move && has cmd 'r') = false := by
  unfold implicitRelocationCollision at hit
  cases hs : has cmd 's' with
  | true => simp [hs, pure, Except.pure, Except.toOption] at hit
  | false =>
    cases hr : (move && has cmd 'r') with
    | true => simp [hs, hr, pure, Except.pure, Except.toOption] at hit
    | false => exact ⟨rfl, rfl⟩

theorem not_exceptional_of_not_groupedInputException {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed st) (safe : ¬ GroupedInputException g st inv cmd) :
    ¬ Exceptional g st inv cmd := by
  intro exc
  unfold Exceptional at exc
  rw [exceptionInput_eq_previous] at exc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at exc
  rcases exc with (((⟨hName, hFork⟩ | ⟨hName, hExp | hImp⟩) | ⟨hName, hImp⟩) | ⟨hName, hKill⟩)
  · exact safe (Or.inr (Or.inl ⟨hName, currentReplacementFork_implies_forkException hFork⟩))
  · have hr := explicitRenumberCollision_has_r hExp
    have notDist : ¬ DistinctSessionWindows st := fun d => by
      rw [explicitRenumberCollision_of_distinct g st inv cmd wf d] at hExp
      cases hExp
    exact safe (Or.inr (Or.inr (Or.inr (Or.inl ⟨hName, by simp [RelocationInputException, hr, notDist]⟩))))
  · obtain ⟨noS, noR⟩ := implicitRelocationCollision_flags hImp
    have hSrc : SrcRenumberOn g st inv cmd := Classical.byContradiction fun noOn => by
      rw [implicitRelocationCollision_of_not_srcRenumberOn g st inv cmd true wf (fun _ => noOn)] at hImp
      cases hImp
    exact safe (Or.inr (Or.inr (Or.inr (Or.inl ⟨hName, by simp [RelocationInputException, noR, noS, hSrc]⟩))))
  · obtain ⟨noS, _⟩ := implicitRelocationCollision_flags hImp
    have hSrc : SrcRenumberOn g st inv cmd := Classical.byContradiction fun noOn => by
      rw [implicitRelocationCollision_of_not_srcRenumberOn g st inv cmd false wf (fun _ => noOn)] at hImp
      cases hImp
    exact safe (Or.inr (Or.inr (Or.inl ⟨hName, by simp [RelocationInputException, noS, hSrc]⟩)))
  · have notSafe : ¬ SafeGroupedKill { g with guardGroupRenumber := false } st := fun sk => by
      have sa : SafeAutomaticRenumber g st := by
        rcases sk with off | ⟨dist, _⟩ | impossible
        · exact Or.inl off
        · exact Or.inr dist
        · cases impossible
      rw [killCommandCollision_noCollision g st inv cmd wf sa] at hKill
      cases hKill
    exact safe (Or.inr (Or.inr (Or.inr (Or.inr ⟨hName, notSafe⟩))))

def AllUngrouped (st : State) : Prop :=
  ∀ s ∈ st.sessions, s.group = none

theorem allUngrouped_groupsOK {st : State} (u : AllUngrouped st) : GroupsOK st := by
  intro a ha b hb _ named _
  rw [u a ha] at named
  cases named

theorem allUngrouped_synchronized {st : State} (u : AllUngrouped st) : Synchronized st := by
  intro a ha _ _ named _
  rw [u a ha] at named
  cases named

theorem allUngrouped_of_sessions {a b : State} (eq : b.sessions = a.sessions) (u : AllUngrouped a) :
    AllUngrouped b := by
  intro s hs; exact u s (eq ▸ hs)

theorem allUngrouped_replace {st : State} {s : Session} (u : AllUngrouped st) (sg : s.group = none) :
    AllUngrouped (replaceSession st s) := by
  intro a ha
  rcases replaceSession_member_cases ha with rfl | ⟨old, _⟩
  · exact sg
  · exact u a old

theorem allUngrouped_remove {st : State} (u : AllUngrouped st) (id : Nat) :
    AllUngrouped (removeSession st id) := by
  intro a ha
  exact u a (List.mem_filter.mp ha).1

theorem allUngrouped_insert {st : State} {s : Session} (u : AllUngrouped st) (sg : s.group = none) :
    AllUngrouped (insertSession st s) := by
  intro a ha
  have ins (xs : List Session) (hxs : ∀ x ∈ xs, x.group = none) :
      ∀ y ∈ insertOrdered (fun x1 x2 : Session => List.Lex (· < ·) x1.name x2.name) s xs, y.group = none := by
    induction xs with
    | nil => intro y hy; rcases List.mem_singleton.mp hy with rfl; exact sg
    | cons hd tl ih =>
      intro y hy
      unfold insertOrdered at hy
      split at hy
      · rcases List.mem_cons.mp hy with rfl | hy2
        · exact sg
        · exact hxs y hy2
      · rcases List.mem_cons.mp hy with rfl | hy2
        · exact hxs y List.mem_cons_self
        · exact ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) y hy2
  exact ins st.sessions u a ha

theorem allUngrouped_select {st : State} {s : Session} (u : AllUngrouped st) (sg : s.group = none)
    (idx : Nat) : AllUngrouped (select st s idx).1 := by
  unfold select
  split
  · exact u
  · apply allUngrouped_replace u
    unfold selectIndex; split <;> exact sg

theorem allUngrouped_releaseWindow {st : State} (u : AllUngrouped st) (wid : Nat) (pin : Option Nat) :
    AllUngrouped (releaseWindow st wid pin).1 := by
  apply allUngrouped_of_sessions _ u
  unfold releaseWindow; split <;> rfl

theorem allUngrouped_destroySession {st : State} {s : Session} (u : AllUngrouped st) (pin : Option Nat) :
    AllUngrouped (destroySession st s pin).1 := by
  unfold destroySession
  dsimp only
  have loop (ls : List Winlink) (acc : State × List String) (ua : AllUngrouped acc.1) :
      AllUngrouped (ls.foldl (fun (state, events) link =>
        let linkedLater := ((sessionLinkOrder s).dropWhile (·.index != link.index)).drop 1
        let linkPin := if linkedLater.any (·.window == link.window) then some link.window else pin
        let (state, close) := releaseWindow state link.window linkPin
        (state, events ++ ["window-unlinked"] ++ close)) acc).1 := by
    induction ls generalizing acc with
    | nil => exact ua
    | cons lk rest ih =>
      rw [List.foldl_cons]
      exact ih _ (allUngrouped_releaseWindow ua _ _)
  exact loop _ _ (allUngrouped_remove u s.id)

theorem allUngrouped_dropLink {st : State} {s : Session} (u : AllUngrouped st) (sg : s.group = none)
    (l : Winlink) (pin : Option Nat) :
    AllUngrouped (dropLink st s l pin).1 ∧ (dropLink st s l pin).2.1.group = none := by
  unfold dropLink
  have u1 : AllUngrouped (clearLinkMark (replaceSession st (eraseLink s l.index)) s.id l.index) :=
    allUngrouped_replace u sg
  exact ⟨allUngrouped_releaseWindow u1 l.window pin, sg⟩

theorem allUngrouped_detach {st : State} {s : Session} (u : AllUngrouped st) (sg : s.group = none)
    (l : Winlink) (pin : Option Nat := none) : AllUngrouped (detach st s l pin).1 := by
  unfold detach
  split
  · exact allUngrouped_destroySession u pin
  · dsimp only
    let fb := ((lastIndex s).orElse fun () => nextIndex s true).filter (· != l.index)
    have hSel : AllUngrouped (if s.current == l.index then match fb with | some idx => select st s idx | none => (st, s, []) else (st, s, [])).1 ∧
        (if s.current == l.index then match fb with | some idx => select st s idx | none => (st, s, []) else (st, s, [])).2.1.group = none := by
      split
      · cases fb with
        | none => exact ⟨u, sg⟩
        | some idx =>
          refine ⟨allUngrouped_select u sg idx, ?_⟩
          unfold select
          by_cases hc : (idx == s.current) = true
          · simp [hc, sg]
          · simp only [hc, Bool.false_eq_true, ite_false]
            unfold selectIndex; split <;> exact sg
      · exact ⟨u, sg⟩
    cases hEq : (if s.current == l.index then match fb with | some idx => select st s idx | none => (st, s, []) else (st, s, [])) with
    | mk st1 rest =>
      rcases rest with ⟨s1, _⟩
      rw [hEq] at hSel
      exact (allUngrouped_dropLink hSel.1 hSel.2 l pin).1

theorem allUngrouped_renumber {g : Given} {st : State} {s : Session} (u : AllUngrouped st) (sg : s.group = none) :
    AllUngrouped (renumber g st s) := by
  unfold renumber
  dsimp only
  split
  · exact u
  · apply allUngrouped_replace u
    exact sg

theorem allUngrouped_renumberIf {g : Given} {st : State} (u : AllUngrouped st) (sid : Nat) :
    AllUngrouped (renumberIf g st sid) := by
  unfold renumberIf
  cases h : sessionById st sid with
  | none => exact u
  | some s =>
    dsimp only
    split
    · exact allUngrouped_renumber (g := g) u (u s (session_lookup h).1)
    · exact u

theorem allUngrouped_killWindowId {g : Given} {st : State} (u : AllUngrouped st) (wid : Nat) (rekey : Bool) :
    AllUngrouped (Sessions.killWindowId g st wid rekey).1 := by
  unfold Sessions.killWindowId
  dsimp only
  have kf (s : Session) (acc : State × List String) (ua : AllUngrouped acc.1) :
      AllUngrouped (killFromSession s wid acc).1 := by
    unfold killFromSession
    have loop (ls : List Winlink) (a : State × List String) (uA : AllUngrouped a.1) :
        AllUngrouped (ls.foldl (fun (st, events) link =>
          if link.window != wid then (st, events)
          else match sessionById st s.id with
            | none => (st, events)
            | some s =>
              let (st, emitted) := detach st s link (some wid)
              (st, events ++ emitted)) a).1 := by
      induction ls generalizing a with
      | nil => exact uA
      | cons lk rest ih =>
        rw [List.foldl_cons]
        rcases a with ⟨st0, ev0⟩
        dsimp only at uA ⊢
        split
        · exact ih (st0, ev0) uA
        · cases hf : sessionById st0 s.id with
          | none => exact ih (st0, ev0) uA
          | some s0 => exact ih _ (allUngrouped_detach uA (uA s0 (session_lookup hf).1) lk (some wid))
    exact loop s.links acc ua
  have loopS (ss : List Session) (acc : State × List String) (ua : AllUngrouped acc.1) :
      AllUngrouped (ss.foldl (fun acc s =>
        let (st, events) := killFromSession s wid acc
        (if rekey then renumberIf g st s.id else st, events)) acc).1 := by
    induction ss generalizing acc with
    | nil => exact ua
    | cons s rest ih =>
      rw [List.foldl_cons]
      have uk := kf s acc ua
      cases rekey
      · exact ih _ uk
      · exact ih _ (allUngrouped_renumberIf uk s.id)
  exact allUngrouped_releaseWindow (loopS _ (st, []) u) wid none

theorem allUngrouped_shuffle {st out : State} {s shifted : Session} {idx : Nat} {key : Nat → Nat}
    {anchor : Option Winlink} {before : Bool} (wf : WellFormed st) (u : AllUngrouped st)
    (mem : s ∈ st.sessions) (done : shuffle st s anchor before = some (out, shifted, idx, key)) :
    AllUngrouped out ∧ shifted.group = none := by
  have sp := shuffle_spec wf mem done
  have sg : shifted.group = none := by rw [sp.session]; exact u s mem
  refine ⟨?_, sg⟩
  rw [sp.state]
  exact allUngrouped_replace u sg

theorem allUngrouped_spawnWindow {g : Given} {st : State} {s : Session} (rq : SpawnRequest)
    (u : AllUngrouped st) (sg : s.group = none) :
    Outcomes (spawnWindow g st s rq) (fun a => AllUngrouped a.1) (fun e => AllUngrouped e.state) := by
  cases idx : spawnIndex g st s rq with
  | none =>
    unfold spawnWindow
    change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = none at idx
    simp only [idx]
    exact u
  | some i =>
    cases ovr : ((linkAt s i).isSome && !rq.overwrite) with
    | true =>
      unfold spawnWindow
      change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = some i at idx
      simp only [idx, ovr, ite_true]
      exact u
    | false =>
      rw [spawnWindow_at idx ovr]
      have slotU : AllUngrouped (prepareSlot st s i).1 ∧ (prepareSlot st s i).2.1.group = none := by
        unfold prepareSlot
        cases linkAt s i with
        | none => exact ⟨u, sg⟩
        | some l => exact allUngrouped_dropLink u sg l none
      unfold spawnAtSlot
      dsimp only
      split
      · exact slotU.1
      · let slot := prepareSlot st s i
        let t := if spawnDirect s i then {insertLink slot.2.1 ⟨i, slot.1.nextWindow⟩ with current := i}
          else insertLink slot.2.1 ⟨i, slot.1.nextWindow⟩
        have tGrp : t.group = none := by unfold t; split <;> exact slotU.2
        have pubU : AllUngrouped (publishWindow (freshActivePoint (spawnReserved slot.1)).2 t
            (makeWindow g (freshActivePoint (spawnReserved slot.1)).2 slot.2.1 rq slot.1.nextWindow
              slot.1.nextPane (spawnReserved slot.1).nextActivePoint)
            slot.1.nextPane rq.name.isSome) := by
          apply allUngrouped_of_sessions _ (allUngrouped_replace slotU.1 tGrp)
          unfold publishWindow; split <;> rfl
        cases rq.detached with
        | true => exact pubU
        | false => exact allUngrouped_select pubU tGrp i

theorem allUngrouped_installMark {st : State} (u : AllUngrouped st) (mark : Option TrackedMark) :
    AllUngrouped (installMark st mark) := by
  intro a ha
  obtain ⟨a0, ha0, _, ga, _⟩ := installMark_groupLinks mark a ha
  exact ga.symm.trans (u a0 ha0)

theorem allUngrouped_finish {x : CommandM Step}
    (h : Outcomes x (fun step => AllUngrouped step.state) (fun e => AllUngrouped e.state)) :
    AllUngrouped (finish x).state := by
  cases x with
  | ok _ => exact h
  | error _ => exact h

theorem allUngrouped_atomicOutside {st : State} {step : Step}
    (u0 : AllUngrouped st) (u1 : AllUngrouped step.state) :
    AllUngrouped (atomicOutside st step).state := by
  cases hs : step.status <;> first | simpa [atomicOutside, hs] using u0 | simpa [atomicOutside, hs] using u1

theorem allUngrouped_ordinary {st : State} {e : Step} (u : AllUngrouped st) (h : OrdinaryFailure st e) :
    AllUngrouped e.state := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact u

theorem allUngrouped_navigationRaw (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) (u : AllUngrouped st) : AllUngrouped (navigationRaw g st inv cmd name).state := by
  unfold navigationRaw
  apply allUngrouped_finish
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun s hs => ?_
  by_cases move : ((name == bytes "next-window" || has cmd 'n') ||
      (name == bytes "previous-window" || has cmd 'p') || (name == bytes "last-window" || has cmd 'l')) = true
  · simp only [move, ite_true]
    cases ((if (name == bytes "next-window" || has cmd 'n') || (name == bytes "previous-window" || has cmd 'p') then
        nextIndex s (!(name == bytes "next-window" || has cmd 'n')) (has cmd 'a')
      else lastIndex s).filter (· != s.current)) with
    | none => exact u
    | some idx => exact allUngrouped_select u (u s hs) idx
  · simp only [move, Bool.false_eq_true, ite_false]
    refine ((resolvedLink_outcomes st s target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun l _ => ?_
    by_cases tog : (has cmd 'T' && l.index == s.current) = true
    · simp only [tog, ite_true]
      cases lastIndex s with
      | none => exact u
      | some idx => exact allUngrouped_select u (u s hs) idx
    · simp only [tog, Bool.false_eq_true, ite_false]
      exact allUngrouped_select u (u s hs) l.index

theorem allUngrouped_navigation (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) (u : AllUngrouped st) : AllUngrouped (navigation g st inv cmd name).state := by
  unfold navigation
  apply allUngrouped_of_sessions (recalculateSizes_sessions g _)
  have raw := allUngrouped_navigationRaw g st inv cmd name u
  unfold navigationAlerts
  split
  · cases ((navigationRaw g st inv cmd name).current.bind (·.window)) with
    | none => exact raw
    | some wid =>
      intro s hs
      obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hs
      exact raw old mem
  · exact raw

theorem allUngrouped_killSession (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (u : AllUngrouped st) : AllUngrouped (killSession g st inv cmd).state := by
  unfold killSession
  apply allUngrouped_atomicOutside u
  apply allUngrouped_finish
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun target _ => ?_
  by_cases bad : (has cmd 'f' && (!has cmd 'a' || has cmd 'C')) = true
  · simp only [bad, ite_true]; exact u
  · simp only [bad, Bool.false_eq_true, ite_false]
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun s _ => ?_
    by_cases hc : has cmd 'C' = true
    · simp only [hc, ite_true]; exact u
    · simp only [hc]
      by_cases hg : (has cmd 'g' && !has cmd 'a' && s.group.isSome) = true
      · simp only [hg, ite_true]; exact u
      · simp only [hg]
        have loop (cs : List Session) (acc : State × List String) (ua : AllUngrouped acc.1) :
            Outcomes (cs.foldlM (fun (state, events) candidate => do
              let matching ← matchesFilter g state {} (sessionScope candidate) (flag cmd 'f')
              if !matching then return (state, events)
              if dispositionNeeded state candidate then
                throw (outside state "kill-session client disposition")
              if candidate.group.isSome then throw (outside state "kill-session session group")
              let (state, emitted) := destroySession state candidate
              return (state, events ++ emitted)) acc)
              (fun a => AllUngrouped a.1) (fun e => AllUngrouped e.state) := by
          induction cs generalizing acc with
          | nil => exact ua
          | cons c rest ih =>
            rw [List.foldlM_cons]
            rcases acc with ⟨st0, ev0⟩
            refine Outcomes.bind (P := fun a => AllUngrouped a.1) ?_ ih
            refine ((matchesFilter_outcomes ..).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary ua h)).bind fun m _ => ?_
            by_cases hm : (!m) = true
            · simp only [hm, ite_true]; exact ua
            · simp only [hm]
              by_cases hd : dispositionNeeded st0 c = true
              · simp only [hd, ite_true]; exact ua
              · simp only [hd]
                by_cases hcg : c.group.isSome = true
                · simp only [hcg, ite_true]; exact ua
                · simp only [hcg]
                  exact allUngrouped_destroySession ua none
        exact (loop _ (st, []) u).bind fun ⟨_, _⟩ h => h

theorem allUngrouped_canKill {st : State} (u : AllUngrouped st) (wid : Nat) :
    Outcomes (canKill st wid) (fun _ => True) (fun e => AllUngrouped e.state) := by
  unfold canKill
  generalize sessionsLinking st wid = ss
  induction ss with
  | nil => simp [Outcomes, pure, Except.pure, bind, Except.bind]
  | cons s rest ih =>
    rw [List.forIn_cons]
    by_cases hg : s.group.isSome = true
    · simp only [hg, ite_true]; exact u
    · simp only [hg]
      by_cases hd : (s.links.all (·.window == wid) && dispositionNeeded st s) = true
      · simp only [hd, ite_true]; exact u
      · simp only [hd]; exact ih

theorem allUngrouped_killOthers (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (sid wid : Nat) :
    ∀ fuel st ev, AllUngrouped st →
      Outcomes (killOthers g inv cmd sid wid fuel st ev) (fun a => AllUngrouped a.1) (fun e => AllUngrouped e.state) := by
  intro fuel
  induction fuel with
  | zero => intro st _ u; exact u
  | succ n ih =>
    intro st ev u
    unfold killOthers
    cases hs : sessionById st sid with
    | none => exact u
    | some s =>
      have findOk (cs : List Winlink) :
          Outcomes (cs.findSomeM? fun link => do
            let matching ← matchesFilter g st { inv with client := none } (windowScope st s link) (flag cmd 'f')
            return if matching then some link else none) (fun _ => True) (fun e => AllUngrouped e.state) := by
        induction cs with
        | nil => trivial
        | cons l rest ihC =>
          rw [List.findSomeM?_cons]
          refine Outcomes.bind (P := fun _ => True) ?_ (fun a _ => by cases a; exact ihC; trivial)
          refine ((matchesFilter_outcomes ..).mono (fun _ _ => trivial) (fun _ h => allUngrouped_ordinary u h)).bind fun m _ => ?_
          trivial
      refine (findOk _).bind fun found _ => ?_
      cases found with
      | none => exact u
      | some lk =>
        refine (allUngrouped_canKill u lk.window).bind fun _ _ => ?_
        exact ih _ _ (allUngrouped_killWindowId u lk.window false)

theorem allUngrouped_killWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (u : AllUngrouped st) : AllUngrouped (killWindow g st inv cmd).state := by
  unfold killWindow killWindowRaw
  apply allUngrouped_of_sessions (recalculateSizes_sessions ..)
  apply allUngrouped_atomicOutside u
  apply allUngrouped_finish
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun target _ => ?_
  by_cases bad : (has cmd 'f' && !has cmd 'a') = true
  · simp only [bad, ite_true]; exact u
  · simp only [bad]
    by_cases noA : (!has cmd 'a') = true
    · simp only [noA, ite_true]
      refine ((require_outcomes st target.window).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun wid _ => ?_
      refine (allUngrouped_canKill u wid).bind fun _ _ => ?_
      exact allUngrouped_killWindowId u wid true
    · simp only [noA, Bool.false_eq_true, ite_false]
      refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun s _ => ?_
      refine ((resolvedLink_outcomes st s target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun l _ => ?_
      by_cases one : (s.links.length == 1) = true
      · simp only [one, ite_true]; exact u
      · simp only [one, Bool.false_eq_true, ite_false]
        refine (allUngrouped_killOthers g inv cmd s.id l.window s.links.length st [] u).bind fun ⟨st1, ev1⟩ u1 => ?_
        have foldRen (ss : List Session) (st2 : State) (u2 : AllUngrouped st2) :
            AllUngrouped (ss.foldl (fun state x => renumberIf g state x.id) st2) := by
          induction ss generalizing st2 with
          | nil => exact u2
          | cons x xs ih => rw [List.foldl_cons]; exact ih _ (allUngrouped_renumberIf u2 x.id)
        cases hs1 : sessionById st1 s.id with
        | none => exact foldRen st1.sessions st1 u1
        | some s1 =>
          have mapOk (ls : List Winlink) :
              Outcomes (ls.mapM fun link =>
                matchesFilter g st1 { inv with client := none } (windowScope st1 s1 link) (flag cmd 'f'))
                (fun _ => True) (fun e => AllUngrouped e.state) := by
            induction ls with
            | nil => trivial
            | cons lk rest ihM =>
              rw [List.mapM_cons]
              refine ((matchesFilter_outcomes ..).mono (fun _ _ => trivial) (fun _ h => allUngrouped_ordinary u1 h)).bind fun _ _ => ?_
              exact ihM.bind fun _ _ => trivial
          refine (mapOk _).bind fun matching _ => ?_
          by_cases prot : ((s1.links.filter (·.window == l.window)).length > 1 && matching.contains true) = true
          · simp only [prot, ite_true]
            refine (allUngrouped_canKill u1 l.window).bind fun _ _ => ?_
            exact foldRen _ _ (allUngrouped_killWindowId u1 l.window false)
          · simp only [prot]
            exact foldRen st1.sessions st1 u1

theorem allUngrouped_unlinkWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (u : AllUngrouped st) : AllUngrouped (unlinkWindow g st inv cmd).state := by
  unfold unlinkWindow unlinkWindowRaw
  apply allUngrouped_of_sessions (recalculateSizes_sessions ..)
  apply allUngrouped_finish
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun s hs => ?_
  refine ((resolvedLink_outcomes st s target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun l _ => ?_
  by_cases hg : s.group.isSome = true
  · simp only [hg, ite_true]; exact u
  · simp only [hg]
    by_cases ho : (!has cmd 'k' && linkCount st l.window == 1) = true
    · simp only [ho, ite_true]; exact u
    · simp only [ho]
      by_cases hd : (s.links.length == 1 && dispositionNeeded st s) = true
      · simp only [hd, ite_true]; exact u
      · simp only [hd]
        exact allUngrouped_detach u (u s hs) l

theorem allUngrouped_relocate (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) (move : Bool)
    (wf : WellFormed st) (u : AllUngrouped st) : AllUngrouped (relocate g st inv cmd move).state := by
  unfold relocate relocateRaw
  apply allUngrouped_of_sessions (recalculateSizes_sessions ..)
  apply allUngrouped_atomicOutside u
  apply allUngrouped_finish
  refine ((resolve_outcomes g st inv (flag cmd 's') .window).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun source _ => ?_
  by_cases ren : (move && has cmd 'r') = true
  · simp only [ren, ite_true]
    refine ((resolve_outcomes g st inv (flag cmd 't') .session { quiet := true }).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun target _ => ?_
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun dst hd => ?_
    exact allUngrouped_renumber u (u dst hd)
  · simp only [ren]
    refine ((resolvedSession_outcomes st source).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun src _ => ?_
    refine ((resolvedLink_outcomes st src source).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun l _ => ?_
    refine ((resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true }).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun target _ => ?_
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun dst hd => ?_
    change Outcomes (relocateWithSlot g st cmd move src dst l target) _ _
    rw [relocateWithSlot_eq]
    have bodyOk : Outcomes (relocationBody g st cmd move src dst l target)
        (fun a => AllUngrouped a.1) (fun e => AllUngrouped e.state) := by
      unfold relocationBody
      have slotOk : Outcomes (relocationSlot st src dst l target cmd)
          (fun a => AllUngrouped a.1 ∧ a.2.1.group = none) (fun e => AllUngrouped e.state) := by
        unfold relocationSlot
        by_cases ab : (has cmd 'a' || has cmd 'b') = true
        · simp only [ab, ite_true]
          let anchor := (target.link.bind fun q => linkAt dst q.index).orElse fun () => linkAt dst dst.current
          cases sh : shuffle st dst anchor (has cmd 'b') with
          | none => exact u
          | some res =>
            rcases res with ⟨st1, dst', idx, rekey⟩
            exact allUngrouped_shuffle wf u hd sh
        · simp only [ab, Bool.false_eq_true, ite_false]
          exact ⟨u, u dst hd⟩
      refine slotOk.bind fun ⟨st1, dst', idx, link⟩ ⟨u1, dstG⟩ => ?_
      by_cases hsg : sameGroup src dst' = true
      · simp only [hsg, ite_true]; exact u1
      · simp only [hsg]
        cases idx.orElse (fun () => vacancy dst' (baseIndex g st1 dst') true) with
        | none => exact u1
        | some i =>
          by_cases hsame : ((linkAt dst' i).any (·.window == link.window)) = true
          · simp only [hsame, ite_true]; exact u1
          · simp only [hsame]
            by_cases hocc : ((linkAt dst' i).isSome && !has cmd 'k') = true
            · simp only [hocc, ite_true]; exact u1
            · simp only [hocc]
              by_cases hgrp : (dst'.group.isSome || (move && src.group.isSome)) = true
              · simp only [hgrp, ite_true]; exact u1
              · simp only [hgrp]
                have rbU : AllUngrouped (relocateBindings st1 src dst' link i cmd).1 := by
                  unfold relocateBindings
                  have dDrop : AllUngrouped (prepareSlot st1 dst' i).1 ∧ (prepareSlot st1 dst' i).2.1.group = none := by
                    unfold prepareSlot
                    cases linkAt dst' i with
                    | none => exact ⟨u1, dstG⟩
                    | some vic => exact allUngrouped_dropLink u1 dstG vic none
                  cases dEq : prepareSlot st1 dst' i with
                  | mk st2 rest2 =>
                    rcases rest2 with ⟨dst2, rem⟩
                    rw [dEq] at dDrop
                    dsimp only at dDrop ⊢
                    have attU : AllUngrouped (attachLink st2 dst2 ⟨i, link.window⟩ (has cmd 'd') ((linkAt dst' i).isSome && dst'.current == i)).1 := by
                      unfold attachLink
                      dsimp only
                      have uRep := allUngrouped_replace (s := insertLink dst2 ⟨i, link.window⟩) dDrop.1 dDrop.2
                      split
                      · exact allUngrouped_replace uRep dDrop.2
                      · split
                        · exact uRep
                        · exact allUngrouped_select (s := insertLink dst2 ⟨i, link.window⟩) uRep dDrop.2 i
                    cases aEq : attachLink st2 dst2 ⟨i, link.window⟩ (has cmd 'd') ((linkAt dst' i).isSome && dst'.current == i) with
                    | mk st3 rest3 =>
                      rcases rest3 with ⟨_, sel⟩
                      rw [aEq] at attU
                      dsimp only at attU ⊢
                      exact allUngrouped_installMark attU _
                cases rbEq : relocateBindings st1 src dst' link i cmd with
                | mk st3 rest3 =>
                  rcases rest3 with ⟨_, _⟩
                  rw [rbEq] at rbU
                  have arOk : Outcomes (afterRelocation st3 src link move)
                      (fun a => AllUngrouped a.1) (fun e => AllUngrouped e.state) := by
                    unfold afterRelocation
                    cases move with
                    | false => exact rbU
                    | true =>
                      simp only [ite_true]
                      cases hf : sessionById st3 src.id with
                      | none => exact rbU
                      | some sLive =>
                        dsimp only [require, bind, Except.bind]
                        by_cases hdisp : (sLive.links.length == 1 && dispositionNeeded st3 sLive) = true
                        · simp only [hdisp, ite_true]; exact rbU
                        · simp only [hdisp]
                          exact allUngrouped_detach rbU (rbU sLive (session_lookup hf).1) link
                  exact arOk.bind fun ⟨st4, _⟩ u4 => u4
    exact bodyOk.bind fun ⟨st4, _⟩ u4 => by
      dsimp only [pure, Except.pure, Outcomes]
      split
      · exact u4
      · exact allUngrouped_renumberIf u4 src.id

theorem allUngrouped_newWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (u : AllUngrouped st) : AllUngrouped (newWindow g st inv cmd).state := by
  have finA : ∀ x : CommandM Step,
      Outcomes x (fun step => AllUngrouped step.state) (fun e => AllUngrouped (atomicOutside st e).state) →
      AllUngrouped (atomicOutside st (finish x)).state := by
    intro x hx
    cases x with
    | ok step => exact allUngrouped_atomicOutside u hx
    | error e => exact hx
  have ordA : ∀ e, OrdinaryFailure st e → AllUngrouped (atomicOutside st e).state := fun e h =>
    allUngrouped_atomicOutside u (allUngrouped_ordinary u h)
  unfold newWindow
  apply finA
  refine ((resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true }).mono (fun _ h => h) ordA).bind fun target _ => ?_
  by_cases hinv : (has cmd 'E' && !(positionals cmd).isEmpty && positionals cmd != [[]]) = true
  · simp only [hinv, ite_true]; exact allUngrouped_atomicOutside u u
  · simp only [hinv]
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) ordA).bind fun s hs => ?_
    refine ((useName_outcomes ..).mono (fun _ h => h) ordA).bind fun name _ => ?_
    refine ((existingWindow_outcomes ..).mono (fun _ h => h) ordA).bind fun ⟨existing, scanned⟩ _ => ?_
    cases existing with
    | some l =>
      by_cases hd : has cmd 'd' = true
      · simp only [hd, ite_true]; exact u
      · simp only [hd]
        apply allUngrouped_of_sessions (recalculateSizes_sessions ..)
        exact allUngrouped_select u (u s hs) l.index
    | none =>
      by_cases hgrp : s.group.isSome = true
      · simp only [hgrp, ite_true]; exact allUngrouped_atomicOutside u u
      · simp only [hgrp]
        refine ((expandDirectory_outcomes ..).mono (fun _ h => h) ordA).bind fun path _ => ?_
        have slotU : AllUngrouped (chooseNewSlot st s target cmd scanned).1 ∧
            (chooseNewSlot st s target cmd scanned).2.1.group = none := by
          unfold chooseNewSlot
          by_cases hasSh : (has cmd 'a' || has cmd 'b') = true
          · simp only [hasSh, ite_true]
            cases sh : shuffle st s (if scanned then none else target.link.bind (fun l => linkAt s l.index)) (has cmd 'b') with
            | none => exact ⟨u, u s hs⟩
            | some res =>
              rcases res with ⟨st1, s1, idx, key⟩
              exact allUngrouped_shuffle wf u hs sh
          · simp only [hasSh, Bool.false_eq_true, ite_false]
            exact ⟨u, u s hs⟩
        change Outcomes (match chooseNewSlot st s target cmd scanned with
          | (state, t, idx) => do
            let (state, t, link, events) ← spawnWindow g state t
              (newWindowRequest g st state inv cmd t idx name path)
            let atLink := fromLink state t link
            let step := ok state (events ++ ["after-new-window"])
            let current := if !has cmd 'd' || t.current == link.index then some atLink else none
            printResult g (withTargetClient g st inv) cmd atLink { step with current }
              "#{session_name}:#{window_index}.#{pane_index}") _ _
        cases ch : chooseNewSlot st s target cmd scanned with
        | mk st1 rest1 =>
          rcases rest1 with ⟨t1, idx1⟩
          rw [ch] at slotU
          refine ((allUngrouped_spawnWindow _ slotU.1 slotU.2).mono (fun _ h => h)
            (fun _ h => allUngrouped_atomicOutside u h)).bind fun ⟨st2, t2, l2, ev2⟩ u2 => ?_
          exact (printResult_outcomes ..).mono (fun _ eq => eq.1.symm ▸ u2)
            (fun _ err => by obtain ⟨_, _, rfl⟩ := err; exact u)

theorem allUngrouped_swapWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (u : AllUngrouped st) : AllUngrouped (swapWindow g st inv cmd).state := by
  unfold swapWindow swapWindowRaw
  apply allUngrouped_of_sessions (recalculateSizes_sessions ..)
  apply allUngrouped_finish
  refine ((resolve_outcomes g st inv (flag cmd 's') .window { defaultMarked := true }).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun source _ => ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .window).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st source).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun src _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun dst _ => ?_
  refine ((resolvedLink_outcomes st src source).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun l _ => ?_
  refine ((resolvedLink_outcomes st dst target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun r _ => ?_
  by_cases hsg : sameGroup src dst = true
  · simp only [hsg, ite_true]; exact u
  · simp only [hsg]
    by_cases heq : (l.window == r.window) = true
    · simp only [heq, ite_true]; exact u
    · simp only [heq]
      by_cases htg : touchesGroup [src, dst] = true
      · simp only [htg, ite_true]; exact u
      · simp only [htg]
        have uSw : AllUngrouped { swapBindings st src l dst r with marked := none } := by
          intro a ha
          rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
          exact u b hb
        by_cases hd : (!has cmd 'd') = true
        · simp only [hd, ite_true]
          exact allUngrouped_installMark uSw _
        · simp only [hd]
          cases h1 : sessionById { swapBindings st src l dst r with marked := none } dst.id with
          | none => exact u
          | some s1 =>
            dsimp only [require, bind, Except.bind]
            have uSel1 := allUngrouped_select uSw (uSw s1 (session_lookup h1).1) r.index
            cases sel1 : select { swapBindings st src l dst r with marked := none } s1 r.index with
            | mk st1 rest1 =>
              rcases rest1 with ⟨_, _⟩
              rw [sel1] at uSel1
              by_cases eqId : (src.id == dst.id) = true
              · simp only [eqId, ite_true]
                exact allUngrouped_installMark uSel1 _
              · simp only [eqId]
                cases h2 : sessionById st1 src.id with
                | none => exact u
                | some s2 =>
                  dsimp only [require, bind, Except.bind]
                  exact allUngrouped_installMark (allUngrouped_select uSel1 (uSel1 s2 (session_lookup h2).1) l.index) _

theorem allUngrouped_renameSession (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (u : AllUngrouped st) : AllUngrouped (renameSession g st inv cmd).state := by
  unfold renameSession
  apply allUngrouped_finish
  refine ((resolve_outcomes g st inv (flag cmd 't') .session).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun s hs => ?_
  refine ((nameArgument_outcomes ..).mono (fun _ h => h) (fun _ h => allUngrouped_ordinary u h)).bind fun name _ => ?_
  by_cases hsame : (name == s.name) = true
  · simp only [hsame, ite_true]; exact u
  · simp only [hsame]
    by_cases hdup : (sessionByName st name).isSome = true
    · simp only [hdup, ite_true]; exact u
    · simp only [hdup]
      exact allUngrouped_insert (allUngrouped_remove u s.id) (u s hs)

set_option maxHeartbeats 2000000 in
theorem plain_command_allUngrouped {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {exec : Executor} (wf : WellFormed st) (u : AllUngrouped st)
    (chosen : command (entryName cmd) = some exec) :
    Live (exec g st inv cmd).state ∧ Synchronized (exec g st inv cmd).state ∨
      Exceptional g st inv cmd := by
  by_cases exc : Exceptional g st inv cmd
  · exact Or.inr exc
  · apply Or.inl
    have wfAfter : WellFormed (exec g st inv cmd).state := by
      have rawEq : raw g st inv cmd = exec g st inv cmd := by
        unfold raw; simp [chosen]
      rw [← rawEq]
      exact raw_wellFormed wf exc
    unfold command at chosen
    dsimp only at chosen
    obtain ⟨row, picked, rfl⟩ := Option.map_eq_some_iff.mp chosen
    have mem := (find_some_key (key := commandNameOf) picked).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact newPlainSession_synchronizes g st inv cmd
        (live_nil wf (allUngrouped_groupsOK u)) (allUngrouped_synchronized u)
    · have u' := allUngrouped_killSession g st inv cmd u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_renameSession g st inv cmd u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_of_sessions (hasSession_sessions g st inv cmd) u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_newWindow g st inv cmd wf u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_killWindow g st inv cmd u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_of_sessions (renameWindow_sessions g st inv cmd) u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' : AllUngrouped (selectWindow g st inv cmd).state :=
        allUngrouped_navigation g st inv cmd (bytes "select-window") u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' : AllUngrouped (nextWindow g st inv cmd).state :=
        allUngrouped_navigation g st inv cmd (bytes "next-window") u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' : AllUngrouped (previousWindow g st inv cmd).state :=
        allUngrouped_navigation g st inv cmd (bytes "previous-window") u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' : AllUngrouped (lastWindow g st inv cmd).state :=
        allUngrouped_navigation g st inv cmd (bytes "last-window") u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_relocate g st inv cmd true wf u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_relocate g st inv cmd false wf u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_unlinkWindow g st inv cmd u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_swapWindow g st inv cmd u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_of_sessions (listSessions_sessions g st inv cmd) u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · have u' := allUngrouped_of_sessions (listWindows_sessions g st inv cmd) u
      exact ⟨live_nil wfAfter (allUngrouped_groupsOK u'), allUngrouped_synchronized u'⟩
    · exact ⟨live_nil wf (allUngrouped_groupsOK u), allUngrouped_synchronized u⟩
    · exact ⟨live_nil wf (allUngrouped_groupsOK u), allUngrouped_synchronized u⟩

set_option maxHeartbeats 2000000 in
theorem groupFallback_sync {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {exec : Executor} (before : Live st) (sync : Synchronized st)
    (grouped : st.sessions.any (·.group.isSome) = true)
    (declined : groupCommand (entryName cmd) g st inv cmd = none)
    (chosen : command (entryName cmd) = some exec) :
    Live (exec g st inv cmd).state ∧ Synchronized (exec g st inv cmd).state := by
  unfold command at chosen
  dsimp only at chosen
  obtain ⟨row, picked, rfl⟩ := Option.map_eq_some_iff.mp chosen
  have spec := find_some_key (key := commandNameOf) picked
  have name : entryName cmd = bytes row.1 := spec.2.symm
  have mem := spec.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only at name ⊢
  all_goals try
    simp [groupCommand, name, grouped] at declined
    repeat first
      | contradiction
      | (rename_i test; exact False.elim (absurd test (by decide +kernel)))
      | split at declined
    done
  · exact newPlainSession_synchronizes g st inv cmd before sync
  · have h := renameSession_in_group g st inv cmd before.1.close before.2 sync
    exact ⟨live_nil h.1 h.2.1, h.2.2.1⟩
  · exact ⟨live_nil (hasSession_preserved g st inv cmd before.1.close).1
      (groupsOK_of_sessions (hasSession_sessions g st inv cmd) before.2),
      synchronized_of_sessions (hasSession_sessions g st inv cmd) sync⟩
  · have h := renameGroupedWindow_preserves g st inv cmd before.1.close before.2
    exact ⟨live_nil h.1 h.2, renameWindow_synchronized g st inv cmd sync⟩
  · exact ⟨live_nil (listSessions_preserved g st inv cmd before.1.close).1
      (groupsOK_of_sessions (listSessions_sessions g st inv cmd) before.2),
      synchronized_of_sessions (listSessions_sessions g st inv cmd) sync⟩
  · exact ⟨live_nil (listWindows_preserved g st inv cmd before.1.close).1
      (groupsOK_of_sessions (listWindows_sessions g st inv cmd) before.2),
      synchronized_of_sessions (listWindows_sessions g st inv cmd) sync⟩
  · exact ⟨before, sync⟩
  · exact ⟨before, sync⟩

theorem groupCommand_sync {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (before : Live st) (sync : Synchronized st)
    (safe : ¬ GroupedInputException g st inv cmd)
    (ran : groupCommand (entryName cmd) g st inv cmd = some step) :
    Live step.state ∧ Synchronized step.state := by
  let name := entryName cmd
  change groupCommand name g st inv cmd = some step at ran
  unfold groupCommand at ran
  split at ran
  · rename_i eqNew
    cases target : flag cmd 't' with
    | none => simp [target] at ran
    | some text =>
      simp only [target, Option.map_some, Option.some.injEq] at ran
      subst step
      have h := newGroupedSession_spec g st inv cmd text before.1.close before.2 sync
      have hSync : Synchronized (newGroupedSession g st inv cmd text).state :=
        h.2.2.1.resolve_right (fun col => safe (Or.inl ⟨beq_iff_eq.mp eqNew, text, target, col⟩))
      exact ⟨live_nil h.1 h.2.1, hSync⟩
  · split at ran
    · contradiction
    · split at ran
      · rename_i eq
        have proof := (newGroupedWindow_preserves g st inv cmd before.1.close before.2 sync).resolve_right
          (fun risk => safe (Or.inr (Or.inl ⟨beq_iff_eq.mp eq, risk⟩)))
        exact (Option.some.inj ran) ▸ ⟨live_nil proof.1 proof.2.1, proof.2.2⟩
      · split at ran
        · have proof := killGroupedSession_preserves g st inv cmd before.1.close before.2
          have hSync := killGroupedSession_synchronizes g st inv cmd before.1.close before.2 sync
          exact (Option.some.inj ran) ▸ ⟨live_nil proof.1 proof.2, hSync⟩
        · split at ran
          · rename_i eq
            have proof := (killGroupedWindow_preserves_sync g st inv cmd before.1.close before.2 sync).resolve_right
              (fun risk => safe (Or.inr (Or.inr (Or.inr (Or.inr ⟨beq_iff_eq.mp eq, fun plain => by
                rcases plain with off | base | impossible
                · exact risk (Or.inl off)
                · exact risk (Or.inr (Or.inl base))
                · cases impossible⟩)))))
            exact (Option.some.inj ran) ▸ ⟨live_nil proof.1 proof.2.1, proof.2.2⟩
          · split at ran
            · have proof := unlinkGroupedWindow_preserves g st inv cmd before.1.close before.2
              have hSync := unlinkGroupedWindow_synchronizes g st inv cmd before.1.close before.2 sync
              exact (Option.some.inj ran) ▸ ⟨live_nil proof.1 proof.2, hSync⟩
            · split at ran
              · rename_i eq
                have proof := (relocateGroupedWindow_preserves g st inv cmd false before.1.close before.2 sync).resolve_right
                  (fun risk => safe (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp eq, risk⟩))))
                exact (Option.some.inj ran) ▸ ⟨live_nil proof.1 proof.2.1, proof.2.2⟩
              · split at ran
                · rename_i eq
                  have proof := (relocateGroupedWindow_preserves g st inv cmd true before.1.close before.2 sync).resolve_right
                    (fun risk => safe (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp eq, risk⟩)))))
                  exact (Option.some.inj ran) ▸ ⟨live_nil proof.1 proof.2.1, proof.2.2⟩
                · split at ran
                  · have h := swapGroupedWindow_preserves g st inv cmd before.1.close before.2
                    have hSync := swapGroupedWindow_synchronizes g st inv cmd before.1.close before.2 sync
                    exact (Option.some.inj ran) ▸ ⟨live_nil h.1 h.2, hSync⟩
                  · split at ran
                    · have h := navigateGrouped_preserves g st inv cmd name before.1.close before.2
                      have hSync := navigateGrouped_synchronizes g st inv cmd name sync
                      exact (Option.some.inj ran) ▸ ⟨live_nil h.1 h.2, hSync⟩
                    · contradiction

theorem groups_run_preserves {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd} {step : Step}
    (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st)
    (ran : rawWithGroups g st inv cmd = some step) :
    (WellFormed step.state ∧ GroupsOK step.state ∧ Synchronized step.state) ∨
      GroupedInputException g st inv cmd := by
  by_cases risk : GroupedInputException g st inv cmd
  · exact Or.inr risk
  · apply Or.inl
    let before := live_nil wf groups
    have after : Live step.state ∧ Synchronized step.state := by
      unfold rawWithGroups at ran
      dsimp only at ran
      cases routed : groupCommand (entryName cmd) g st inv cmd with
      | some group =>
        rw [routed] at ran
        have eq : some group = some step := ran
        exact groupCommand_sync before sync risk (eq ▸ routed)
      | none =>
        rw [routed] at ran
        obtain ⟨exec, chosen, rfl⟩ := Option.map_eq_some_iff.mp ran
        by_cases hasGrp : st.sessions.any (·.group.isSome) = true
        · exact groupFallback_sync before sync hasGrp routed chosen
        · have u : AllUngrouped st := by
            intro s hs
            cases hsg : s.group with
            | none => rfl
            | some gn =>
              exact (hasGrp (List.any_eq_true.mpr ⟨s, hs, by simp [hsg]⟩)).elim
          exact (plain_command_allUngrouped wf u chosen).resolve_right
            (not_exceptional_of_not_groupedInputException wf risk)
    exact ⟨after.1.1.close, after.1.2, after.2⟩

theorem groups_runWithGroups_never_faults {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st)
    (safe : ¬ GroupedInputException g st inv cmd)
    (ran : runWithGroups g st inv cmd = some step) :
    boundaryFault step = false ∧ WellFormed step.state ∧ GroupsOK step.state ∧ Synchronized step.state := by
  rw [runWithGroups_eq] at ran
  cases routed : groupCommand (entryName cmd) g st inv cmd with
  | some rawStep =>
    rw [routed] at ran
    have eqStep := Option.some.inj ran
    have good := groupCommand_sync (live_nil wf groups) sync safe routed
    have bfRaw : boundaryFault rawStep = false := boundaryFault_of_wellFormed good.1.1.close
    rw [bfRaw] at eqStep
    simp only [Bool.false_eq_true, ite_false] at eqStep
    rw [← eqStep]
    cases hs : rawStep.status with
    | ok =>
      simp only [atomicOutside, hs]
      exact ⟨bfRaw, good.1.1.close, good.1.2, good.2⟩
    | error =>
      simp only [atomicOutside, hs]
      exact ⟨bfRaw, good.1.1.close, good.1.2, good.2⟩
    | outside reason =>
      simp only [atomicOutside, hs]
      exact ⟨boundaryFault_of_wellFormed wf, wf, groups, sync⟩
  | none =>
    rw [routed] at ran
    unfold run at ran
    obtain ⟨exec, chosen, eqStep⟩ := Option.map_eq_some_iff.mp ran
    have rawStepGood : WellFormed (exec g st inv cmd).state ∧ GroupsOK (exec g st inv cmd).state ∧
        Synchronized (exec g st inv cmd).state := by
      have rawRan : rawWithGroups g st inv cmd = some (exec g st inv cmd) := by
        unfold rawWithGroups
        simp [routed, chosen]
      exact (groups_run_preserves wf groups sync rawRan).resolve_right safe
    let cb := commandBoundary st cmd (exec g st inv cmd)
    have cbGood : WellFormed cb.state ∧ GroupsOK cb.state ∧ Synchronized cb.state := by
      unfold cb commandBoundary
      cases hs : (exec g st inv cmd).status with
      | ok => exact rawStepGood
      | outside _ => exact ⟨wf, groups, sync⟩
      | error =>
        by_cases ec : errorChangesState cmd (exec g st inv cmd) = true
        · simp only [ec, ite_true]; exact rawStepGood
        · simp only [ec, Bool.false_eq_true, ite_false]; exact ⟨wf, groups, sync⟩
    have decTrue : @decide (WellFormed cb.state) (decideState cb.state) = true :=
      @decide_eq_true (WellFormed cb.state) (decideState cb.state) cbGood.1
    have stepEq : step = cb := by
      rw [← eqStep]
      rw [checkedStep_eq]
      change (if boundaryFault cb || @decide (WellFormed cb.state) (decideState cb.state) then cb
        else outside st "server state invariant check") = cb
      simp [decTrue]
    rw [stepEq]
    exact ⟨boundaryFault_of_wellFormed cbGood.1, cbGood⟩

theorem groups_runWithGroups_preserves {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st)
    (ran : runWithGroups g st inv cmd = some step) :
    (WellFormed step.state ∧ GroupsOK step.state ∧ Synchronized step.state) ∨
      GroupedInputException g st inv cmd := by
  by_cases exc : GroupedInputException g st inv cmd
  · exact Or.inr exc
  · have h := groups_runWithGroups_never_faults wf groups sync exc ran
    exact Or.inl h.2

theorem ungrouped_dispatch {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (ungrouped : ∀ s ∈ st.sessions, s.group = none)
    (legacy : entryName cmd = bytes "new-session" → flag cmd 't' = none) :
    groupCommand (entryName cmd) g st inv cmd = none := by
  have empty : st.sessions.any (·.group.isSome) = false := by
    apply Bool.eq_false_iff.mpr
    intro nonempty
    obtain ⟨s, hs, someGroup⟩ := List.any_eq_true.mp nonempty
    simp [ungrouped s hs] at someGroup
  unfold groupCommand
  by_cases same : entryName cmd = bytes "new-session"
  · simp [same, legacy same]
  · simp [same, empty]

theorem rawWithGroups_ungrouped {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (ungrouped : ∀ s ∈ st.sessions, s.group = none)
    (legacy : entryName cmd = bytes "new-session" → flag cmd 't' = none) :
    (rawWithGroups g st inv cmd).getD (outside st "unrecognized session or window command") = raw g st inv cmd := by
  simp [rawWithGroups, ungrouped_dispatch ungrouped legacy (g := g) (inv := inv), raw]

theorem runWithGroups_ungrouped {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (ungrouped : ∀ s ∈ st.sessions, s.group = none)
    (legacy : entryName cmd = bytes "new-session" → flag cmd 't' = none) :
    runWithGroups g st inv cmd = run g st inv cmd := by
  simp [runWithGroups_eq, ungrouped_dispatch ungrouped legacy (g := g) (inv := inv)]

theorem rawWithGroups_wellFormed_ungrouped {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (ungrouped : ∀ s ∈ st.sessions, s.group = none)
    (legacy : entryName cmd = bytes "new-session" → flag cmd 't' = none)
    (wf : WellFormed st) (safe : ¬ Exceptional g st inv cmd) :
    WellFormed ((rawWithGroups g st inv cmd).getD (outside st "unrecognized session or window command")).state := by
  rw [rawWithGroups_ungrouped ungrouped legacy]
  exact raw_wellFormed wf safe

theorem runWithGroups_wellFormed_ungrouped {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (ungrouped : ∀ s ∈ st.sessions, s.group = none)
    (legacy : entryName cmd = bytes "new-session" → flag cmd 't' = none)
    (wf : WellFormed st) (ran : runWithGroups g st inv cmd = some step)
    (safe : ¬ Exceptional g st inv cmd) : WellFormed step.state :=
  run_wellFormed_unconditional wf (by rwa [runWithGroups_ungrouped ungrouped legacy] at ran) safe

end Tmuxspec.Server.Groups
