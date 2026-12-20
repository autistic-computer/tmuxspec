import Tmuxspec.Server.SessionsWfCollisionLinks
import Tmuxspec.Server.SessionsWfNewSession

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

def relocationSlot (original : State) (src dst : Session) (link : Winlink)
    (target : Find.FindState) (cmd : Parse.Cmd) : CommandM (State × Session × Option Nat × Winlink) :=
  if has cmd 'a' || has cmd 'b' then do
    let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    let some (state, shifted, idx, rekey) := shuffle original dst anchor (has cmd 'b')
      | throw (failure original none)
    let link := if src.id == dst.id then { link with index := rekey link.index } else link
    pure (state, shifted, some idx, link)
  else pure (original, dst, targetIndex target, link)

structure RelocationSlot (original : State) (src : Session) (l : Winlink)
    (out : State × Session × Option Nat × Winlink) : Prop where
  wf : WellFormed out.1
  destination : out.2.1 ∈ out.1.sessions
  source : ∃ s ∈ out.1.sessions, s.id = src.id ∧ out.2.2.2 ∈ s.links
  window : out.2.2.2.window = l.window
  free : out.1 = original ∨ ∃ i, out.2.2.1 = some i ∧ linkAt out.2.1 i = none

theorem relocationSlot_outcomes {st : State} {src dst : Session} {l : Winlink}
    (target : Find.FindState) (cmd : Parse.Cmd) (wf : WellFormed st)
    (hsrc : src ∈ st.sessions) (hdst : dst ∈ st.sessions) (hl : l ∈ src.links) :
    Outcomes (relocationSlot st src dst l target cmd) (RelocationSlot st src l) (OrdinaryFailure st) := by
  unfold relocationSlot
  split
  · let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    cases step : shuffle st dst anchor (has cmd 'b') with
    | none =>
      change Outcomes (match shuffle st dst anchor (has cmd 'b') with
        | some (state, shifted, i, key) =>
          pure (state, shifted, some i, if src.id == dst.id then { l with index := key l.index } else l)
        | _ => throw (failure st none)) _ _
      rw [step]
      exact Or.inl ⟨_, _, rfl⟩
    | some out =>
      rcases out with ⟨state, shifted, i, key⟩
      change Outcomes (match shuffle st dst anchor (has cmd 'b') with
        | some (state, shifted, i, key) =>
          pure (state, shifted, some i, if src.id == dst.id then { l with index := key l.index } else l)
        | _ => throw (failure st none)) _ _
      rw [step]
      have sh := shuffle_spec wf hdst step
      have window : (if src.id == dst.id then { l with index := key l.index } else l).window = l.window := by
        split <;> rfl
      refine ⟨sh.wellFormed, sh.member, ?_, window, Or.inr ⟨i, rfl, sh.free⟩⟩
      dsimp only
      by_cases same : src.id = dst.id
      · have id : shifted.id = dst.id := by
          rw [sh.session]
          rfl
        have eq := registryId_inj Session.id wf.sessionIds hsrc hdst same
        subst src
        refine ⟨shifted, sh.member, id, ?_⟩
        simp only [beq_self_eq_true, ite_true, sh.session]
        exact List.mem_map_of_mem hl
      · refine ⟨src, ?_, rfl, by simp [same, hl]⟩
        rw [sh.state]
        have id : shifted.id = dst.id := by
          rw [sh.session]
          rfl
        exact replaceSession_member_other hsrc (fun eq => same (eq.trans id))
  · exact ⟨wf, hdst, ⟨src, hsrc, rfl, hl⟩, rfl, Or.inl rfl⟩

def relocateBindings (st : State) (src dst : Session) (l : Winlink) (i : Nat)
    (cmd : Parse.Cmd) : State × List String × List String :=
  let force := (linkAt dst i).isSome && dst.current == i
  let (state, dest, removed) := prepareSlot st dst i
  let (state, _, selected) := attachLink state dest ⟨i, l.window⟩ (has cmd 'd') force
  (transferMark state src l dest i, removed, selected)

theorem relocateBindings_spec {st : State} {src dst : Session} {l : Winlink} {i : Nat}
    (cmd : Parse.Cmd) (wf : WellFormed st) (hdst : dst ∈ st.sessions)
    (hsrc : ∃ a ∈ st.sessions, a.id = src.id ∧ l ∈ a.links)
    (different : (linkAt dst i).any (·.window == l.window) = false) :
    let state := (relocateBindings st src dst l i cmd).1
    WellFormed state ∧ ∃ a ∈ state.sessions, a.id = src.id ∧ l ∈ a.links := by
  let slot := prepareSlot st dst i
  let dest := slot.2.1
  let force := (linkAt dst i).isSome && dst.current == i
  let link : Winlink := ⟨i, l.window⟩
  let attached := attachLink slot.1 dest link (has cmd 'd') force
  have p := prepareSlot_spec (idx := i) (StagedWF.of_open (OpenWF.of_wellFormed wf []) dst.id) hdst
  obtain ⟨origin, hOrigin, sid, source⟩ := hsrc
  have diffWindow (old : Winlink) (oldAt : linkAt dst i = some old) : l.window ≠ old.window := by
    intro same
    simp [oldAt, same] at different
  obtain ⟨w, hw, wid⟩ := wf.linkWindows origin hOrigin l source
  have safeW : w ∈ slot.1.windows := p.window w hw (fun old h => by
    simpa [wid] using diffWindow old h)
  have stage : StagedWF slot.1 dest.id [] := p.id.symm ▸ p.staged
  have bound := attachLink_wf (l := link) stage p.member (has cmd 'd') force p.available
    (preparedCurrent p (wf.sessionsValid dst hdst)) ⟨w, safeW, wid⟩
  have views := attachLink_sessions (st := slot.1) (s := dest) (l := link) (has cmd 'd') force
  have nextDst : attached.2.1 ∈ attached.1.sessions := by
    change attached.1.sessions = (replaceSession slot.1 attached.2.1).sessions ∧ _ at views
    rw [views.1]
    exact replaceSession_member p.member views.2.1
  have evidence : ∃ a ∈ attached.1.sessions, a.id = src.id ∧ l ∈ a.links := by
    have views := attachLink_sessions (st := slot.1) (s := dest) (l := link) (has cmd 'd') force
    by_cases same : origin.id = dst.id
    · have eq := registryId_inj Session.id wf.sessionIds hOrigin hdst same
      have oldLink : l ∈ dst.links := eq ▸ source
      have otherIdx : l.index ≠ i := by
        intro hi
        obtain ⟨old, atOld⟩ := find_key_exists (key := Winlink.index) ⟨l, oldLink, hi⟩
        obtain ⟨oldMem, oldIdx⟩ := link_lookup atOld
        have eqL := registryId_inj Winlink.index (pending_distinct (wf.sessionsValid dst hdst))
          oldLink oldMem (hi.trans oldIdx.symm)
        exact diffWindow old atOld (congrArg Winlink.window eqL)
      have remains := p.links l oldLink otherIdx
      exact ⟨attached.2.1, nextDst, views.2.1.trans (p.id.trans (same.symm.trans sid)),
        views.2.2 ▸ insertedLink_members.mpr (Or.inr remains)⟩
    · have still := (p.other origin same).mpr hOrigin
      have no : origin.id ≠ attached.2.1.id := fun eq => same (eq.trans (views.2.1.trans p.id))
      exact ⟨origin, views.1 ▸ replaceSession_member_other still no, sid, source⟩
  show WellFormed (relocateBindings st src dst l i cmd).1 ∧ _
  unfold relocateBindings
  cases before : prepareSlot st dst i with
  | mk pre rest =>
    rcases rest with ⟨s, removed⟩
    have before' : slot = (pre, s, removed) := before
    cases after : attachLink pre s link (has cmd 'd') force with
    | mk stepped rest =>
      rcases rest with ⟨t, selected⟩
      have after' : attached = (stepped, t, selected) := by
        simpa only [attached, dest, before'] using after
      have wf := transferMark_wf (src := src) (dst := slot.2.1) (l := l) (i := i) bound
      have preservedSource :
          ∃ a ∈ (transferMark attached.1 src l slot.2.1 i).sessions,
            a.id = src.id ∧ l ∈ a.links := by
        obtain ⟨a, mem, sid, link⟩ := evidence
        obtain ⟨t, member, id, links⟩ := installMark_session bound mem
          ((trackedMark attached.1).map
            (retargetMark ⟨src.id, l.index⟩ ⟨slot.2.1.id, i⟩))
        exact ⟨t, member, id.trans sid, links.symm ▸ link⟩
      change WellFormed (transferMark attached.1 src l slot.2.1 i) at wf
      rw [after', before'] at wf
      rw [after', before'] at preservedSource
      dsimp only
      rw [after]
      exact ⟨wf, preservedSource⟩

def afterRelocation (state : State) (src : Session) (l : Winlink) (move : Bool) :
    CommandM (State × List String) :=
  if move then do
    let actual ← require state (sessionById state src.id)
    if actual.links.length == 1 && dispositionNeeded state actual then
      throw (outside state "move-window client disposition")
    pure (detach state actual l)
  else pure (state, [])

theorem afterRelocation_outcomes {state : State} {src : Session} {l : Winlink}
    (move : Bool) (wf : WellFormed state)
    (source : ∃ a ∈ state.sessions, a.id = src.id ∧ l ∈ a.links) :
    Outcomes (afterRelocation state src l move) (fun out => WellFormed out.1) DeferredOutside := by
  unfold afterRelocation
  split
  · obtain ⟨s, hs, sid, sl⟩ := source
    have lookup : sessionById state src.id = some s := by
      obtain ⟨a, got⟩ := find_key_exists (key := Session.id) ⟨s, hs, sid⟩
      obtain ⟨ha, aid⟩ := session_lookup got
      rw [registryId_inj Session.id wf.sessionIds ha hs (aid.trans sid.symm)] at got
      exact got
    simp only [lookup, require, bind, Except.bind]
    by_cases clean : (s.links.length == 1 && dispositionNeeded state s) = true
    · simp only [clean, ite_true]
      exact ⟨_, _, rfl⟩
    · simp only [clean]
      exact (detach_open (pin := none) (OpenWF.of_wellFormed wf []) hs sl (fun only =>
        Bool.eq_false_iff.mpr (fun needed => clean (by simp [only, needed])))).close
  · exact wf


def relocationBody (g : Given) (original : State) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (l : Winlink) (target : Find.FindState) :
    CommandM (State × List String) := do
  let (state, dst, index, l) ← relocationSlot original src dst l target cmd
  if sameGroup src dst then throw (error state "sessions are grouped")
  let base := baseIndex g state dst
  let some i := index.orElse (fun () => vacancy dst base true)
    | throw (failure state (some (bytes "index in use: -" ++ numbered (base + 1))))
  let victim := linkAt dst i
  if victim.any (·.window == l.window) then
    throw (failure state (some (bytes "same index: " ++ numbered i)))
  if victim.isSome && !has cmd 'k' then
    throw (failure state (some (bytes "index in use: " ++ numbered i)))
  if dst.group.isSome || (move && src.group.isSome) then
    throw (outside state "move/link-window session group")
  let (state, removed, selected) := relocateBindings state src dst l i cmd
  let (state, detached) ← afterRelocation state src l move
  return (state, removed ++ ["window-linked"] ++ selected ++ detached)

theorem relocationBody_outcomes {original : State} {src dst : Session} {l : Winlink}
    (g : Given) (cmd : Parse.Cmd) (move : Bool) (target : Find.FindState)
    (wf : WellFormed original) (hsrc : src ∈ original.sessions) (hdst : dst ∈ original.sessions)
    (hl : l ∈ src.links) :
    Outcomes (relocationBody g original cmd move src dst l target)
      (fun out => WellFormed out.1) (fun e => Preserved original cmd (atomicOutside original e)) := by
  unfold relocationBody
  refine ((relocationSlot_outcomes target cmd wf hsrc hdst hl).mono
    (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind_eq
    fun ⟨state, t, idx, link⟩ slot view => ?_
  by_cases grouped : sameGroup src t = true
  · simp only [grouped, ite_true]
    by_cases same : state = original
    · subst state
      exact ordinary_atomic wf (Or.inl ⟨_, _, rfl⟩)
    · have shuffled : (has cmd 'a' || has cmd 'b') = true := by
        cases eq : has cmd 'a' || has cmd 'b'
        · simp [relocationSlot, eq, pure, Except.pure] at slot
          exact (same slot.1.symm).elim
        · rfl
      have wf' := view.wf
      exact ⟨wf', by simp [atomicOutside, commandBoundary, failure, error, errorChangesState, shuffled]⟩
  · simp only [grouped]
    cases pick : idx.orElse (fun () => vacancy t (baseIndex g state t) true) with
      | none =>
        have same : state = original := view.free.resolve_right (by
          rintro ⟨i, exactIdx, _⟩
          change idx = some i at exactIdx
          simp [exactIdx] at pick)
        subst state
        exact ordinary_atomic wf (Or.inl ⟨_, _, rfl⟩)
      | some i =>
        have unchanged (occupied : (linkAt t i).isSome = true) : state = original :=
          view.free.resolve_right (by
            rintro ⟨j, exactIdx, vacant⟩
            change idx = some j at exactIdx
            have eq : j = i := by simpa [exactIdx] using pick
            subst j
            simp [vacant] at occupied)
        by_cases same : (linkAt t i).any (·.window == link.window) = true
        · simp only [same, ite_true]
          have occupied : (linkAt t i).isSome = true := by
            cases hit : linkAt t i
            · simp [hit] at same
            · rfl
          have eq := unchanged occupied
          subst state
          exact ordinary_atomic wf (Or.inl ⟨_, _, rfl⟩)
        · simp only [same]
          by_cases occupied : ((linkAt t i).isSome && !has cmd 'k') = true
          · simp only [occupied, ite_true]
            have eq := unchanged (Bool.and_eq_true_iff.mp occupied).1
            subst state
            exact ordinary_atomic wf (Or.inl ⟨_, _, rfl⟩)
          · simp only [occupied]
            by_cases groups : (t.group.isSome || (move && src.group.isSome)) = true
            · simp only [groups, ite_true]
              exact atomicDeferred_preserved wf ⟨_, _, rfl⟩
            · simp only [groups]
              have h := relocateBindings_spec cmd view.wf view.destination view.source (Bool.eq_false_iff.mpr same)
              cases selected : relocateBindings state src t link i cmd with
              | mk added rest =>
                rcases rest with ⟨removed, selectedEvents⟩
                rw [selected] at h
                exact ((afterRelocation_outcomes move h.1 h.2).mono (fun _ q => q)
                  (fun _ q => atomicDeferred_preserved wf q)).bind fun ⟨final, detached⟩ hw => hw

def relocateTail (g : Given) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (link : Winlink) (st : State) (idx : Option Nat) : CommandM Step := do
  if sameGroup src dst then throw (error st "sessions are grouped")
  let base := baseIndex g st dst
  let some idx := idx.orElse (fun () => vacancy dst base true)
    | throw (failure st (some (bytes "index in use: -" ++ numbered (base + 1))))
  let victim := linkAt dst idx
  if victim.any (·.window == link.window) then
    throw (failure st (some (bytes "same index: " ++ numbered idx)))
  if victim.isSome && !has cmd 'k' then
    throw (failure st (some (bytes "index in use: " ++ numbered idx)))
  if dst.group.isSome || (move && src.group.isSome) then
    throw (outside st "move/link-window session group")
  let force := victim.isSome && dst.current == idx
  let (st, dst, removed) := victim.elim (st, dst, []) (dropLink st dst)
  let newLink : Winlink := ⟨idx, link.window⟩
  let (st, _, selected) := attachLink st dst newLink (has cmd 'd') force
  let st := transferMark st src link dst idx
  let (st, detached) ← if move then do
    let src ← require st (sessionById st src.id)
    if src.links.length == 1 && dispositionNeeded st src then
      throw (outside st "move-window client disposition")
    pure (detach st src link)
    else pure (st, [])
  let st := if has cmd 's' then st else renumberIf g st src.id
  return ok st (removed ++ ["window-linked"] ++ selected ++ detached)

def relocateWithSlot (g : Given) (original : State) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (link : Winlink) (target : Find.FindState) : CommandM Step := do
  let idx := targetIndex target
  let (st, dst, idx, link) ← if has cmd 'a' || has cmd 'b' then
    let anchor := (target.link.bind fun l => linkAt dst l.index).orElse
      fun () => linkAt dst dst.current
    let some (st, dst', idx, rekey) := shuffle original dst anchor (has cmd 'b')
      | throw (failure original none)
    let link := if src.id == dst.id then { link with index := rekey link.index } else link
    pure (st, dst', some idx, link)
    else pure (original, dst, idx, link)
  if sameGroup src dst then throw (error st "sessions are grouped")
  let base := baseIndex g st dst
  let some idx := idx.orElse (fun () => vacancy dst base true)
    | throw (failure st (some (bytes "index in use: -" ++ numbered (base + 1))))
  let victim := linkAt dst idx
  if victim.any (·.window == link.window) then
    throw (failure st (some (bytes "same index: " ++ numbered idx)))
  if victim.isSome && !has cmd 'k' then
    throw (failure st (some (bytes "index in use: " ++ numbered idx)))
  if dst.group.isSome || (move && src.group.isSome) then
    throw (outside st "move/link-window session group")
  let force := victim.isSome && dst.current == idx
  let (st, dst, removed) := victim.elim (st, dst, []) (dropLink st dst)
  let newLink : Winlink := ⟨idx, link.window⟩
  let (st, _, selected) := attachLink st dst newLink (has cmd 'd') force
  let st := transferMark st src link dst idx
  let (st, detached) ← if move then do
    let src ← require st (sessionById st src.id)
    if src.links.length == 1 && dispositionNeeded st src then
      throw (outside st "move-window client disposition")
    pure (detach st src link)
    else pure (st, [])
  let st := if has cmd 's' then st else renumberIf g st src.id
  return ok st (removed ++ ["window-linked"] ++ selected ++ detached)

theorem relocateTail_eq (g : Given) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (l : Winlink) (state : State) (index : Option Nat) :
    relocateTail g cmd move src dst l state index = (do
      if sameGroup src dst then throw (error state "sessions are grouped")
      let base := baseIndex g state dst
      let some i := index.orElse (fun () => vacancy dst base true)
        | throw (failure state (some (bytes "index in use: -" ++ numbered (base + 1))))
      let victim := linkAt dst i
      if victim.any (·.window == l.window) then
        throw (failure state (some (bytes "same index: " ++ numbered i)))
      if victim.isSome && !has cmd 'k' then
        throw (failure state (some (bytes "index in use: " ++ numbered i)))
      if dst.group.isSome || (move && src.group.isSome) then
        throw (outside state "move/link-window session group")
      let (state, removed, selected) := relocateBindings state src dst l i cmd
      let (state, detached) ← afterRelocation state src l move
      let state := if has cmd 's' then state else renumberIf g state src.id
      return ok state (removed ++ ["window-linked"] ++ selected ++ detached)) := by
  unfold relocateTail
  by_cases grouped : sameGroup src dst = true
  · simp only [grouped, ite_true]
    rfl
  · simp only [grouped]
    cases pick : index.orElse (fun () => vacancy dst (baseIndex g state dst) true) with
    | none => rfl
    | some i =>
      by_cases same : (linkAt dst i).any (·.window == l.window) = true
      · simp only [same, ite_true]
        rfl
      · simp only [same]
        by_cases occupied : ((linkAt dst i).isSome && !has cmd 'k') = true
        · simp only [occupied, ite_true]
          rfl
        · simp only [occupied]
          by_cases groups : (dst.group.isSome || (move && src.group.isSome)) = true
          · simp only [groups, ite_true]
            rfl
          · simp only [groups]
            unfold relocateBindings afterRelocation
            rw [show prepareSlot state dst i = (linkAt dst i).elim (state, dst, []) (dropLink state dst) from rfl]
            generalize eq : (linkAt dst i).elim (state, dst, []) (dropLink state dst) = prepared
            rcases prepared with ⟨ready, t, removed⟩
            generalize attached : attachLink ready t ⟨i, l.window⟩ (has cmd 'd')
              ((linkAt dst i).isSome && dst.current == i) = result
            rcases result with ⟨added, updated, selected⟩
            dsimp only
            simp only [attached]
            let marked := transferMark added src l t i
            cases move
            · simp only [Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind]
            · simp only [ite_true]
              cases require marked (sessionById marked src.id) with
              | error e => simp [bind, Except.bind]
              | ok s =>
                simp only [bind, Except.bind]
                by_cases clients : (s.links.length == 1 && dispositionNeeded marked s) = true
                · simp only [marked] at clients
                  simp only [clients, ite_true]
                  rfl
                · simp only [marked] at clients
                  simp [clients, pure, Except.pure]

theorem relocateTail_map (g : Given) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (l : Winlink) (state : State) (index : Option Nat) :
    (do
      if sameGroup src dst then throw (error state "sessions are grouped")
      let base := baseIndex g state dst
      let some i := index.orElse (fun () => vacancy dst base true)
        | throw (failure state (some (bytes "index in use: -" ++ numbered (base + 1))))
      let victim := linkAt dst i
      if victim.any (·.window == l.window) then
        throw (failure state (some (bytes "same index: " ++ numbered i)))
      if victim.isSome && !has cmd 'k' then
        throw (failure state (some (bytes "index in use: " ++ numbered i)))
      if dst.group.isSome || (move && src.group.isSome) then
        throw (outside state "move/link-window session group")
      let (state, removed, selected) := relocateBindings state src dst l i cmd
      let (state, detached) ← afterRelocation state src l move
      let state := if has cmd 's' then state else renumberIf g state src.id
      return ok state (removed ++ ["window-linked"] ++ selected ++ detached)) =
    (((do
      if sameGroup src dst then throw (error state "sessions are grouped")
      let base := baseIndex g state dst
      let some i := index.orElse (fun () => vacancy dst base true)
        | throw (failure state (some (bytes "index in use: -" ++ numbered (base + 1))))
      let victim := linkAt dst i
      if victim.any (·.window == l.window) then
        throw (failure state (some (bytes "same index: " ++ numbered i)))
      if victim.isSome && !has cmd 'k' then
        throw (failure state (some (bytes "index in use: " ++ numbered i)))
      if dst.group.isSome || (move && src.group.isSome) then
        throw (outside state "move/link-window session group")
      let (state, removed, selected) := relocateBindings state src dst l i cmd
      let (state, detached) ← afterRelocation state src l move
      return (state, removed ++ ["window-linked"] ++ selected ++ detached)) : CommandM (State × List String)) >>= fun out =>
        pure (ok (if has cmd 's' then out.1 else renumberIf g out.1 src.id) out.2)) := by
  by_cases grouped : sameGroup src dst = true
  · simp only [grouped, ite_true]
    rfl
  · simp only [grouped]
    cases pick : index.orElse (fun () => vacancy dst (baseIndex g state dst) true) with
    | none => rfl
    | some i =>
      by_cases same : (linkAt dst i).any (·.window == l.window) = true
      · simp only [same, ite_true]
        rfl
      · simp only [same]
        by_cases occupied : ((linkAt dst i).isSome && !has cmd 'k') = true
        · simp only [occupied, ite_true]
          rfl
        · simp only [occupied]
          by_cases groups : (dst.group.isSome || (move && src.group.isSome)) = true
          · simp only [groups, ite_true]
            rfl
          · simp only [groups]
            cases plan : relocateBindings state src dst l i cmd with
            | mk added rest =>
              rcases rest with ⟨removed, selected⟩
              cases det : afterRelocation added src l move with
              | error e => simp [bind, Except.bind]
              | ok out =>
                rcases out with ⟨state, events⟩
                simp [bind, Except.bind, pure, Except.pure]

theorem relocateWithSlot_eq (g : Given) (st : State) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (l : Winlink) (target : Find.FindState) :
    relocateWithSlot g st cmd move src dst l target = (do
      let (state, events) ← relocationBody g st cmd move src dst l target
      return ok (if has cmd 's' then state else renumberIf g state src.id) events) := by
  unfold relocateWithSlot relocationBody relocationSlot
  by_cases shuffled : (has cmd 'a' || has cmd 'b') = true
  · simp only [shuffled, ite_true]
    let anchor := (target.link.bind fun q => linkAt dst q.index).orElse fun () => linkAt dst dst.current
    cases picked : shuffle st dst anchor (has cmd 'b') with
    | none => rfl
    | some result =>
      rcases result with ⟨state, t, i, key⟩
      simp only [pure, Except.pure, bind, Except.bind]
      let link := if src.id == dst.id then { l with index := key l.index } else l
      change relocateTail g cmd move src t link state (some i) = _
      rw [relocateTail_eq]
      have joined := relocateTail_map g cmd move src t link state (some i)
      simpa only [bind, Except.bind, pure, Except.pure] using joined
  · simp only [shuffled, Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind]
    change relocateTail g cmd move src dst l st (targetIndex target) = _
    rw [relocateTail_eq]
    have joined := relocateTail_map g cmd move src dst l st (targetIndex target)
    simpa only [bind, Except.bind, pure, Except.pure] using joined

def implicitRelocationCollision (g : Given) (original : State) (inv : Invocation)
    (cmd : Parse.Cmd) (move : Bool) : Bool :=
  let path : CommandM Bool := do
    if has cmd 's' || (move && has cmd 'r') then return false
    let source ← resolve g original inv (flag cmd 's') .window
    let src ← resolvedSession original source
    let link ← resolvedLink original src source
    let target ← resolve g original inv (flag cmd 't') .window { windowIndex := true }
    let dst ← resolvedSession original target
    let (state, _) ← relocationBody g original cmd move src dst link target
    return renumberIfCollision g state src.id
  path.toOption.getD false

def CollisionLinks.shift (s : CollisionLinks) (key : Nat → Nat) : CollisionLinks :=
  ⟨s.links.map (fun l => { l with index := key l.index }), key s.current, s.history.map key⟩

def CollisionLinks.attach (s : CollisionLinks) (l : Winlink) (detached : Bool) : CollisionLinks :=
  let force := (s.atIndex l.index).isSome && s.current == l.index
  let prepared := if (s.atIndex l.index).isSome then s.erase l.index else s
  let added := { prepared with links := insertOrdered (fun a b : Winlink => a.index < b.index) l prepared.links }
  if force then { added with current := l.index }
  else if detached then added else added.select l.index

def relocationSourceCollision (g : Given) (st : State) (src : Session) (l : Winlink)
    (move : Bool) (links : CollisionLinks) : Bool :=
  optionNumber g st (.session src.id) "renumber-windows" != 0 &&
    (if move then links.links.length != 1 && (links.detach l.index).collision (baseIndex g st src)
     else links.collision (baseIndex g st src))

def relocationSlotCollision (g : Given) (st : State) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (l : Winlink) (links : CollisionLinks) (index : Option Nat) : Bool :=
  if sameGroup src dst then false else
  match index.orElse (fun () => vacancy dst (baseIndex g st dst) true) with
  | none => false
  | some i =>
    let victim := links.atIndex i
    if victim.any (·.window == l.window) ||
        (victim.isSome && !has cmd 'k') || dst.group.isSome || (move && src.group.isSome) then false
    else
      let source := if src.id == dst.id then links.attach ⟨i, l.window⟩ (has cmd 'd')
        else collisionLinks src
      relocationSourceCollision g st src l move source

def relocationCollisionInput (g : Given) (st : State) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (l : Winlink) (target : Find.FindState) : Bool :=
  if has cmd 'a' || has cmd 'b' then
    let anchor := (target.link.bind fun q => linkAt dst q.index).orElse fun () => linkAt dst dst.current
    match shuffleRange dst anchor (has cmd 'b') with
    | none => false
    | some (start, free) =>
      let key := shiftIndex start free
      let l := if src.id == dst.id then { l with index := key l.index } else l
      relocationSlotCollision g st cmd move src dst l ((collisionLinks dst).shift key) (some start)
  else relocationSlotCollision g st cmd move src dst l (collisionLinks dst) (targetIndex target)

def implicitRelocationCollisionInput (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (move : Bool) : Bool :=
  let path : CommandM Bool := do
    if has cmd 's' || (move && has cmd 'r') then return false
    let source ← resolve g st inv (flag cmd 's') .window
    let src ← resolvedSession st source
    let link ← resolvedLink st src source
    let target ← resolve g st inv (flag cmd 't') .window { windowIndex := true }
    let dst ← resolvedSession st target
    return relocationCollisionInput g st cmd move src dst link target
  path.toOption.getD false

theorem prepareSlot_collisionLinks (st : State) (s : Session) (i : Nat) :
    collisionLinks (prepareSlot st s i).2.1 =
      if (linkAt s i).isSome then (collisionLinks s).erase i else collisionLinks s := by
  cases hit : linkAt s i with
  | none => simp [prepareSlot, hit]
  | some l => simpa [prepareSlot, hit, dropLink, (link_lookup hit).2] using collisionLinks_erase s i

theorem prepareSlot_sessionOptions (st : State) (s : Session) (i : Nat) :
    sessionOptions (prepareSlot st s i).1 = sessionOptions st := by
  cases hit : linkAt s i with
  | none => simp [prepareSlot, hit]
  | some l =>
    rw [prepareSlot, hit]
    exact releaseWindow_sessionOptions _ _ _

theorem prepareSlot_sessions_for_lookup (st : State) (s : Session) (i : Nat) :
    (prepareSlot st s i).1.sessions =
      if (linkAt s i).isSome then (replaceSession st (prepareSlot st s i).2.1).sessions
      else st.sessions := by
  cases hit : linkAt s i with
  | none => simp [prepareSlot, hit]
  | some l =>
    simp only [prepareSlot, hit, Option.elim, Option.isSome_some, ite_true]
    exact dropLink_sessions st s l none

theorem prepareSlot_id (st : State) (s : Session) (i : Nat) :
    (prepareSlot st s i).2.1.id = s.id := by
  cases hit : linkAt s i <;> simp [prepareSlot, hit, dropLink, eraseLink]

theorem attachLink_lookup (st : State) (dst : Session) (l : Winlink) (detached force : Bool) :
    let result := attachLink st dst l detached force
    result.2.1.id = dst.id ∧ result.1.sessions = (replaceSession st result.2.1).sessions ∧
      sessionOptions result.1 = sessionOptions st := by
  unfold attachLink
  cases force
  · cases detached
    · have eq (s : Session) : (selectIndex s l.index (some (st.nextWindow, st.clock + 1))).id = s.id := by
        simp [selectIndex]
        split <;> rfl
      simp only [Bool.false_eq_true, ite_false, select]
      split
      · exact ⟨rfl, rfl, rfl⟩
      · let s := insertLink dst l
        let t := selectIndex s l.index (some (st.nextWindow, st.clock + 1))
        change t.id = dst.id ∧ (replaceSession (replaceSession st s) t).sessions =
          (replaceSession st t).sessions ∧ _
        rw [replaceSession_twice (eq s).symm]
        exact ⟨eq s, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · change _ ∧ (replaceSession (replaceSession st (insertLink dst l)) _).sessions = _ ∧ _
    rw [replaceSession_twice (s := insertLink dst l) (t := { insertLink dst l with current := l.index }) rfl]
    exact ⟨rfl, rfl, rfl⟩

theorem attachLink_collisionLinks (st : State) (s : Session) (i w : Nat) (d : Bool) :
    collisionLinks (attachLink (prepareSlot st s i).1 (prepareSlot st s i).2.1 ⟨i, w⟩ d
      ((linkAt s i).isSome && s.current == i)).2.1 =
    (collisionLinks s).attach ⟨i, w⟩ d := by
  let prep := prepareSlot st s i
  let added := insertLink prep.2.1 ⟨i, w⟩
  let force := (linkAt s i).isSome && s.current == i
  let view := collisionLinks added
  have expanded : (collisionLinks s).attach ⟨i, w⟩ d =
      if force then { view with current := i } else if d then view else view.select i := by
    have eq : (if (linkAt s i).isSome then (collisionLinks s).erase i else collisionLinks s) =
        collisionLinks prep.2.1 := (prepareSlot_collisionLinks st s i).symm
    unfold CollisionLinks.attach
    change (let prepared := if (linkAt s i).isSome then (collisionLinks s).erase i else collisionLinks s
      let added := { prepared with
        links := insertOrdered (fun a b : Winlink => a.index < b.index) ⟨i, w⟩ prepared.links }
      if force then { added with current := i } else if d then added else added.select i) = _
    rw [eq]
    rfl
  rw [expanded]
  change collisionLinks (attachLink prep.1 prep.2.1 ⟨i, w⟩ d force).2.1 = _
  unfold attachLink
  by_cases h : force = true
  · simp only [h, ite_true]
    rfl
  · cases d <;> simp only [h, Bool.false_eq_true, ite_false, ite_true, collisionLinks_select_state, view] <;> rfl

theorem transferMark_lookup (st : State) (src dst : Session) (l : Winlink) (i id : Nat) :
    (sessionById (transferMark st src l dst i) id).map collisionLinks =
      (sessionById st id).map collisionLinks := by
  unfold transferMark installMark
  dsimp only
  split
  · rfl
  · rename_i mark _
    let visible := visibleMark st mark
    let dormant := if visible.isNone then some (mark.link, mark.window, mark.pane) else none
    let marked := { st with marked := visible }
    let displaced := dormant.bind fun (ref, wid, pane) => saveDisplacedLink marked mark.origin ref wid pane
    let saved := { marked with displacedMark := displaced }
    let stored := if displaced.isSome then none else dormant
    change (sessionById (match sessionById st mark.origin with
      | some s => replaceSession saved { s with dormantMark := stored }
      | none => saved) id).map collisionLinks = _
    cases lookup : sessionById st mark.origin with
    | none => rfl
    | some s =>
      rw [sessionById_replaceSession]
      change ((sessionById st id).map _).map collisionLinks = _
      by_cases same : id = mark.origin
      · subst id
        simp [lookup, (session_lookup lookup).2, collisionLinks]
      · cases sessionById st id <;> simp [(session_lookup lookup).2, same]

theorem transferMark_sessionOptions (st : State) (src dst : Session) (l : Winlink) (i : Nat) :
    sessionOptions (transferMark st src l dst i) = sessionOptions st := by
  unfold transferMark installMark
  dsimp only
  split
  · rfl
  · rename_i mark _
    unfold rememberMark
    dsimp only
    cases found : sessionById st mark.origin <;>
      simp only [sessionById] at found ⊢ <;> rw [found] <;> rfl

theorem relocateBindings_lookup (st : State) (src dst current : Session) (l : Winlink) (i : Nat)
    (cmd : Parse.Cmd) (found : sessionById st src.id = some current) :
    (sessionById (relocateBindings st src dst l i cmd).1 src.id).map collisionLinks =
      some (if src.id == dst.id then (collisionLinks dst).attach ⟨i, l.window⟩ (has cmd 'd')
        else collisionLinks current) := by
  let prep := prepareSlot st dst i
  let link : Winlink := ⟨i, l.window⟩
  let force := (linkAt dst i).isSome && dst.current == i
  let attached := attachLink prep.1 prep.2.1 link (has cmd 'd') force
  change (sessionById (transferMark attached.1 src l prep.2.1 i) src.id).map collisionLinks = _
  rw [transferMark_lookup]
  obtain ⟨id, sessions, _⟩ := attachLink_lookup prep.1 prep.2.1 link (has cmd 'd') force
  have sid : attached.2.1.id = dst.id := id.trans (prepareSlot_id st dst i)
  have before : sessionById attached.1 src.id = sessionById (replaceSession prep.1 attached.2.1) src.id :=
    congrArg (List.find? (fun s : Session => s.id == src.id)) sessions
  rw [before, sessionById_replaceSession, sid]
  have prepLookup : sessionById prep.1 src.id =
      if (linkAt dst i).isSome then sessionById (replaceSession st prep.2.1) src.id
      else sessionById st src.id := by
    unfold sessionById
    rw [prepareSlot_sessions_for_lookup]
    split <;> rfl
  have attachedLinks : collisionLinks attached.2.1 =
      (collisionLinks dst).attach link (has cmd 'd') :=
    attachLink_collisionLinks st dst i l.window (has cmd 'd')
  by_cases occupied : (linkAt dst i).isSome = true
  · rw [prepLookup, ite_eq_left occupied, sessionById_replaceSession, found]
    rw [show prep.2.1.id = dst.id from prepareSlot_id st dst i]
    by_cases same : (src.id == dst.id) = true
    · simp only [same, ite_true, Option.map_some, attachedLinks, link]
    · simp only [same, Bool.false_eq_true, ite_false, Option.map_some]
  · rw [prepLookup, ite_eq_right occupied, found]
    by_cases same : (src.id == dst.id) = true
    · simp only [same, ite_true, Option.map_some, attachedLinks, link]
    · simp only [same, Bool.false_eq_true, ite_false, Option.map_some]

theorem relocateBindings_sessionOptions (st : State) (src dst : Session) (l : Winlink) (i : Nat)
    (cmd : Parse.Cmd) :
    sessionOptions (relocateBindings st src dst l i cmd).1 = sessionOptions st := by
  unfold relocateBindings
  dsimp only
  rw [transferMark_sessionOptions, (attachLink_lookup ..).2.2, prepareSlot_sessionOptions]

theorem detach_renumber_collision (g : Given) (st : State) (s : Session) (l : Winlink)
    (found : sessionById st s.id = some s) :
    renumberIfCollision g (detach st s l).1 s.id =
      relocationSourceCollision g st s l true (collisionLinks s) := by
  by_cases only : s.links.length = 1
  · have gone : sessionById (detach st s l).1 s.id = none := by
      unfold sessionById
      rw [show (detach st s l).1.sessions = (removeSession st s.id).sessions by
        simpa only [only, ite_true] using detach_sessions_effect st s l none]
      apply List.find?_eq_none.mpr
      intro t mem
      exact fun h => (bne_iff_ne.mp (List.mem_filter.mp mem).2) (beq_iff_eq.mp h)
    simp [renumberIfCollision, gone, relocationSourceCollision, collisionLinks, only]
  · let view := fun (id : Nat) (_ : Option Bytes) (links : CollisionLinks) => (id, links)
    let project := fun s : Session => (s.id, collisionLinks s)
    have sessions := collisionLinks_detach_sessions st s l none project view (fun _ => rfl)
    rw [ite_eq_right only] at sessions
    have h := congrArg (List.find? (fun p : Nat × CollisionLinks => p.1 == s.id)) sessions
    have lhs : ((detach st s l).1.sessions.map project).find? (·.1 == s.id) =
        (sessionById (detach st s l).1 s.id).map project := List.find?_map
    have rhs : (st.sessions.map fun old =>
        if old.id == s.id then view s.id s.group ((collisionLinks s).detach l.index) else project old).find?
          (·.1 == s.id) = some (s.id, (collisionLinks s).detach l.index) := by
      rw [List.find?_map, Function.comp_def]
      have key : (fun old : Session =>
            ((if old.id == s.id then view s.id s.group ((collisionLinks s).detach l.index)
              else project old).1 == s.id)) = fun old => old.id == s.id := by
        funext old
        by_cases same : old.id = s.id <;> simp [same, view, project]
      rw [key]
      change (sessionById st s.id).map _ = _
      simp [found, view]
    rw [lhs, rhs] at h
    cases actual : sessionById (detach st s l).1 s.id with
    | none => simp [actual] at h
    | some t =>
      have ht : collisionLinks t = (collisionLinks s).detach l.index := by
        rw [actual, Option.map_some] at h
        exact congrArg Prod.snd (Option.some.inj h)
      have id := (session_lookup actual).2
      have opts := detach_sessionOptions_of_multiple st s l none only
      have on : optionNumber g (detach st s l).1 (.session s.id) "renumber-windows" =
          optionNumber g st (.session s.id) "renumber-windows" := optionNumber_sessionOptions opts _ _
      have base : baseIndex g (detach st s l).1 t = baseIndex g st s := by
        unfold baseIndex
        rw [id, optionNumber_sessionOptions opts s.id "base-index"]
      have more : (s.links.length != 1) = true := bne_iff_ne.mpr only
      simp only [renumberIfCollision, actual, Option.any_some, on, ← collisionLinks_base, ht, base,
        relocationSourceCollision, ite_true, show ((collisionLinks s).links.length != 1) = true from more,
        Bool.true_and]

theorem afterRelocation_collision (g : Given) (original state : State) (src : Session)
    (l : Winlink) (move : Bool) (links : CollisionLinks)
    (opts : sessionOptions state = sessionOptions original)
    (found : (sessionById state src.id).map collisionLinks = some links) :
    ((afterRelocation state src l move).toOption.any fun out =>
      renumberIfCollision g out.1 src.id) = relocationSourceCollision g original src l move links := by
  cases lookup : sessionById state src.id with
  | none => simp [lookup] at found
  | some actual =>
    rw [lookup, Option.map_some] at found
    have eqLinks := Option.some.inj found
    subst links
    have sid := (session_lookup lookup).2
    have on : optionNumber g state (.session src.id) "renumber-windows" =
        optionNumber g original (.session src.id) "renumber-windows" :=
      optionNumber_sessionOptions opts _ _
    have base : baseIndex g state actual = baseIndex g original src := by
      unfold baseIndex
      rw [sid, optionNumber_sessionOptions opts src.id "base-index"]
    cases move
    · simp [afterRelocation, pure, Except.pure, Except.toOption, renumberIfCollision, lookup,
        ← collisionLinks_base, on, base, relocationSourceCollision]
    · by_cases blocked : (actual.links.length == 1 && dispositionNeeded state actual) = true
      · have only : actual.links.length = 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp blocked).1
        simp [afterRelocation, require, lookup, bind, Except.bind, (Bool.and_eq_true_iff.mp blocked).2, throw,
          Except.toOption, relocationSourceCollision, collisionLinks, only] <;> rfl
      · have collision := detach_renumber_collision g state actual l (by simpa [sid] using lookup)
        rw [show renumberIfCollision g (detach state actual l).1 actual.id =
          renumberIfCollision g (detach state actual l).1 src.id by rw [sid]] at collision
        simp [afterRelocation, require, lookup, bind, Except.bind, blocked, pure, Except.pure,
          Except.toOption, collision, relocationSourceCollision, sid, on, base]

theorem relocationTail_collision (g : Given) (original st : State) (cmd : Parse.Cmd) (move : Bool)
    (src dst dest : Session) (l : Winlink) (index : Option Nat)
    (found : sessionById st src.id = some (if src.id == dest.id then dest else src))
    (opts : sessionOptions st = sessionOptions original)
    (sid : dest.id = dst.id) (group : dest.group = dst.group)
    (alloc : index.isSome = true ∨ dest = dst) :
    (((do
      if sameGroup src dest then throw (error st "sessions are grouped")
      let base := baseIndex g st dest
      let some i := index.orElse (fun () => vacancy dest base true)
        | throw (failure st (some (bytes "index in use: -" ++ numbered (base + 1))))
      let victim := linkAt dest i
      if victim.any (·.window == l.window) then
        throw (failure st (some (bytes "same index: " ++ numbered i)))
      if victim.isSome && !has cmd 'k' then
        throw (failure st (some (bytes "index in use: " ++ numbered i)))
      if dest.group.isSome || (move && src.group.isSome) then
        throw (outside st "move/link-window session group")
      let (state, removed, selected) := relocateBindings st src dest l i cmd
      let (state, detached) ← afterRelocation state src l move
      return (state, removed ++ ["window-linked"] ++ selected ++ detached)) :
      CommandM (State × List String)).toOption.any (fun out => renumberIfCollision g out.1 src.id)) =
    relocationSlotCollision g original cmd move src dst l (collisionLinks dest) index := by
  have grouped : sameGroup src dest = sameGroup src dst := by simp only [sameGroup, sid, group]
  have base : baseIndex g st dest = baseIndex g original dst := by
    unfold baseIndex
    rw [sid, optionNumber_sessionOptions opts dst.id "base-index"]
  have choose : index.orElse (fun () => vacancy dest (baseIndex g st dest) true) =
      index.orElse (fun () => vacancy dst (baseIndex g original dst) true) := by
    cases index with
    | none =>
      obtain rfl := alloc.resolve_left (by decide)
      rw [base]
    | some _ => rfl
  unfold relocationSlotCollision
  dsimp only
  rw [grouped, choose]
  by_cases sg : sameGroup src dst = true
  · simp only [sg, ite_true]
    rfl
  · simp only [sg, Bool.false_eq_true, ite_false]
    cases pick : index.orElse (fun () => vacancy dst (baseIndex g original dst) true) with
    | none => rfl
    | some i =>
      dsimp only
      have atIndex : (collisionLinks dest).atIndex i = linkAt dest i := rfl
      rw [atIndex]
      by_cases same : (linkAt dest i).any (·.window == l.window) = true
      · simp [same, throw, Except.toOption] <;> rfl
      · by_cases busy : ((linkAt dest i).isSome && !has cmd 'k') = true
        · simp [same, busy, throw, Except.toOption] <;> rfl
        · by_cases groups : (dst.group.isSome || (move && src.group.isSome)) = true
          · simp [same, busy, groups, group, throw, Except.toOption] <;> rfl
          · simp only [same, busy, group, groups, ite_false, Bool.false_or, Bool.false_eq_true]
            let state := (relocateBindings st src dest l i cmd).1
            have afterOpts : sessionOptions state = sessionOptions original :=
              (relocateBindings_sessionOptions st src dest l i cmd).trans opts
            let before := if src.id == dest.id then dest else src
            have linkFound := relocateBindings_lookup st src dest before l i cmd found
            have source : (if src.id == dest.id then (collisionLinks dest).attach ⟨i, l.window⟩ (has cmd 'd')
                else collisionLinks before) =
                (if src.id == dst.id then (collisionLinks dest).attach ⟨i, l.window⟩ (has cmd 'd')
                else collisionLinks src) := by
              by_cases h : src.id = dst.id <;> simp [sid, h, before]
            rw [source] at linkFound
            have eq := afterRelocation_collision g original state src l move _ afterOpts linkFound
            change ((do
              let (state', detached) ← afterRelocation state src l move
              return (state', _ ++ ["window-linked"] ++ _ ++ detached) :
                CommandM (State × List String)).toOption.any
                  (fun out => renumberIfCollision g out.1 src.id)) = _
            cases result : afterRelocation state src l move with
            | error e => simpa [result, bind, Except.bind, Except.toOption] using eq
            | ok out =>
              rcases out with ⟨after, emitted⟩
              simpa [result, bind, Except.bind, pure, Except.pure, Except.toOption] using eq

theorem relocationBody_collision_eq_input (g : Given) (st : State) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (l : Winlink) (target : Find.FindState)
    (source : sessionById st src.id = some src) (dest : sessionById st dst.id = some dst) :
    ((relocationBody g st cmd move src dst l target).toOption.any
      fun out => renumberIfCollision g out.1 src.id) =
    relocationCollisionInput g st cmd move src dst l target := by
  unfold relocationBody relocationSlot relocationCollisionInput
  by_cases shifted : (has cmd 'a' || has cmd 'b') = true
  · simp only [shifted, ite_true, shuffle_eq_range]
    let anchor := (target.link.bind fun q => linkAt dst q.index).orElse fun () => linkAt dst dst.current
    cases picked : shuffleRange dst anchor (has cmd 'b') with
    | none => rfl
    | some range =>
      obtain ⟨start, free⟩ := range
      let key := shiftIndex start free
      let shifted := shiftedSession dst key
      let l' := if src.id == dst.id then { l with index := key l.index } else l
      let state := rekeyMark (replaceSession st shifted) dst.id key
      have lookup : sessionById state src.id = some (if src.id == shifted.id then shifted else src) := by
        change sessionById (replaceSession st shifted) src.id = _
        rw [sessionById_replaceSession, source]
        rfl
      exact relocationTail_collision g st state cmd move src dst shifted l' (some start)
        lookup rfl rfl rfl (Or.inl rfl)
  · simp only [shifted, ite_false, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
    have lookup : sessionById st src.id = some (if src.id == dst.id then dst else src) := by
      by_cases same : src.id = dst.id
      · simpa [same] using dest
      · simpa [same] using source
    exact relocationTail_collision g st st cmd move src dst dst l (targetIndex target)
      lookup rfl rfl rfl (Or.inr rfl)

theorem implicitRelocationCollision_eq_input (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (move : Bool) :
    implicitRelocationCollision g st inv cmd move = implicitRelocationCollisionInput g st inv cmd move := by
  unfold implicitRelocationCollision implicitRelocationCollisionInput
  by_cases skip : (has cmd 's' || (move && has cmd 'r')) = true
  · simp only [skip, ite_true]
  · simp only [skip, ite_false, Bool.false_eq_true]
    cases start : resolve g st inv (flag cmd 's') .window with
    | error e => rfl
    | ok source =>
      simp only [bind, Except.bind]
      cases origin : resolvedSession st source with
      | error e => rfl
      | ok src =>
        dsimp only
        cases link : resolvedLink st src source with
        | error e => rfl
        | ok l =>
          dsimp only
          cases to : resolve g st inv (flag cmd 't') .window { windowIndex := true } with
          | error e => rfl
          | ok target =>
            dsimp only
            cases destination : resolvedSession st target with
            | error e => rfl
            | ok dst =>
              dsimp only
              have eq := relocationBody_collision_eq_input g st cmd move src dst l target
                (resolvedSession_byId origin) (resolvedSession_byId destination)
              cases result : relocationBody g st cmd move src dst l target <;>
                simpa only [result, Except.toOption, Option.any_none, Option.any_some, pure,
                  Except.pure, Option.getD_none, Option.getD_some] using eq

theorem relocation_implicit_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) (wf : WellFormed st) (ordinary : (move && has cmd 'r') = false)
    (safe : implicitRelocationCollision g st inv cmd move = false) :
    Preserved st cmd (relocate g st inv cmd move) := by
  unfold relocate
  apply recalculateSizes_preserved
  unfold relocateRaw
  apply finish_preserved_atomic
  refine ((resolve_outcomes g st inv (flag cmd 's') .window).mono
    (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind_eq fun source hs _ => ?_
  simp only [ordinary, Bool.false_eq_true, ite_false]
  refine ((resolvedSession_outcomes ..).mono (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind_eq
    fun src hSrc mSrc => ?_
  refine ((resolvedLink_outcomes ..).mono (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind_eq
    fun l hLink mLink => ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .window { windowIndex := true }).mono
    (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind_eq fun target ht _ => ?_
  refine ((resolvedSession_outcomes ..).mono (fun _ h => h) (fun _ h => ordinary_atomic wf h)).bind_eq
    fun dst hDst mDst => ?_
  change Outcomes (relocateWithSlot g st cmd move src dst l target) _ _
  rw [relocateWithSlot_eq]
  refine (relocationBody_outcomes g cmd move target wf mSrc mDst mLink).bind_eq
    fun ⟨state, events⟩ done valid => ?_
  by_cases explicit : has cmd 's' = true
  · simp only [explicit, ite_true]
    exact ⟨rfl, valid⟩
  · have last : renumberIfCollision g state src.id = false := by
      simpa [implicitRelocationCollision, explicit, ordinary, hs, hSrc, hLink, ht, hDst, done,
        bind, Except.bind, pure, Except.pure, Except.toOption] using safe
    have final := ((renumberIf_open (OpenWF.of_wellFormed valid []) last).1).close
    simp only [explicit]
    exact ⟨rfl, final⟩

end Tmuxspec.Server.Sessions
