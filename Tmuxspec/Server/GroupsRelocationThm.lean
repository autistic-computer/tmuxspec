import Tmuxspec.Server.GroupsSpawnThm
import Tmuxspec.Server.SessionsWfPlainRelocation

namespace Tmuxspec.Server.Groups

open Sessions
open Parse (bytes)

theorem publishGroupedLink_live {st : State} {src dst : Session} {link : Winlink} {idx : Nat}
    (before : Live st) (hd : dst ∈ st.sessions) (hs : src ∈ st.sessions) (hl : link ∈ src.links)
    (different : (linkAt dst idx).any (·.window == link.window) = false) :
    Live (publishGroupedLink st dst link idx).1 := by
  let slot := prepareSlot st dst idx
  let s := slot.2.1
  let l : Winlink := ⟨idx, link.window⟩
  let force := (linkAt dst idx).isSome && dst.current == idx
  let t := insertLink s l
  have p := prepareSlot_spec (idx := idx) (StagedWF.of_open before.1 dst.id) hd
  obtain ⟨w, hw, id⟩ := before.1.linked src hs link hl
  have still : w ∈ slot.1.windows := by
    apply p.window w hw
    intro old found eq
    simp [found, id.symm.trans eq] at different
  have added := addLink_open (l := l) (p.id.symm ▸ p.staged) p.member force p.available
    (preparedCurrent p (before.1.registry.sessionsValid dst hd)) ⟨w, still, id⟩
  have same : (if force then {t with current := idx} else t) = t := by
    split
    · rename_i replacing
      have current := beq_iff_eq.mp (Bool.and_eq_true_iff.mp replacing).2
      have eq : t.current = idx := p.current.trans current
      cases ht : t
      simp only [ht] at eq
      cases eq
      rfl
    · rfl
  change OpenWF (replaceSession slot.1 (if force then {t with current := idx} else t))
      ([].filter (· != l.window)) ∧ _ at added
  rw [same] at added
  have slots := prepared_roster before.1.registry hd p
  have inserted := roster_replace_ids (new := t) p.staged.registry.sessionIds p.member rfl
  have live : Live (replaceSession slot.1 t) :=
    ⟨added.1, before.2.of_roster_subset (fun {_} h => by rwa [inserted, slots] at h)⟩
  unfold publishGroupedLink
  change Live (match slot with
    | (state, dest, removed) =>
      let inserted := insertLink dest l
      let updated := if (linkAt dst idx).isSome then
        {inserted with linkAlerts := inserted.linkAlerts.filter (·.1 != idx)} else inserted
      (replaceSession state updated, removed)).1
  cases eq : slot with
  | mk state rest =>
    rcases rest with ⟨dest, removed⟩
    dsimp only
    by_cases present : (linkAt dst idx).isSome = true
    · rw [ite_eq_left present]
      let alerts := t.linkAlerts.filter (·.1 != idx)
      let updated := {t with linkAlerts := alerts}
      have frame := roster_replace (new := updated) live.1.registry added.2 rfl
      have opened := replaceLinkMetadata_open live.1 added.2 alerts t.linkGeneration
      have maintained : Live (replaceSession (replaceSession slot.1 t) updated) :=
        ⟨opened, live.2.of_roster_subset (fun {_} h => by rwa [frame] at h)⟩
      have once := replaceSession_twice (st := slot.1) (s := t) (t := updated) rfl
      rw [once] at maintained
      simpa only [updated, alerts, t, s, eq] using maintained
    · simp only [present, Bool.false_eq_true, ite_false]
      simpa only [t, s, eq] using live

theorem selectGroupedLink_live {st : State} (before : Live st) (sid idx : Nat) (force detached : Bool) :
    Live (selectGroupedLink st sid idx force detached).1 := by
  unfold selectGroupedLink
  cases force
  · simp only [Bool.false_eq_true, ite_false]
    cases detached
    · simp only [Bool.false_eq_true, ite_false]
      cases chosen : sessionById st sid with
      | none => exact before
      | some s =>
        have next := selectSlot_preserves_live before (session_lookup chosen).1 idx
        change Live (selectSlot st s idx).1
        exact next
    · exact before
  · exact live_nil (tick_wellFormed before.1.close) before.2

theorem attachGroupedLink_live {st : State} {src source dst : Session} {link : Winlink} {idx : Nat}
    (before : Live st) (hd : dst ∈ st.sessions) (hs : source ∈ st.sessions) (hl : link ∈ source.links)
    (different : (linkAt dst idx).any (·.window == link.window) = false) (detached : Bool) :
    Live (attachGroupedLink st src dst link idx detached).1 := by
  unfold attachGroupedLink
  have good := publishGroupedLink_live before hd hs hl different
  cases ready : publishGroupedLink st dst link idx with
  | mk state removed =>
    rw [ready] at good
    dsimp only
    have synced := syncFrom_live good dst.id
    cases copy : syncFrom state dst.id with
    | mk after events =>
      rw [copy] at synced
      dsimp only
      let mark := (trackedMark after).map (retargetMark ⟨src.id, link.index⟩ ⟨dst.id, idx⟩)
      have marked := installMark_live synced mark
      have selected := selectGroupedLink_live marked dst.id idx
        ((linkAt dst idx).isSome && dst.current == idx) detached
      change Live (match selectGroupedLink (installMark after mark) dst.id idx
        ((linkAt dst idx).isSome && dst.current == idx) detached with
        | (s, e) => (s, removed ++ [Event.linked dst.id ⟨idx, link.window⟩] ++ events ++ e)).1
      cases eq : selectGroupedLink (installMark after mark) dst.id idx
          ((linkAt dst idx).isSome && dst.current == idx) detached with
      | mk final notifications => rwa [eq] at selected

theorem detachRelocatedLink_live {st : State} (before : Live st) (sid : Nat) (l : Winlink) (move : Bool) :
    Outcomes (detachRelocatedLink st sid l move) (fun a => Live a.1) DeferredOutside := by
  unfold detachRelocatedLink
  cases move
  · exact before
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases src : sessionById st sid with
    | none => exact ⟨_, _, rfl⟩
    | some s =>
      dsimp only [require, bind, Except.bind]
      cases hit : (linkAt s l.index).filter (·.window == l.window) with
      | none => exact ⟨_, _, rfl⟩
      | some live =>
        have h := (Option.filter_eq_some_iff.mp hit).1
        exact detachLink_outcomes before (session_lookup src).1 (link_lookup h).1 (by simp)

structure GroupLinkSlot (src : Session) (out : State × Session × Option Nat × Winlink) : Prop where
  live : Live out.1
  destination : out.2.1 ∈ out.1.sessions
  source : ∃ s ∈ out.1.sessions, s.id = src.id ∧ out.2.2.2 ∈ s.links

theorem groupLinkSlot_outcomes {st : State} {src dst : Session} {l : Winlink}
    (target : Find.FindState) (cmd : Parse.Cmd) (before : Live st)
    (hsrc : src ∈ st.sessions) (hdst : dst ∈ st.sessions) (hl : l ∈ src.links) :
    Outcomes (groupLinkSlot st src dst l target cmd) (GroupLinkSlot src) (OrdinaryFailure st) := by
  unfold groupLinkSlot
  split
  · let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    change Outcomes (match shuffleLinks st dst anchor (has cmd 'b') with
      | some (state, shifted, i, key) =>
        pure (state, shifted, some i, if src.id == dst.id then {l with index := key l.index} else l)
      | _ => throw (failure st none)) _ _
    cases shift : shuffleLinks st dst anchor (has cmd 'b') with
    | none => exact Or.inl ⟨_, _, rfl⟩
    | some chosen =>
      rcases chosen with ⟨state, updated, index, key⟩
      have opened := shuffleLinks_preserves before hdst shift
      refine ⟨opened.1, opened.2.1, ?_⟩
      unfold shuffleLinks at shift
      cases raw : shuffle st dst anchor (has cmd 'b') with
      | none => simp [raw, bind, Option.bind] at shift
      | some plan =>
        rcases plan with ⟨middle, shifted, idx, rekey⟩
        let s := {shifted with linkAlerts := dst.linkAlerts.map fun (i, bits) => (rekey i, bits)}
        have eq : some (replaceSession middle s, s, idx, rekey) = some (state, updated, index, key) := by
          simpa only [raw, bind, Option.bind, pure] using shift
        have parts := Option.some.inj eq
        simp only [Prod.mk.injEq] at parts
        obtain ⟨rfl, rfl, rfl, rfl⟩ := parts
        have spec := shuffle_spec before.1.close hdst raw
        have id : shifted.id = dst.id := by
          rw [spec.session]
          rfl
        dsimp only
        by_cases same : src.id = dst.id
        · have identical := registryId_inj Session.id before.1.registry.sessionIds hsrc hdst same
          subst src
          refine ⟨s, opened.2.1, id, ?_⟩
          simp only [beq_self_eq_true, ite_true, s, spec.session]
          exact List.mem_map_of_mem hl
        · refine ⟨src, ?_, rfl, by simp [same, hl]⟩
          have earlier : src ∈ middle.sessions := by
            rw [spec.state]
            exact replaceSession_member_other hsrc (fun eq => same (eq.trans id))
          exact replaceSession_member_other earlier (fun eq => same (eq.trans id))
  · exact ⟨before, hdst, ⟨src, hsrc, rfl, hl⟩⟩

theorem renumberLocalIf_live {g : Given} {st : State} {sid : Nat} (before : Live st)
    (safe : renumberIfCollision g st sid = false) : Live (renumberLocalIf g st sid) := by
  unfold renumberLocalIf
  cases found : sessionById st sid with
  | none => exact before
  | some s =>
    by_cases active : (optionNumber g st (.session sid) "renumber-windows" != 0) = true
    · simp only [active, ite_true]
      by_cases fits : s.links.length ≤ maxIndex - baseIndex g st s + 1
      · apply renumberOne_open before (session_lookup found).1
        simpa [renumberIfCollision, found, active, renumberCollision, fits] using safe
      · simpa [renumberOne, Nat.lt_of_not_ge fits] using before
    · simp only [active]
      exact before

theorem ordinary_live {st : State} {e : Step} (before : Live st)
    (h : OrdinaryFailure st e) : Live e.state := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact before

theorem groupRelocationPlan_live (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (source : Find.FindState) (move : Bool) (before : Live st) :
    Outcomes (groupRelocationPlan g st inv cmd source move) (fun a => Live a.1)
      (fun e => Live e.state ∨ DeferredOutside e) := by
  unfold groupRelocationPlan
  refine ((resolvedSession_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl (ordinary_live before h))).bind
    fun src hs => ?_
  refine ((resolvedLink_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl (ordinary_live before h))).bind
    fun l hl => ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .window {windowIndex := true}).mono
    (fun _ h => h) (fun _ h => Or.inl (ordinary_live before h))).bind fun target _ => ?_
  refine ((resolvedSession_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl (ordinary_live before h))).bind
    fun dst hd => ?_
  refine ((groupLinkSlot_outcomes target cmd before hs hd hl).mono
    (fun _ h => h) (fun _ h => Or.inl (ordinary_live before h))).bind fun ⟨state, target, idx, link⟩ good => ?_
  dsimp only
  by_cases grouped : sameGroup src target = true
  · simp only [grouped, ite_true]
    exact Or.inl good.live
  · simp only [grouped]
    cases slot : idx.orElse (fun () => vacancy target (baseIndex g state target) true) with
    | none => exact Or.inl good.live
    | some i =>
      dsimp only
      by_cases equal : (linkAt target i).any (·.window == link.window) = true
      · simp only [equal, ite_true]
        exact Or.inl good.live
      · simp only [equal]
        by_cases blocked : ((linkAt target i).isSome && !has cmd 'k') = true
        · simp only [blocked, ite_true]
          exact Or.inl good.live
        · simp only [blocked]
          obtain ⟨owner, ho, _, hosted⟩ := good.source
          have attached := attachGroupedLink_live (src := src) good.live good.destination ho hosted
            (Bool.eq_false_iff.mpr equal) (has cmd 'd')
          cases attachedEq : attachGroupedLink state src target link i (has cmd 'd') with
          | mk after events =>
            rw [attachedEq] at attached
            refine ((detachRelocatedLink_live attached src.id link move).mono
              (fun _ h => h) (fun _ h => Or.inr h)).bind fun ⟨final, _⟩ valid => ?_
            exact valid

def TargetHasPeer (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Prop :=
  ∃ target dst,
    resolve g st inv (flag cmd 't') .session { quiet := true } = .ok target ∧
    target.session.bind (sessionById st) = some dst ∧
    ∃ p ∈ st.sessions, p.id ≠ dst.id ∧ dst.group.isSome = true ∧ p.group = dst.group

def TargetsSameGroup (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Prop :=
  ∃ source src target dst,
    resolve g st inv (flag cmd 's') .window = .ok source ∧
    source.session.bind (sessionById st) = some src ∧
    resolve g st inv (flag cmd 't') .window { windowIndex := true } = .ok target ∧
    target.session.bind (sessionById st) = some dst ∧
    sameGroup src dst = true

def SrcRenumberOn (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Prop :=
  ∃ source src,
    resolve g st inv (flag cmd 's') .window = .ok source ∧
    source.session.bind (sessionById st) = some src ∧
    optionNumber g st (.session src.id) "renumber-windows" ≠ 0

def RelocationInputException (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) : Prop :=
  if move && has cmd 'r' then
    ¬ DistinctSessionWindows st ∨ TargetHasPeer g st inv cmd
  else
    ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ TargetsSameGroup g st inv cmd) ∨
    (has cmd 's' = false ∧ SrcRenumberOn g st inv cmd)

theorem optionNumber_retained {g : Given} {a b : State} {s : Session} (name : String)
    (ret : SessionTreesRetained a.options b.options) (opts : OptionsMatch b)
    (mem : s ∈ b.sessions) :
    optionNumber g b (.session s.id) name = optionNumber g a (.session s.id) name := by
  have present : s.id ∈ b.options.sessions.map Prod.fst :=
    opts.sessions.mem_iff.mpr (List.mem_map.mpr ⟨s, mem, rfl⟩)
  have live := (sessionTree_present b.options s.id).mpr present
  have sameTree := (ret.localTree s.id).resolve_right live
  exact optionNumber_session ret.global sameTree

theorem publishGroupedLink_sync_retains {st : State} {src dst : Session} {link : Winlink} {idx : Nat}
    (before : Live st) (syncEx : SynchronizedExcept st dst.group)
    (hd : dst ∈ st.sessions) (hs : src ∈ st.sessions) (hl : link ∈ src.links)
    (different : (linkAt dst idx).any (·.window == link.window) = false) :
    let after := (publishGroupedLink st dst link idx).1
    Live after ∧ SynchronizedExcept after dst.group ∧
      SessionTreesRetained st.options after.options ∧
      ∃ dst' ∈ after.sessions, dst'.id = dst.id ∧ dst'.group = dst.group := by
  have liveAfter := publishGroupedLink_live before hd hs hl different
  have p := prepareSlot_spec (idx := idx) (StagedWF.of_open before.1 dst.id) hd
  have pGrp : (prepareSlot st dst idx).2.1.group = dst.group :=
    congrArg (fun r => r.2.1) (prepared_membership st dst idx)
  have pRet := prepareSlot_retains st dst idx
  have slotSx : SynchronizedExcept (prepareSlot st dst idx).1 dst.group := by
    have replSx := synchronizedExcept_replace syncEx pGrp rfl
    exact synchronizedExcept_of_groupLinks_subset replSx (fun a ha => ⟨a, p.sessions ▸ ha, rfl, rfl⟩)
  have pMem := p.member
  have pId := p.id
  unfold publishGroupedLink at liveAfter ⊢
  let pub := match prepareSlot st dst idx with
    | (state, dest, removed) =>
      let inserted := insertLink dest ⟨idx, link.window⟩
      let updated := if (linkAt dst idx).isSome then
        {inserted with linkAlerts := inserted.linkAlerts.filter (·.1 != idx)} else inserted
      (replaceSession state updated, removed)
  change Live pub.1 at liveAfter
  change Live pub.1 ∧ SynchronizedExcept pub.1 dst.group ∧
    SessionTreesRetained st.options pub.1.options ∧
    ∃ dst' ∈ pub.1.sessions, dst'.id = dst.id ∧ dst'.group = dst.group
  unfold pub at liveAfter ⊢
  cases eq : prepareSlot st dst idx with
  | mk state rest =>
    rcases rest with ⟨dest, removed⟩
    rw [eq] at liveAfter pGrp pRet slotSx pMem pId
    dsimp only at liveAfter pGrp pRet slotSx pMem pId ⊢
    let inserted := insertLink dest ⟨idx, link.window⟩
    let updated := if (linkAt dst idx).isSome then
      {inserted with linkAlerts := inserted.linkAlerts.filter (·.1 != idx)} else inserted
    have uId : updated.id = dst.id := by
      unfold updated inserted insertLink
      split <;> exact pId
    have uGrp : updated.group = dst.group := by
      unfold updated inserted insertLink
      split <;> exact pGrp
    refine ⟨liveAfter, synchronizedExcept_replace slotSx uGrp rfl, pRet,
      updated, replaceSession_member pMem (uId.trans pId.symm), uId, uGrp⟩

theorem selectGroupedLink_sync_options {st : State} (before : Live st) (sync : Synchronized st)
    (sid idx : Nat) (force detached : Bool) :
    let after := (selectGroupedLink st sid idx force detached).1
    Live after ∧ Synchronized after ∧ after.options = st.options := by
  have liveAfter := selectGroupedLink_live before sid idx force detached
  unfold selectGroupedLink at liveAfter ⊢
  cases force
  · simp only [Bool.false_eq_true, ite_false] at liveAfter ⊢
    cases detached
    · simp only [Bool.false_eq_true, ite_false] at liveAfter ⊢
      cases chosen : sessionById st sid with
      | none => exact ⟨before, sync, rfl⟩
      | some s =>
        rw [chosen] at liveAfter
        exact ⟨liveAfter, selectSlot_synchronized sync (session_lookup chosen).1 idx,
          selectSlot_options st s idx⟩
    · exact ⟨before, sync, rfl⟩
  · exact ⟨liveAfter, sync, rfl⟩

theorem attachGroupedLink_sync_retains {st : State} {src source dst : Session} {link : Winlink} {idx : Nat}
    (before : Live st) (syncEx : SynchronizedExcept st dst.group)
    (hd : dst ∈ st.sessions) (hs : source ∈ st.sessions) (hl : link ∈ source.links)
    (different : (linkAt dst idx).any (·.window == link.window) = false) (detached : Bool) :
    let after := (attachGroupedLink st src dst link idx detached).1
    Live after ∧ Synchronized after ∧ SessionTreesRetained st.options after.options := by
  unfold attachGroupedLink
  have pub := publishGroupedLink_sync_retains before syncEx hd hs hl different
  cases ready : publishGroupedLink st dst link idx with
  | mk state removed =>
    rw [ready] at pub
    dsimp only at pub ⊢
    obtain ⟨liveP, sxP, retP, dst', hdst', idD', grpD'⟩ := pub
    have hFind : sessionById state dst.id = some dst' := by
      obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨dst', hdst', idD'⟩
      have eqX := registryId_inj Session.id liveP.1.registry.sessionIds (session_lookup hx).1 hdst'
        ((session_lookup hx).2.trans idD'.symm)
      subst x; exact hx
    have syncedLive := syncFrom_live liveP dst.id
    have syncedSync := syncFrom_synchronizes (pin := none) liveP.1 hFind (fun _ h => by cases h) (grpD' ▸ sxP)
    have syncedRet := syncFrom_retains state dst.id none
    cases copy : syncFrom state dst.id with
    | mk after events =>
      rw [copy] at syncedLive syncedSync syncedRet
      dsimp only at syncedLive syncedSync syncedRet ⊢
      let mark := (trackedMark after).map (retargetMark ⟨src.id, link.index⟩ ⟨dst.id, idx⟩)
      have markedLive := installMark_live syncedLive mark
      have markedSync : Synchronized (installMark after mark) := by
        intro a ha b hb named same
        obtain ⟨a0, ha0, _, ga, la⟩ := installMark_groupLinks mark a ha
        obtain ⟨b0, hb0, _, gb, lb⟩ := installMark_groupLinks mark b hb
        exact la.symm.trans ((syncedSync a0 ha0 b0 hb0 (ga.symm ▸ named) (ga.trans (same.trans gb.symm))).trans lb)
      have markedOpt : (installMark after mark).options = after.options :=
        installMark_options after mark
      have sel := selectGroupedLink_sync_options markedLive markedSync dst.id idx
        ((linkAt dst idx).isSome && dst.current == idx) detached
      change Live (match selectGroupedLink (installMark after mark) dst.id idx
          ((linkAt dst idx).isSome && dst.current == idx) detached with
        | (s, e) => (s, removed ++ [Event.linked dst.id ⟨idx, link.window⟩] ++ events ++ e)).1 ∧
        Synchronized (match selectGroupedLink (installMark after mark) dst.id idx
          ((linkAt dst idx).isSome && dst.current == idx) detached with
        | (s, e) => (s, removed ++ [Event.linked dst.id ⟨idx, link.window⟩] ++ events ++ e)).1 ∧
        SessionTreesRetained st.options (match selectGroupedLink (installMark after mark) dst.id idx
          ((linkAt dst idx).isSome && dst.current == idx) detached with
        | (s, e) => (s, removed ++ [Event.linked dst.id ⟨idx, link.window⟩] ++ events ++ e)).1.options
      cases eq : selectGroupedLink (installMark after mark) dst.id idx
          ((linkAt dst idx).isSome && dst.current == idx) detached with
      | mk final notifications =>
        rw [eq] at sel
        dsimp only at sel ⊢
        refine ⟨sel.1, sel.2.1, ?_⟩
        rw [sel.2.2, markedOpt]
        exact retP.trans syncedRet

theorem detachRelocatedLink_sync_retains {st : State} (before : Live st) (sync : Synchronized st)
    (sid : Nat) (l : Winlink) (move : Bool)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (detachRelocatedLink st sid l move dispose)
      (fun a => Live a.1 ∧ Synchronized a.1 ∧ SessionTreesRetained st.options a.1.options)
      DeferredOutside := by
  unfold detachRelocatedLink
  cases move
  · exact ⟨before, sync, .refl _⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases src : sessionById st sid with
    | none => exact ⟨_, _, rfl⟩
    | some s =>
      dsimp only [require, bind, Except.bind]
      cases hit : (linkAt s l.index).filter (·.window == l.window) with
      | none => exact ⟨_, _, rfl⟩
      | some live =>
        have h := (Option.filter_eq_some_iff.mp hit).1
        exact (detachLink_spec before sync (session_lookup src).1 (link_lookup h).1 (by simp) (dispose := dispose) (contract := contract)).mono
          (fun _ r => ⟨r.1, r.2.1, r.2.2.1⟩) (fun _ e => e)

structure GroupLinkSlotSync (st : State) (src dst : Session) (cmd : Parse.Cmd)
    (out : State × Session × Option Nat × Winlink) : Prop extends GroupLinkSlot src out where
  dstId : out.2.1.id = dst.id
  dstGroup : out.2.1.group = dst.group
  options : out.1.options = st.options
  syncEx : SynchronizedExcept out.1 dst.group
  branch : (out.1 = st ∧ Synchronized out.1) ∨
    ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ ∃ i, out.2.2.1 = some i ∧ linkAt out.2.1 i = none)

theorem groupLinkSlot_sync_outcomes {st : State} {src dst : Session} {l : Winlink}
    (target : Find.FindState) (cmd : Parse.Cmd) (before : Live st) (sync : Synchronized st)
    (hsrc : src ∈ st.sessions) (hdst : dst ∈ st.sessions) (hl : l ∈ src.links) :
    Outcomes (groupLinkSlot st src dst l target cmd) (GroupLinkSlotSync st src dst cmd) (OrdinaryFailure st) := by
  have base := groupLinkSlot_outcomes target cmd before hsrc hdst hl
  unfold groupLinkSlot at base ⊢
  split
  · rename_i ab
    simp only [ab, ite_true] at base
    let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    change Outcomes (match shuffleLinks st dst anchor (has cmd 'b') with
      | some (state, shifted, i, key) =>
        pure (state, shifted, some i, if src.id == dst.id then {l with index := key l.index} else l)
      | _ => throw (failure st none)) _ _ at base ⊢
    cases shift : shuffleLinks st dst anchor (has cmd 'b') with
    | none => exact Or.inl ⟨_, _, rfl⟩
    | some chosen =>
      rcases chosen with ⟨state, updated, index, key⟩
      rw [shift] at base
      dsimp only [Outcomes, pure, Except.pure] at base ⊢
      have pres := shuffleLinks_preserves before hdst shift
      have mRes := shuffleLinks_cwd_env before hdst shift
      have sx := shuffleLinks_synchronizedExcept before (sync.except dst.group) hdst shift
      exact ⟨base, mRes.1, mRes.2.1, mRes.2.2.2.2, sx, Or.inr ⟨Bool.or_eq_true_iff.mp ab, index, rfl, pres.2.2.1⟩⟩
  · rename_i noAb
    have noAbF : (has cmd 'a' || has cmd 'b') = false := Bool.eq_false_iff.mpr noAb
    simp only [noAbF, Bool.false_eq_true, ite_false] at base
    exact ⟨base, rfl, rfl, rfl, sync.except dst.group, Or.inl ⟨rfl, sync⟩⟩

theorem groupRelocationPlan_sync (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (source : Find.FindState) (move : Bool) (before : Live st) (sync : Synchronized st)
    (hRes : resolve g st inv (flag cmd 's') .window = .ok source)
    (noShuffleSame : ¬ ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ TargetsSameGroup g st inv cmd))
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (groupRelocationPlan g st inv cmd source move dispose)
      (fun a => Live a.1 ∧ Synchronized a.1 ∧ SessionTreesRetained st.options a.1.options ∧
        ∃ src, source.session.bind (sessionById st) = some src ∧ a.2.1 = src.id)
      (fun e => (Live e.state ∧ Synchronized e.state) ∨ DeferredOutside e) := by
  have ordOk : ∀ e, OrdinaryFailure st e → (Live e.state ∧ Synchronized e.state) ∨ DeferredOutside e := by
    intro e h; exact Or.inl ⟨ordinary_live before h, by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact sync⟩
  unfold groupRelocationPlan
  refine ((resolvedSession_outcomes st source).mono (fun _ h => h) ordOk).bind_eq fun src srcEq hs => ?_
  have srcBind : source.session.bind (sessionById st) = some src := by
    unfold resolvedSession at srcEq
    cases h : source.session.bind (sessionById st) with
    | none => simp [h, require] at srcEq
    | some x => simp [h, require] at srcEq; exact srcEq ▸ rfl
  refine ((resolvedLink_outcomes st src source).mono (fun _ h => h) ordOk).bind fun l hl => ?_
  refine ((resolve_outcomes g st inv (flag cmd 't') .window {windowIndex := true}).mono
    (fun _ h => h) ordOk).bind_eq fun target tgtEq _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) ordOk).bind_eq fun dst dstEq hd => ?_
  have dstBind : target.session.bind (sessionById st) = some dst := by
    unfold resolvedSession at dstEq
    cases h : target.session.bind (sessionById st) with
    | none => simp [h, require] at dstEq
    | some x => simp [h, require] at dstEq; exact dstEq ▸ rfl
  refine ((groupLinkSlot_sync_outcomes target cmd before sync hs hd hl).mono
    (fun _ h => h) ordOk).bind fun ⟨state, dst', idx, link⟩ good => ?_
  dsimp only
  have sgEq : sameGroup src dst' = sameGroup src dst := by
    unfold sameGroup
    rw [good.dstId, good.dstGroup]
  by_cases grouped : sameGroup src dst' = true
  · simp only [grouped, ite_true]
    rcases good.branch with ⟨_, syncS⟩ | ⟨ab, _⟩
    · exact Or.inl ⟨good.live, syncS⟩
    · exact (noShuffleSame ⟨ab, source, src, target, dst, hRes, srcBind, tgtEq, dstBind, sgEq.symm.trans grouped⟩).elim
  · simp only [grouped, Bool.false_eq_true, ite_false]
    cases slot : idx.orElse (fun () => vacancy dst' (baseIndex g state dst') true) with
    | none =>
      rcases good.branch with ⟨_, syncS⟩ | ⟨_, i, hIdx, _⟩
      · exact Or.inl ⟨good.live, syncS⟩
      · dsimp only at hIdx; rw [hIdx] at slot; cases slot
    | some i =>
      dsimp only
      by_cases equal : (linkAt dst' i).any (·.window == link.window) = true
      · simp only [equal, ite_true]
        rcases good.branch with ⟨_, syncS⟩ | ⟨_, j, hIdx, vac⟩
        · exact Or.inl ⟨good.live, syncS⟩
        · dsimp only at hIdx vac; rw [hIdx] at slot; cases slot; simp [vac] at equal
      · simp only [equal, Bool.false_eq_true, ite_false]
        by_cases blocked : ((linkAt dst' i).isSome && !has cmd 'k') = true
        · simp only [blocked, ite_true]
          rcases good.branch with ⟨_, syncS⟩ | ⟨_, j, hIdx, vac⟩
          · exact Or.inl ⟨good.live, syncS⟩
          · dsimp only at hIdx vac; rw [hIdx] at slot; cases slot; simp [vac] at blocked
        · simp only [blocked, Bool.false_eq_true, ite_false]
          obtain ⟨owner, ho, _, hosted⟩ := good.source
          have attached := attachGroupedLink_sync_retains (src := src) good.live (good.dstGroup.symm ▸ good.syncEx)
            good.destination ho hosted (Bool.eq_false_iff.mpr equal) (has cmd 'd')
          cases attachedEq : attachGroupedLink state src dst' link i (has cmd 'd') with
          | mk after events =>
            rw [attachedEq] at attached
            dsimp only at attached ⊢
            have optEq : state.options = st.options := good.options
            have ret1 : SessionTreesRetained st.options after.options := by
              rw [← optEq]
              exact attached.2.2
            refine ((detachRelocatedLink_sync_retains attached.1 attached.2.1 src.id link move (dispose := dispose) (contract := contract)).mono
              (fun _ h => h) (fun _ h => Or.inr h)).bind fun ⟨final, _⟩ fin => ?_
            exact ⟨fin.1, fin.2.1, ret1.trans fin.2.2, src, srcBind, rfl⟩

theorem renumberLocalIf_off {g : Given} {st after : State} {sid : Nat}
    (before : Live after) (ret : SessionTreesRetained st.options after.options)
    (zero : optionNumber g st (.session sid) "renumber-windows" = 0) :
    renumberLocalIf g after sid = after := by
  unfold renumberLocalIf
  cases found : sessionById after sid with
  | none => rfl
  | some s =>
    have sId : s.id = sid := (session_lookup found).2
    have hOpt := optionNumber_retained (g := g) "renumber-windows" ret before.1.options (session_lookup found).1
    rw [sId] at hOpt
    simp [hOpt, zero]

theorem moveGroupedRenumber_spec (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st)
    (distinct : DistinctSessionWindows st) (renumbering : has cmd 'r' = true) :
    let step := relocateGroupedWindow g st inv cmd true
    WellFormed step.state ∧ GroupsOK step.state ∧
      (step.status = .ok →
        ∃ source target dst,
          resolve g st inv (flag cmd 's') .window = .ok source ∧
          resolve g st inv (flag cmd 't') .session { quiet := true } = .ok target ∧
          target.session.bind (sessionById st) = some dst ∧
          roster step.state = roster st ∧
          SynchronizedExcept step.state dst.group ∧
          (∀ q, sessionLinks step.state q =
            if q = dst.id then
              some (if dst.links.length > maxIndex - baseIndex g st dst + 1 then dst.links
                else newLinkIndices dst.links (baseIndex g st dst))
            else sessionLinks st q) ∧
          (¬ TargetHasPeer g st inv cmd → Synchronized step.state)) ∧
      (step.status ≠ .ok → step.state = st ∧ Synchronized step.state) ∧
      (¬ TargetHasPeer g st inv cmd → Synchronized step.state) := by
  let before := live_nil wf groups
  let P (step : Step) : Prop :=
    Live step.state ∧
    (step.status = .ok →
      ∃ source target dst,
        resolve g st inv (flag cmd 's') .window = .ok source ∧
        resolve g st inv (flag cmd 't') .session { quiet := true } = .ok target ∧
        target.session.bind (sessionById st) = some dst ∧
        roster step.state = roster st ∧
        SynchronizedExcept step.state dst.group ∧
        (∀ q, sessionLinks step.state q =
          if q = dst.id then
            some (if dst.links.length > maxIndex - baseIndex g st dst + 1 then dst.links
              else newLinkIndices dst.links (baseIndex g st dst))
          else sessionLinks st q) ∧
        (¬ TargetHasPeer g st inv cmd → Synchronized step.state)) ∧
    (step.status ≠ .ok → step.state = st ∧ Synchronized step.state)
  have ofFail : ∀ e, OrdinaryFailure st e → P (atomicOutside st e) := by
    intro e oe
    rcases oe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨before, by simp [atomicOutside, Sessions.failure], fun _ => ⟨rfl, sync⟩⟩
    · exact ⟨before, by simp [atomicOutside, outside], fun _ => ⟨rfl, sync⟩⟩
  have fin : ∀ x : CommandM Step, Outcomes x P (fun e => P (atomicOutside st e)) →
      P (atomicOutside st (finish x)) := by
    intro x hx
    cases x with
    | error e => exact hx
    | ok step =>
      change P step at hx
      cases hs : step.status with
      | ok => simpa [finish, atomicOutside, hs] using hx
      | error => simpa [finish, atomicOutside, hs] using hx
      | outside _ =>
        simp only [finish, atomicOutside, hs]
        exact ⟨before, by simp, fun _ => ⟨rfl, sync⟩⟩
  have inner : P (atomicOutside st (finish (do
      let source ← resolve g st inv (flag cmd 's') .window
      if true && has cmd 'r' then
        let target ← resolve g st inv (flag cmd 't') .session { quiet := true }
        let dst ← resolvedSession st target
        return ok (renumberOne g st dst)
      let (st, sid, events) ← groupRelocationPlan g st inv cmd source true
      let st := if has cmd 's' then st else renumberLocalIf g st sid
      return groupStep st events groupEventName))) := by
    apply fin
    refine ((resolve_outcomes ..).mono (fun _ h => h) ofFail).bind_eq fun source srcEq _ => ?_
    simp only [renumbering, Bool.true_and, ite_true]
    refine ((resolve_outcomes g st inv (flag cmd 't') .session { quiet := true }).mono
      (fun _ h => h) ofFail).bind_eq fun target tgtEq _ => ?_
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) ofFail).bind_eq
      fun dst dstEq member => ?_
    have dstBind : target.session.bind (sessionById st) = some dst := by
      unfold resolvedSession at dstEq
      cases h : target.session.bind (sessionById st) with
      | none => simp [h, require] at dstEq
      | some x => simp [h, require] at dstEq; exact dstEq ▸ rfl
    have safeHist : (WindowHistory dst).Nodup := windowHistory_nodup (wf.sessionsValid dst member).lastWindows.1 (distinct dst member)
    have liveR := renumberOne_open before member safeHist (g := g)
    have rosR := renumberOne_roster g wf.toRegistryWF member
    have sxR := renumberOne_synchronizedExcept g wf.toRegistryWF member (sync.except dst.group)
    have linksR := renumberOne_links_spec g wf.toRegistryWF.sessionIds member
    have syncSolo : ¬ TargetHasPeer g st inv cmd → Synchronized (renumberOne g st dst) := by
      intro noPeer
      apply renumberOne_synchronized_of_no_peer g wf.toRegistryWF member sync
      intro p hp pNe
      cases hdg : dst.group with
      | none => exact Or.inl rfl
      | some gn =>
        apply Or.inr
        intro sameG
        exact noPeer ⟨target, dst, tgtEq, dstBind, p, hp, pNe, by simp [hdg], sameG.trans hdg.symm⟩
    exact ⟨liveR, fun _ => ⟨source, target, dst, srcEq, tgtEq, dstBind, rosR, sxR, linksR, syncSolo⟩,
      by simp [ok]⟩
  obtain ⟨liveI, okI, neOkI⟩ := inner
  let baseStep := atomicOutside st (finish (do
    let source ← resolve g st inv (flag cmd 's') .window
    if true && has cmd 'r' then
      let target ← resolve g st inv (flag cmd 't') .session { quiet := true }
      let dst ← resolvedSession st target
      return ok (renumberOne g st dst)
    let (st, sid, events) ← groupRelocationPlan g st inv cmd source true
    let st := if has cmd 's' then st else renumberLocalIf g st sid
    return groupStep st events groupEventName))
  have liveRec := recalculateSizes_live (g := g) (step := baseStep) liveI
  have sessRec : (recalculateSizes g baseStep).state.sessions = baseStep.state.sessions :=
    recalculateSizes_sessions g baseStep
  have statusRec : (recalculateSizes g baseStep).status = baseStep.status := by
    have loop (ids : List Nat) (s : Step) : (ids.foldl (recalculateWindow g) s).status = s.status := by
      induction ids generalizing s with
      | nil => rfl
      | cons i rest ih =>
        rw [List.foldl_cons, ih]
        unfold recalculateWindow
        split
        · rfl
        · split
          · rfl
          · dsimp only; split <;> rfl
    unfold recalculateSizes
    split
    · exact loop _ _
    · rfl
  have okFull : (recalculateSizes g baseStep).status = .ok →
      ∃ source target dst,
        resolve g st inv (flag cmd 's') .window = .ok source ∧
        resolve g st inv (flag cmd 't') .session { quiet := true } = .ok target ∧
        target.session.bind (sessionById st) = some dst ∧
        roster (recalculateSizes g baseStep).state = roster st ∧
        SynchronizedExcept (recalculateSizes g baseStep).state dst.group ∧
        (∀ q, sessionLinks (recalculateSizes g baseStep).state q =
          if q = dst.id then
            some (if dst.links.length > maxIndex - baseIndex g st dst + 1 then dst.links
              else newLinkIndices dst.links (baseIndex g st dst))
          else sessionLinks st q) ∧
        (¬ TargetHasPeer g st inv cmd → Synchronized (recalculateSizes g baseStep).state) := by
    intro hOk
    obtain ⟨source, target, dst, srcEq, tgtEq, dstBind, rosR, sxR, linksR, syncSolo⟩ := okI (statusRec ▸ hOk)
    refine ⟨source, target, dst, srcEq, tgtEq, dstBind, ?_, ?_, ?_, ?_⟩
    · unfold roster; rw [sessRec]; exact rosR
    · intro a ha b hb named same neG
      rw [sessRec] at ha hb
      exact sxR a ha b hb named same neG
    · intro q
      unfold sessionLinks sessionById
      rw [sessRec]
      exact linksR q
    · intro noPeer
      exact recalculateSizes_synchronized (syncSolo noPeer)
  have neOkFull : (recalculateSizes g baseStep).status ≠ .ok →
      (recalculateSizes g baseStep).state = st ∧ Synchronized (recalculateSizes g baseStep).state := by
    intro hNe
    have hNeB : baseStep.status ≠ .ok := fun eq => hNe (statusRec.trans eq)
    have hEq : recalculateSizes g baseStep = baseStep := by
      unfold recalculateSizes
      have f : (baseStep.status == .ok) = false := beq_false_of_ne hNeB
      simp [f]
    rw [hEq]
    exact neOkI hNeB
  refine ⟨liveRec.1.close, liveRec.2, okFull, neOkFull, ?_⟩
  intro noPeer
  by_cases hOk : (recalculateSizes g baseStep).status = .ok
  · obtain ⟨_, _, _, _, _, _, _, _, _, hSync⟩ := okFull hOk
    exact hSync noPeer
  · exact (neOkFull hOk).2

set_option maxHeartbeats 2000000 in
theorem relocateGroupedWindow_preserves (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (move : Bool)
    (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    (WellFormed (relocateGroupedWindow g st inv cmd move (dispose := dispose)).state ∧
      GroupsOK (relocateGroupedWindow g st inv cmd move (dispose := dispose)).state ∧
      Synchronized (relocateGroupedWindow g st inv cmd move (dispose := dispose)).state) ∨
      RelocationInputException g st inv cmd move := by
  by_cases exc : RelocationInputException g st inv cmd move
  · exact Or.inr exc
  · apply Or.inl
    by_cases ren : (move && has cmd 'r') = true
    · have parts := Bool.and_eq_true_iff.mp ren
      obtain ⟨rfl, hr⟩ := parts
      have notOr : ¬ (¬ DistinctSessionWindows st ∨ TargetHasPeer g st inv cmd) := by
        simpa [RelocationInputException, hr] using exc
      have dist : DistinctSessionWindows st :=
        Classical.byContradiction fun h => notOr (Or.inl h)
      have noPeer : ¬ TargetHasPeer g st inv cmd := fun h => notOr (Or.inr h)
      have same : relocateGroupedWindow g st inv cmd true (dispose := dispose) =
          relocateGroupedWindow g st inv cmd true := by
        simp only [relocateGroupedWindow, hr, Bool.and_true, ite_true]
      rw [same]
      have spec := moveGroupedRenumber_spec g st inv cmd wf groups sync dist hr
      exact ⟨spec.1, spec.2.1, spec.2.2.2.2 noPeer⟩
    · have renF : (move && has cmd 'r') = false := Bool.eq_false_iff.mpr ren
      have notOr : ¬ (((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ TargetsSameGroup g st inv cmd) ∨
          (has cmd 's' = false ∧ SrcRenumberOn g st inv cmd)) := by
        simpa [RelocationInputException, renF] using exc
      have noSh : ¬ ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ TargetsSameGroup g st inv cmd) :=
        fun h => notOr (Or.inl h)
      have noSrc : ¬ (has cmd 's' = false ∧ SrcRenumberOn g st inv cmd) :=
        fun h => notOr (Or.inr h)
      let before := live_nil wf groups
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
      have ofFail : ∀ e, OrdinaryFailure st e →
          Live (atomicOutside st e).state ∧ Synchronized (atomicOutside st e).state := by
        intro e oe
        rcases oe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨before, sync⟩
      have result : Live (relocateGroupedWindow g st inv cmd move (dispose := dispose)).state ∧
          Synchronized (relocateGroupedWindow g st inv cmd move (dispose := dispose)).state := by
        unfold relocateGroupedWindow
        have inner : Live (atomicOutside st (finish (do
            let source ← resolve g st inv (flag cmd 's') .window
            if move && has cmd 'r' then
              let target ← resolve g st inv (flag cmd 't') .session { quiet := true }
              let dst ← resolvedSession st target
              return ok (renumberOne g st dst)
            let (st, sid, events) ← groupRelocationPlan g st inv cmd source move dispose
            let st := if has cmd 's' then st else renumberLocalIf g st sid
            return groupStep st events groupEventName))).state ∧
          Synchronized (atomicOutside st (finish (do
            let source ← resolve g st inv (flag cmd 's') .window
            if move && has cmd 'r' then
              let target ← resolve g st inv (flag cmd 't') .session { quiet := true }
              let dst ← resolvedSession st target
              return ok (renumberOne g st dst)
            let (st, sid, events) ← groupRelocationPlan g st inv cmd source move dispose
            let st := if has cmd 's' then st else renumberLocalIf g st sid
            return groupStep st events groupEventName))).state := by
          apply fin
          refine ((resolve_outcomes ..).mono (fun _ h => h) ofFail).bind_eq fun source srcEq _ => ?_
          simp only [renF, Bool.false_eq_true, ite_false]
          refine ((groupRelocationPlan_sync g st inv cmd source move before sync srcEq noSh (dispose := dispose) (contract := contract)).mono
            (fun _ h => h) (fun e h => by
              rcases h with ⟨liveE, syncE⟩ | ⟨_, _, rfl⟩
              · cases hs : e.status with
                | ok => simp only [atomicOutside, hs]; exact ⟨liveE, syncE⟩
                | error => simp only [atomicOutside, hs]; exact ⟨liveE, syncE⟩
                | outside _ => simp only [atomicOutside, hs]; exact ⟨before, sync⟩
              · exact ⟨before, sync⟩)).bind fun ⟨after, sid, events⟩ hPlan => ?_
          obtain ⟨liveA, syncA, retA, src, srcBind, sidEq⟩ := hPlan
          cases hs : has cmd 's' with
          | true =>
            simp only [ite_true]
            exact ⟨liveA, syncA⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have zeroOpt : optionNumber g st (.session src.id) "renumber-windows" = 0 :=
              Classical.byContradiction fun nz => noSrc ⟨hs, source, src, srcEq, srcBind, nz⟩
            dsimp only at sidEq
            have noRen : renumberLocalIf g after sid = after :=
              renumberLocalIf_off liveA retA (sidEq.symm ▸ zeroOpt)
            change Live (renumberLocalIf g after sid) ∧ Synchronized (renumberLocalIf g after sid)
            rw [noRen]
            exact ⟨liveA, syncA⟩
        exact ⟨recalculateSizes_live inner.1, recalculateSizes_synchronized inner.2⟩
      exact ⟨result.1.1.close, result.1.2, result.2⟩

theorem implicitRelocationCollision_of_not_srcRenumberOn (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (move : Bool) (wf : WellFormed st)
    (noSrc : has cmd 's' = false → ¬ SrcRenumberOn g st inv cmd) :
    implicitRelocationCollision g st inv cmd move = false := by
  unfold implicitRelocationCollision
  by_cases skip : (has cmd 's' || (move && has cmd 'r')) = true
  · simp [skip, pure, Except.pure, Except.toOption]
  · simp only [skip]
    have noS : has cmd 's' = false := by
      cases hs : has cmd 's' <;> simp [hs] at skip ⊢
    cases hRes : resolve g st inv (flag cmd 's') .window with
    | error e => simp [bind, Except.bind, Except.toOption]
    | ok source =>
      simp only [bind, Except.bind]
      cases hSrc : resolvedSession st source with
      | error e => simp [Except.toOption]
      | ok src =>
        have mSrc := resolvedSession_outcomes st source
        rw [hSrc] at mSrc
        have srcBind : source.session.bind (sessionById st) = some src := by
          unfold resolvedSession at hSrc
          cases h : source.session.bind (sessionById st) with
          | none => simp [h, require] at hSrc
          | some x => simp [h, require] at hSrc; exact hSrc ▸ rfl
        have zeroOpt : optionNumber g st (.session src.id) "renumber-windows" = 0 :=
          Classical.byContradiction fun nz => noSrc noS ⟨source, src, hRes, srcBind, nz⟩
        simp only
        cases hLink : resolvedLink st src source with
        | error e => simp [Except.toOption]
        | ok l =>
          have mLink := resolvedLink_outcomes st src source
          rw [hLink] at mLink
          simp only
          cases hTgt : resolve g st inv (flag cmd 't') .window { windowIndex := true } with
          | error e => simp [Except.toOption]
          | ok target =>
            simp only
            cases hDst : resolvedSession st target with
            | error e => simp [Except.toOption]
            | ok dst =>
              simp only
              have member := resolvedSession_outcomes st target
              rw [hDst] at member
              have valid := relocationBody_outcomes g cmd move target wf mSrc member mLink
              have retained := relocationBody_retains g st cmd move src dst l target wf member
              cases result : relocationBody g st cmd move src dst l target with
              | error e => simp [Except.toOption]
              | ok out =>
                rcases out with ⟨state, events⟩
                simp only [pure, Except.pure, Except.toOption]
                rw [result] at retained valid
                unfold renumberIfCollision
                cases found : sessionById state src.id with
                | none => rfl
                | some s' =>
                  have s'Id : s'.id = src.id := (session_lookup found).2
                  have hOpt := optionNumber_retained (g := g) "renumber-windows" retained
                    (show WellFormed state from valid).optionsMatch (session_lookup found).1
                  rw [s'Id] at hOpt
                  simp [hOpt, zeroOpt]

end Tmuxspec.Server.Groups
