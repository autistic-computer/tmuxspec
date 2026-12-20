import Tmuxspec.Server.GroupsSelectionThm
import Tmuxspec.Server.GroupsEnvThm
import Tmuxspec.Server.SessionsWfNewSession

namespace Tmuxspec.Server.Groups

open Sessions
open Parse (bytes)

theorem prefixedName_spec (st : State) (stem : Bytes) :
    st.nextSession ≤ (prefixedName st stem).1 ∧
      sessionByName st (prefixedName st stem).2 = none := by
  let offsets := List.range (st.sessions.length + 1)
  let format := fun id => stem ++ [45] ++ numbered id
  let available := fun delta => (sessionByName st (format (st.nextSession + delta))).isNone
  let pool := offsets.map fun delta => format (st.nextSession + delta)
  have found : ∃ delta, offsets.find? available = some delta := by
    cases h : offsets.find? available with
    | some delta => exact ⟨delta, rfl⟩
    | none =>
      exfalso
      have distinct : pool.Nodup := nodup_map_injective List.nodup_range _ (fun a b eq => by
        have digits : numbered (st.nextSession + a) = numbered (st.nextSession + b) :=
          List.append_cancel_left eq
        have equal := numbered_inj digits
        omega)
      have contained : pool ⊆ st.sessions.map Session.name := by
        intro name hm
        obtain ⟨delta, hd, rfl⟩ := List.mem_map.mp hm
        have missing := List.find?_eq_none.mp h delta hd
        cases choice : sessionByName st (format (st.nextSession + delta)) with
        | none => simp [available, choice] at missing
        | some s =>
          obtain ⟨present, key⟩ := find_some_key (key := Session.name) choice
          exact List.mem_map.mpr ⟨s, present, key⟩
      have length := distinct.length_le_of_subset contained
      simp [pool, offsets] at length
      omega
  obtain ⟨delta, found⟩ := found
  have absent : sessionByName st (format (st.nextSession + delta)) = none := by
    simpa [available] using List.find?_some (p := available) found
  change st.nextSession ≤ st.nextSession + (offsets.find? available).getD st.sessions.length ∧
    sessionByName st (format (st.nextSession + (offsets.find? available).getD st.sessions.length)) = none
  simp [found, absent]

theorem appendMemberId_live {st : State} (h : Live st) (member : Nat) (name : Bytes) :
    Live (appendMemberId st member name).1 := by
  unfold appendMemberId
  cases hit : sessionById st member with
  | none => exact h
  | some s =>
    have result := appendMember_preserves h.1.close h.2 (session_lookup hit).1 name
    exact live_nil result.1 result.2

theorem selectSlot_live {st : State} {s : Session} (h : Live st) (mem : s ∈ st.sessions)
    (index : Nat) : Live (selectSlot st s index).1 :=
  ⟨selectSlot_open h.1 mem index, h.2.of_roster_subset (fun {_} member => by
    rwa [roster_selectSlot h.1.registry mem index] at member)⟩

theorem chooseFirst_live {st : State} (h : Live st) (sid : Nat) :
    Live (((sessionById st sid).bind fun s =>
      s.links.head?.map fun l => selectSlot st s l.index).getD (st, [])).1 := by
  cases found : sessionById st sid with
  | none => exact h
  | some s =>
    simp only [Option.bind_some]
    cases s.links.head? with
    | none => exact h
    | some l => exact selectSlot_live h (session_lookup found).1 l.index

theorem joinSessionGroup_live {st : State} (h : Live st) (sid : Nat) (info : GroupTarget) :
    Live (joinSessionGroup st sid info).1 := by
  let start := info.initialMember.elim (st, []) fun member => appendMemberId st member info.name
  have first : Live start.1 := by
    cases chose : info.initialMember with
    | none => simpa [start, chose] using h
    | some m => simpa [start, chose] using appendMemberId_live h m info.name
  let next := appendMemberId start.1 sid info.name
  have second : Live next.1 := appendMemberId_live first sid info.name
  let copy := syncTo next.1 sid
  have synced : Live copy.1 :=
    let result := syncTo_preserves second.1.close second.2 sid
    live_nil result.1 result.2
  unfold joinSessionGroup
  change Live
    (((sessionById copy.1 sid).bind fun s =>
      s.links.head?.map fun l => selectSlot copy.1 s l.index).getD (copy.1, [])).1
  exact chooseFirst_live synced sid

def groupNextRank (st : State) (name : Bytes) : Nat :=
  (members st name).foldl (fun n s => max n (s.groupPosition + 1)) 0

theorem appendMemberId_session_props {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (mid : Nat) (gname : Bytes) (q : Nat) :
    sessionById (appendMemberId st mid gname).1 q =
      (sessionById st q).map fun a =>
        if a.id == mid && a.group.isNone then
          { a with group := some gname, groupPosition := groupNextRank st gname }
        else a := by
  unfold appendMemberId
  cases hit : sessionById st mid with
  | none =>
    dsimp only [Option.elim]
    cases hq : sessionById st q with
    | none => rfl
    | some a =>
      have neq : a.id ≠ mid := fun e => by
        have noneM := find_none_key (key := Session.id) hit a (session_lookup hq).1
        exact noneM e
      simp [neq]
  | some s =>
    dsimp only [Option.elim]
    have smem := (session_lookup hit).1
    have sid := (session_lookup hit).2
    unfold appendMember
    by_cases grp : s.group.isSome = true
    · simp only [grp, ite_true]
      cases hq : sessionById st q with
      | none => rfl
      | some a =>
        by_cases eq : a.id = mid
        · have aEq := registryId_inj Session.id ids (session_lookup hq).1 smem (eq.trans sid.symm)
          subst a
          cases hsg : s.group with
          | none => simp [hsg] at grp
          | some gn => simp [hsg]
        · simp [eq]
    · simp only [grp, Bool.false_eq_true, ite_false]
      have sNone : s.group = none := by cases hsg : s.group <;> simp [hsg] at grp ⊢
      let upd := { s with group := some gname, groupPosition := groupNextRank st gname }
      change (st.sessions.map fun a => if a.id == upd.id then upd else a).find? (·.id == q) = _
      rw [List.find?_map]
      have fkey : (fun a => a.id == q) ∘ (fun a => if a.id == upd.id then upd else a) = fun a => a.id == q := by
        funext a; dsimp only [Function.comp]
        by_cases e : a.id = s.id <;> simp [e, upd]
      rw [fkey]
      unfold sessionById
      cases hq : st.sessions.find? (·.id == q) with
      | none => rfl
      | some a =>
        have amem := (find_some_key (key := Session.id) hq).1
        by_cases eq : a.id = mid
        · have aEq := registryId_inj Session.id ids amem smem (eq.trans sid.symm)
          subst a
          simp [upd, sid, sNone]
        · have neS : a.id ≠ s.id := fun e => eq (e.trans sid)
          simp [upd, eq, neS]

theorem syncOne_metadata {st : State} (ids : (st.sessions.map Session.id).Nodup)
    (src dst q : Nat) (pin : Option Nat) :
    ∀ a, sessionById (syncOne st src dst pin).1 q = some a →
      ∃ a0, sessionById st q = some a0 ∧
        a.id = a0.id ∧ a.name = a0.name ∧ a.group = a0.group ∧ a.groupPosition = a0.groupPosition ∧
        a.cwd = a0.cwd ∧ a.environment = a0.environment := by
  intro a ha
  unfold syncOne at ha
  by_cases same : (src == dst) = true
  · simp only [same, ite_true] at ha
    exact ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [same, Bool.false_eq_true, ite_false] at ha
    cases hs : sessionById st src with
    | none => rw [hs] at ha; exact ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some source =>
      cases hr : sessionById st dst with
      | none => rw [hs, hr] at ha; exact ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some recipient =>
        rw [hs, hr] at ha
        by_cases empty : source.links.isEmpty = true
        · simp only [empty, ite_true] at ha
          exact ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [empty, Bool.false_eq_true, ite_false] at ha
          let prepared := (chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)
          have prepMeta : ∀ b, sessionById prepared.1 q = some b →
              ∃ a0, sessionById st q = some a0 ∧
                b.id = a0.id ∧ b.name = a0.name ∧ b.group = a0.group ∧ b.groupPosition = a0.groupPosition ∧
                b.cwd = a0.cwd ∧ b.environment = a0.environment := by
            intro b hb
            unfold prepared at hb
            cases hChoice : chooseOldCurrent source recipient with
            | none => rw [hChoice] at hb; exact ⟨b, hb, rfl, rfl, rfl, rfl, rfl, rfl⟩
            | some idx =>
              rw [hChoice] at hb
              dsimp only [Option.elim, selectSlot] at hb
              cases hLink : linkAt recipient idx with
              | none => rw [hLink] at hb; exact ⟨b, hb, rfl, rfl, rfl, rfl, rfl, rfl⟩
              | some l =>
                rw [hLink] at hb
                by_cases cur : (idx == recipient.current) = true
                · simp only [cur, ite_true] at hb; exact ⟨b, hb, rfl, rfl, rfl, rfl, rfl, rfl⟩
                · simp only [cur, Bool.false_eq_true, ite_false] at hb
                  have hClear : sessionById (clearAlertsOn (select st recipient idx).1 l.window) q =
                      (sessionById (select st recipient idx).1 q).map (fun x =>
                        { x with linkAlerts := x.linkAlerts.filter (fun pair => !(linkAt x pair.1).any (fun (link : Winlink) => link.window == l.window)) }) := by
                    unfold sessionById clearAlertsOn
                    rw [List.find?_map]; rfl
                  rw [hClear] at hb
                  obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
                  rw [select_sessionById ids (session_lookup hr).1 idx q] at hb1
                  by_cases eqR : q = recipient.id
                  · simp only [eqR, ite_true, Option.some.injEq] at hb1
                    subst b1
                    refine ⟨recipient, eqR ▸ (session_lookup hr).2 ▸ hr, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                      (unfold select selectIndex; simp [cur])
                  · simp only [eqR, ite_false] at hb1
                    exact ⟨b1, hb1, rfl, rfl, rfl, rfl, rfl, rfl⟩
          cases h1 : sessionById prepared.1 src with
          | none =>
            rw [h1] at ha; exact prepMeta a ha
          | some source' =>
            cases h2 : sessionById prepared.1 dst with
            | none =>
              rw [h1, h2] at ha; exact prepMeta a ha
            | some recipient' =>
              rw [h1, h2] at ha
              dsimp only at ha
              unfold rebuildPeer at ha
              cases hHead : source'.links.head? with
              | none => rw [hHead] at ha; dsimp only at ha; exact prepMeta a ha
              | some first =>
                rw [hHead] at ha
                dsimp only at ha
                have hReb : sessionById (drainLinks (bindReplica prepared.1 source' recipient' first) recipient'.id source'.links pin (sessionLinkOrder recipient')).1 q =
                    (sessionById prepared.1 q).map (fun x =>
                      { (if x.id == recipient'.id then rebuildSession source' recipient' first else x) with
                        dormantMark := (if x.id == recipient'.id then rebuildSession source' recipient' first else x).dormantMark.filter (·.1.session != recipient'.id) }) := by
                  unfold sessionById
                  rw [drainLinks_sessions]
                  change ((prepared.1.sessions.map (fun x => if x.id == recipient'.id then rebuildSession source' recipient' first else x)).map
                    (fun x => { x with dormantMark := x.dormantMark.filter (·.1.session != recipient'.id) })).find? (·.id == q) = _
                  rw [List.map_map, List.find?_map]
                  have fkey : (fun x => x.id == q) ∘ ((fun x => { x with dormantMark := x.dormantMark.filter (·.1.session != recipient'.id) }) ∘
                      fun x => if x.id == recipient'.id then rebuildSession source' recipient' first else x) = fun x => x.id == q := by
                    funext x; dsimp only [Function.comp]
                    by_cases e : x.id = recipient'.id <;> simp [e, rebuildSession]
                  rw [fkey]; rfl
                rw [hReb] at ha
                obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
                obtain ⟨a0, ha0, id0, n0, g0, p0, c0, e0⟩ := prepMeta b hb
                by_cases e : b.id = recipient'.id
                · have bEq : b = recipient' := by
                    have hPrepIds : (prepared.1.sessions.map Session.id).Nodup := by
                      unfold prepared
                      cases chooseOldCurrent source recipient with
                      | none => dsimp only [Option.elim]; exact ids
                      | some idx =>
                        dsimp only [Option.elim]
                        unfold selectSlot
                        cases linkAt recipient idx with
                        | none => exact ids
                        | some l =>
                          by_cases cur : (idx == recipient.current) = true
                          · simp [cur, ids]
                          · simp only [cur, Bool.false_eq_true, ite_false]
                            have mEq : (clearAlertsOn (select st recipient idx).1 l.window).sessions.map Session.id =
                                st.sessions.map Session.id := by
                              unfold clearAlertsOn select
                              simp only [cur, Bool.false_eq_true, ite_false, tick, replaceSession]
                              rw [List.map_map, List.map_map]
                              apply List.map_congr_left
                              intro x _; dsimp only [Function.comp]
                              have sidR : (selectIndex recipient idx (some (st.nextWindow, st.clock + 1))).id = recipient.id := by
                                unfold selectIndex; split <;> rfl
                              by_cases ex : x.id = recipient.id <;> simp [sidR, ex]
                            rw [mEq]; exact ids
                    exact registryId_inj Session.id hPrepIds (session_lookup hb).1 (session_lookup h2).1 e
                  subst b
                  exact ⟨a0, ha0, by simpa [rebuildSession] using id0, by simpa [rebuildSession] using n0,
                    by simpa [rebuildSession] using g0, by simpa [rebuildSession] using p0,
                    by simpa [rebuildSession] using c0, by simpa [rebuildSession] using e0⟩
                · exact ⟨a0, ha0, by simpa [e] using id0, by simpa [e] using n0,
                    by simpa [e] using g0, by simpa [e] using p0,
                    by simpa [e] using c0, by simpa [e] using e0⟩

theorem syncTo_metadata {st : State} (ids : (st.sessions.map Session.id).Nodup) (sid q : Nat) :
    ∀ a, sessionById (syncTo st sid).1 q = some a →
      ∃ a0, sessionById st q = some a0 ∧
        a.id = a0.id ∧ a.name = a0.name ∧ a.group = a0.group ∧ a.groupPosition = a0.groupPosition ∧
        a.cwd = a0.cwd ∧ a.environment = a0.environment := by
  intro a ha
  unfold syncTo at ha
  cases hs : sessionById st sid with
  | none => rw [hs] at ha; exact ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some s =>
    rw [hs] at ha
    dsimp only at ha
    cases hp : (peers st s).find? (·.id != sid) with
    | none => rw [hp] at ha; exact ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some cand =>
      rw [hp] at ha
      exact syncOne_metadata ids cand.id sid q none a ha

theorem chooseFirst_metadata {st : State} (ids : (st.sessions.map Session.id).Nodup) (sid q : Nat) :
    ∀ a, sessionById (((sessionById st sid).bind fun s =>
      s.links.head?.map fun l => selectSlot st s l.index).getD (st, [])).1 q = some a →
      ∃ a0, sessionById st q = some a0 ∧
        a.id = a0.id ∧ a.name = a0.name ∧ a.group = a0.group ∧ a.groupPosition = a0.groupPosition ∧
        a.links = a0.links ∧ a.cwd = a0.cwd ∧ a.environment = a0.environment := by
  intro a ha
  cases hs : sessionById st sid with
  | none =>
    rw [hs] at ha
    dsimp only [Option.bind, Option.getD] at ha
    exact ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some s =>
    rw [hs] at ha
    dsimp only [Option.bind] at ha
    cases hh : s.links.head? with
    | none =>
      rw [hh] at ha
      dsimp only [Option.map, Option.getD] at ha
      exact ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some l =>
      rw [hh] at ha
      dsimp only [Option.map, Option.getD] at ha
      unfold selectSlot at ha
      cases hl : linkAt s l.index with
      | none => rw [hl] at ha; exact ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some lk =>
        rw [hl] at ha
        by_cases cur : (l.index == s.current) = true
        · simp only [cur, ite_true] at ha; exact ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [cur, Bool.false_eq_true, ite_false] at ha
          have hClear : sessionById (clearAlertsOn (select st s l.index).1 lk.window) q =
              (sessionById (select st s l.index).1 q).map (fun x =>
                { x with linkAlerts := x.linkAlerts.filter (fun pair => !(linkAt x pair.1).any (fun (link : Winlink) => link.window == lk.window)) }) := by
            unfold sessionById clearAlertsOn; rw [List.find?_map]; rfl
          rw [hClear] at ha
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
          rw [select_sessionById ids (session_lookup hs).1 l.index q] at hb
          by_cases eqS : q = s.id
          · simp only [eqS, ite_true, Option.some.injEq] at hb
            subst b
            refine ⟨s, eqS ▸ (session_lookup hs).2 ▸ hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (unfold select selectIndex; simp [cur])
          · simp only [eqS, ite_false] at hb
            exact ⟨b, hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem chooseFirst_synchronized {st : State} (sync : Synchronized st) (sid : Nat) :
    Synchronized (((sessionById st sid).bind fun s =>
      s.links.head?.map fun l => selectSlot st s l.index).getD (st, [])).1 := by
  cases hs : sessionById st sid with
  | none => exact sync
  | some s =>
    simp only [Option.bind_some]
    cases hh : s.links.head? with
    | none => exact sync
    | some l =>
      simp only [Option.map_some, Option.getD_some]
      exact selectSlot_synchronized sync (session_lookup hs).1 l.index

theorem nodup_of_map_nodup {α β : Type} (f : α → β) {xs : List α} (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩

theorem joinSessionGroup_spec {st : State} {sid : Nat} {sNew : Session} {info : GroupTarget}
    (h : Live st) (hNew : sessionById st sid = some sNew) (ungrp : sNew.group = none)
    (otherSync : ∀ a ∈ st.sessions, ∀ b ∈ st.sessions, a.id ≠ sid → b.id ≠ sid →
      a.group.isSome = true → a.group = b.group → a.links = b.links)
    (initProp : ∀ mid, info.initialMember = some mid →
      ∃ init, sessionById st mid = some init ∧ init.id ≠ sid ∧ init.group = none) :
    let after := (joinSessionGroup st sid info).1
    Live after ∧
      (∃ s' ∈ after.sessions, sessionById after sid = some s' ∧
        s'.id = sid ∧ s'.name = sNew.name ∧ s'.group = some info.name ∧
        s'.cwd = sNew.cwd ∧ s'.environment = sNew.environment ∧
        s' ∈ members after info.name ∧
        ((∀ mid, info.initialMember = some mid → False) → members st info.name = [] →
          s'.links = sNew.links ∧ members after info.name = [s'])) ∧
      (∀ mid, info.initialMember = some mid →
        ∃ init' ∈ after.sessions, init'.id = mid ∧ init'.group = some info.name ∧
          init' ∈ members after info.name) ∧
      ((∀ mid, info.initialMember = some mid → members st info.name = []) → Synchronized after) := by
  have liveAfter := joinSessionGroup_live h sid info
  let s1 := info.initialMember.elim (st, []) fun member => appendMemberId st member info.name
  have live1 : Live s1.1 := by
    unfold s1
    cases hm : info.initialMember with
    | none => exact h
    | some m => exact appendMemberId_live h m info.name
  let s2 := appendMemberId s1.1 sid info.name
  have live2 : Live s2.1 := appendMemberId_live live1 sid info.name
  let s3 := syncTo s2.1 sid
  have live3 : Live s3.1 :=
    let result := syncTo_preserves live2.1.close live2.2 sid
    live_nil result.1 result.2
  have s1ById (q : Nat) :
      sessionById s1.1 q =
        (sessionById st q).map fun a =>
          if info.initialMember == some a.id && a.group.isNone then
            { a with group := some info.name, groupPosition := groupNextRank st info.name }
          else a := by
    unfold s1
    cases hm : info.initialMember with
    | none => simp
    | some m =>
      simp only [Option.elim_some]
      rw [appendMemberId_session_props h.1.registry.sessionIds m info.name q]
      cases sessionById st q with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Option.some.injEq]
        by_cases eq : a.id = m
        · subst eq; simp
        · have neq : (m == a.id) = false := beq_false_of_ne (Ne.symm eq)
          simp [eq, neq]
  have s2ById (q : Nat) :
      sessionById s2.1 q =
        (sessionById s1.1 q).map fun a =>
          if a.id == sid && a.group.isNone then
            { a with group := some info.name, groupPosition := groupNextRank s1.1 info.name }
          else a :=
    appendMemberId_session_props live1.1.registry.sessionIds sid info.name q
  have sNewId : sNew.id = sid := (session_lookup hNew).2
  have sNewNotInit : info.initialMember ≠ some sid := by
    intro eq
    obtain ⟨init, hinit, neq, _⟩ := initProp sid eq
    exact neq ((session_lookup hinit).2)
  have s1New : sessionById s1.1 sid = some sNew := by
    rw [s1ById sid, hNew]
    have neq : (info.initialMember == some sNew.id) = false := beq_false_of_ne (sNewId.symm ▸ sNewNotInit)
    simp only [Option.map_some, neq, Bool.false_and, Bool.false_eq_true, ite_false]
  have s2New : sessionById s2.1 sid = some { sNew with group := some info.name, groupPosition := groupNextRank s1.1 info.name } := by
    rw [s2ById sid, s1New]
    simp [sNewId, ungrp]
  have s3Ros : roster s3.1 = roster s2.1 := roster_syncTo live2.1 sid
  have afterRos : roster (joinSessionGroup st sid info).1 = roster s3.1 := by
    unfold joinSessionGroup
    change roster (((sessionById s3.1 sid).bind fun s =>
      s.links.head?.map fun l => selectSlot s3.1 s l.index).getD (s3.1, [])).1 = roster s3.1
    cases hf : sessionById s3.1 sid with
    | none => rfl
    | some s =>
      simp only [Option.bind_some]
      cases hh : s.links.head? with
      | none => rfl
      | some l => exact roster_selectSlot live3.1.registry (session_lookup hf).1 l.index
  have existsInAfter (q : Nat) (x2 : Session) (hx2 : sessionById s2.1 q = some x2) :
      ∃ x', sessionById (joinSessionGroup st sid info).1 q = some x' ∧
        x'.id = x2.id ∧ x'.name = x2.name ∧ x'.group = x2.group ∧
        x'.cwd = x2.cwd ∧ x'.environment = x2.environment := by
    obtain ⟨x', hx', hfx', idX, _, _⟩ :=
      session_of_roster liveAfter.1.registry (afterRos.trans s3Ros).symm (session_lookup hx2).1
    have hq : sessionById (joinSessionGroup st sid info).1 q = some x' := (session_lookup hx2).2 ▸ hfx'
    obtain ⟨x3, hx3, id3, n3, g3, p3, _, c3, e3⟩ := chooseFirst_metadata live3.1.registry.sessionIds sid q x' hq
    obtain ⟨x2', hx2', id2, n2, g2, _, c2, e2⟩ := syncTo_metadata live2.1.registry.sessionIds sid q x3 hx3
    rw [hx2] at hx2'
    have eq2 := Option.some.inj hx2'
    subst eq2
    exact ⟨x', hq, id3.trans id2, n3.trans n2, g3.trans g2, c3.trans c2, e3.trans e2⟩
  refine ⟨liveAfter, ?_, ?_, ?_⟩
  · obtain ⟨s', hs', id', n', g', c', e'⟩ := existsInAfter sid _ s2New
    have s'Mem : s' ∈ (joinSessionGroup st sid info).1.sessions := (session_lookup hs').1
    refine ⟨s', s'Mem, hs', id'.trans sNewId, n', g', c', e', mem_members.mpr ⟨s'Mem, g'⟩, ?_⟩
    intro noInit emptyBefore
    have initNone : info.initialMember = none := by
      cases hm : info.initialMember with
      | none => rfl
      | some m => exact (noInit m hm).elim
    have s1Eq : s1.1 = st := by simp [s1, initNone]
    have onlyInS2 : ∀ a ∈ s2.1.sessions, a.group = some info.name → a.id = sid := by
      intro a ha agrp
      obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨a, ha, rfl⟩
      have sameX := registryId_inj Session.id live2.1.registry.sessionIds (session_lookup hx).1 ha (session_lookup hx).2
      subst x
      change sessionById s2.1 a.id = some a at hx
      rw [s2ById a.id, s1Eq] at hx
      obtain ⟨a0, ha0, eqA⟩ := Option.map_eq_some_iff.mp hx
      by_cases isSid : a0.id = sid
      · have a0Id := (session_lookup ha0).2
        have aId : a.id = a0.id := by
          rw [← eqA]; split <;> rfl
        exact aId.trans isSid
      · have neq : (a0.id == sid) = false := beq_false_of_ne isSid
        simp only [neq, Bool.false_and, Bool.false_eq_true, ite_false] at eqA
        subst eqA
        have inMem : a0 ∈ members st info.name := mem_members.mpr ⟨(session_lookup ha0).1, agrp⟩
        rw [emptyBefore] at inMem
        cases inMem
    have noPeerS2 : (peers s2.1 { sNew with group := some info.name, groupPosition := groupNextRank s1.1 info.name }).find? (·.id != sid) = none := by
      apply List.find?_eq_none.mpr
      intro p hp
      have pMem := (mem_members.mp hp)
      have pid := onlyInS2 p pMem.1 pMem.2
      simp [pid]
    have s3Eq : s3.1 = s2.1 := by
      change (syncTo s2.1 sid).1 = s2.1
      unfold syncTo
      rw [s2New]
      dsimp only
      rw [noPeerS2]
    have s'Links : s'.links = sNew.links := by
      obtain ⟨x3, hx3, _, _, _, _, l3, _, _⟩ := chooseFirst_metadata live3.1.registry.sessionIds sid sid s' hs'
      rw [s3Eq, s2New] at hx3
      have eq := Option.some.inj hx3
      rw [l3, ← eq]
    refine ⟨s'Links, ?_⟩
    have memAfter : ∀ a ∈ members (joinSessionGroup st sid info).1 info.name, a = s' := by
      intro a ha
      obtain ⟨amem, agrp⟩ := mem_members.mp ha
      obtain ⟨a2, ha2, _, idA, gA, _⟩ := session_of_roster live2.1.registry (afterRos.trans s3Ros) amem
      have a2Id := onlyInS2 a2 ha2 (gA.trans agrp)
      exact registryId_inj Session.id liveAfter.1.registry.sessionIds amem s'Mem
        (idA.symm.trans (a2Id.trans (id'.trans sNewId).symm))
    have inM : s' ∈ members (joinSessionGroup st sid info).1 info.name := mem_members.mpr ⟨s'Mem, g'⟩
    have nd : (members (joinSessionGroup st sid info).1 info.name).Nodup :=
      ((members_perm _ _).nodup_iff.mpr (List.filter_sublist.nodup (nodup_of_map_nodup Session.id liveAfter.1.registry.sessionIds)))
    cases hm : members (joinSessionGroup st sid info).1 info.name with
    | nil => rw [hm] at inM; cases inM
    | cons hd tl =>
      have hdEq : hd = s' := memAfter hd (hm ▸ List.mem_cons_self)
      subst hd
      cases tl with
      | nil => rfl
      | cons hd2 _ =>
        have hd2Eq : hd2 = s' := memAfter hd2 (hm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        subst hd2
        rw [hm] at nd
        have notIn := (List.nodup_cons.mp nd).1
        exact (notIn List.mem_cons_self).elim
  · intro mid hmid
    obtain ⟨init, hinit, initNe, initUngrp⟩ := initProp mid hmid
    have initId : init.id = mid := (session_lookup hinit).2
    have s1Init : sessionById s1.1 mid = some { init with group := some info.name, groupPosition := groupNextRank st info.name } := by
      rw [s1ById mid, hinit, hmid]
      simp [initId, initUngrp]
    have s2Init : sessionById s2.1 mid = some { init with group := some info.name, groupPosition := groupNextRank st info.name } := by
      rw [s2ById mid, s1Init]
      simp
    obtain ⟨init', hinit', id', _, g', _, _⟩ := existsInAfter mid _ s2Init
    have m' := (session_lookup hinit').1
    exact ⟨init', m', id'.trans initId, g', mem_members.mpr ⟨m', g'⟩⟩
  · intro noCollision
    have s2OtherSync : ∀ a ∈ s2.1.sessions, ∀ b ∈ s2.1.sessions, a.id ≠ sid → b.id ≠ sid →
        a.group.isSome = true → a.group = b.group → a.links = b.links := by
      intro a ha b hb aNe bNe named same
      have fromS2 (x : Session) (hx : x ∈ s2.1.sessions) (xNe : x.id ≠ sid) :
          ∃ x0 ∈ st.sessions, x0.id = x.id ∧ x0.links = x.links ∧
            (x.group = x0.group ∨ (info.initialMember = some x0.id ∧ x0.group = none ∧ x.group = some info.name)) := by
        obtain ⟨y, hy⟩ := find_key_exists (key := Session.id) ⟨x, hx, rfl⟩
        have eqY := registryId_inj Session.id live2.1.registry.sessionIds (session_lookup hy).1 hx (session_lookup hy).2
        subst y
        change sessionById s2.1 x.id = some x at hy
        rw [s2ById x.id, s1ById x.id] at hy
        cases h0 : sessionById st x.id with
        | none => simp [h0] at hy
        | some x0 =>
          rw [h0] at hy
          have x0Mem := (session_lookup h0).1
          have x0Id := (session_lookup h0).2
          have neq : (x0.id == sid) = false := beq_false_of_ne (x0Id.symm ▸ xNe)
          by_cases hit : (info.initialMember == some x0.id && x0.group.isNone) = true
          · simp only [Option.map_some, hit, ite_true, neq, Bool.false_and, Bool.false_eq_true, ite_false, Option.some.injEq] at hy
            subst x
            have parts := Bool.and_eq_true_iff.mp hit
            exact ⟨x0, x0Mem, rfl, rfl, Or.inr ⟨beq_iff_eq.mp parts.1, Option.isNone_iff_eq_none.mp parts.2, rfl⟩⟩
          · simp only [Option.map_some, hit, Bool.false_eq_true, ite_false, neq, Bool.false_and, Option.some.injEq] at hy
            subst x
            exact ⟨x0, x0Mem, rfl, rfl, Or.inl rfl⟩
      obtain ⟨a0, ha0, idA, lA, gA⟩ := fromS2 a ha aNe
      obtain ⟨b0, hb0, idB, lB, gB⟩ := fromS2 b hb bNe
      rcases gA with gA | ⟨mA, _, gA⟩
      · rcases gB with gB | ⟨mB, _, gB⟩
        · exact lA.symm.trans ((otherSync a0 ha0 b0 hb0 (idA.symm ▸ aNe) (idB.symm ▸ bNe)
            (gA ▸ named) (gA.symm.trans (same.trans gB))).trans lB)
        · have empty := noCollision b0.id mB
          have inM : a0 ∈ members st info.name := mem_members.mpr ⟨ha0, gA.symm.trans (same.trans gB)⟩
          rw [empty] at inM
          cases inM
      · rcases gB with gB | ⟨mB, _, gB⟩
        · have empty := noCollision a0.id mA
          have inM : b0 ∈ members st info.name := mem_members.mpr ⟨hb0, gB.symm.trans (same.symm.trans gA)⟩
          rw [empty] at inM
          cases inM
        · have eqId : a0.id = b0.id := Option.some.inj (mA.symm.trans mB)
          have eq0 := registryId_inj Session.id h.1.registry.sessionIds ha0 hb0 eqId
          subst eq0
          exact lA.symm.trans lB
    have sync3 : Synchronized s3.1 := syncTo_synchronizes live2.1.close s2New s2OtherSync
    unfold joinSessionGroup
    exact chooseFirst_synchronized sync3 sid

theorem groupsOK_allocateSession (st : State) (groups : GroupsOK st) (id : Nat) (name : Bytes)
    (size : Option Bytes) (cwd : Bytes) (environment : List (Bytes × Option Bytes × Bool) := []) :
    GroupsOK (allocateSession st id name size cwd environment).1 := by
  let s := (allocateSession st id name size cwd environment).2
  have ungrouped : s.group = none := by cases size <;> rfl
  have perm : (allocateSession st id name size cwd environment).1.sessions.Perm (s :: st.sessions) := by
    cases size <;> exact insertOrdered_perm (fun a b : Session => List.Lex (· < ·) a.name b.name) _ _
  intro a memA b memB distinct named same
  rcases List.mem_cons.mp (perm.mem_iff.mp memA) with rfl | ha
  · simp [ungrouped] at named
  rcases List.mem_cons.mp (perm.mem_iff.mp memB) with rfl | hb
  · simp [ungrouped, same] at named
  exact groups a ha b hb distinct named same

set_option maxHeartbeats 800000 in
theorem releaseNewSession_spec (g : Given) (st : State) (id : Nat) (name : Bytes)
    (size : Option Bytes) (cwd : Bytes) (wf : WellFormed st) (groups : GroupsOK st)
    (sync : Synchronized st)
    (fresh : st.nextSession ≤ id) (unused : sessionByName st name = none) (cmd : Parse.Cmd)
    (winName : Option Bytes := none) (argv : List Bytes := [])
    (environment : List (Bytes × Option Bytes × Bool) := []) (inv : Invocation := {})
    (panePath : Option Bytes := none) :
    let (state, s) := allocateSession st id name size cwd environment
    Outcomes ((spawnWindow g state s (newSessionWindowRequest g st inv cmd panePath winName argv)).mapError fun e => {e with state := discardSessionTree e.state id})
      (fun result => Live result.1 ∧
        sessionById result.1 id = some result.2.1 ∧
        result.2.1.id = id ∧ result.2.1.name = name ∧ result.2.1.group = none ∧
        result.2.1.cwd = cwd ∧ result.2.1.environment = environment ∧
        result.2.1.links = [result.2.2.1] ∧
        (∃ w ∈ result.1.windows, w.id = result.2.2.1.window ∧
          ∃ p ∈ w.panes, p.startPath = panePath.getD cwd) ∧
        (∀ a ∈ result.1.sessions, a.id ≠ id → a ∈ st.sessions) ∧
        (∀ a ∈ st.sessions, a ∈ result.1.sessions ∧ a.id ≠ id) ∧
        (∀ a ∈ result.1.sessions, ∀ b ∈ result.1.sessions, a.id ≠ id → b.id ≠ id →
          a.group.isSome = true → a.group = b.group → a.links = b.links) ∧
        (∀ gname, members result.1 gname = members st gname))
      (fun error => Live (atomicOutside st error).state ∧ Synchronized (atomicOutside st error).state ∧
        (atomicOutside st error).status ≠ .ok) := by
  dsimp only
  let state := (allocateSession st id name size cwd environment).1
  let s := (allocateSession st id name size cwd environment).2
  let req := newSessionWindowRequest g st inv cmd panePath winName argv
  let i := baseIndex g state s
  let spawn := (spawnWindow g state s req).mapError fun e => {e with state := discardSessionTree e.state id}
  have framed := allocatedSpawn_outcomes g st id name size winName argv wf fresh unused cmd cwd environment inv panePath
  change Outcomes spawn (fun result => WellFormed result.1) (Preserved st cmd) at framed
  have grew := groupsOK_allocateSession st groups id name size cwd environment
  have stage := allocateSession_stage wf fresh unused size cwd environment
  have sFields : s.id = id ∧ s.name = name ∧ s.group = none ∧ s.cwd = cwd ∧ s.environment = environment ∧ s.links = [] := by
    cases size <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have permState : state.sessions.Perm (s :: st.sessions) := by
    cases size <;> exact insertOrdered_perm (fun a b : Session => List.Lex (· < ·) a.name b.name) _ _
  have oldNeId : ∀ a ∈ st.sessions, a.id ≠ id := by
    intro a ha eq
    have b := wf.sessionBound a ha
    omega
  have available : linkAt s i = none := by simp [linkAt, sFields.2.2.2.2.2]
  have found : vacancy s i true = some i := vacancy_empty s i sFields.2.2.2.2.2 (Nat.min_le_left _ _)
  let ready := (freshPane (tick (tick (freshWindow state).2).2).2).2
  let active := (freshActivePoint ready).2
  let link : Winlink := ⟨i, state.nextWindow⟩
  let updated := { insertLink s link with current := i }
  let made := makeWindow g active s req state.nextWindow state.nextPane ready.nextActivePoint
  let published := publishWindow active updated made state.nextPane req.name.isSome
  have performed : spawnWindow g state s req =
      (if g.panePid state.nextPane == 0 then
        .error (createFailure ready (bytes "fork failed: Resource temporarily unavailable")
          ["window-layout-changed", "window-closed"])
      else .ok (published, updated, link, ["pane-created", "window-created", "window-linked"])) := by
    unfold spawnWindow
    simp only [req, i] at found available ⊢
    simp [found, available, sFields.2.2.2.2.2, ready, active, link, updated, made, published, req,
      select, freshPane, freshActivePoint, freshWindow, tick, newSessionWindowRequest, initialWindowRequest]
    <;> rfl
  have pubSessions : published.sessions = (replaceSession state updated).sessions := by
    unfold published publishWindow
    split <;> rfl
  have publishedRoster : roster published = roster state := by
    unfold roster
    rw [pubSessions]
    apply map_replace_key Session.id membership
    intro row present eq
    have identity := registryId_inj Session.id stage.registry.sessionIds present
      (allocateSession_member st id name size cwd environment) eq
    exact identity ▸ rfl
  change Outcomes spawn _ _
  unfold spawn at framed ⊢
  rw [performed] at framed ⊢
  by_cases fork : (g.panePid state.nextPane == 0) = true
  · simp only [fork, ite_true, Except.mapError, Outcomes]
    simp only [fork, ite_true, Except.mapError, Outcomes] at framed
    have preserved := preserved_atomic framed
    have discSub : ∀ a ∈ (atomicOutside st { createFailure ready (bytes "fork failed: Resource temporarily unavailable")
        ["window-layout-changed", "window-closed"] with state := discardSessionTree ready id }).state.sessions,
        a ∈ st.sessions := by
      intro a ha
      change a ∈ (discardSessionTree ready id).sessions at ha
      obtain ⟨inState, neId⟩ := List.mem_filter.mp ha
      rcases List.mem_cons.mp (permState.mem_iff.mp inState) with rfl | old
      · simp [sFields.1] at neId
      · exact old
    refine ⟨live_nil preserved.1 ?_, ?_, ?_⟩
    · apply groups.of_roster_subset
      intro row hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      exact List.mem_map_of_mem (discSub a ha)
    · exact synchronized_of_groupLinks_subset sync (fun a ha => ⟨a, discSub a ha, rfl, rfl⟩)
    · simp [atomicOutside, createFailure, Sessions.failure]
  · simp only [fork, Bool.false_eq_true, ite_false, Except.mapError, Outcomes]
    simp only [fork, Bool.false_eq_true, ite_false, Except.mapError, Outcomes] at framed
    have livePub : Live published :=
      live_nil framed (grew.of_roster_subset (fun {_} present => by rwa [publishedRoster] at present))
    have updFields : updated.id = id ∧ updated.name = name ∧ updated.group = none ∧
        updated.cwd = cwd ∧ updated.environment = environment ∧ updated.links = [link] := by
      refine ⟨sFields.1, sFields.2.1, sFields.2.2.1, sFields.2.2.2.1, sFields.2.2.2.2.1, ?_⟩
      simp [updated, insertLink, sFields.2.2.2.2.2, insertOrdered]
    have updMem : updated ∈ published.sessions := by
      rw [pubSessions]
      exact replaceSession_member (allocateSession_member st id name size cwd environment) rfl
    have updById : sessionById published id = some updated := by
      obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨updated, updMem, updFields.1⟩
      have eq := registryId_inj Session.id framed.sessionIds (session_lookup hx).1 updMem
        ((session_lookup hx).2.trans updFields.1.symm)
      subst x; exact hx
    have pubOther : ∀ a ∈ published.sessions, a.id ≠ id → a ∈ st.sessions := by
      intro a ha ne
      rw [pubSessions] at ha
      rcases replaceSession_member_cases ha with rfl | ⟨inState, _⟩
      · exact (ne updFields.1).elim
      · rcases List.mem_cons.mp (permState.mem_iff.mp inState) with rfl | old
        · exact (ne sFields.1).elim
        · exact old
    have stInPub : ∀ a ∈ st.sessions, a ∈ published.sessions ∧ a.id ≠ id := by
      intro a ha
      have ne := oldNeId a ha
      refine ⟨?_, ne⟩
      rw [pubSessions]
      exact replaceSession_member_other (permState.mem_iff.mpr (List.mem_cons_of_mem _ ha)) (updFields.1.symm ▸ ne)
    have winInPub : ∃ w ∈ published.windows, w.id = link.window ∧ ∃ p ∈ w.panes, p.startPath = panePath.getD cwd := by
      have winPerm : published.windows.Perm (made :: state.windows) := by
        have eqW : published.windows = (insertWindow active made).windows := by
          unfold published publishWindow; split <;> rfl
        rw [eqW]
        exact insertOrdered_perm (fun a b : Window => a.id < b.id) made state.windows
      refine ⟨made, winPerm.mem_iff.mpr List.mem_cons_self, rfl, ?_⟩
      refine ⟨{ (if req.empty then { id := state.nextPane } else paneWithProcess g state.nextPane) with
          activePoint := ready.nextActivePoint,
          startCommand := (bytes " ").intercalate ((spawnArgv g active s req.argv).map Parse.escape),
          startPath := req.cwd.getD s.cwd }, List.mem_cons_self, ?_⟩
      simp [req, newSessionWindowRequest, initialWindowRequest, sFields.2.2.2.1]
    have memEq (gname : Bytes) : members published gname = members st gname := by
      have filtEq : published.sessions.filter (·.group == some gname) = st.sessions.filter (·.group == some gname) := by
        have stateEq : state.sessions = (insertSession st s).sessions := by cases size <;> rfl
        have replEq : published.sessions = (insertSession st updated).sessions := by
          rw [pubSessions]
          unfold replaceSession
          rw [stateEq]
          have mapIns : ∀ (xs : List Session), (∀ x ∈ xs, x.id ≠ id) →
              (insertOrdered (fun a b : Session => List.Lex (· < ·) a.name b.name) s xs).map
                (fun a => if a.id == updated.id then updated else a) =
              insertOrdered (fun a b : Session => List.Lex (· < ·) a.name b.name) updated xs := by
            intro xs hne
            induction xs with
            | nil => simp [insertOrdered, sFields.1, updFields.1]
            | cons hd tl ih =>
              have hdNe := hne hd List.mem_cons_self
              have tlNe := fun x hx => hne x (List.mem_cons_of_mem _ hx)
              have idMap : tl.map (fun a => if a.id == updated.id then updated else a) = tl := by
                conv => rhs; rw [← List.map_id tl]
                apply List.map_congr_left
                intro x hx
                have xne := tlNe x hx
                simp [updFields.1, xne]
              have nameEq : s.name = updated.name := sFields.2.1.trans updFields.2.1.symm
              have hdNe' : (hd.id == updated.id) = false := beq_false_of_ne (updFields.1.symm ▸ hdNe)
              have sEq' : (s.id == updated.id) = true := beq_iff_eq.mpr (sFields.1.trans updFields.1.symm)
              by_cases ord : List.Lex (· < ·) s.name hd.name
              · have ord' : List.Lex (· < ·) updated.name hd.name := nameEq ▸ ord
                simp only [insertOrdered, ord, ord', ite_true, List.map_cons, sEq', hdNe', Bool.false_eq_true, ite_false, idMap]
              · have ord' : ¬ List.Lex (· < ·) updated.name hd.name := fun h => ord (nameEq.symm ▸ h)
                simp only [insertOrdered, ord, ord', ite_false, List.map_cons, hdNe', Bool.false_eq_true, ih tlNe]
          exact mapIns st.sessions oldNeId
        rw [replEq]
        have filtIns : ∀ (xs : List Session),
            (insertOrdered (fun a b : Session => List.Lex (· < ·) a.name b.name) updated xs).filter (·.group == some gname) =
            xs.filter (·.group == some gname) := by
          intro xs
          induction xs with
          | nil => simp [insertOrdered, updFields.2.2.1]
          | cons hd tl ih =>
            simp only [insertOrdered]
            split
            · simp [updFields.2.2.1]
            · simp only [List.filter_cons]
              cases hhd : (hd.group == some gname)
              · simp only [Bool.false_eq_true, ite_false]; exact ih
              · simp only [ite_true]; exact congrArg (hd :: ·) ih
        exact filtIns st.sessions
      unfold members
      rw [filtEq]
    refine ⟨livePub, updById, updFields.1, updFields.2.1, updFields.2.2.1, updFields.2.2.2.1,
      updFields.2.2.2.2.1, updFields.2.2.2.2.2, winInPub, pubOther, stInPub, ?_, memEq⟩
    intro a ha b hb aNe bNe named same
    exact sync a (pubOther a ha aNe) b (pubOther b hb bNe) named same

theorem groupsOK_releaseNewSession (g : Given) (st : State) (id : Nat) (name : Bytes)
    (size : Option Bytes) (cwd : Bytes) (wf : WellFormed st) (groups : GroupsOK st)
    (fresh : st.nextSession ≤ id) (unused : sessionByName st name = none) (cmd : Parse.Cmd)
    (winName : Option Bytes := none) (argv : List Bytes := [])
    (environment : List (Bytes × Option Bytes × Bool) := []) (inv : Invocation := {})
    (panePath : Option Bytes := none) :
    let (state, s) := allocateSession st id name size cwd environment
    Outcomes ((spawnWindow g state s (newSessionWindowRequest g st inv cmd panePath winName argv)).mapError fun e => {e with state := discardSessionTree e.state id})
      (fun result => Live result.1)
      (fun error => Live (atomicOutside st error).state) := by
  dsimp only
  let state := (allocateSession st id name size cwd environment).1
  let s := (allocateSession st id name size cwd environment).2
  let req := newSessionWindowRequest g st inv cmd panePath winName argv
  let i := baseIndex g state s
  let spawn := (spawnWindow g state s req).mapError fun e => {e with state := discardSessionTree e.state id}
  have framed := allocatedSpawn_outcomes g st id name size winName argv wf fresh unused cmd cwd environment inv panePath
  change Outcomes spawn (fun result => WellFormed result.1) (Preserved st cmd) at framed
  have grew := groupsOK_allocateSession st groups id name size cwd environment
  have stage := allocateSession_stage wf fresh unused size cwd environment
  have empty : s.links = [] := by cases size <;> rfl
  have available : linkAt s i = none := by simp [linkAt, empty]
  have found : vacancy s i true = some i := vacancy_empty s i empty (Nat.min_le_left _ _)
  let ready := (freshPane (tick (tick (freshWindow state).2).2).2).2
  let active := (freshActivePoint ready).2
  let link : Winlink := ⟨i, state.nextWindow⟩
  let updated := { insertLink s link with current := i }
  let made := makeWindow g active s req state.nextWindow state.nextPane ready.nextActivePoint
  let published := publishWindow active updated made state.nextPane req.name.isSome
  have performed : spawnWindow g state s req =
      (if g.panePid state.nextPane == 0 then
        .error (createFailure ready (bytes "fork failed: Resource temporarily unavailable")
          ["window-layout-changed", "window-closed"])
      else .ok (published, updated, link, ["pane-created", "window-created", "window-linked"])) := by
    unfold spawnWindow
    simp only [req, i] at found available ⊢
    simp [found, available, empty, ready, active, link, updated, made, published, req,
      select, freshPane, freshActivePoint, freshWindow, tick, newSessionWindowRequest, initialWindowRequest]
    <;> rfl
  have publishedRoster : roster published = roster state := by
    have projection : published.sessions = (replaceSession state updated).sessions := by
      unfold published publishWindow
      split <;> rfl
    unfold roster
    rw [projection]
    apply map_replace_key Session.id membership
    intro row present eq
    have identity := registryId_inj Session.id stage.registry.sessionIds present
      (allocateSession_member st id name size cwd environment) eq
    exact identity ▸ rfl
  change Outcomes spawn _ _
  unfold spawn at framed ⊢
  rw [performed] at framed ⊢
  by_cases fork : (g.panePid state.nextPane == 0) = true
  · simp only [fork, ite_true, Except.mapError, Outcomes]
    simp only [fork, ite_true, Except.mapError, Outcomes] at framed
    have preserved := preserved_atomic framed
    exact live_nil preserved.1 (by
      apply grew.of_roster_subset
      intro row has
      obtain ⟨member, present, rfl⟩ := List.mem_map.mp has
      exact List.mem_map_of_mem (List.mem_filter.mp present).1)
  · simp only [fork, Except.mapError, Outcomes]
    simp only [fork, Except.mapError, Outcomes] at framed
    exact live_nil framed (grew.of_roster_subset (fun {_} present => by rwa [publishedRoster] at present))

theorem finishCreation_live {x : CommandM Step} {st : State} (before : Live st)
    (h : Outcomes x (fun step => Live step.state) (fun error => Live (atomicOutside st error).state)) :
    Live (atomicOutside st (finish x)).state := by
  cases x with
  | ok step =>
    change Live step.state at h
    cases status : step.status <;> solve
    | simpa [finish, atomicOutside, status] using h
    | simpa [finish, atomicOutside, status] using before
  | error e => exact h

theorem creationFailure_live {st : State} {e : Step} (before : Live st)
    (ordinary : OrdinaryFailure st e) : Live (atomicOutside st e).state := by
  rcases ordinary with ⟨msg, events, rfl⟩ | ⟨reason, rfl⟩ <;> exact before

def GroupTargetSpec (st : State) (arg : Bytes) (target : Find.FindState) (gt : GroupTarget) : Prop :=
  match target.session.bind (sessionById st) with
  | some s =>
    match s.group with
    | some gname => gt = ⟨gname, gname, none⟩
    | none => gt = ⟨s.name, s.name, some s.id⟩
  | none =>
    if !(members st arg).isEmpty then gt = ⟨arg, arg, none⟩
    else validName (fun _ => none) arg = true ∧ gt = ⟨arg, clean arg, none⟩

theorem groupTarget_outcomes (st : State) (arg : Bytes) (target : Find.FindState) :
    Outcomes (newSessionGroupTarget st arg target)
      (GroupTargetSpec st arg target) (OrdinaryFailure st) := by
  unfold newSessionGroupTarget GroupTargetSpec
  cases chosen : target.session.bind (sessionById st) with
  | some s =>
    simp only
    cases sg : s.group with
    | some gname => simp [Outcomes, pure, Except.pure]
    | none => simp [Outcomes, pure, Except.pure]
  | none =>
    dsimp only
    by_cases existsGroup : (!(members st arg).isEmpty) = true
    · simp [existsGroup, Outcomes, pure, Except.pure]
    · simp only [existsGroup, Bool.false_eq_true, ite_false]
      by_cases bad : (!validName (fun _ => none) arg) = true
      · simp only [bad, ite_true]
        exact Or.inl ⟨_, _, rfl⟩
      · have okName : validName (fun _ => none) arg = true := by
          cases hv : validName (fun _ => none) arg <;> simp [hv] at bad ⊢
        simp [okName, Outcomes, pure, Except.pure]

def NewSessionGroupCollision (g : Given) (st : State) (inv : Invocation) (targetArg : Bytes) : Prop :=
  ∃ target s, resolve g st inv (some targetArg) .session { canFail := true } = .ok target ∧
    target.session.bind (sessionById st) = some s ∧
    s.group = none ∧ ∃ m ∈ st.sessions, m.group = some s.name

theorem attachNewSession_metadata (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid : Nat) :
    let next := (Clients.attachNewSession g st inv cmd sid).1.state
    ∃ edit : Session → Session,
      next = { st with sessions := st.sessions.map edit, clients := next.clients, clock := next.clock } ∧
      ∀ s, edit s = { s with attached := (edit s).attached, activity := (edit s).activity } :=
  Clients.attachNewSession_frame g st inv cmd sid

theorem attachNewSession_live {st : State} (before : Live st) (g : Given) (inv : Invocation)
    (cmd : Parse.Cmd) (sid : Nat) : Live (Clients.attachNewSession g st inv cmd sid).1.state := by
  obtain ⟨edit, state, fields⟩ := Clients.attachNewSession_frame g st inv cmd sid
  exact live_nil ((Clients.attachNewSession g st inv cmd sid).1.wellFormed before.1.close)
    (dispositionFrame_groups (pin := none) (.metadata edit state fields) before.2)

theorem attachNewSession_synchronized {st : State} (before : Synchronized st) (g : Given)
    (inv : Invocation) (cmd : Parse.Cmd) (sid : Nat) :
    Synchronized (Clients.attachNewSession g st inv cmd sid).1.state := by
  obtain ⟨edit, state, fields⟩ := Clients.attachNewSession_frame g st inv cmd sid
  exact dispositionFrame_sync (pin := none) (.metadata edit state fields) before

private theorem members_of_disposition_edit {st after : State} {edit : Session → Session}
    (rows : after.sessions = st.sessions.map edit)
    (fields : ∀ s, edit s = { s with attached := (edit s).attached, activity := (edit s).activity })
    (name : Bytes) : members after name = (members st name).map edit := by
  have groups (s : Session) : (edit s).group = s.group := by
    simpa only using congrArg Session.group (fields s)
  have pos (s : Session) : (edit s).groupPosition = s.groupPosition :=
    by simpa only using congrArg Session.groupPosition (fields s)
  have insert (s : Session) (xs : List Session) :
      insertOrdered (fun a b : Session => a.groupPosition ≤ b.groupPosition) (edit s) (xs.map edit) =
        (insertOrdered (fun a b : Session => a.groupPosition ≤ b.groupPosition) s xs).map edit := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases left : s.groupPosition ≤ x.groupPosition <;>
        simp [insertOrdered, pos, left, ih]
  unfold members
  rw [rows, List.filter_map]
  simp only [Function.comp_def, groups]
  generalize st.sessions.filter (·.group == some name) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, ih, insert]

theorem createGroupedSession_live {st : State} (h : Live st) (g : Given) (inv : Invocation)
    (cmd : Parse.Cmd) (group : GroupTarget) (id : Nat) (name : Bytes) (size : Option Bytes)
    (fresh : st.nextSession ≤ id) (unused : sessionByName st name = none)
    (target : Option Session := none) :
    Outcomes (createGroupedSession g st inv cmd group id name size groupEventName target) (fun step => Live step.state)
      (fun error => Live (atomicOutside st error).state) := by
  unfold createGroupedSession
  refine ((sessionDirectories_outcomes g st inv cmd target).mono
    (fun _ ok => ok) (fun _ failure => creationFailure_live h failure)).bind fun ⟨sessionPath, panePath⟩ _ => ?_
  refine (groupsOK_releaseNewSession g st id name size sessionPath
    h.1.close h.2 fresh unused cmd none [] (newSessionEnvironment g st inv cmd) inv panePath).bind fun ⟨state, _, _, events⟩ grown => ?_
  dsimp only
  let joined := joinSessionGroup state id group
  have stable : Live joined.1 := joinSessionGroup_live grown id group
  cases found : sessionById joined.1 id with
  | none =>
    simp only [← show joined = joinSessionGroup state id group from rfl, require]
    exact h
  | some s =>
    simp only [← show joined = joinSessionGroup state id group from rfl, require, bind, Except.bind]
    cases link : linkAt s s.current with
    | none =>
      exact h
    | some l =>
      exact (printNewSessionResult_outcomes ..).mono
        (fun _ eq => eq.1.symm ▸ attachNewSession_live stable g inv cmd id) (fun _ error => by
        obtain ⟨bad, reason, rfl⟩ := error
        exact h)

theorem createGroupedSession_spec {st : State} (h : Live st) (sync : Synchronized st)
    (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (group : GroupTarget)
    (id : Nat) (name : Bytes) (size : Option Bytes)
    (fresh : st.nextSession ≤ id) (unused : sessionByName st name = none)
    (target : Option Session := none)
    (initSpec : ∀ mid, group.initialMember = some mid →
      ∃ init, sessionById st mid = some init ∧ init.group = none) :
    Outcomes (createGroupedSession g st inv cmd group id name size groupEventName target)
      (fun step => step.status = .ok ∧ Live step.state ∧
        ((∀ mid, group.initialMember = some mid → members st group.name = []) → Synchronized step.state) ∧
        ∃ sessionPath panePath, sessionDirectories g st inv cmd target = .ok (sessionPath, panePath) ∧
          ∃ s' ∈ step.state.sessions, s'.id = id ∧ s'.name = name ∧
            s'.group = some group.name ∧ s' ∈ members step.state group.name ∧
            s'.cwd = sessionPath ∧ s'.environment = newSessionEnvironment g st inv cmd ∧
            ((∀ mid, group.initialMember = some mid → False) → members st group.name = [] →
              members step.state group.name = [s'] ∧
              ∃ l ∈ s'.links, ∃ w ∈ step.state.windows, w.id = l.window ∧
                ∃ p ∈ w.panes, p.startPath = panePath.getD sessionPath) ∧
            (∀ mid, group.initialMember = some mid →
              ∃ init' ∈ step.state.sessions, init'.id = mid ∧ init'.group = some group.name ∧
                init' ∈ members step.state group.name))
      (fun error => Live (atomicOutside st error).state ∧ Synchronized (atomicOutside st error).state ∧
        (atomicOutside st error).status ≠ .ok) := by
  unfold createGroupedSession
  have failSync : ∀ e, OrdinaryFailure st e →
      Live (atomicOutside st e).state ∧ Synchronized (atomicOutside st e).state ∧
      (atomicOutside st e).status ≠ .ok := by
    intro e oe; rcases oe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨h, sync, by simp [atomicOutside, Sessions.failure]⟩
    · exact ⟨h, sync, by simp [atomicOutside, outside]⟩
  refine ((sessionDirectories_outcomes g st inv cmd target).mono (fun _ ok => ok) failSync).bind_eq
    fun ⟨sessionPath, panePath⟩ dirEq _ => ?_
  refine (releaseNewSession_spec g st id name size sessionPath h.1.close h.2 sync fresh unused
    cmd none [] (newSessionEnvironment g st inv cmd) inv panePath).bind
    fun ⟨state, sCreated, createdLink, events⟩ sp => ?_
  obtain ⟨live1, hId1, id1, n1, g1, c1, e1, l1, win1, other1, stIn1, otherSync1, memEq1⟩ := sp
  dsimp only
  have initInState : ∀ mid, group.initialMember = some mid →
      ∃ init, sessionById state mid = some init ∧ init.id ≠ id ∧ init.group = none := by
    intro mid hm
    obtain ⟨init, hinit, iUngrp⟩ := initSpec mid hm
    have iMem := (session_lookup hinit).1
    have iId := (session_lookup hinit).2
    obtain ⟨in1, ne1⟩ := stIn1 init iMem
    obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨init, in1, iId⟩
    have eqX := registryId_inj Session.id live1.1.registry.sessionIds (session_lookup hx).1 in1 ((session_lookup hx).2.trans iId.symm)
    subst x
    exact ⟨init, hx, ne1, iUngrp⟩
  have joined := joinSessionGroup_spec live1 hId1 g1 otherSync1 initInState
  cases jEq : joinSessionGroup state id group with
  | mk after evJoin =>
    rw [jEq] at joined
    dsimp only at joined
    obtain ⟨liveA, ⟨s', s'Mem, hs', s'Id, s'N, s'G, s'C, s'E, s'InM, s'Fresh⟩, initAfter, syncAfter⟩ := joined
    have hs'' : sessionById after id = some s' := hs'
    rw [hs'']
    dsimp only [require, bind, Except.bind]
    cases linkCur : linkAt s' s'.current with
    | none => exact ⟨h, sync, by simp [atomicOutside, outside]⟩
    | some lk =>
      refine (printNewSessionResult_outcomes ..).mono (fun step ⟨eqSt, eqStatus⟩ => ?_) (fun _ err => by
        obtain ⟨_, _, rfl⟩ := err; exact ⟨h, sync, by simp [atomicOutside, outside]⟩)
      rw [eqSt]
      let attached := (Clients.attachNewSession g after inv cmd id).1.state
      obtain ⟨edit, framed, fields⟩ := attachNewSession_metadata g after inv cmd id
      have roster : attached.sessions = after.sessions.map edit := congrArg State.sessions framed
      have windows : attached.windows = after.windows := by simpa only using congrArg State.windows framed
      have memberMap := members_of_disposition_edit roster fields group.name
      have mapMem (s : Session) (mem : s ∈ after.sessions) : edit s ∈ attached.sessions :=
        roster.symm ▸ List.mem_map_of_mem mem
      have idOf (s : Session) : (edit s).id = s.id := by simpa only using congrArg Session.id (fields s)
      have groupOf (s : Session) : (edit s).group = s.group := by simpa only using congrArg Session.group (fields s)
      have linksOf (s : Session) : (edit s).links = s.links := by simpa only using congrArg Session.links (fields s)
      have nameOf : (edit s').name = s'.name := by simpa only using congrArg Session.name (fields s')
      have cwdOf : (edit s').cwd = s'.cwd := by simpa only using congrArg Session.cwd (fields s')
      have envOf : (edit s').environment = s'.environment := by simpa only using congrArg Session.environment (fields s')
      have retained (mid : Nat) (hm : group.initialMember = some mid) :
          ∃ s ∈ attached.sessions, s.id = mid ∧ s.group = some group.name ∧ s ∈ members attached group.name := by
        obtain ⟨s, mem, key, group, membership⟩ := initAfter mid hm
        exact ⟨edit s, mapMem s mem, (idOf s).trans key,
          (groupOf s).trans group, memberMap.symm ▸ List.mem_map_of_mem membership⟩
      refine ⟨eqStatus, attachNewSession_live liveA g inv cmd id,
        fun noCol => attachNewSession_synchronized
          (syncAfter (fun mid hm => (memEq1 group.name).trans (noCol mid hm))) g inv cmd id,
        sessionPath, panePath, dirEq, edit s', mapMem s' s'Mem,
        (idOf s').trans s'Id, nameOf.trans (s'N.trans n1),
        (groupOf s').trans s'G, memberMap.symm ▸ List.mem_map_of_mem s'InM,
        cwdOf.trans (s'C.trans c1), envOf.trans (s'E.trans e1), ?_, retained⟩
      intro noInit emptyM
      have freshRes := s'Fresh noInit ((memEq1 group.name).trans emptyM)
      have onlyMember : members attached group.name = [edit s'] := by
        simp only [memberMap, freshRes.2, List.map_cons, List.map_nil]
      refine ⟨onlyMember, createdLink,
        (linksOf s').symm ▸ (freshRes.1 ▸ l1 ▸ List.mem_cons_self), ?_⟩
      change ∃ w ∈ attached.windows, w.id = createdLink.window ∧
        ∃ p ∈ w.panes, p.startPath = panePath.getD sessionPath
      rw [windows]
      obtain ⟨w, hw, wid, p, hp, hpath⟩ := win1
      have wInAfter : ∃ w' ∈ after.windows, w'.id = createdLink.window ∧ ∃ p' ∈ w'.panes, p'.startPath = panePath.getD sessionPath := by
        have initNone : group.initialMember = none := by
          cases hm : group.initialMember with
          | none => rfl
          | some m => exact (noInit m hm).elim
        have afterWin : after.windows = state.windows := by
          have jWin : (joinSessionGroup state id group).1.windows = state.windows := by
            unfold joinSessionGroup
            simp only [initNone, Option.elim_none]
            have wApp : (appendMemberId state id group.name).1.windows = state.windows := by
              unfold appendMemberId
              cases sessionById state id with
              | none => rfl
              | some a =>
                unfold appendMember
                by_cases hg : a.group.isSome = true
                · simp [hg]
                · simp [hg]; rfl
            have s2New : sessionById (appendMemberId state id group.name).1 id =
                some { sCreated with group := some group.name, groupPosition := groupNextRank state group.name } := by
              dsimp only at id1 g1
              rw [appendMemberId_session_props live1.1.registry.sessionIds id group.name id, hId1]
              simp [id1, g1]
            have noPeer : (peers (appendMemberId state id group.name).1
                { sCreated with group := some group.name, groupPosition := groupNextRank state group.name }).find? (·.id != id) = none := by
              apply List.find?_eq_none.mpr
              intro q hq
              obtain ⟨qMem, qGrp⟩ := mem_members.mp hq
              have live2 := appendMemberId_live live1 id group.name
              obtain ⟨y, hy⟩ := find_key_exists (key := Session.id) ⟨q, qMem, rfl⟩
              have eqY := registryId_inj Session.id live2.1.registry.sessionIds (session_lookup hy).1 qMem (session_lookup hy).2
              subst y
              change sessionById (appendMemberId state id group.name).1 q.id = some q at hy
              rw [appendMemberId_session_props live1.1.registry.sessionIds id group.name q.id] at hy
              obtain ⟨q0, hq0, eqQ⟩ := Option.map_eq_some_iff.mp hy
              by_cases eqId : q0.id = id
              · have qId : q.id = q0.id := by rw [← eqQ]; split <;> rfl
                simp [qId.trans eqId]
              · have neq : (q0.id == id) = false := beq_false_of_ne eqId
                simp only [neq, Bool.false_and, Bool.false_eq_true, ite_false] at eqQ
                subst eqQ
                have inM : q0 ∈ members state group.name := mem_members.mpr ⟨(session_lookup hq0).1, qGrp⟩
                rw [memEq1, emptyM] at inM
                cases inM
            have s3Eq : (syncTo (appendMemberId state id group.name).1 id).1 = (appendMemberId state id group.name).1 := by
              unfold syncTo; rw [s2New]; dsimp only; rw [noPeer]
            have selWin (st0 : State) (s0 : Session) (idx : Nat) : (selectSlot st0 s0 idx).1.windows = st0.windows := by
              unfold selectSlot
              cases linkAt s0 idx with
              | none => rfl
              | some _ =>
                by_cases hc : (idx == s0.current) = true
                · simp [hc]
                · simp only [hc, Bool.false_eq_true, ite_false]
                  unfold select
                  simp only [hc, Bool.false_eq_true, ite_false]
                  rfl
            cases hf : sessionById (syncTo (appendMemberId state id group.name).1 id).1 id with
            | none => simp only [Option.bind_none, Option.getD_none]; rw [s3Eq, wApp]
            | some sx =>
              simp only [Option.bind_some]
              cases hh : sx.links.head? with
              | none => simp only [Option.map_none, Option.getD_none]; rw [s3Eq, wApp]
              | some lx =>
                simp only [Option.map_some, Option.getD_some]
                rw [selWin, s3Eq, wApp]
          rw [jEq] at jWin
          exact jWin
        rw [afterWin]
        exact ⟨w, hw, wid, p, hp, hpath⟩
      exact wInAfter

theorem checkGroupedSessionName_outcomes (st : State) (cmd : Parse.Cmd)
    (target : Find.FindState) (name : Option Bytes) :
    Outcomes (checkGroupedSessionName st cmd target name)
      (fun _ => ∀ n, name = some n → sessionByName st n = none) (OrdinaryFailure st) := by
  unfold checkGroupedSessionName
  cases name with
  | none =>
    dsimp only [Option.elim]
    split
    · exact Or.inr ⟨_, rfl⟩
    · simp [Outcomes]
  | some name =>
    cases found : sessionByName st name with
    | some other =>
      simp only [Option.elim, found, Option.isSome_some, Bool.and_true]
      split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨_, _, rfl⟩
    | none =>
      simp only [Option.elim, found, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false]
      intro n equal
      cases equal
      exact found

theorem newGroupedSession_options_live {st : State} (h : Live st) (g : Given) (inv : Invocation)
    (cmd : Parse.Cmd) (targetArg : Bytes) (target : Find.FindState) (name : Option Bytes)
    (available : ∀ n, name = some n → sessionByName st n = none) :
    Outcomes (groupCreationOptions g st inv cmd targetArg target name)
      (fun step => Live step.state) (fun error => Live (atomicOutside st error).state) := by
  unfold groupCreationOptions
  refine ((groupTarget_outcomes st targetArg target).mono (fun _ h => h)
    (fun _ failure => creationFailure_live h failure)).bind fun group _ => ?_
  let client := inv.client.bind (st.clients[·]?)
  by_cases attach : (!has cmd 'd' && client.any (!·.control)) = true
  · simp only [client] at attach
    simp only [attach, ite_true]
    exact h
  · simp only [client] at attach
    simp only [attach]
    refine ((sessionDimensions_outcomes g st cmd inv).mono (fun _ h => h)
      (fun _ failure => creationFailure_live h failure)).bind fun size _ => ?_
    cases name with
    | none =>
      exact createGroupedSession_live h g inv cmd group _ _ size (prefixedName_spec st group.stem).1
        (prefixedName_spec st group.stem).2 (target.session.bind (sessionById st))
    | some name =>
      exact createGroupedSession_live h g inv cmd group _ _ size (Nat.le_refl _)
        (available name rfl) (target.session.bind (sessionById st))

theorem newGroupedSession_spec (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (targetArg : Bytes)
    (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st) :
    let step := newGroupedSession g st inv cmd targetArg
    WellFormed step.state ∧ GroupsOK step.state ∧
      (Synchronized step.state ∨ NewSessionGroupCollision g st inv targetArg) ∧
      (step.status = .ok →
        ∃ target group sessionPath panePath,
          resolve g st inv (some targetArg) .session { canFail := true } = .ok target ∧
          GroupTargetSpec st targetArg target group ∧
          sessionDirectories g st inv cmd (target.session.bind (sessionById st)) = .ok (sessionPath, panePath) ∧
          ∃ s' ∈ step.state.sessions,
            s'.group = some group.name ∧ s' ∈ members step.state group.name ∧
            s'.cwd = sessionPath ∧ s'.environment = newSessionEnvironment g st inv cmd ∧
            ((∀ mid, group.initialMember = some mid → False) → members st group.name = [] →
              members step.state group.name = [s'] ∧
              ∃ l ∈ s'.links, ∃ w ∈ step.state.windows, w.id = l.window ∧
                ∃ p ∈ w.panes, p.startPath = panePath.getD sessionPath) ∧
            (∀ mid, group.initialMember = some mid →
              ∃ init' ∈ step.state.sessions, init'.id = mid ∧ init'.group = some group.name ∧
                init' ∈ members step.state group.name)) := by
  let before := live_nil wf groups
  let P (step : Step) : Prop :=
    Live step.state ∧
    (Synchronized step.state ∨ NewSessionGroupCollision g st inv targetArg) ∧
    (step.status = .ok →
      ∃ target group sessionPath panePath,
        resolve g st inv (some targetArg) .session { canFail := true } = .ok target ∧
        GroupTargetSpec st targetArg target group ∧
        sessionDirectories g st inv cmd (target.session.bind (sessionById st)) = .ok (sessionPath, panePath) ∧
        ∃ s' ∈ step.state.sessions,
          s'.group = some group.name ∧ s' ∈ members step.state group.name ∧
          s'.cwd = sessionPath ∧ s'.environment = newSessionEnvironment g st inv cmd ∧
          ((∀ mid, group.initialMember = some mid → False) → members st group.name = [] →
            members step.state group.name = [s'] ∧
            ∃ l ∈ s'.links, ∃ w ∈ step.state.windows, w.id = l.window ∧
              ∃ p ∈ w.panes, p.startPath = panePath.getD sessionPath) ∧
          (∀ mid, group.initialMember = some mid →
            ∃ init' ∈ step.state.sessions, init'.id = mid ∧ init'.group = some group.name ∧
              init' ∈ members step.state group.name))
  have ofFail : ∀ e, OrdinaryFailure st e → P (atomicOutside st e) := by
    intro e oe
    rcases oe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨before, Or.inl sync, by simp [atomicOutside, Sessions.failure]⟩
    · exact ⟨before, Or.inl sync, by simp [atomicOutside, outside]⟩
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
        exact ⟨before, Or.inl sync, by simp⟩
  have full : P (newGroupedSession g st inv cmd targetArg) := by
    unfold newGroupedSession
    apply fin
    refine ((resolve_outcomes g st inv (some targetArg) .session { canFail := true }).mono
      (fun _ h => h) ofFail).bind_eq fun target resEq _ => ?_
    by_cases invalid : (!(positionals cmd).isEmpty || has cmd 'n') = true
    · simp only [invalid, ite_true]
      exact ⟨before, Or.inl sync, by simp [atomicOutside, error, Sessions.failure]⟩
    · simp only [invalid, Bool.false_eq_true, ite_false]
      refine ((useName_outcomes ..).mono (fun _ h => h) ofFail).bind fun name _ => ?_
      refine ((checkGroupedSessionName_outcomes st cmd target name).mono (fun _ h => h) ofFail).bind fun () available => ?_
      unfold groupCreationOptions
      refine ((groupTarget_outcomes st targetArg target).mono (fun _ h => h) ofFail).bind fun group gtSpec => ?_
      let client := inv.client.bind (st.clients[·]?)
      by_cases attach : (!has cmd 'd' && client.any (!·.control)) = true
      · simp only [client] at attach
        simp only [attach, ite_true]
        exact ⟨before, Or.inl sync, by simp [atomicOutside, outside]⟩
      · simp only [client] at attach
        simp only [attach, Bool.false_eq_true, ite_false]
        refine ((sessionDimensions_outcomes g st cmd inv).mono (fun _ h => h) ofFail).bind fun size _ => ?_
        have initSpec : ∀ mid, group.initialMember = some mid →
            ∃ init, sessionById st mid = some init ∧ init.group = none := by
          intro mid hm
          unfold GroupTargetSpec at gtSpec
          cases ht : target.session.bind (sessionById st) with
          | none =>
            rw [ht] at gtSpec
            dsimp only at gtSpec
            by_cases ex : (!(members st targetArg).isEmpty) = true
            · simp only [ex, ite_true] at gtSpec
              rw [gtSpec] at hm; cases hm
            · simp only [ex, Bool.false_eq_true, ite_false] at gtSpec
              rw [gtSpec.2] at hm; cases hm
          | some s =>
            rw [ht] at gtSpec
            dsimp only at gtSpec
            cases sg : s.group with
            | some gn => rw [sg] at gtSpec; dsimp only at gtSpec; rw [gtSpec] at hm; cases hm
            | none =>
              rw [sg] at gtSpec
              dsimp only at gtSpec
              rw [gtSpec] at hm
              have midEq : s.id = mid := Option.some.inj hm
              cases hts : target.session with
              | none => simp [hts] at ht
              | some sid =>
                simp only [hts, Option.bind_some] at ht
                have sidEq : s.id = sid := (session_lookup ht).2
                exact ⟨s, midEq ▸ sidEq ▸ ht, sg⟩
        have syncOrCol : ∀ s' : State, ((∀ mid, group.initialMember = some mid → members st group.name = []) → Synchronized s') →
            Synchronized s' ∨ NewSessionGroupCollision g st inv targetArg := by
          intro s' hSync
          by_cases emptyInit : ∀ mid, group.initialMember = some mid → members st group.name = []
          · exact Or.inl (hSync emptyInit)
          · right
            have exBad : ∃ mid, group.initialMember = some mid ∧ members st group.name ≠ [] := by
              exact Classical.byContradiction fun no =>
                emptyInit (fun mid hm => Classical.byContradiction fun ne => no ⟨mid, hm, ne⟩)
            obtain ⟨mid, hm, nonEmpty⟩ := exBad
            unfold GroupTargetSpec at gtSpec
            cases ht : target.session.bind (sessionById st) with
            | none =>
              rw [ht] at gtSpec
              dsimp only at gtSpec
              by_cases ex : (!(members st targetArg).isEmpty) = true
              · simp only [ex, ite_true] at gtSpec
                rw [gtSpec] at hm; cases hm
              · simp only [ex, Bool.false_eq_true, ite_false] at gtSpec
                rw [gtSpec.2] at hm; cases hm
            | some s =>
              rw [ht] at gtSpec
              dsimp only at gtSpec
              cases sg : s.group with
              | some gn => rw [sg] at gtSpec; dsimp only at gtSpec; rw [gtSpec] at hm; cases hm
              | none =>
                rw [sg] at gtSpec
                dsimp only at gtSpec
                rw [gtSpec] at nonEmpty
                cases hmem : members st s.name with
                | nil => exact (nonEmpty hmem).elim
                | cons m _ =>
                  have mInfo := mem_members.mp (hmem ▸ List.mem_cons_self)
                  exact ⟨target, s, resEq, ht, sg, m, mInfo.1, mInfo.2⟩
        have wrap (id : Nat) (n : Bytes) (fresh : st.nextSession ≤ id) (unused : sessionByName st n = none) :
            Outcomes (createGroupedSession g st inv cmd group id n size groupEventName (target.session.bind (sessionById st)))
              P (fun e => P (atomicOutside st e)) := by
          refine (createGroupedSession_spec before sync g inv cmd group id n size fresh unused
            (target.session.bind (sessionById st)) initSpec).mono (fun step hs => ?_) (fun e ⟨hl, hsy, hne⟩ => ?_)
          · obtain ⟨okSt, lv, sy, sp, pp, dEq, s', s'm, _, _, s'g, s'in, s'c, s'e, s'fr, s'init⟩ := hs
            exact ⟨lv, syncOrCol step.state sy, fun _ =>
              ⟨target, group, sp, pp, resEq, gtSpec, dEq, s', s'm, s'g, s'in, s'c, s'e, s'fr, s'init⟩⟩
          · exact ⟨hl, Or.inl hsy, fun isOk => (hne isOk).elim⟩
        cases name with
        | none =>
          exact wrap _ _ (prefixedName_spec st group.stem).1 (prefixedName_spec st group.stem).2
        | some n =>
          exact wrap _ n (Nat.le_refl _) (available n rfl)
  exact ⟨full.1.1.close, full.1.2, full.2.1, full.2.2⟩

theorem newGroupedSession_preserves (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (targetArg : Bytes)
    (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st) :
    WellFormed (newGroupedSession g st inv cmd targetArg).state ∧
      GroupsOK (newGroupedSession g st inv cmd targetArg).state ∧
      (Synchronized (newGroupedSession g st inv cmd targetArg).state ∨
        NewSessionGroupCollision g st inv targetArg) :=
  let h := newGroupedSession_spec g st inv cmd targetArg wf groups sync
  ⟨h.1, h.2.1, h.2.2.1⟩

end Tmuxspec.Server.Groups
