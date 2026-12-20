import Tmuxspec.Server.ExecGroupsOKThm
import Tmuxspec.Server.ExecDispositionThm

namespace Tmuxspec.Server.Exec

open Groups Sessions

theorem decideDispositionPublication_iff_of_groupsOK {before after : State}
    (groups : GroupsOK before) :
    @decide _ (decideDispositionPublication before after) = true ↔
      Server.WellFormed after ∧ GroupsOK after ∧
        ∀ a ∈ after.sessions, ∀ b ∈ after.sessions, a.group.isSome = true →
          a.group = b.group → a.links ≠ b.links →
          ∃ oldA ∈ before.sessions, ∃ oldB ∈ before.sessions,
            dispositionGroupEntry oldA = dispositionGroupEntry a ∧
            dispositionGroupEntry oldB = dispositionGroupEntry b ∧ oldA.links ≠ oldB.links := by
  rw [@decide_eq_true_iff _ (decideDispositionPublication before after)]
  constructor
  · rintro ⟨valid, checked⟩
    refine ⟨valid, (dispositionGroups_preserves checked).1 groups, ?_⟩
    intro a ha b hb named same unequal
    rcases checked a ha b hb named same with pair | ⟨oldA, ma, oldB, mb, ea, eb, prior⟩
    · exact (unequal pair.2).elim
    · refine ⟨oldA, ma, oldB, mb, ea, eb, ?_⟩
      rcases prior with unequalBefore | copies
      · exact unequalBefore
      · intro eq
        exact unequal (copies.1.trans (eq.trans copies.2.symm))
  · rintro ⟨valid, groupAfter, checked⟩
    refine ⟨valid, ?_⟩
    intro a ha b hb named same
    by_cases links : a.links = b.links
    · exact Or.inl ⟨fun ne => groupAfter a ha b hb ne named same, links⟩
    · obtain ⟨oldA, ma, oldB, mb, ea, eb, prior⟩ := checked a ha b hb named same links
      exact Or.inr ⟨oldA, ma, oldB, mb, ea, eb, Or.inl prior⟩

theorem decideDispositionPublication_rekey_iff {before after : State}
    (valid : Server.WellFormed before) (groups : GroupsOK before)
    (afterValid : Server.WellFormed after)
    (entries : ∀ row ∈ after.sessions, ∃ old ∈ before.sessions,
      dispositionGroupEntry old = dispositionGroupEntry row) :
    @decide _ (decideDispositionPublication before after) = true ↔
      ∀ a ∈ after.sessions, ∀ b ∈ after.sessions, a.group.isSome = true → a.group = b.group →
        ∀ oldA ∈ before.sessions, ∀ oldB ∈ before.sessions,
          dispositionGroupEntry oldA = dispositionGroupEntry a →
          dispositionGroupEntry oldB = dispositionGroupEntry b →
          oldA.links = oldB.links → a.links = b.links := by
  rw [decideDispositionPublication_iff_of_groupsOK groups]
  constructor
  · rintro ⟨_, _, accepted⟩ a ha b hb named same oldA ma oldB mb ea eb equal
    apply Classical.byContradiction
    intro unequal
    obtain ⟨priorA, pa, priorB, pb, fa, fb, different⟩ := accepted a ha b hb named same unequal
    have sa := registryId_inj Session.id valid.toRegistryWF.sessionIds ma pa
      (congrArg Prod.fst (ea.trans fa.symm))
    have sb := registryId_inj Session.id valid.toRegistryWF.sessionIds mb pb
      (congrArg Prod.fst (eb.trans fb.symm))
    apply different
    rwa [← sa, ← sb]
  · intro keep
    have groupsAfter : GroupsOK after := by
      intro a ha b hb different named same
      obtain ⟨oldA, ma, ea⟩ := entries a ha
      obtain ⟨oldB, mb, eb⟩ := entries b hb
      simp only [dispositionGroupEntry, Prod.mk.injEq] at ea eb
      exact fun eq => groups oldA ma oldB mb
        (fun eq => different (ea.1.symm.trans (eq.trans eb.1)))
        (ea.2.1.symm ▸ named) (ea.2.1.trans (same.trans eb.2.1.symm))
        (ea.2.2.1.trans (eq.trans eb.2.2.1.symm))
    refine ⟨afterValid, groupsAfter, ?_⟩
    intro a ha b hb named same unequal
    obtain ⟨oldA, ma, ea⟩ := entries a ha
    obtain ⟨oldB, mb, eb⟩ := entries b hb
    exact ⟨oldA, ma, oldB, mb, ea, eb, fun eq =>
      unequal (keep a ha b hb named same oldA ma oldB mb ea eb eq)⟩

theorem DispositionGroups.refl (st : State) : DispositionGroups st st :=
  fun a ha b hb _ _ => Or.inr ⟨a, ha, b, hb, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem DispositionGroups.trans {before middle after : State}
    (first : DispositionGroups before middle) (last : DispositionGroups middle after) :
    DispositionGroups before after := by
  intro a ha b hb named same
  rcases last a ha b hb named same with direct | ⟨midA, ma, midB, mb, ea, eb, old⟩
  · exact Or.inl direct
  · have namedMid : midA.group.isSome = true := by
      rw [show midA.group = a.group from congrArg (fun row => row.2.1) ea]
      exact named
    have sameMid : midA.group = midB.group := by
      rw [show midA.group = a.group from congrArg (fun row => row.2.1) ea,
        show midB.group = b.group from congrArg (fun row => row.2.1) eb]
      exact same
    rcases first midA ma midB mb namedMid sameMid with direct | ⟨oldA, oa, oldB, ob, fa, fb, prior⟩
    · rcases old with diff | equal
      · exact (diff direct.2).elim
      · refine Or.inl ⟨?_, equal.1.trans (direct.2.trans equal.2.symm)⟩
        have ida : midA.id = a.id := congrArg Prod.fst ea
        have idb : midB.id = b.id := congrArg Prod.fst eb
        have posa : midA.groupPosition = a.groupPosition := congrArg (fun row => row.2.2.1) ea
        have posb : midB.groupPosition = b.groupPosition := congrArg (fun row => row.2.2.1) eb
        intro ne
        simpa only [dispositionGroupEntry, posa, posb] using
          (direct.1 (fun eq => ne (ida.symm.trans (eq.trans idb))))
    · refine Or.inr ⟨oldA, oa, oldB, ob, fa.trans ea, fb.trans eb, ?_⟩
      rcases prior with diff | equal
      · exact Or.inl diff
      · rcases old with diff | copies
        · exact Or.inl (fun eq => diff (equal.1.trans (eq.trans equal.2.symm)))
        · exact Or.inr ⟨copies.1.trans equal.1, copies.2.trans equal.2⟩

private def renumberedLinks (g : Given) (st : State) (row : Session) : List Winlink :=
  let base := baseIndex g st row
  if row.links.length > maxIndex - base + 1 then row.links else newLinkIndices row.links base

private theorem renumberedLinks_window_ids (g : Given) (st : State) (row : Session) :
    (renumberedLinks g st row).map Winlink.window = row.links.map Winlink.window := by
  have keys (links : List Winlink) (base : Nat) :
      (newLinkIndices links base).map Winlink.window = links.map Winlink.window := by
    induction links generalizing base with
    | nil => rfl
    | cons link rest ih =>
      simp only [newLinkIndices, List.zipIdx_cons, List.map_cons]
      exact congrArg (link.window :: ·) (ih (base + 1))
  unfold renumberedLinks
  dsimp only
  split
  · rfl
  · exact keys _ _

private theorem renumberPeers_link_lookup (g : Given) (rows : List Session) (st : State)
    (ids : (st.sessions.map Session.id).Nodup)
    (members : ∀ row ∈ rows, row ∈ st.sessions) (unique : (rows.map Session.id).Nodup) (sid : Nat) :
    sessionLinks (rows.foldl (renumberOne g) st) sid =
      match rows.find? (·.id == sid) with
      | some row => some (renumberedLinks g st row)
      | none => sessionLinks st sid := by
  induction rows generalizing st with
  | nil => rfl
  | cons head tail ih =>
    have headMem := members head List.mem_cons_self
    have different := (List.nodup_cons.mp unique).1
    let mid := renumberOne g st head
    have idsMid : (mid.sessions.map Session.id).Nodup := by
      rw [sessionIds_of_roster_eq (roster_renumberOne_of_nodup g ids headMem rfl)]
      exact ids
    have remain (row : Session) (mem : row ∈ tail) : row ∈ mid.sessions :=
      (renumberOne_other g st head row (fun eq => different (eq ▸ List.mem_map_of_mem mem))).mpr
        (members row (List.mem_cons_of_mem head mem))
    rw [List.foldl_cons, ih mid idsMid remain (List.nodup_cons.mp unique).2]
    cases found : tail.find? (·.id == sid) with
    | none =>
      simp only [List.find?_cons, found]
      rw [renumberOne_links_spec g ids headMem sid]
      by_cases eq : sid = head.id
      · subst sid
        simp only [beq_self_eq_true, renumberedLinks, ite_true]
      · simp only [beq_false_of_ne (Ne.symm eq), ite_eq_right eq]
    | some row =>
      obtain ⟨mem, eq⟩ := find_some_key (key := Session.id) found
      have noHead : (head.id == sid) = false := beq_false_of_ne fun same =>
        different (same.symm ▸ eq ▸ List.mem_map_of_mem mem)
      simp only [List.find?_cons, noHead, Bool.false_eq_true, ite_false, found]
      unfold renumberedLinks baseIndex optionNumber
      rw [renumberOne_options]

private theorem renumberPeer_member_iff {st : State} {anchor a b : Session}
    (anchorMem : anchor ∈ st.sessions) (ha : a ∈ st.sessions) (hb : b ∈ st.sessions)
    (named : a.group.isSome = true) (same : a.group = b.group) :
    a ∈ peers st anchor ↔ b ∈ peers st anchor := by
  rw [mem_peers_iff anchorMem, mem_peers_iff anchorMem]
  have sameNamed : b.group.isSome = true := same ▸ named
  constructor
  · rintro ⟨_, ⟨none, rfl⟩ | ⟨group, peer⟩⟩
    · simp [none] at named
    · exact ⟨hb, Or.inr ⟨group, same.symm.trans peer⟩⟩
  · rintro ⟨_, ⟨none, rfl⟩ | ⟨group, peer⟩⟩
    · simp [none] at sameNamed
    · exact ⟨ha, Or.inr ⟨group, same.trans peer⟩⟩

theorem renumberGroup_dispositionGroups_of_guard {g : Given} {st : State} {orphans : List Nat}
    (valid : Live st orphans) (guarded : g.guardGroupRenumber = true)
    (sid : Nat) :
    DispositionGroups st (renumberGroup g st sid) := by
  classical
  have final := renumberGroup_open_guarded (g := g) valid sid (Or.inr guarded)
  have roster := roster_renumberGroup_of_nodup g valid.1.registry.sessionIds sid
  unfold renumberGroup
  cases found : sessionById st sid with
  | none => exact DispositionGroups.refl st
  | some anchor =>
    cases blocked : (optionNumber g st (.session sid) "renumber-windows" == 0 ||
        (g.guardGroupRenumber && renumberConflict g st anchor)) with
    | true =>
      simp only [blocked, ite_true]
      exact DispositionGroups.refl st
    | false =>
      simp only [blocked, Bool.false_eq_true, ite_false]
      let rows := peers st anchor
      let next := rows.foldl (renumberOne g) st
      have ran : renumberGroup g st sid = next := by
        simp only [next, rows, renumberGroup, found, blocked, Bool.false_eq_true, ite_false]
      have wf := ran ▸ final.1.registry
      have groups := ran ▸ final.2
      have rosterNext := ran ▸ roster
      have enabled : renumberConflict g st anchor = false := by
        simpa only [guarded, Bool.true_and, Bool.or_eq_false_iff] using
          (Bool.or_eq_false_iff.mp blocked).2
      have anchorMem := (session_lookup found).1
      have members (a : Session) (ha : a ∈ rows) : a ∈ st.sessions :=
        ((mem_peers_iff anchorMem).mp ha).1
      have unique : (rows.map Session.id).Nodup := by
        unfold rows peers
        cases group : anchor.group with
        | none => simp
        | some name =>
          simp only [Option.elim_some]
          apply ((members_perm st name).map Session.id).nodup_iff.mpr
          exact (List.filter_sublist.map Session.id).nodup valid.1.registry.sessionIds
      have base (a : Session) (ha : a ∈ rows) :
          baseIndex g st a = baseIndex g st anchor := by
        have clear := Bool.eq_false_iff.mpr (List.any_eq_false.mp enabled a ha)
        exact beq_iff_eq.mp (by simpa using (Bool.or_eq_false_iff.mp clear).2)
      have newLinks {a old : Session} (after : a ∈ next.sessions)
          (prior : sessionById st a.id = some old) :
          a.links = if old ∈ rows then renumberedLinks g st old else old.links := by
        have row := renumberPeers_link_lookup g rows st valid.1.registry.sessionIds members unique a.id
        change sessionLinks next a.id = _ at row
        rw [sessionLinks_of_mem wf after] at row
        cases picked : rows.find? (·.id == a.id) with
        | none =>
          have absent : old ∉ rows :=
            fun mem => find_none_key picked old mem (session_lookup prior).2
          simpa only [picked, sessionLinks, prior, Option.map_some, Option.some.injEq, if_neg absent] using row
        | some candidate =>
          obtain ⟨mem, id⟩ := find_some_key (key := Session.id) picked
          have equal := registryId_inj Session.id valid.1.registry.sessionIds (members candidate mem)
            (session_lookup prior).1 (id.trans (session_lookup prior).2.symm)
          subst candidate
          simpa only [picked, Option.some.injEq, if_pos mem] using row
      have entry {a old : Session} (ia : old.id = a.id) (ga : old.group = a.group)
          (pa : old.groupPosition = a.groupPosition)
          (links : a.links = if old ∈ rows then renumberedLinks g st old else old.links) :
          dispositionGroupEntry old = dispositionGroupEntry a := by
        unfold dispositionGroupEntry
        rw [ia, ga, pa, links]
        split
        · rw [renumberedLinks_window_ids]
        · rfl
      intro a ha b hb named same
      by_cases different : a.links ≠ b.links
      · obtain ⟨oldA, ma, pa, ia, ga, posa⟩ := session_of_roster valid.1.registry rosterNext ha
        obtain ⟨oldB, mb, pb, ib, gb, posb⟩ := session_of_roster valid.1.registry rosterNext hb
        have linkA := newLinks ha pa
        have linkB := newLinks hb pb
        refine Or.inr ⟨oldA, ma, oldB, mb, entry ia ga posa linkA, entry ib gb posb linkB, Or.inl ?_⟩
        intro equal
        apply different
        have both := renumberPeer_member_iff anchorMem ma mb (ga.symm ▸ named) (ga.trans (same.trans gb.symm))
        by_cases member : oldA ∈ rows
        · have memberB := both.mp member
          rw [linkA, linkB, if_pos member, if_pos memberB]
          unfold renumberedLinks
          rw [base oldA member, base oldB memberB, equal]
        · have absent : oldB ∉ rows := fun m => member (both.mpr m)
          simpa only [linkA, linkB, if_neg member, if_neg absent] using equal
      · exact Or.inl ⟨fun ne => groups a ha b hb ne named same, Classical.byContradiction different⟩

theorem renumberGroup_accepts_of_guard {g : Given} {st : State}
    (valid : Server.WellFormed st) (groups : GroupsOK st) (guarded : g.guardGroupRenumber = true)
    (sid : Nat) :
    @decide _ (decideDispositionPublication st (renumberGroup g st sid)) = true := by
  let live := live_nil valid groups
  have final := renumberGroup_open_guarded (g := g) live sid (Or.inr guarded)
  exact @decide_eq_true _ (decideDispositionPublication st (renumberGroup g st sid))
    ⟨final.1.close, renumberGroup_dispositionGroups_of_guard live guarded sid⟩

theorem renumberGroupFold_accepts_of_guard {g : Given} {st : State}
    (valid : Server.WellFormed st) (groups : GroupsOK st) (guarded : g.guardGroupRenumber = true)
    (visits : List Nat) :
    @decide _ (decideDispositionPublication st (visits.foldl (renumberGroup g) st)) = true := by
  induction visits generalizing st with
  | nil =>
    apply (@decide_eq_true _ (decideDispositionPublication st st))
    exact ⟨valid, DispositionGroups.refl st⟩
  | cons sid rest ih =>
    let mid := renumberGroup g st sid
    let after := rest.foldl (renumberGroup g) mid
    have first := @of_decide_eq_true _ (decideDispositionPublication st mid)
      (renumberGroup_accepts_of_guard valid groups guarded sid)
    have midGroups := (dispositionGroups_preserves first.2).1 groups
    have final := @of_decide_eq_true _ (decideDispositionPublication mid after)
      (ih first.1 midGroups)
    exact @decide_eq_true _ (decideDispositionPublication st after) ⟨final.1, first.2.trans final.2⟩

theorem dispositionGroups_of_unchanged_links {before after : State}
    (kept : Clients.GroupsPreserved before after) : DispositionGroups before after := by
  intro a ha b hb _ _
  obtain ⟨oldA, ma, ia, ga, pa, la⟩ := kept a ha
  obtain ⟨oldB, mb, ib, gb, pb, lb⟩ := kept b hb
  refine Or.inr ⟨oldA, ma, oldB, mb, ?_, ?_, Or.inr ⟨la, lb⟩⟩
  · simp [dispositionGroupEntry, ia, ga, pa, la]
  · simp [dispositionGroupEntry, ib, gb, pb, lb]

private theorem destroyGroup_keeps_links (state : State) (s : Session) (pin : Option Nat)
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    Outcomes (destroyGroup state s pin dispose)
      (fun out => Clients.GroupsPreserved state out.1) (fun _ => True) := by
  have removed (st : State) (row : Session) :
      Clients.GroupsPreserved st (destroyMember st row pin).1 := by
    intro a ha
    rw [destroyMember_sessions] at ha
    obtain ⟨old, hm, rfl⟩ := List.mem_map.mp ha
    exact ⟨old, (List.mem_filter.mp hm).1, rfl, rfl, rfl, rfl⟩
  have visit (st : State) (id : Nat) :
      Outcomes (destroyCandidate pin st id dispose)
        (fun out => Clients.GroupsPreserved st out.1) (fun _ => True) := by
    unfold destroyCandidate
    cases lookup : sessionById st id with
    | none => exact Clients.GroupsPreserved.refl _
    | some row =>
      cases dispose with
      | none =>
        dsimp only
        split
        · trivial
        · exact removed st row
      | some run =>
        let first : Clients.GroupsPreserved st (run st row.id pin).1 :=
          dispositionFrame_survivors (contract st row.id pin).1
        dsimp only [completeDisposition]
        split
        · exact first
        · exact first.trans (removed _ _)
  have fold (candidates : List Session) (acc : State × List Event) :
      Outcomes (candidates.foldlM (fun (st, events) victim => do
          let (next, emitted) ← destroyCandidate pin st victim.id dispose
          return (next, events ++ emitted)) acc)
        (fun out => Clients.GroupsPreserved acc.1 out.1) (fun _ => True) := by
    induction candidates generalizing acc with
    | nil => exact Clients.GroupsPreserved.refl _
    | cons row rest ih =>
      obtain ⟨st, events⟩ := acc
      rw [List.foldlM_cons]
      have first : Outcomes (do
          let (next, emitted) ← destroyCandidate pin st row.id dispose
          return (next, events ++ emitted))
          (fun out => Clients.GroupsPreserved st out.1) (fun _ => True) :=
        (visit st row.id).bind fun ⟨_, _⟩ kept => kept
      exact first.bind fun next kept =>
        (ih next).mono (fun _ last => kept.trans last) (fun _ h => h)
  exact fold (peers state s) (state, [])

def OtherGroupLinks (before after : State) (edited : Option Bytes) : Prop :=
  ∀ a ∈ after.sessions, a.group ≠ edited →
    ∃ old ∈ before.sessions, dispositionGroupEntry old = dispositionGroupEntry a ∧ a.links = old.links

theorem OtherGroupLinks.refl (st : State) (edited : Option Bytes) : OtherGroupLinks st st edited :=
  fun a ha _ => ⟨a, ha, rfl, rfl⟩

theorem OtherGroupLinks.trans {a b c : State} {edited : Option Bytes}
    (first : OtherGroupLinks a b edited) (last : OtherGroupLinks b c edited) :
    OtherGroupLinks a c edited := by
  intro row mem other
  obtain ⟨mid, hm, midEq, links⟩ := last row mem other
  have group := congrArg (fun x => x.2.1) midEq
  obtain ⟨old, ho, oldEq, prev⟩ := first mid hm (fun h => other (group.symm.trans h))
  exact ⟨old, ho, oldEq.trans midEq, links.trans prev⟩

theorem OtherGroupLinks.replace {st : State} {row : Session} :
    OtherGroupLinks st (replaceSession st row) row.group := by
  intro a mem other
  rcases replaceSession_member_cases mem with rfl | ⟨old, _⟩
  · exact (other rfl).elim
  · exact ⟨a, old, rfl, rfl⟩

theorem shuffleLinks_otherGroupLinks {st out : State} {s shifted : Session} {idx : Nat}
    {key : Nat → Nat} {anchor : Option Winlink} {first : Bool}
    (before : Live st) (member : s ∈ st.sessions)
    (done : shuffleLinks st s anchor first = some (out, shifted, idx, key)) :
    OtherGroupLinks st out s.group := by
  have info := shuffleLinks_roster_options before member done
  have liveOut := (shuffleLinks_preserves before member done).1
  intro a ha other
  obtain ⟨old, oldMem, found, oldID, oldGroup, oldPos⟩ :=
    session_of_roster before.1.registry info.1 ha
  have ne : a.id ≠ s.id := by
    intro equal
    have self := registryId_inj Session.id before.1.registry.sessionIds oldMem member (oldID.trans equal)
    subst old
    exact other oldGroup.symm
  have links := info.2.2.2.2 a.id ne
  rw [sessionLinks_of_mem liveOut.1.registry ha, show sessionLinks st a.id = some old.links by
    simp [sessionLinks, found]] at links
  have eq := Option.some.inj links
  exact ⟨old, oldMem, by simp [dispositionGroupEntry, oldID, oldGroup, oldPos, eq], eq⟩

theorem syncFrom_dispositionGroups {before st : State} {s : Session} {pin : Option Nat}
    {orphans : List Nat} (live : Live st orphans) (found : sessionById st s.id = some s)
    (pinned : ∀ w, pin = some w → w ∈ orphans)
    (kept : OtherGroupLinks before st s.group) :
    DispositionGroups before (syncFrom st s.id pin).1 := by
  have roster := roster_syncFrom live.1 s.id pinned
  have reg := (syncFrom_open (sid := s.id) live.1 pinned).registry
  have groups := syncFrom_groupsOK live.1 live.2 s.id pinned
  have sMem := (session_lookup found).1
  have copied {a : Session} (ha : a ∈ (syncFrom st s.id pin).1.sessions) :
      ∃ prior ∈ st.sessions, prior.id = a.id ∧ prior.group = a.group ∧
        prior.groupPosition = a.groupPosition ∧
        a.links = if prior ∈ peers st s then s.links else prior.links := by
    classical
    obtain ⟨prior, mem, lookup, id, group, pos⟩ := session_of_roster live.1.registry roster ha
    refine ⟨prior, mem, id, group, pos, ?_⟩
    have links := syncFrom_sessionLinks live.1 found pinned a.id
    rw [sessionLinks_of_mem reg ha, show sessionLinks st a.id = some prior.links by simp [sessionLinks, lookup]] at links
    simp only [Option.map_some, Option.some.injEq] at links
    have chosen : ((peers st s).any (·.id == a.id) = true) ↔ prior ∈ peers st s := by
      constructor
      · intro h
        obtain ⟨peer, hp, eq⟩ := List.any_eq_true.mp h
        have same := registryId_inj Session.id live.1.registry.sessionIds ((mem_peers_iff sMem).mp hp).1
          mem ((beq_iff_eq.mp eq).trans id.symm)
        exact same ▸ hp
      · intro h
        exact List.any_eq_true.mpr ⟨prior, h, beq_iff_eq.mpr id⟩
    simpa only [chosen] using links
  intro a ha b hb named same
  obtain ⟨x, hx, xa, xg, xp, xl⟩ := copied ha
  obtain ⟨y, hy, yb, yg, yp, yl⟩ := copied hb
  have namedX : x.group.isSome = true := xg.symm ▸ named
  have namedY : y.group.isSome = true := yg.symm ▸ (same ▸ named)
  have peer {row : Session} (mem : row ∈ st.sessions) (named : row.group.isSome = true) :
      row ∈ peers st s ↔ row.group = s.group := by
    rw [mem_peers_iff sMem]
    cases sg : s.group with
    | none =>
      have present : row.group ≠ none := Option.isSome_iff_ne_none.mp named
      have different : row ≠ s := fun eq => present (eq.symm ▸ sg)
      simp [present, different]
    | some key => simp [mem]
  have peersX := peer hx namedX
  have peersY := peer hy namedY
  by_cases group : x.group = s.group
  · have groupY : y.group = s.group := yg.trans (same.symm.trans (xg.symm.trans group))
    rw [if_pos (peersX.mpr group)] at xl
    rw [if_pos (peersY.mpr groupY)] at yl
    exact Or.inl ⟨fun ne => groups a ha b hb ne named same, xl.trans yl.symm⟩
  · have groupY : y.group ≠ s.group := fun h => group (xg.trans (same.trans (yg.symm.trans h)))
    rw [if_neg (fun h => group (peersX.mp h))] at xl
    rw [if_neg (fun h => groupY (peersY.mp h))] at yl
    obtain ⟨oldA, ma, ea, la⟩ := kept x hx group
    obtain ⟨oldB, mb, eb, lb⟩ := kept y hy groupY
    exact Or.inr ⟨oldA, ma, oldB, mb, ea.trans (by simp [dispositionGroupEntry, xa, xg, xp, xl]),
      eb.trans (by simp [dispositionGroupEntry, yb, yg, yp, yl]), Or.inr ⟨xl.trans la, yl.trans lb⟩⟩

theorem detachLink_dispositionGroups {st : State} {s : Session} {link : Winlink}
    {pin : Option Nat} {orphans : List Nat} (before : Live st orphans)
    (member : s ∈ st.sessions) (hosted : link ∈ s.links)
    (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    Outcomes (detachLink st s link pin dispose)
      (fun out => Live out.1 orphans ∧ DispositionGroups st out.1) DeferredOutside := by
  have valid := detachLink_outcomes before member hosted pinned dispose contract
  refine outcomes_and valid (show Outcomes (detachLink st s link pin dispose)
    (fun out => DispositionGroups st out.1) DeferredOutside from ?_)
  unfold detachLink at valid ⊢
  by_cases only : s.links.length = 1
  · simp only [only, beq_self_eq_true, ite_true] at valid ⊢
    have kept := destroyGroup_keeps_links st s pin dispose contract
    cases ran : destroyGroup st s pin dispose with
    | error failed => simpa only [ran, Outcomes] using valid
    | ok out =>
      rw [ran] at kept
      exact dispositionGroups_of_unchanged_links kept
  · have many : (s.links.length == 1) = false := beq_false_of_ne only
    simp only [many, Bool.false_eq_true, ite_false]
    let localState := (detachedSlot st s link pin).1
    have validLocal := detachedSlot_open before member hosted only pinned
    have localRoster := detachedSlot_roster before.1.registry member link pin only
    have facts := detachedSlot_session_props before.1.registry member link pin only
    obtain ⟨s', _, found, id, group, _⟩ := facts.1
    have found' : sessionById localState s'.id = some s' := id.symm ▸ found
    have result := syncFrom_dispositionGroups (before := st) (s := s') validLocal found' pinned
    rw [id] at result
    have retained := result (by
      intro a ha outside
      obtain ⟨old, ma, oldFound, oldID, oldGroup, oldPos⟩ :=
        session_of_roster before.1.registry localRoster ha
      have other : a.id ≠ s.id := by
        intro equal
        have self := registryId_inj Session.id before.1.registry.sessionIds ma member (oldID.trans equal)
        subst old
        exact outside (oldGroup.symm.trans group.symm)
      have links := (facts.2 a.id other).1
      rw [sessionLinks_of_mem validLocal.1.registry ha,
        show sessionLinks st a.id = some old.links by simp [sessionLinks, oldFound]] at links
      have eq := Option.some.inj links
      exact ⟨old, ma, by simp [dispositionGroupEntry, oldID, oldGroup, oldPos, eq], eq⟩)
    cases localEq : detachedSlot st s link pin with
    | mk middle notices =>
      change DispositionGroups st (syncFrom middle s.id pin).1
      simpa only [localState, localEq] using retained

private theorem killHosted_dispositionGroups (wid sid : Nat) (pin : Option Nat)
    (dispose : Option Dispose) (contract : DisposeContract dispose) (fuel : Nat) (st : State)
    {orphans : List Nat} (before : Live st orphans) (pinned : ∀ w, pin = some w → w ∈ orphans) :
    Outcomes (killHosted wid sid pin dispose fuel st)
      (fun out => Live out.1 orphans ∧ DispositionGroups st out.1) DeferredOutside := by
  induction fuel generalizing st with
  | zero => exact ⟨before, DispositionGroups.refl _⟩
  | succ fuel ih =>
    rw [killHosted]
    cases found : sessionById st sid with
    | none => exact ⟨before, DispositionGroups.refl _⟩
    | some row =>
      dsimp only
      cases chosen : row.links.find? (·.window == wid) with
      | none => exact ⟨before, DispositionGroups.refl _⟩
      | some link =>
        refine (detachLink_dispositionGroups before (session_lookup found).1
          (List.mem_of_find?_eq_some chosen) pinned dispose contract).bind fun ⟨next, emitted⟩ good => ?_
        exact (ih next good.1).bind fun ⟨_, _⟩ later => ⟨later.1, good.2.trans later.2⟩

theorem killWindowId_dispositionGroups {g : Given} {st : State} (wid : Nat) (rekey : Bool)
    (before : Live st) (guarded : g.guardGroupRenumber = true)
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    Outcomes (Groups.killWindowId g st wid rekey dispose)
      (fun out => Live out.1 ∧ DispositionGroups st out.1) DeferredOutside := by
  have visit (acc : State × List Event) (candidate : Session) (live : Live acc.1 [wid]) :
      Outcomes (killWindowVisit wid acc candidate dispose)
        (fun out => Live out.1 [wid] ∧ DispositionGroups acc.1 out.1) DeferredOutside := by
    obtain ⟨state, events⟩ := acc
    unfold killWindowVisit
    dsimp only
    cases found : sessionById state candidate.id with
    | none => exact ⟨live, DispositionGroups.refl _⟩
    | some row =>
      dsimp only
      split
      · exact ⟨live, DispositionGroups.refl _⟩
      · exact (killHosted_dispositionGroups wid row.id (some wid) dispose contract
          row.links.length state live (by simp)).bind fun ⟨_, _⟩ good => good
  have fold (candidates : List Session) (acc : State × List Event) (live : Live acc.1 [wid]) :
      Outcomes (candidates.foldlM
        (fun state row => (killWindowVisit wid state row dispose).map (rekeyVisited g rekey)) acc)
        (fun out => Live out.1 [wid] ∧ DispositionGroups acc.1 out.1) DeferredOutside := by
    induction candidates generalizing acc with
    | nil => exact ⟨live, DispositionGroups.refl _⟩
    | cons row rest ih =>
      rw [List.foldlM_cons]
      refine ((visit acc row live).map (Q := fun next => Live next.1 [wid] ∧
        DispositionGroups acc.1 next.1) (fun stage good => ?_)).bind
          fun next good => (ih next good.1).mono
            (fun _ last => ⟨last.1, good.2.trans last.2⟩) (fun _ h => h)
      change Live (rekeyVisited g rekey stage).1 [wid] ∧
        DispositionGroups acc.1 (rekeyVisited g rekey stage).1
      unfold rekeyVisited
      cases rekey
      · exact good
      · cases stage.2.2 with
        | none => exact good
        | some sid =>
          exact ⟨renumberGroup_open_guarded good.1 sid (Or.inr guarded),
            good.2.trans (renumberGroup_dispositionGroups_of_guard good.1 guarded sid)⟩
  unfold Groups.killWindowId
  exact (fold st.sessions (st, []) ⟨before.1.mono (by simp), before.2⟩).bind
    fun ⟨state, _⟩ good => ⟨releasePinned_live good.1,
      good.2.trans (dispositionGroups_of_unchanged_links
        (groupsPreserved_of_sessions (releaseWindow_sessions state wid none)))⟩

private theorem killGroupedAllPlan_dispositionGroups (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (s : Session) (wid : Nat) (before : Live st)
    (guarded : g.guardGroupRenumber = true) (dispose : Option Dispose) (contract : DisposeContract dispose) :
    Outcomes (killGroupedAllPlan g st inv cmd s wid dispose)
      (fun out => Live out.1 ∧ DispositionGroups st out.1) DeferredOutside := by
  have others (fuel : Nat) (state : State) (events : List Event) (live : Live state) :
      Outcomes (killGroupedOthers g inv cmd s.id wid dispose fuel state events)
        (fun out => Live out.1 ∧ DispositionGroups state out.1) DeferredOutside := by
    induction fuel generalizing state events with
    | zero => exact ⟨live, DispositionGroups.refl state⟩
    | succ fuel ih =>
      rw [killGroupedOthers]
      cases found : sessionById state s.id with
      | none => exact ⟨live, DispositionGroups.refl state⟩
      | some row =>
        dsimp only
        refine (findSomeM_outcomes _ _ (fun _ =>
          (matchesFilter_deferred ..).map fun _ _ => trivial)).bind fun chosen _ => ?_
        cases chosen with
        | none => exact ⟨live, DispositionGroups.refl state⟩
        | some link =>
          refine (killWindowId_dispositionGroups link.window false live guarded dispose contract).bind
            fun ⟨next, emitted⟩ good => ?_
          exact (ih next (events ++ emitted) good.1).mono
            (fun _ last => ⟨last.1, good.2.trans last.2⟩) (fun _ h => h)
  unfold killGroupedAllPlan
  refine (others s.links.length st [] before).bind fun ⟨state, events⟩ good => ?_
  unfold killProtectedAliases
  dsimp only
  cases found : sessionById state s.id with
  | none => exact good
  | some row =>
    dsimp only
    refine (mapM_outcomes _ _ (fun _ => matchesFilter_deferred ..)).bind fun _ _ => ?_
    split
    · exact (killWindowId_dispositionGroups wid false good.1 guarded dispose contract).bind
        fun ⟨_, _⟩ last => ⟨last.1, good.2.trans last.2⟩
    · exact good

private theorem dispositionCommand_accepts {g : Given} {st : State} {body : CommandM Step}
    (before : Live st)
    (runs : Outcomes body (fun step => Live step.state ∧ DispositionGroups st step.state)
      (fun failed => OrdinaryFailure st failed ∨ DeferredOutside failed)) :
    @decide _ (decideDispositionPublication st (recalculateSizes g (atomicOutside st (finish body))).state) =
      true := by
  let initial := DispositionGroups.refl st
  have result : Live (atomicOutside st (finish body)).state ∧
      DispositionGroups st (atomicOutside st (finish body)).state := by
    cases body with
    | error e =>
      rcases runs with (⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩
      all_goals exact ⟨before, initial⟩
    | ok step =>
      change Live step.state ∧ DispositionGroups st step.state at runs
      unfold finish atomicOutside
      split
      · exact ⟨before, initial⟩
      · exact runs
  apply @decide_eq_true _ (decideDispositionPublication st _)
  exact ⟨(recalculateSizes_live result.1).1.close,
    result.2.trans (dispositionGroups_of_unchanged_links
      (groupsPreserved_of_sessions (recalculateSizes_sessions g _)))⟩

theorem killGroupedWindow_accepts_of_guard {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} (before : Live st) (guarded : g.guardGroupRenumber = true)
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    @decide _ (decideDispositionPublication st
      (killGroupedWindow g st inv cmd (dispose := dispose)).state) = true := by
  unfold killGroupedWindow
  apply dispositionCommand_accepts before
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun target _ => ?_
  by_cases bad : (has cmd 'f' && !has cmd 'a') = true
  · simp only [bad, ite_true]
    exact Or.inl (Or.inl ⟨_, _, rfl⟩)
  · simp only [bad, ite_false]
    refine ((require_outcomes st target.window).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun wid _ => ?_
    cases all : has cmd 'a'
    · simp only [all, Bool.not_false, ite_true]
      exact ((killWindowId_dispositionGroups wid true before guarded dispose contract).mono
        (fun _ h => h) (fun _ h => Or.inr h)).bind fun ⟨_, _⟩ good => good
    · simp only [all, Bool.not_true, Bool.false_eq_true, ite_false]
      refine ((resolvedSession_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun row _ => ?_
      unfold killGroupedAll
      split
      · exact ⟨before, DispositionGroups.refl _⟩
      · refine ((killGroupedAllPlan_dispositionGroups g st inv cmd row wid before guarded dispose contract).mono
          (fun _ h => h) (fun _ h => Or.inr h)).bind fun ⟨state, _⟩ good => ?_
        have accepted := renumberGroupFold_accepts_of_guard good.1.1.close good.1.2 guarded
          (state.sessions.map Session.id)
        rw [List.foldl_map] at accepted
        obtain ⟨valid, kept⟩ := @of_decide_eq_true _ (decideDispositionPublication state _) accepted
        exact ⟨live_nil valid ((dispositionGroups_preserves kept).1 good.1.2), good.2.trans kept⟩

theorem unlinkGroupedWindow_accepts {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} (before : Live st) (dispose : Option Dispose) (contract : DisposeContract dispose) :
    @decide _ (decideDispositionPublication st
      (unlinkGroupedWindow g st inv cmd (dispose := dispose)).state) = true := by
  unfold unlinkGroupedWindow
  apply dispositionCommand_accepts before
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun target _ => ?_
  refine ((resolvedSession_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun row member => ?_
  refine ((resolvedLink_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun link hosted => ?_
  split
  · exact Or.inl (Or.inl ⟨_, _, rfl⟩)
  exact ((detachLink_dispositionGroups before member hosted (pin := none) (by simp) dispose contract).mono
    (fun _ h => h) (fun _ h => Or.inr h)).bind fun ⟨_, _⟩ good => good

theorem windowDispositionStep_accepts_of_core {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (valid : Server.WellFormed full.state)
    (ran : windowDispositionStep params full inv cmd = some raw)
    (core : ∀ floating step, runWindowDispositionCore
      { givenForCommand params full inv cmd with guardGroupRenumber := true }
      full.state inv cmd params.deferWindowSizes floating = some step →
      @decide _ (decideDispositionPublication full.state step.state) = true) :
    @decide _ (decideDispositionPublication full.state raw.state) = true := by
  let st := full.state
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let deferExit := params.deferWindowSizes
  have unchanged : @decide _ (decideDispositionPublication st st) = true :=
    @decide_eq_true _ (decideDispositionPublication st st) ⟨valid, DispositionGroups.refl _⟩
  unfold windowDispositionStep at ran
  cases route : windowDispositionTarget params full inv cmd with
  | none => simp [route, bind, Option.bind] at ran
  | some floating =>
    simp only [route, bind, Option.bind] at ran
    simp only [runWindowDisposition] at ran
    change (runWindowDispositionCore g st inv cmd deferExit floating).map _ = some raw at ran
    cases step : runWindowDispositionCore g st inv cmd deferExit floating with
    | none => simp [step] at ran
    | some candidate =>
      simp only [step, Option.map_some, Option.some.injEq] at ran
      split at ran
      · rw [← ran]
        exact unchanged
      · rw [← ran]
        exact core floating candidate step

theorem windowDisposition_killOrUnlink_accepts {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (valid : Server.WellFormed full.state) (groups : GroupsOK full.state)
    (name : entryName cmd = Parse.bytes "kill-window" ∨ entryName cmd = Parse.bytes "unlink-window")
    (ran : windowDispositionStep params full inv cmd = some raw) :
    @decide _ (decideDispositionPublication full.state raw.state) = true := by
  apply windowDispositionStep_accepts_of_core valid ran
  intro floating step picked
  let st := full.state
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let deferExit := params.deferWindowSizes
  let dispose := some (windowSessionDispose g deferExit)
  have contract : DisposeContract dispose := windowSessionDispose_contract g deferExit
  have before := live_nil valid groups
  change runWindowDispositionCore g st inv cmd deferExit floating = some step at picked
  change @decide _ (decideDispositionPublication st step.state) = true
  rcases name with kill | unlink
  · have spelling : Panes.textOf (entryName cmd) = "kill-window" := by rw [kill]; decide +kernel
    cases floating
    · have eq : killGroupedWindow g st inv cmd (dispose := dispose) = step := by
        simpa [runWindowDispositionCore, dispositionInputGuard, spelling, dispose] using picked
      rw [← eq]
      exact killGroupedWindow_accepts_of_guard before rfl dispose contract
    · have paneName : Panes.textOf (Panes.entryName cmd) = "kill-window" := by
        simpa only [panes_entryName_eq] using spelling
      simp [runWindowDispositionCore, dispositionInputGuard, spelling, floatingUnsafeReason,
        Panes.runFloatingUnchecked, Panes.floatTransition, paneName] at picked
  · have spelling : Panes.textOf (entryName cmd) = "unlink-window" := by rw [unlink]; decide +kernel
    cases floating
    · have eq : unlinkGroupedWindow g st inv cmd (dispose := dispose) = step := by
        simpa [runWindowDispositionCore, dispositionInputGuard, spelling, dispose] using picked
      rw [← eq]
      exact unlinkGroupedWindow_accepts before dispose contract
    · have paneName : Panes.textOf (Panes.entryName cmd) = "unlink-window" := by
        simpa only [panes_entryName_eq] using spelling
      simp [runWindowDispositionCore, dispositionInputGuard, spelling, floatingUnsafeReason,
        Panes.runFloatingUnchecked, Panes.floatTransition, paneName] at picked

end Tmuxspec.Server.Exec
