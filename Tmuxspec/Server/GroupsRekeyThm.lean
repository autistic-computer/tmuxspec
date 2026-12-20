import Tmuxspec.Server.GroupsSelectionThm
import Tmuxspec.Server.SessionsWfAllocation

namespace Tmuxspec.Server.Groups

open Sessions

theorem renumber_roster {g : Given} {st : State} {s : Session} (wf : RegistryWF st)
    (member : s ∈ st.sessions) : roster (renumber g st s) = roster st := by
  unfold renumber
  dsimp only
  split
  · rfl
  · change roster (replaceSession st _) = roster st
    exact roster_replace wf member rfl

theorem replaceLinkMetadata_open {st : State} {s : Session} {orphans : List Nat}
    (before : OpenWF st orphans) (member : s ∈ st.sessions)
    (alerts : List (Nat × Nat)) (generation : Nat) :
    OpenWF (replaceSession st {s with linkAlerts := alerts, linkGeneration := generation}) orphans := by
  let updated := {s with linkAlerts := alerts, linkGeneration := generation}
  let f := fun a => if a = s then updated else a
  have equal : (replaceSession st updated).sessions = st.sessions.map f := by
    apply List.map_congr_left
    intro a ma
    by_cases same : a = s
    · subst a
      simp [f, updated]
    · have ids : a.id ≠ s.id := fun h =>
        same (registryId_inj Session.id before.registry.sessionIds ma member h)
      simp [f, updated, same, ids]
  have stateEq : replaceSession st updated = {st with sessions := st.sessions.map f, marked := st.marked} :=
    congrArg (fun sessions => {st with sessions}) equal
  rw [stateEq]
  refine mapMetadata_open before f st.marked ?_ ?_ ?_ ?_ (fun _ h => h)
  · intro a
    by_cases same : a = s <;> simp [f, updated, same]
  · intro a
    by_cases same : a = s <;> simp [f, updated, same]
  · intro a
    by_cases same : a = s <;> simp [f, updated, same]
  · intro a valid
    by_cases same : a = s
    · subst a
      simpa only [f, ite_eq_left rfl] using
        (show updated.Valid from ⟨valid.linkOrder, valid.currentLink, valid.lastWindows⟩)
    · simpa [f, same] using valid

theorem shuffle_membership {st middle : State} {s t : Session} {anchor : Option Winlink}
    {first : Bool} {idx : Nat} {key : Nat → Nat}
    (found : shuffle st s anchor first = some (middle, t, idx, key)) :
    membership s = membership t := by
  unfold shuffle at found
  cases anchor with
  | none => cases found
  | some link =>
    simp only [bind, Option.bind, pure] at found
    split at found
    · contradiction
    · rename_i valid
      cases slot : vacancy s (link.index + if first then 0 else 1) false with
      | none => simp [slot] at found
      | some free =>
        simp only [slot] at found
        split at found
        · contradiction
        · have equal := congrArg (fun result => result.map (fun a => membership a.2.1)) found
          exact Option.some.inj equal

theorem shuffleLinks_preserves {st out : State} {s shifted : Session} {idx : Nat} {key : Nat → Nat}
    {anchor : Option Winlink} {first : Bool} (before : Live st) (member : s ∈ st.sessions)
    (done : shuffleLinks st s anchor first = some (out, shifted, idx, key)) :
    Live out ∧ shifted ∈ out.sessions ∧ linkAt shifted idx = none ∧ out.nextPane = st.nextPane := by
  unfold shuffleLinks at done
  cases h : shuffle st s anchor first with
  | none => simp [h, bind, Option.bind] at done
  | some result =>
    rcases result with ⟨middle, keys, i, rekey⟩
    have found := shuffle_spec before.1.close member h
    let alerts := s.linkAlerts.map fun (i, bits) => (rekey i, bits)
    let updated := {keys with linkAlerts := alerts}
    have actual : some (replaceSession middle updated, updated, i, rekey) =
        some (out, shifted, idx, key) := by simpa only [h, bind, Option.bind, pure] using done
    have eq := Option.some.inj actual
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    have mid : GroupsOK middle := by
      have row : roster middle = roster st := by
        rw [found.state]
        change roster (replaceSession st keys) = roster st
        exact roster_replace before.1.registry member (shuffle_membership h)
      exact before.2.of_roster_subset (fun {_} h => by rwa [row] at h)
    have wf := replaceLinkMetadata_open (OpenWF.of_wellFormed found.wellFormed [])
      found.member alerts keys.linkGeneration
    refine ⟨⟨wf, ?_⟩, replaceSession_member found.member rfl, found.free, ?_⟩
    · exact mid.of_roster_subset (fun {_} h => by
        rwa [roster_replace (new := updated) found.wellFormed.toRegistryWF found.member rfl] at h)
    · rw [found.state]
      rfl

theorem renumberOne_open {g : Given} {st : State} {s : Session} {orphans : List Nat}
    (before : Live st orphans) (member : s ∈ st.sessions)
    (safe : (WindowHistory s).Nodup) : Live (renumberOne g st s) orphans := by
  unfold renumberOne
  dsimp only
  split
  · exact before
  · have opened := renumber_open before.1 member safe (g := g)
    have row := renumber_roster (g := g) before.1.registry member
    have groups := before.2.of_roster_subset (fun {_} present => by rwa [row] at present)
    cases hit : sessionById (renumber g st s) s.id with
    | none => exact ⟨opened, groups⟩
    | some after =>
      let alerts := s.links.zipIdx (baseIndex g st s) |>.filterMap fun (link, index) =>
        (s.linkAlerts.lookup link.index).map (index, ·)
      let updated := {after with linkAlerts := alerts, linkGeneration := s.linkGeneration + 1}
      have mem := (session_lookup hit).1
      refine ⟨replaceLinkMetadata_open opened mem alerts _, groups.of_roster_subset ?_⟩
      intro a present
      rw [roster_replace (new := updated) opened.registry mem rfl] at present
      exact present

def RenumberSafe (st : State) : Prop :=
  ∀ s ∈ st.sessions, (WindowHistory s).Nodup

theorem moveGroupedRenumber_preserves (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : WellFormed st) (groups : GroupsOK st)
    (renumbering : has cmd 'r' = true) (safe : RenumberSafe st) :
    WellFormed (relocateGroupedWindow g st inv cmd true).state ∧
      GroupsOK (relocateGroupedWindow g st inv cmd true).state := by
  let before := live_nil wf groups
  have after : Live (relocateGroupedWindow g st inv cmd true).state := by
    unfold relocateGroupedWindow
    apply recalculateSizes_live
    apply finishAtomic_live before
    refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun _ _ => ?_
    simp only [renumbering, Bool.true_and, ite_true]
    refine ((resolve_outcomes g st inv (flag cmd 't') .session { quiet := true }).mono
      (fun _ h => h) (fun _ h => Or.inl h)).bind fun target _ => ?_
    refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun s hm => ?_
    exact renumberOne_open before hm (safe s hm)
  exact ⟨after.1.close, after.2⟩

theorem renumber_other (g : Given) (st : State) (s : Session) : OtherSessions st (renumber g st s) s.id := by
  unfold renumber
  dsimp only
  split
  · exact otherSessions_refl _ _
  · change OtherSessions st (replaceSession st _) s.id
    exact replaceSession_other

theorem renumberOne_other (g : Given) (st : State) (s : Session) : OtherSessions st (renumberOne g st s) s.id := by
  unfold renumberOne
  dsimp only
  split
  · exact otherSessions_refl _ _
  · cases lookup : sessionById (renumber g st s) s.id with
    | none => exact renumber_other g st s
    | some updated =>
      have id := (session_lookup lookup).2
      apply (renumber_other g st s).trans
      intro x different
      exact replaceSession_other x (fun h => different (h.trans id))

theorem renumberOne_options (g : Given) (st : State) (s : Session) :
    (renumberOne g st s).options = st.options := by
  unfold renumberOne
  dsimp only
  split
  · rfl
  · cases sessionById (renumber g st s) s.id <;> dsimp only <;>
      unfold renumber <;> dsimp only <;> split <;> rfl

def GroupRenumberRisk (g : Given) (st : State) (sid : Nat) : Prop :=
  ∃ s, sessionById st sid = some s ∧ optionNumber g st (.session sid) "renumber-windows" ≠ 0 ∧
    ∃ a ∈ peers st s, renumberCollision g st a = true

theorem renumberOne_open_if_safe {g : Given} {st : State} {s : Session} {orphans : List Nat}
    (before : Live st orphans) (member : s ∈ st.sessions)
    (safe : renumberCollision g st s = false) : Live (renumberOne g st s) orphans := by
  by_cases fits : s.links.length ≤ maxIndex - baseIndex g st s + 1
  · apply renumberOne_open before member
    simpa [renumberCollision, fits] using safe
  · simpa [renumberOne, Nat.lt_of_not_ge fits] using before

theorem renumberGroup_open_guarded {g : Given} {st : State} {orphans : List Nat}
    (before : Live st orphans) (sid : Nat)
    (safe : (¬ GroupRenumberRisk g st sid) ∨ g.guardGroupRenumber = true) :
    Live (renumberGroup g st sid) orphans := by
  unfold renumberGroup
  cases found : sessionById st sid with
  | none => exact before
  | some s =>
    dsimp only
    split
    · exact before
    · rename_i enabled
      have loop (candidates : List Session) (state : State) (valid : Live state orphans)
          (members : ∀ a ∈ candidates, a ∈ state.sessions)
          (unique : (candidates.map Session.id).Nodup)
          (clean : ∀ a ∈ candidates, renumberCollision g state a = false) :
          Live (candidates.foldl (renumberOne g) state) orphans := by
        induction candidates generalizing state with
        | nil => exact valid
        | cons a rest ih =>
          rw [List.foldl_cons]
          have nd := List.nodup_cons.mp unique
          apply ih _ (renumberOne_open_if_safe valid (members a (by simp)) (clean a (by simp)))
          · intro b hb
            have different : b.id ≠ a.id := fun h =>
              nd.1 (h ▸ List.mem_map_of_mem (f := Session.id) hb)
            exact (renumberOne_other g state a b different).mpr (members b (List.mem_cons_of_mem _ hb))
          · exact nd.2
          · intro b hb
            let check (options : Options.World) := renumberCollision g { state with options } b
            change check (renumberOne g state a).options = false
            rw [renumberOne_options]
            exact clean b (List.mem_cons_of_mem _ hb)
      have identified : ∀ a ∈ peers st s, a ∈ st.sessions := by
        intro a h
        unfold peers at h
        cases group : s.group with
        | none =>
          have eq : a = s := List.mem_singleton.mp (by simpa [group] using h)
          exact eq ▸ (session_lookup found).1
        | some name => exact (mem_members.mp (by simpa [group] using h)).1
      apply loop _ st before identified
      · unfold peers
        cases group : s.group with
        | none => simp
        | some name =>
          simp only [Option.elim_some]
          apply ((members_perm st name).map Session.id).nodup_iff.mpr
          exact (List.filter_sublist.map Session.id).nodup before.1.registry.sessionIds
      · intro a ha
        apply Bool.eq_false_iff.mpr
        intro repeats
        rcases safe with safe | guarded
        · exact safe ⟨s, found, fun zero => enabled (by simp [zero]), a, ha, repeats⟩
        · have conflict : renumberConflict g st s = true :=
            List.any_eq_true.mpr ⟨a, ha, by simp [repeats]⟩
          exact enabled (by simp [guarded, conflict])

theorem renumberGroup_open_if_safe {g : Given} {st : State} {orphans : List Nat}
    (before : Live st orphans) (sid : Nat) (safe : ¬ GroupRenumberRisk g st sid) :
    Live (renumberGroup g st sid) orphans :=
  renumberGroup_open_guarded before sid (Or.inl safe)

theorem renumberGroup_open {g : Given} {st : State} {orphans : List Nat}
    (before : Live st orphans) (sid : Nat) (safe : RenumberSafe st) :
    Live (renumberGroup g st sid) orphans := by
  apply renumberGroup_open_if_safe before sid
  rintro ⟨s, found, _, a, member, repeats⟩
  have mem : a ∈ st.sessions := by
    unfold peers at member
    cases group : s.group with
    | none =>
      have eq : a = s := List.mem_singleton.mp (by simpa [group] using member)
      exact eq ▸ (session_lookup found).1
    | some name => exact (mem_members.mp (by simpa [group] using member)).1
  simp [renumberCollision, safe a mem] at repeats

theorem shuffleLinks_roster_options {st out : State} {s shifted : Session} {idx : Nat}
    {key : Nat → Nat} {anchor : Option Winlink} {first : Bool}
    (before : Live st) (member : s ∈ st.sessions)
    (done : shuffleLinks st s anchor first = some (out, shifted, idx, key)) :
    roster out = roster st ∧ out.options = st.options ∧ shifted.id = s.id ∧ shifted.group = s.group ∧
      (∀ q, q ≠ s.id → sessionLinks out q = sessionLinks st q) := by
  unfold shuffleLinks at done
  cases h : shuffle st s anchor first with
  | none => simp [h, bind, Option.bind] at done
  | some result =>
    rcases result with ⟨middle, keys, i, rekey⟩
    have found := shuffle_spec before.1.close member h
    have rowM := shuffle_membership h
    let alerts := s.linkAlerts.map fun (i, bits) => (rekey i, bits)
    let updated := {keys with linkAlerts := alerts}
    have actual : some (replaceSession middle updated, updated, i, rekey) =
        some (out, shifted, idx, key) := by simpa only [h, bind, Option.bind, pure] using done
    have eq := Option.some.inj actual
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    have idEq : keys.id = s.id := (congrArg Prod.fst rowM).symm
    have grpEq : keys.group = s.group := (congrArg (fun r => r.2.1) rowM).symm
    have rosMid : roster middle = roster st := by
      rw [found.state]
      change roster (replaceSession st keys) = roster st
      exact roster_replace before.1.registry member rowM
    have rosOut : roster (replaceSession middle updated) = roster st :=
      (roster_replace (new := updated) found.wellFormed.toRegistryWF found.member rfl).trans rosMid
    have optOut : (replaceSession middle updated).options = st.options := by
      change middle.options = st.options
      rw [found.state]; rfl
    have otherLinks : ∀ q, q ≠ s.id → sessionLinks (replaceSession middle updated) q = sessionLinks st q := by
      intro q neq
      have sl1 : sessionLinks (replaceSession middle updated) q = sessionLinks middle q := by
        unfold sessionLinks sessionById replaceSession
        rw [List.find?_map]
        have fkey : (fun a => a.id == q) ∘ (fun a => if a.id == updated.id then updated else a) = fun a => a.id == q := by
          funext a; dsimp only [Function.comp]
          by_cases e : a.id = updated.id <;> simp [e, updated]
        rw [fkey]
        cases hf : middle.sessions.find? (·.id == q) with
        | none => rfl
        | some a =>
          have aid := (find_some_key (key := Session.id) hf).2
          have neU : a.id ≠ updated.id := fun e => neq (aid.symm.trans (e.trans idEq))
          simp [updated, neU]
      have sl2 : sessionLinks middle q = sessionLinks st q := by
        rw [found.state]
        unfold sessionLinks sessionById rekeyMark replaceSession
        dsimp only
        rw [List.find?_map]
        have fkey : (fun a => a.id == q) ∘ (fun a => if a.id == keys.id then keys else a) = fun a => a.id == q := by
          funext a; dsimp only [Function.comp]
          by_cases e : a.id = keys.id <;> simp [e]
        rw [fkey]
        cases hf : st.sessions.find? (·.id == q) with
        | none => rfl
        | some a =>
          have aid := (find_some_key (key := Session.id) hf).2
          have neK : a.id ≠ keys.id := fun e => neq (aid.symm.trans (e.trans idEq))
          simp [neK]
      exact sl1.trans sl2
    exact ⟨rosOut, optOut, idEq, grpEq, otherLinks⟩

theorem shuffleLinks_synchronizedExcept {st out : State} {s shifted : Session} {idx : Nat}
    {key : Nat → Nat} {anchor : Option Winlink} {first : Bool}
    (before : Live st) (sync : SynchronizedExcept st s.group) (member : s ∈ st.sessions)
    (done : shuffleLinks st s anchor first = some (out, shifted, idx, key)) :
    SynchronizedExcept out s.group := by
  unfold shuffleLinks at done
  cases h : shuffle st s anchor first with
  | none => simp [h, bind, Option.bind] at done
  | some result =>
    rcases result with ⟨middle, keys, i, rekey⟩
    have found := shuffle_spec before.1.close member h
    have rowM := shuffle_membership h
    let alerts := s.linkAlerts.map fun (i, bits) => (rekey i, bits)
    let updated := {keys with linkAlerts := alerts}
    have actual : some (replaceSession middle updated, updated, i, rekey) =
        some (out, shifted, idx, key) := by simpa only [h, bind, Option.bind, pure] using done
    have eq := Option.some.inj actual
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    have grpEq : keys.group = s.group := (congrArg (fun r => r.2.1) rowM).symm
    have midSync : SynchronizedExcept middle s.group := by
      rw [found.state]
      exact synchronizedExcept_of_groupLinks_subset
        (synchronizedExcept_replace sync grpEq rfl) (fun a ha => ⟨a, ha, rfl, rfl⟩)
    exact synchronizedExcept_replace midSync grpEq rfl

theorem renumber_links_spec (g : Given) {st : State} {s : Session}
    (ids : (st.sessions.map Session.id).Nodup) (member : s ∈ st.sessions) (q : Nat) :
    sessionLinks (renumber g st s) q =
      if q = s.id then
        some (if s.links.length > maxIndex - baseIndex g st s + 1 then s.links
          else newLinkIndices s.links (baseIndex g st s))
      else sessionLinks st q := by
  unfold renumber
  dsimp only
  by_cases over : s.links.length > maxIndex - baseIndex g st s + 1
  · simp only [over, ite_true]
    by_cases eq : q = s.id
    · subst q
      obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨s, member, rfl⟩
      have same := registryId_inj Session.id ids (session_lookup hx).1 member (session_lookup hx).2
      subst x
      simp [sessionLinks, sessionById, hx]
    · simp [eq]
  · simp only [over, ite_false]
    let links := newLinkIndices s.links (baseIndex g st s)
    let rekey := fun idx =>
      ((s.links.zip links).find? fun (old, _) => old.index == idx).map (·.2.index) |>.getD idx
    let history := s.lastWindows.filterMap fun idx => do
      let old ← linkAt s idx
      let link ← links.find? (·.window == old.window)
      return link.index
    let upd := rebuildIndex s links (rekey s.current) history
    change sessionLinks (rekeyMark (replaceSession st upd) s.id rekey) q =
      if q = s.id then some links else sessionLinks st q
    unfold sessionLinks sessionById rekeyMark replaceSession
    dsimp only
    rw [List.find?_map]
    have fkey : (fun a => a.id == q) ∘ (fun a => if a.id == upd.id then upd else a) = fun a => a.id == q := by
      funext a; dsimp only [Function.comp]
      by_cases e : a.id = s.id <;> simp [e, upd, rebuildIndex]
    rw [fkey]
    by_cases eq : q = s.id
    · subst q
      obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨s, member, rfl⟩
      have same := registryId_inj Session.id ids (session_lookup hx).1 member (session_lookup hx).2
      subst x
      simp [hx, upd, rebuildIndex]
    · cases hf : st.sessions.find? (·.id == q) with
      | none => simp [eq]
      | some a =>
        have aid := (find_some_key (key := Session.id) hf).2
        have ne : a.id ≠ s.id := fun e => eq (aid.symm.trans e)
        simp [eq, ne, upd, rebuildIndex]

theorem renumberOne_links_spec (g : Given) {st : State} {s : Session}
    (ids : (st.sessions.map Session.id).Nodup) (member : s ∈ st.sessions) (q : Nat) :
    sessionLinks (renumberOne g st s) q =
      if q = s.id then
        some (if s.links.length > maxIndex - baseIndex g st s + 1 then s.links
          else newLinkIndices s.links (baseIndex g st s))
      else sessionLinks st q := by
  unfold renumberOne
  dsimp only
  by_cases over : s.links.length > maxIndex - baseIndex g st s + 1
  · simp only [over, ite_true]
    by_cases eq : q = s.id
    · subst q
      obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨s, member, rfl⟩
      have same := registryId_inj Session.id ids (session_lookup hx).1 member (session_lookup hx).2
      subst x
      simp [sessionLinks, sessionById, hx]
    · simp [eq]
  · simp only [over, ite_false]
    have hRen := renumber_links_spec g ids member q
    simp only [over, ite_false] at hRen
    cases found : sessionById (renumber g st s) s.id with
    | none => simpa [over] using hRen
    | some updated =>
      have uid := (session_lookup found).2
      let alerts := s.links.zipIdx (baseIndex g st s) |>.filterMap fun (link, index) =>
        (s.linkAlerts.lookup link.index).map (index, ·)
      let repl := { updated with linkAlerts := alerts, linkGeneration := s.linkGeneration + 1 }
      have sameLinks : sessionLinks (replaceSession (renumber g st s) repl) q =
          sessionLinks (renumber g st s) q := by
        unfold sessionLinks sessionById replaceSession
        rw [List.find?_map]
        have fkey : (fun a => a.id == q) ∘ (fun a => if a.id == repl.id then repl else a) = fun a => a.id == q := by
          funext a; dsimp only [Function.comp]
          by_cases e : a.id = repl.id <;> simp [e, repl]
        rw [fkey]
        cases hf : (renumber g st s).sessions.find? (·.id == q) with
        | none => rfl
        | some a =>
          have aid := (find_some_key (key := Session.id) hf).2
          by_cases eq : a.id = repl.id
          · have eqS : a.id = s.id := eq.trans uid
            have hRenIds : ((renumber g st s).sessions.map Session.id).Nodup := by
              have mEq : (renumber g st s).sessions.map Session.id = st.sessions.map Session.id := by
                unfold renumber
                dsimp only
                simp only [over, ite_false]
                unfold rekeyMark replaceSession
                dsimp only
                rw [List.map_map]
                apply List.map_congr_left
                intro x _
                dsimp only [Function.comp]
                by_cases ex : x.id = s.id <;> simp [ex, rebuildIndex]
              rw [mEq]
              exact ids
            have aEq := registryId_inj Session.id hRenIds (find_some_key (key := Session.id) hf).1
              (session_lookup found).1 (eqS.trans uid.symm)
            subst a
            simp only [eq, beq_self_eq_true, ite_true, Option.map_some]
            rfl
          · simp [eq]
      change sessionLinks (replaceSession (renumber g st s) repl) q = _
      rw [sameLinks, hRen]

theorem renumberOne_roster (g : Given) {st : State} {s : Session} (wf : RegistryWF st)
    (member : s ∈ st.sessions) : roster (renumberOne g st s) = roster st := by
  unfold renumberOne
  dsimp only
  by_cases over : s.links.length > maxIndex - baseIndex g st s + 1
  · simp [over]
  · simp only [over, ite_false]
    have r1 := renumber_roster (g := g) wf member
    cases found : sessionById (renumber g st s) s.id with
    | none => exact r1
    | some updated =>
      have memU := (session_lookup found).1
      have idsRen : ((renumber g st s).sessions.map Session.id).Nodup := by
        have mEq : roster (renumber g st s) = roster st := r1
        have idEq : (renumber g st s).sessions.map Session.id = st.sessions.map Session.id := by
          have p := congrArg (List.map Prod.fst) mEq
          simpa [roster, List.map_map, Function.comp_def, membership] using p
        rw [idEq]; exact wf.sessionIds
      have r2 : roster (replaceSession (renumber g st s) { updated with
          linkAlerts := s.links.zipIdx (baseIndex g st s) |>.filterMap fun (link, index) =>
            (s.linkAlerts.lookup link.index).map (index, ·),
          linkGeneration := s.linkGeneration + 1 }) = roster (renumber g st s) := by
        apply map_replace_key Session.id membership
        intro x hx xid
        have eq := registryId_inj Session.id idsRen hx memU xid
        subst x; rfl
      exact r2.trans r1

theorem renumberOne_synchronizedExcept (g : Given) {st : State} {s : Session}
    (wf : RegistryWF st) (member : s ∈ st.sessions)
    (sync : SynchronizedExcept st s.group) :
    SynchronizedExcept (renumberOne g st s) s.group := by
  have ros := renumberOne_roster g wf member
  have idsAfter : ((renumberOne g st s).sessions.map Session.id).Nodup := by
    have p := congrArg (List.map Prod.fst) ros
    have idEq : (renumberOne g st s).sessions.map Session.id = st.sessions.map Session.id := by
      simpa [roster, List.map_map, Function.comp_def, membership] using p
    rw [idEq]; exact wf.sessionIds
  intro a ha b hb named same neS
  obtain ⟨a0, ha0, hfa, idA, gA, _⟩ := session_of_roster wf ros ha
  obtain ⟨b0, hb0, hfb, idB, gB, _⟩ := session_of_roster wf ros hb
  have aNe : a.id ≠ s.id := fun eq => by
    have a0Eq := registryId_inj Session.id wf.sessionIds ha0 member (idA.trans eq)
    exact neS (gA.symm.trans (congrArg Session.group a0Eq))
  have bNe : b.id ≠ s.id := fun eq => by
    have b0Eq := registryId_inj Session.id wf.sessionIds hb0 member (idB.trans eq)
    exact neS (same.trans (gB.symm.trans (congrArg Session.group b0Eq)))
  have la : sessionLinks (renumberOne g st s) a.id = some a.links := by
    obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨a, ha, rfl⟩
    have eqx := registryId_inj Session.id idsAfter (session_lookup hx).1 ha (session_lookup hx).2
    subst x; unfold sessionLinks sessionById; rw [hx]; rfl
  have lb : sessionLinks (renumberOne g st s) b.id = some b.links := by
    obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨b, hb, rfl⟩
    have eqx := registryId_inj Session.id idsAfter (session_lookup hx).1 hb (session_lookup hx).2
    subst x; unfold sessionLinks sessionById; rw [hx]; rfl
  rw [renumberOne_links_spec g wf.sessionIds member a.id] at la
  simp only [aNe, ite_false] at la
  rw [renumberOne_links_spec g wf.sessionIds member b.id] at lb
  simp only [bNe, ite_false] at lb
  have la0 : sessionLinks st a.id = some a0.links := by simp [sessionLinks, hfa]
  have lb0 : sessionLinks st b.id = some b0.links := by simp [sessionLinks, hfb]
  rw [la0] at la; rw [lb0] at lb
  exact (Option.some.inj la).symm.trans
    ((sync a0 ha0 b0 hb0 (gA.symm ▸ named) (gA.trans (same.trans gB.symm)) (gA.symm ▸ neS)).trans (Option.some.inj lb))

theorem renumberOne_synchronized_of_no_peer (g : Given) {st : State} {s : Session}
    (wf : RegistryWF st) (member : s ∈ st.sessions) (sync : Synchronized st)
    (solo : ∀ p ∈ st.sessions, p.id ≠ s.id → s.group = none ∨ p.group ≠ s.group) :
    Synchronized (renumberOne g st s) := by
  have except := renumberOne_synchronizedExcept g wf member (sync.except s.group)
  have ros := renumberOne_roster g wf member
  intro a ha b hb named same
  by_cases inS : a.group = s.group
  · obtain ⟨a0, ha0, _, idA, gA, _⟩ := session_of_roster wf ros ha
    obtain ⟨b0, hb0, _, idB, gB, _⟩ := session_of_roster wf ros hb
    have sNamed : s.group ≠ none := by
      rw [← inS]; intro eq; simp [eq] at named
    have a0Id : a0.id = s.id :=
      Classical.byContradiction fun ne => by
        rcases solo a0 ha0 ne with h | h
        · exact sNamed h
        · exact h (gA.trans inS)
    have b0Id : b0.id = s.id :=
      Classical.byContradiction fun ne => by
        rcases solo b0 hb0 ne with h | h
        · exact sNamed h
        · exact h (gB.trans (same.symm.trans inS))
    have idsAfter : ((renumberOne g st s).sessions.map Session.id).Nodup := by
      have p := congrArg (List.map Prod.fst) ros
      have idEq : (renumberOne g st s).sessions.map Session.id = st.sessions.map Session.id := by
        simpa [roster, List.map_map, Function.comp_def, membership] using p
      rw [idEq]; exact wf.sessionIds
    have abEq := registryId_inj Session.id idsAfter ha hb (idA.symm.trans (a0Id.trans (b0Id.symm.trans idB)))
    rw [abEq]
  · exact except a ha b hb named same inS

theorem renumberGroup_off {g : Given} {st : State} (opts : OptionsMatch st)
    (off : AutomaticRenumberOff g st) (sid : Nat) :
    renumberGroup g st sid = st := by
  unfold renumberGroup
  cases hs : sessionById st sid with
  | none => rfl
  | some s =>
    have mem := (session_lookup hs).1
    have idEq := (session_lookup hs).2
    have present : sid ∈ st.options.sessions.map Prod.fst :=
      opts.sessions.mem_iff.mpr (List.mem_map.mpr ⟨s, mem, idEq⟩)
    have zero := off sid present
    simp [zero]

theorem renumberGroup_roster_sync_local (g : Given) {st : State} {orphans : List Nat}
    (before : Live st orphans) (sync : Synchronized st) (sid : Nat)
    (sameBase : ∀ s, sessionById st sid = some s →
      (optionNumber g st (.session sid) "renumber-windows" == 0 ||
        (g.guardGroupRenumber && renumberConflict g st s)) = false →
      ∀ p ∈ peers st s, baseIndex g st p = baseIndex g st s) :
    roster (renumberGroup g st sid) = roster st ∧
      Synchronized (renumberGroup g st sid) ∧
      (SameGroupBaseIndex g st → SameGroupBaseIndex g (renumberGroup g st sid)) := by
  unfold renumberGroup
  cases hs : sessionById st sid with
  | none => exact ⟨rfl, sync, id⟩
  | some s =>
    cases off : (optionNumber g st (.session sid) "renumber-windows" == 0 ||
        (g.guardGroupRenumber && renumberConflict g st s)) with
    | true =>
      simp only [off, ite_true]
      exact ⟨trivial, sync, id⟩
    | false =>
      simp only [off, Bool.false_eq_true, ite_false]
      have sMem := (session_lookup hs).1
      let targetLinks := if s.links.length > maxIndex - baseIndex g st s + 1 then s.links
        else newLinkIndices s.links (baseIndex g st s)
      have loop (ps : List Session) (state : State)
          (ids : (state.sessions.map Session.id).Nodup)
          (ros : roster state = roster st)
          (optEq : state.options = st.options)
          (pMem : ∀ p ∈ ps, p ∈ state.sessions)
          (pUniq : (ps.map Session.id).Nodup)
          (pLinks : ∀ p ∈ ps, p.links = s.links ∧ baseIndex g state p = baseIndex g st s) :
          roster (ps.foldl (renumberOne g) state) = roster st ∧
          (ps.foldl (renumberOne g) state).options = st.options ∧
          (∀ q, sessionLinks (ps.foldl (renumberOne g) state) q =
            if ps.any (·.id == q) then some targetLinks else sessionLinks state q) := by
        induction ps generalizing state with
        | nil => exact ⟨ros, optEq, fun _ => rfl⟩
        | cons p rest ih =>
          rw [List.foldl_cons]
          obtain ⟨notIn, restNd⟩ := List.nodup_cons.mp pUniq
          have pm : p ∈ state.sessions := pMem p List.mem_cons_self
          have pInfo := pLinks p List.mem_cons_self
          have rStep : roster (renumberOne g state p) = roster state := by
            unfold renumberOne
            dsimp only
            by_cases over : p.links.length > maxIndex - baseIndex g state p + 1
            · simp [over]
            · simp only [over, ite_false]
              have r1 : roster (renumber g state p) = roster state := by
                unfold renumber
                dsimp only
                simp only [over, ite_false]
                apply map_replace_key Session.id membership
                intro x hx xid
                have eq := registryId_inj Session.id ids hx pm xid
                subst x; rfl
              have ids1 : ((renumber g state p).sessions.map Session.id).Nodup := by
                have pe := congrArg (List.map Prod.fst) r1
                have ie : (renumber g state p).sessions.map Session.id = state.sessions.map Session.id := by
                  simpa [roster, List.map_map, Function.comp_def, membership] using pe
                rw [ie]; exact ids
              cases found : sessionById (renumber g state p) p.id with
              | none => exact r1
              | some u =>
                have r2 : roster (replaceSession (renumber g state p) { u with
                    linkAlerts := p.links.zipIdx (baseIndex g state p) |>.filterMap fun (link, index) =>
                      (p.linkAlerts.lookup link.index).map (index, ·),
                    linkGeneration := p.linkGeneration + 1 }) = roster (renumber g state p) := by
                  apply map_replace_key Session.id membership
                  intro x hx xid
                  have eq := registryId_inj Session.id ids1 hx (session_lookup found).1 xid
                  subst x; rfl
                exact r2.trans r1
          have optStep : (renumberOne g state p).options = st.options :=
            (renumberOne_options g state p).trans optEq
          have idsStep : ((renumberOne g state p).sessions.map Session.id).Nodup := by
            have pe := congrArg (List.map Prod.fst) rStep
            have ie : (renumberOne g state p).sessions.map Session.id = state.sessions.map Session.id := by
              simpa [roster, List.map_map, Function.comp_def, membership] using pe
            rw [ie]; exact ids
          have restMem : ∀ b ∈ rest, b ∈ (renumberOne g state p).sessions := by
            intro b hb
            have neq : b.id ≠ p.id := fun e => notIn (e ▸ List.mem_map_of_mem hb)
            exact (renumberOne_other g state p b neq).mpr (pMem b (List.mem_cons_of_mem _ hb))
          have restLinks : ∀ b ∈ rest, b.links = s.links ∧ baseIndex g (renumberOne g state p) b = baseIndex g st s := by
            intro b hb
            have bh := pLinks b (List.mem_cons_of_mem _ hb)
            refine ⟨bh.1, ?_⟩
            have optSame : (renumberOne g state p).options = state.options := renumberOne_options g state p
            have baseEq : baseIndex g (renumberOne g state p) b = baseIndex g state b := by
              unfold baseIndex optionNumber
              rw [optSame]
            exact baseEq.trans bh.2
          have done := ih (renumberOne g state p) idsStep (rStep.trans ros) optStep restMem restNd restLinks
          refine ⟨done.1, done.2.1, fun q => ?_⟩
          rw [done.2.2 q]
          by_cases inRest : rest.any (·.id == q) = true
          · simp [inRest]
          · have inRestF : rest.any (·.id == q) = false := Bool.eq_false_iff.mpr inRest
            simp only [inRestF, List.any_cons, Bool.or_false]
            rw [renumberOne_links_spec g ids pm q]
            by_cases eq : q = p.id
            · subst q
              simp [pInfo.1, pInfo.2, targetLinks]
            · have neq : (p.id == q) = false := beq_false_of_ne (Ne.symm eq)
              simp [eq, neq]
      have peerIds : ((peers st s).map Session.id).Nodup := by
        unfold peers
        cases s.group with
        | none => simp
        | some name =>
          apply ((members_perm st name).map Session.id).nodup_iff.mpr
          exact (List.filter_sublist.map Session.id).nodup before.1.registry.sessionIds
      have peerMem : ∀ p ∈ peers st s, p ∈ st.sessions :=
        fun p hp => ((mem_peers_iff sMem).mp hp).1
      have peerInfo : ∀ p ∈ peers st s, p.links = s.links ∧ baseIndex g st p = baseIndex g st s := by
        intro p hp
        have h := (mem_peers_iff sMem).mp hp
        rcases h.2 with ⟨_, rfl⟩ | ⟨sSome, pGrp⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨sync p h.1 s sMem (pGrp.symm ▸ sSome) pGrp,
            sameBase s hs off p hp⟩
      have res := loop (peers st s) st before.1.registry.sessionIds rfl rfl peerMem peerIds peerInfo
      have idsAfter : (((peers st s).foldl (renumberOne g) st).sessions.map Session.id).Nodup := by
        have pe := congrArg (List.map Prod.fst) res.1
        have ie : ((peers st s).foldl (renumberOne g) st).sessions.map Session.id = st.sessions.map Session.id := by
          simpa [roster, List.map_map, Function.comp_def, membership] using pe
        rw [ie]; exact before.1.registry.sessionIds
      refine ⟨res.1, ?_, ?_⟩
      · intro a ha b hb named same
        obtain ⟨a0, ha0, hfa, idA, gA, _⟩ := session_of_roster before.1.registry res.1 ha
        obtain ⟨b0, hb0, hfb, idB, gB, _⟩ := session_of_roster before.1.registry res.1 hb
        have la : sessionLinks ((peers st s).foldl (renumberOne g) st) a.id = some a.links := by
          obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨a, ha, rfl⟩
          have eqx := registryId_inj Session.id idsAfter (session_lookup hx).1 ha (session_lookup hx).2
          subst x; unfold sessionLinks sessionById; rw [hx]; rfl
        have lb : sessionLinks ((peers st s).foldl (renumberOne g) st) b.id = some b.links := by
          obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨b, hb, rfl⟩
          have eqx := registryId_inj Session.id idsAfter (session_lookup hx).1 hb (session_lookup hx).2
          subst x; unfold sessionLinks sessionById; rw [hx]; rfl
        rw [res.2.2 a.id] at la
        rw [res.2.2 b.id] at lb
        by_cases inS : a.group = s.group
        · have aP : a0 ∈ peers st s := (mem_peers_iff sMem).mpr ⟨ha0, Or.inr ⟨inS ▸ named, gA.trans inS⟩⟩
          have bP : b0 ∈ peers st s := (mem_peers_iff sMem).mpr ⟨hb0, Or.inr ⟨inS ▸ named, gB.trans (same.symm.trans inS)⟩⟩
          have anyA : (peers st s).any (·.id == a.id) = true := List.any_eq_true.mpr ⟨a0, aP, beq_iff_eq.mpr idA⟩
          have anyB : (peers st s).any (·.id == b.id) = true := List.any_eq_true.mpr ⟨b0, bP, beq_iff_eq.mpr idB⟩
          simp only [anyA, ite_true] at la
          simp only [anyB, ite_true] at lb
          exact (Option.some.inj la).symm.trans (Option.some.inj lb)
        · have notA : (peers st s).any (·.id == a.id) = false := by
            apply Bool.eq_false_iff.mpr; intro yes
            obtain ⟨p, hp, pid⟩ := List.any_eq_true.mp yes
            have pI := (mem_peers_iff sMem).mp hp
            have eq := registryId_inj Session.id before.1.registry.sessionIds pI.1 ha0 ((beq_iff_eq.mp pid).trans idA.symm)
            subst eq
            rcases pI.2 with ⟨sNone, rfl⟩ | ⟨_, pGrp⟩
            · rw [sNone] at gA; rw [← gA] at named; simp at named
            · exact inS (gA.symm.trans pGrp)
          have notB : (peers st s).any (·.id == b.id) = false := by
            apply Bool.eq_false_iff.mpr; intro yes
            obtain ⟨p, hp, pid⟩ := List.any_eq_true.mp yes
            have pI := (mem_peers_iff sMem).mp hp
            have eq := registryId_inj Session.id before.1.registry.sessionIds pI.1 hb0 ((beq_iff_eq.mp pid).trans idB.symm)
            subst eq
            rcases pI.2 with ⟨sNone, rfl⟩ | ⟨_, pGrp⟩
            · rw [sNone] at gB; rw [← gB] at same; simp [same] at named
            · exact inS (same.trans (gB.symm.trans pGrp))
          simp only [notA, Bool.false_eq_true, ite_false] at la
          simp only [notB, Bool.false_eq_true, ite_false] at lb
          have la0 : sessionLinks st a.id = some a0.links := by simp [sessionLinks, hfa]
          have lb0 : sessionLinks st b.id = some b0.links := by simp [sessionLinks, hfb]
          rw [la0] at la; rw [lb0] at lb
          exact (Option.some.inj la).symm.trans
            ((sync a0 ha0 b0 hb0 (gA.symm ▸ named) (gA.trans (same.trans gB.symm))).trans (Option.some.inj lb))
      · intro sameBaseAll a ha b hb named same
        obtain ⟨a0, ha0, _, idA, gA, _⟩ := session_of_roster before.1.registry res.1 ha
        obtain ⟨b0, hb0, _, idB, gB, _⟩ := session_of_roster before.1.registry res.1 hb
        have ba : baseIndex g ((peers st s).foldl (renumberOne g) st) a = baseIndex g st a0 := by
          unfold baseIndex optionNumber
          rw [res.2.1, idA]
        have bb : baseIndex g ((peers st s).foldl (renumberOne g) st) b = baseIndex g st b0 := by
          unfold baseIndex optionNumber
          rw [res.2.1, idB]
        rw [ba, bb]
        exact sameBaseAll a0 ha0 b0 hb0 (gA.symm ▸ named) (gA.trans (same.trans gB.symm))


theorem renumberGroup_roster_and_sync (g : Given) {st : State} {orphans : List Nat}
    (before : Live st orphans) (sync : Synchronized st) (sameBase : SameGroupBaseIndex g st)
    (sid : Nat) :
    roster (renumberGroup g st sid) = roster st ∧
      Synchronized (renumberGroup g st sid) ∧
      SameGroupBaseIndex g (renumberGroup g st sid) := by
  have outcome := renumberGroup_roster_sync_local g before sync sid (by
    intro s found _ p member
    have live := (session_lookup found).1
    obtain ⟨hp, solo | grouped⟩ := (mem_peers_iff live).mp member
    · rw [solo.2]
    · exact sameBase p hp s live (grouped.2.symm ▸ grouped.1) grouped.2)
  exact ⟨outcome.1, outcome.2.1, outcome.2.2 sameBase⟩

end Tmuxspec.Server.Groups
