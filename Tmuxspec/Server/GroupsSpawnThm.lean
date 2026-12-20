import Tmuxspec.Server.GroupsCreationThm
import Tmuxspec.Server.GroupsSwapThm
import Tmuxspec.Server.GroupsRekeyThm
import Tmuxspec.Server.SessionsWfNewWindow

namespace Tmuxspec.Server.Groups

open Sessions
open Parse (bytes)

theorem roster_replace_ids {st : State} {old new : Session}
    (ids : (st.sessions.map Session.id).Nodup)
    (member : old ∈ st.sessions) (row : membership old = membership new) :
    roster (replaceSession st new) = roster st := by
  apply map_replace_key Session.id membership
  intro s hs id
  have eq := registryId_inj Session.id ids hs member (id.trans (congrArg Prod.fst row).symm)
  exact eq ▸ row

theorem prepared_membership (st : State) (s : Session) (i : Nat) :
    membership (prepareSlot st s i).2.1 = membership s := by
  unfold prepareSlot
  cases hit : linkAt s i with
  | none => rfl
  | some l =>
    dsimp only [Option.elim_some, dropLink]
    cases releaseWindow (clearLinkMark (replaceSession st (eraseLink s l.index)) s.id l.index) l.window
    rfl

theorem prepared_cwd (st : State) (s : Session) (i : Nat) :
    (prepareSlot st s i).2.1.cwd = s.cwd := by
  unfold prepareSlot
  cases hit : linkAt s i with
  | none => rfl
  | some l =>
    dsimp only [Option.elim_some, dropLink]
    cases releaseWindow (clearLinkMark (replaceSession st (eraseLink s l.index)) s.id l.index) l.window
    rfl

theorem prepared_roster {st : State} {s : Session} {i : Nat} (wf : RegistryWF st)
    (mem : s ∈ st.sessions) (p : PreparedSlot st s i) :
    roster (prepareSlot st s i).1 = roster st := by
  change ((prepareSlot st s i).1.sessions.map membership) = _
  rw [p.sessions]
  exact roster_replace wf mem (prepared_membership st s i).symm

theorem select_roster_ids {st : State} {s : Session} (ids : (st.sessions.map Session.id).Nodup)
    (mem : s ∈ st.sessions) (index : Nat) : roster (select st s index).1 = roster st := by
  unfold select
  split
  · rfl
  · rename_i different
    have ne : index ≠ s.current := fun h => different (beq_iff_eq.mpr h)
    change roster (replaceSession st (selectIndex s index (some (st.nextWindow, st.clock + 1)))) = _
    apply roster_replace_ids ids mem
    simp [membership, selectIndex, ne]

theorem spawnWindow_roster {g : Given} {st : State} {s : Session} (rq : SpawnRequest)
    (wf : WellFormed st) (member : s ∈ st.sessions) :
    Outcomes (spawnWindow g st s rq)
      (fun a => roster a.1 = roster st) (fun e => roster e.state = roster st) := by
  cases idx : spawnIndex g st s rq with
  | none =>
    unfold spawnWindow
    change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = none at idx
    simp only [idx]
    rfl
  | some i =>
    cases overwrite : ((linkAt s i).isSome && !rq.overwrite) with
    | true =>
      unfold spawnWindow
      change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = some i at idx
      simp only [idx, overwrite, ite_true]
      rfl
    | false =>
      rw [spawnWindow_at idx overwrite]
      let slot := prepareSlot st s i
      have p := prepareSlot_spec (idx := i) (StagedWF.of_open (OpenWF.of_wellFormed wf []) s.id) member
      have row := prepared_roster wf.toRegistryWF member p
      unfold spawnAtSlot
      dsimp only
      by_cases fork : spawnForkFails g slot.1 rq = true
      · simp only [show slot = prepareSlot st s i from rfl] at fork
        simp only [fork, ite_true]
        exact row
      · let active := (freshActivePoint (spawnReserved slot.1)).2
        let w := makeWindow g active slot.2.1 rq slot.1.nextWindow slot.1.nextPane
          (spawnReserved slot.1).nextActivePoint
        let l : Winlink := ⟨i, slot.1.nextWindow⟩
        let t := if spawnDirect s i then {insertLink slot.2.1 l with current := i} else insertLink slot.2.1 l
        let published := publishWindow active t w slot.1.nextPane rq.name.isSome
        have same : membership slot.2.1 = membership t := by
          unfold t
          split <;> rfl
        have sameId : t.id = slot.2.1.id := (congrArg Prod.fst same).symm
        have projection : published.sessions = (replaceSession slot.1 t).sessions := by
          unfold published publishWindow
          split <;> rfl
        have live : t ∈ published.sessions := by
          rw [projection]
          exact replaceSession_member p.member sameId
        have ids : (published.sessions.map Session.id).Nodup := by
          rw [projection, replaceSession, map_replace_key Session.id Session.id t slot.1.sessions (fun _ _ h => h)]
          exact p.staged.registry.sessionIds
        have publishedRow : roster published = roster st := by
          unfold roster
          rw [projection]
          exact (roster_replace_ids p.staged.registry.sessionIds p.member same).trans row
        simp only [show slot = prepareSlot st s i from rfl] at fork
        simp only [fork, Bool.false_eq_true, ite_false]
        change Outcomes (match (if rq.detached then (published, t, []) else select published t i) with
          | (after, result, selected) => .ok (after, result, l,
              slot.2.2 ++ ["pane-created"] ++ selected ++ ["window-created", "window-linked"])) _ _
        cases detached : rq.detached with
        | true => exact publishedRow
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have kept := select_roster_ids ids live i
          cases eq : select published t i with
          | mk after values =>
            rw [eq] at kept
            rcases values with ⟨_, _⟩
            exact kept.trans publishedRow

theorem groupedNewSlot_live {st : State} {s : Session} (before : Live st) (mem : s ∈ st.sessions)
    (target : Find.FindState) (cmd : Parse.Cmd) (scanned : Bool) :
    let (after, dst, _) := groupedNewSlot st s target cmd scanned
    Live after ∧ dst ∈ after.sessions ∧ after.nextPane = st.nextPane := by
  unfold groupedNewSlot
  dsimp only
  split
  · cases eq : shuffleLinks st s (if scanned then none else target.link.bind (fun l => linkAt s l.index))
      (has cmd 'b') with
    | none => exact ⟨before, mem, rfl⟩
    | some plan =>
      rcases plan with ⟨after, dst, idx, rekey⟩
      have h := shuffleLinks_preserves before mem eq
      exact ⟨h.1, h.2.1, h.2.2.2⟩
  · exact ⟨before, mem, rfl⟩

theorem groupedSpawnMetadata_live {st : State} {s : Session} (before : Live st) (mem : s ∈ st.sessions)
    (idx : Option Nat) (overwrite : Bool) :
    let (after, dst) := groupedSpawnMetadata st s idx overwrite
    Live after ∧ dst ∈ after.sessions ∧ after.nextPane = st.nextPane := by
  cases overwrite
  · exact ⟨before, mem, rfl⟩
  · let alerts := s.linkAlerts.filter (fun pair => some pair.1 != idx)
    let updated := {s with linkAlerts := alerts}
    have wf := replaceLinkMetadata_open before.1 mem alerts s.linkGeneration
    have rosterEq := roster_replace (new := updated) before.1.registry mem rfl
    change Live (replaceSession st updated) ∧ updated ∈ (replaceSession st updated).sessions ∧ _
    exact ⟨⟨wf, before.2.of_roster_subset (fun {_} h => by rwa [rosterEq] at h)⟩,
      replaceSession_member mem rfl, rfl⟩

theorem prepareGroupedSpawn_live (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    {s : Session} (target : Find.FindState) (name : Option Bytes) (scanned : Bool)
    (before : Live st) (mem : s ∈ st.sessions) (path : Option Bytes := none) :
    let (after, dst, rq) := prepareGroupedSpawn g st inv cmd s target name scanned path
    Live after ∧ dst ∈ after.sessions ∧ after.nextPane = st.nextPane ∧ rq.overwrite = has cmd 'k' := by
  have slot := groupedNewSlot_live before mem target cmd scanned
  unfold prepareGroupedSpawn
  generalize eq : groupedNewSlot st s target cmd scanned = chosen at slot ⊢
  rcases chosen with ⟨after, dst, idx⟩
  dsimp only at slot
  have cleared := groupedSpawnMetadata_live slot.1 slot.2.1 idx (has cmd 'k')
  change Live (groupedSpawnMetadata after dst idx (has cmd 'k')).1 ∧
    (groupedSpawnMetadata after dst idx (has cmd 'k')).2 ∈
      (groupedSpawnMetadata after dst idx (has cmd 'k')).1.sessions ∧
    (groupedSpawnMetadata after dst idx (has cmd 'k')).1.nextPane = st.nextPane ∧
    has cmd 'k' = has cmd 'k'
  exact ⟨cleared.1, cleared.2.1, cleared.2.2.trans slot.2.2, rfl⟩

def GroupedNewWindowForkException (g : Given) (st : State) (cmd : Parse.Cmd) : Prop :=
  (has cmd 'k' = true ∨ has cmd 'a' = true ∨ has cmd 'b' = true) ∧
  !(has cmd 'E' || positionals cmd == [[]]) = true ∧
  g.panePid st.nextPane = 0

theorem shuffleLinks_cwd_env {st out : State} {s shifted : Session} {idx : Nat} {key : Nat → Nat}
    {anchor : Option Winlink} {first : Bool} (before : Live st) (member : s ∈ st.sessions)
    (done : shuffleLinks st s anchor first = some (out, shifted, idx, key)) :
    shifted.id = s.id ∧ shifted.group = s.group ∧ shifted.cwd = s.cwd ∧
      shifted.environment = s.environment ∧ out.options = st.options := by
  unfold shuffleLinks at done
  cases h : shuffle st s anchor first with
  | none => simp [h, bind, Option.bind] at done
  | some result =>
    rcases result with ⟨middle, keys, i, rekey⟩
    have found := shuffle_spec before.1.close member h
    have actual : some (replaceSession middle {keys with linkAlerts := s.linkAlerts.map fun (i, bits) => (rekey i, bits)},
        {keys with linkAlerts := s.linkAlerts.map fun (i, bits) => (rekey i, bits)}, i, rekey) =
        some (out, shifted, idx, key) := by simpa only [h, bind, Option.bind, pure] using done
    have eq := Option.some.inj actual
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [found.session]
      rfl
    · rw [found.session]
      rfl
    · rw [found.session]
      rfl
    · rw [found.session]
      rfl
    · change middle.options = st.options
      rw [found.state]; rfl

theorem groupedNewSlot_spec {st : State} {s : Session} (before : Live st) (sync : Synchronized st)
    (mem : s ∈ st.sessions) (target : Find.FindState) (cmd : Parse.Cmd) (scanned : Bool) :
    let (after, dst, idx) := groupedNewSlot st s target cmd scanned
    Live after ∧ dst ∈ after.sessions ∧ after.nextPane = st.nextPane ∧ after.options = st.options ∧
      dst.id = s.id ∧ dst.group = s.group ∧ dst.cwd = s.cwd ∧ dst.environment = s.environment ∧
      SynchronizedExcept after s.group ∧
      ((after = st ∧ dst = s ∧ Synchronized after) ∨
        ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ ∃ i, idx = some i ∧ linkAt dst i = none)) := by
  unfold groupedNewSlot
  dsimp only
  split
  · rename_i sh
    cases eq : shuffleLinks st s (if scanned then none else target.link.bind (fun l => linkAt s l.index))
        (has cmd 'b') with
    | none => exact ⟨before, mem, rfl, rfl, rfl, rfl, rfl, rfl, sync.except s.group, Or.inl ⟨rfl, rfl, sync⟩⟩
    | some plan =>
      rcases plan with ⟨after, dst, idx, rekey⟩
      have h := shuffleLinks_preserves before mem eq
      have m := shuffleLinks_cwd_env before mem eq
      have sx := shuffleLinks_synchronizedExcept before (sync.except s.group) mem eq
      exact ⟨h.1, h.2.1, h.2.2.2, m.2.2.2.2, m.1, m.2.1, m.2.2.1, m.2.2.2.1, sx,
        Or.inr ⟨Bool.or_eq_true_iff.mp sh, idx, rfl, h.2.2.1⟩⟩
  · exact ⟨before, mem, rfl, rfl, rfl, rfl, rfl, rfl, sync.except s.group, Or.inl ⟨rfl, rfl, sync⟩⟩

theorem groupedSpawnMetadata_spec {st : State} {s : Session} (before : Live st) (mem : s ∈ st.sessions)
    (idx : Option Nat) (overwrite : Bool) :
    let (after, dst) := groupedSpawnMetadata st s idx overwrite
    Live after ∧ dst ∈ after.sessions ∧ after.nextPane = st.nextPane ∧ after.options = st.options ∧
      dst.id = s.id ∧ dst.group = s.group ∧ dst.cwd = s.cwd ∧ dst.environment = s.environment ∧
      dst.links = s.links ∧
      (Synchronized st → Synchronized after) ∧
      (∀ gname, SynchronizedExcept st gname → SynchronizedExcept after gname) := by
  cases overwrite
  · exact ⟨before, mem, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, fun _ h => h⟩
  · let alerts := s.linkAlerts.filter (fun pair => some pair.1 != idx)
    let updated := {s with linkAlerts := alerts}
    have wf := replaceLinkMetadata_open before.1 mem alerts s.linkGeneration
    have rosterEq := roster_replace (new := updated) before.1.registry mem rfl
    have sameGL : ∀ a ∈ (replaceSession st updated).sessions,
        ∃ b ∈ st.sessions, a.group = b.group ∧ a.links = b.links := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      by_cases eq : b.id = s.id
      · have beq := registryId_inj Session.id before.1.registry.sessionIds hb mem eq
        subst b
        exact ⟨s, mem, by simp [updated], by simp [updated]⟩
      · exact ⟨b, hb, by simp [updated, eq], by simp [updated, eq]⟩
    change Live (replaceSession st updated) ∧ updated ∈ (replaceSession st updated).sessions ∧ _
    refine ⟨⟨wf, before.2.of_roster_subset (fun {_} h => by rwa [rosterEq] at h)⟩,
      replaceSession_member mem rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro sync a ha b hb named same
      obtain ⟨a0, ha0, ga, la⟩ := sameGL a ha
      obtain ⟨b0, hb0, gb, lb⟩ := sameGL b hb
      exact la.trans ((sync a0 ha0 b0 hb0 (ga ▸ named) (ga.symm.trans (same.trans gb))).trans lb.symm)
    · intro gname sx a ha b hb named same neG
      obtain ⟨a0, ha0, ga, la⟩ := sameGL a ha
      obtain ⟨b0, hb0, gb, lb⟩ := sameGL b hb
      exact la.trans ((sx a0 ha0 b0 hb0 (ga ▸ named) (ga.symm.trans (same.trans gb)) (ga ▸ neG)).trans lb.symm)

theorem prepareGroupedSpawn_spec (g : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    {s : Session} (target : Find.FindState) (name : Option Bytes) (scanned : Bool)
    (path : Option Bytes) (before : Live st) (sync : Synchronized st) (mem : s ∈ st.sessions) :
    let (after, dst, rq) := prepareGroupedSpawn g st inv cmd s target name scanned path
    Live after ∧ dst ∈ after.sessions ∧ after.nextPane = st.nextPane ∧ after.options = st.options ∧
      dst.id = s.id ∧ dst.group = s.group ∧ dst.cwd = s.cwd ∧ dst.environment = s.environment ∧
      rq.cwd = some (paneDirectory st inv (some s) path) ∧
      rq.environment = environmentAssignments ∅ cmd ∧
      rq.overwrite = has cmd 'k' ∧
      rq.empty = (has cmd 'E' || positionals cmd == [[]]) ∧
      SynchronizedExcept after s.group ∧
      (Synchronized after ∨
        ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ ∃ i, rq.index = some i ∧ linkAt dst i = none)) ∧
      observeSpawn g after dst rq after.nextPane =
        observeSpawn g st s (newWindowRequest g st st inv cmd s rq.index name path) st.nextPane := by
  have slot := groupedNewSlot_spec before sync mem target cmd scanned
  unfold prepareGroupedSpawn
  generalize eq : groupedNewSlot st s target cmd scanned = chosen at slot ⊢
  rcases chosen with ⟨after1, dst1, idx⟩
  dsimp only at slot ⊢
  obtain ⟨live1, mem1, np1, opt1, id1, grp1, cwd1, env1, sx1, branch1⟩ := slot
  have mRes := groupedSpawnMetadata_spec live1 mem1 idx (has cmd 'k')
  generalize eq2 : groupedSpawnMetadata after1 dst1 idx (has cmd 'k') = chosen2 at mRes ⊢
  rcases chosen2 with ⟨after, dst⟩
  dsimp only at mRes ⊢
  obtain ⟨live2, mem2, np2, opt2, id2, grp2, cwd2, env2, links2, keepSync, keepSx⟩ := mRes
  have cwdEq : dst.cwd = s.cwd := cwd2.trans cwd1
  have envEq : dst.environment = s.environment := env2.trans env1
  have idEq : dst.id = s.id := id2.trans id1
  have grpEq : dst.group = s.group := grp2.trans grp1
  have npEq : after.nextPane = st.nextPane := np2.trans np1
  have optEq : after.options = st.options := opt2.trans opt1
  have pdEq : paneDirectory st inv (some dst) path = paneDirectory st inv (some s) path := by
    unfold paneDirectory callerDirectory
    simp [cwdEq]
  refine ⟨live2, mem2, npEq, optEq, idEq, grpEq, cwdEq, envEq, ?_, rfl, rfl, rfl,
    keepSx s.group sx1, ?_, ?_⟩
  · simp [newWindowRequest, pdEq]
  · rcases branch1 with ⟨rfl, rfl, sync1⟩ | ⟨ab, i, rfl, vac⟩
    · exact Or.inl (keepSync sync1)
    · refine Or.inr ⟨ab, i, rfl, ?_⟩
      unfold linkAt at vac ⊢
      rw [links2]
      exact vac
  · unfold observeSpawn processEnvironment defaultShell newWindowRequest
    simp [npEq, optEq, idEq, cwdEq, envEq, pdEq]

theorem spawnWindow_error_status {g : Given} {st : State} {s : Session} {rq : SpawnRequest}
    {e : Step} (failed : spawnWindow g st s rq = .error e) : e.status = .error := by
  cases idx : spawnIndex g st s rq with
  | none =>
    unfold spawnWindow at failed
    change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = none at idx
    simp only [idx] at failed
    exact (Except.error.inj failed) ▸ rfl
  | some i =>
    cases bad : ((linkAt s i).isSome && !rq.overwrite) with
    | true =>
      unfold spawnWindow at failed
      change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = some i at idx
      simp only [idx, bad, ite_true] at failed
      exact (Except.error.inj failed) ▸ rfl
    | false =>
      rw [spawnWindow_at idx bad] at failed
      unfold spawnAtSlot at failed
      dsimp only at failed
      split at failed
      · exact (Except.error.inj failed) ▸ rfl
      · split at failed <;> contradiction

theorem spawnWindow_live {g : Given} {st : State} {s : Session} (cmd : Parse.Cmd)
    (rq : SpawnRequest) (wf : Live st) (member : s ∈ st.sessions)
    (safe : ∀ i, spawnIndex g st s rq = some i → spawnForkFails g st rq = true →
      ((linkAt s i).isSome && !rq.overwrite) = false →
      ((linkAt s i).isSome && s.current == i) = false) :
    Outcomes (spawnWindow g st s rq) (fun a => Live a.1) (fun e => Live e.state) := by
  have preserved := spawnLinked_outcomes g st st s cmd rq wf.1.close member (Or.inl rfl) safe
  have same := spawnWindow_roster rq wf.1.close member (g := g)
  cases result : spawnWindow g st s rq with
  | ok a =>
    rw [result] at preserved same
    exact live_nil preserved (wf.2.of_roster_subset (fun {_} h => by rwa [same] at h))
  | error e =>
    rw [result] at preserved same
    have eq : atomicOutside st e = e := by simp [atomicOutside, spawnWindow_error_status result]
    change Preserved st cmd (atomicOutside st e) at preserved
    rw [eq] at preserved
    exact live_nil preserved.1 (wf.2.of_roster_subset (fun {_} h => by rwa [same] at h))

theorem releaseWindow_keeps_linked {st : State} {w : Window} {s : Session} {l : Winlink}
    (hw : w ∈ st.windows) (hs : s ∈ st.sessions) (hl : l ∈ s.links) (widEq : l.window = w.id)
    (wid : Nat) (pin : Option Nat) :
    w ∈ (releaseWindow st wid pin).1.windows := by
  unfold releaseWindow
  by_cases same : wid = w.id
  · subst same
    have nonEmpty : (sessionsLinking st w.id).isEmpty = false := by
      have mem : s ∈ sessionsLinking st w.id :=
        List.mem_filter.mpr ⟨hs, List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr widEq⟩⟩
      cases h : sessionsLinking st w.id with
      | nil => rw [h] at mem; cases mem
      | cons _ _ => rfl
    simp [nonEmpty, hw]
  · split
    · exact hw
    · change w ∈ st.windows.filter (·.id != wid)
      exact List.mem_filter.mpr ⟨hw, bne_iff_ne.mpr (Ne.symm same)⟩

theorem drainLinks_keeps_linked {st : State} {w : Window} {s : Session} {l : Winlink}
    (hw : w ∈ st.windows) (hs : s ∈ st.sessions) (hl : l ∈ s.links) (widEq : l.window = w.id)
    (sid : Nat) (kept : List Winlink) (pin : Option Nat) (links : List Winlink) :
    w ∈ (drainLinks st sid kept pin links).1.windows := by
  induction links generalizing st with
  | nil => exact hw
  | cons lk rest ih =>
    unfold drainLinks
    dsimp only
    let lp := if rest.any (·.window == lk.window) then some lk.window else pin
    have stepW := releaseWindow_keeps_linked hw hs hl widEq lk.window lp
    have stepS : s ∈ (releaseWindow st lk.window lp).1.sessions := by
      have eqS : (releaseWindow st lk.window lp).1.sessions = st.sessions := by
        unfold releaseWindow
        split <;> rfl
      rw [eqS]; exact hs
    exact ih stepW stepS

theorem syncOne_keeps_src_and_window {st : State} {w : Window} {s : Session} {l : Winlink}
    (hw : w ∈ st.windows) (hs : s ∈ st.sessions) (hl : l ∈ s.links) (widEq : l.window = w.id)
    (dst : Nat) (pin : Option Nat) :
    (∃ s' ∈ (syncOne st s.id dst pin).1.sessions, s'.id = s.id ∧ l ∈ s'.links) ∧
      w ∈ (syncOne st s.id dst pin).1.windows := by
  unfold syncOne
  by_cases same : (s.id == dst) = true
  · simp only [same, ite_true]
    exact ⟨⟨s, hs, rfl, hl⟩, hw⟩
  · simp only [same, Bool.false_eq_true, ite_false]
    have neDst : s.id ≠ dst := fun eq => same (beq_iff_eq.mpr eq)
    cases hSrc : sessionById st s.id with
    | none => exact ⟨⟨s, hs, rfl, hl⟩, hw⟩
    | some source =>
      cases hDst : sessionById st dst with
      | none => exact ⟨⟨s, hs, rfl, hl⟩, hw⟩
      | some recipient =>
        by_cases empty : source.links.isEmpty = true
        · simp only [empty, ite_true]
          exact ⟨⟨s, hs, rfl, hl⟩, hw⟩
        · simp only [empty, Bool.false_eq_true, ite_false]
          let prepared := (chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)
          have prepKeep : (∃ s' ∈ prepared.1.sessions, s'.id = s.id ∧ l ∈ s'.links) ∧
              w ∈ prepared.1.windows := by
            unfold prepared
            cases chooseOldCurrent source recipient with
            | none => exact ⟨⟨s, hs, rfl, hl⟩, hw⟩
            | some idx =>
              dsimp only [Option.elim]
              unfold selectSlot
              cases linkAt recipient idx with
              | none => exact ⟨⟨s, hs, rfl, hl⟩, hw⟩
              | some lk =>
                by_cases cur : (idx == recipient.current) = true
                · simp only [cur, ite_true]; exact ⟨⟨s, hs, rfl, hl⟩, hw⟩
                · simp only [cur, Bool.false_eq_true, ite_false]
                  have sInSel : s ∈ (select st recipient idx).1.sessions := by
                    unfold select
                    simp only [cur, Bool.false_eq_true, ite_false]
                    have recId : recipient.id = dst := (session_lookup hDst).2
                    have neR : s.id ≠ (selectIndex recipient idx (some (st.nextWindow, st.clock + 1))).id := by
                      have sidR : (selectIndex recipient idx (some (st.nextWindow, st.clock + 1))).id = recipient.id := by
                        unfold selectIndex; split <;> rfl
                      rw [sidR, recId]; exact neDst
                    exact replaceSession_member_other hs neR
                  have winSel : (clearAlertsOn (select st recipient idx).1 lk.window).windows = st.windows := by
                    unfold clearAlertsOn select
                    simp only [cur, Bool.false_eq_true, ite_false]
                    rfl
                  refine ⟨⟨{ s with linkAlerts := s.linkAlerts.filter (fun pair => !(linkAt s pair.1).any (fun (link : Winlink) => link.window == lk.window)) },
                    List.mem_map_of_mem sInSel, rfl, hl⟩, winSel ▸ hw⟩
          cases h1 : sessionById prepared.1 s.id with
          | none => exact prepKeep
          | some source' =>
            cases h2 : sessionById prepared.1 dst with
            | none => exact prepKeep
            | some recipient' =>
              dsimp only
              unfold rebuildPeer
              cases hHead : source'.links.head? with
              | none => exact prepKeep
              | some first =>
                dsimp only
                obtain ⟨⟨s1, hs1, id1, hl1⟩, hw1⟩ := prepKeep
                have neR' : s1.id ≠ recipient'.id := by
                  rw [id1, (session_lookup h2).2]; exact neDst
                have s1InBind : ∃ s2 ∈ (bindReplica prepared.1 source' recipient' first).sessions,
                    s2.id = s.id ∧ l ∈ s2.links := by
                  have inRep : s1 ∈ (replaceSession prepared.1 (rebuildSession source' recipient' first)).sessions :=
                    replaceSession_member_other hs1 (by simpa [rebuildSession] using neR')
                  exact ⟨{ s1 with dormantMark := s1.dormantMark.filter (·.1.session != recipient'.id) },
                    List.mem_map_of_mem inRep, id1, hl1⟩
                obtain ⟨s2, hs2, id2, hl2⟩ := s1InBind
                have hw2 : w ∈ (bindReplica prepared.1 source' recipient' first).windows := hw1
                have s2After : s2 ∈ (drainLinks (bindReplica prepared.1 source' recipient' first)
                    recipient'.id source'.links pin (sessionLinkOrder recipient')).1.sessions := by
                  rw [drainLinks_sessions]; exact hs2
                exact ⟨⟨s2, s2After, id2, hl2⟩,
                  drainLinks_keeps_linked hw2 hs2 hl2 widEq recipient'.id source'.links pin (sessionLinkOrder recipient')⟩

theorem syncFrom_keeps_src_and_window {st : State} {w : Window} {s : Session} {l : Winlink}
    (hw : w ∈ st.windows) (hs : s ∈ st.sessions) (hl : l ∈ s.links) (widEq : l.window = w.id)
    (pin : Option Nat := none) :
    (∃ s' ∈ (syncFrom st s.id pin).1.sessions, s'.id = s.id ∧ l ∈ s'.links) ∧
      w ∈ (syncFrom st s.id pin).1.windows := by
  unfold syncFrom
  cases h : sessionById st s.id with
  | none => exact ⟨⟨s, hs, rfl, hl⟩, hw⟩
  | some s0 =>
    have loop (ps : List Session) (state : State) (evs : List Event)
        (hCur : (∃ s' ∈ state.sessions, s'.id = s.id ∧ l ∈ s'.links) ∧ w ∈ state.windows) :
        (∃ s' ∈ (ps.foldl (fun (acc : State × List Event) peer =>
          let (st1, em) := syncOne acc.1 s.id peer.id pin
          (st1, acc.2 ++ em)) (state, evs)).1.sessions, s'.id = s.id ∧ l ∈ s'.links) ∧
        w ∈ (ps.foldl (fun (acc : State × List Event) peer =>
          let (st1, em) := syncOne acc.1 s.id peer.id pin
          (st1, acc.2 ++ em)) (state, evs)).1.windows := by
      induction ps generalizing state evs with
      | nil => exact hCur
      | cons p rest ih =>
        rw [List.foldl_cons]
        obtain ⟨⟨s1, hs1, id1, hl1⟩, hw1⟩ := hCur
        have step := syncOne_keeps_src_and_window hw1 hs1 hl1 widEq p.id pin
        rw [id1] at step
        exact ih _ _ step
    exact loop (peers st s0) st [] ⟨⟨s, hs, rfl, hl⟩, hw⟩

theorem insertOrdered_self {α : Type} (lt : α → α → Prop) [DecidableRel lt] (x : α) (xs : List α) :
    x ∈ insertOrdered lt x xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons hd tl ih =>
    unfold insertOrdered
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ih

theorem spawnWindow_sync_spec {g : Given} {st : State} {s : Session} (cmd : Parse.Cmd)
    (rq : SpawnRequest) (wf : Live st) (member : s ∈ st.sessions)
    (syncEx : SynchronizedExcept st s.group)
    (safe : (Synchronized st ∧ (spawnForkFails g st rq = true → rq.overwrite = false)) ∨
      (spawnForkFails g st rq = false ∧ ∃ i, rq.index = some i ∧ linkAt s i = none)) :
    Outcomes (spawnWindow g st s rq)
      (fun a => Live a.1 ∧ SynchronizedExcept a.1 s.group ∧
        a.2.1 ∈ a.1.sessions ∧ a.2.1.id = s.id ∧ a.2.1.group = s.group ∧
        a.2.2.1 ∈ a.2.1.links ∧
        ∃ w ∈ a.1.windows, w.id = a.2.2.1.window ∧ ∃ p ∈ w.panes, p.startPath = rq.cwd.getD s.cwd)
      (fun e => Live e.state ∧ Synchronized e.state ∧ e.status = .error) := by
  have noCurrentFork : ∀ i, spawnIndex g st s rq = some i → spawnForkFails g st rq = true →
      ((linkAt s i).isSome && !rq.overwrite) = false →
      ((linkAt s i).isSome && s.current == i) = false := by
    intro i idx fork free
    rcases safe with ⟨_, noK⟩ | ⟨noFork, _⟩
    · have noOvr := noK fork
      have noneL : (linkAt s i).isSome = false := by simpa [noOvr] using free
      simp [noneL]
    · rw [noFork] at fork; cases fork
  have liveOut := spawnWindow_live cmd rq wf member noCurrentFork
  cases idx : spawnIndex g st s rq with
  | none =>
    rcases safe with ⟨sync, _⟩ | ⟨_, i, hIdx, _⟩
    · unfold spawnWindow
      change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = none at idx
      simp only [idx]
      exact ⟨wf, sync, rfl⟩
    · simp [spawnIndex, hIdx] at idx
  | some i =>
    cases overwrite : ((linkAt s i).isSome && !rq.overwrite) with
    | true =>
      rcases safe with ⟨sync, _⟩ | ⟨_, j, hIdx, vac⟩
      · unfold spawnWindow
        change rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) = some i at idx
        simp only [idx, overwrite, ite_true]
        exact ⟨wf, sync, rfl⟩
      · have eqJ : j = i := by simpa [spawnIndex, hIdx] using idx
        subst eqJ
        simp [vac] at overwrite
    | false =>
      rw [spawnWindow_at idx overwrite] at liveOut ⊢
      let slot := prepareSlot st s i
      have p := prepareSlot_spec (idx := i) (StagedWF.of_open (OpenWF.of_wellFormed wf.1.close []) s.id) member
      have pGrp : slot.2.1.group = s.group := (congrArg (fun r => r.2.1) (prepared_membership st s i))
      have pCwd : slot.2.1.cwd = s.cwd := prepared_cwd st s i
      unfold spawnAtSlot at liveOut ⊢
      dsimp only at liveOut ⊢
      by_cases fork : spawnForkFails g slot.1 rq = true
      · have forkSt : spawnForkFails g st rq = true := by
          unfold spawnForkFails at fork ⊢
          rw [show slot = prepareSlot st s i from rfl, p.paneCounter] at fork
          exact fork
        rcases safe with ⟨sync, noK⟩ | ⟨noFork, _⟩
        · have noOvr := noK forkSt
          have noneL : linkAt s i = none := by
            cases hl : linkAt s i <;> simp [hl, noOvr] at overwrite ⊢
          have slotEq : (prepareSlot st s i).1 = st := by
            simp [prepareSlot, noneL]
          simp only [show slot = prepareSlot st s i from rfl] at fork
          simp only [fork, ite_true] at liveOut ⊢
          have sessEq : (spawnReserved (prepareSlot st s i).1).sessions = st.sessions := by
            rw [slotEq]; rfl
          refine ⟨liveOut, ?_, rfl⟩
          intro a ha b hb named same
          change a ∈ (spawnReserved (prepareSlot st s i).1).sessions at ha
          change b ∈ (spawnReserved (prepareSlot st s i).1).sessions at hb
          rw [sessEq] at ha hb
          exact sync a ha b hb named same
        · rw [noFork] at forkSt; cases forkSt
      · let active := (freshActivePoint (spawnReserved slot.1)).2
        let w := makeWindow g active slot.2.1 rq slot.1.nextWindow slot.1.nextPane
          (spawnReserved slot.1).nextActivePoint
        let l : Winlink := ⟨i, slot.1.nextWindow⟩
        let t := if spawnDirect s i then {insertLink slot.2.1 l with current := i} else insertLink slot.2.1 l
        let published := publishWindow active t w slot.1.nextPane rq.name.isSome
        have tGrp : t.group = s.group := by unfold t; split <;> exact pGrp
        have tId : t.id = s.id := by unfold t; split <;> exact p.id
        have lInT : l ∈ t.links := by
          have hl : l ∈ (insertLink slot.2.1 l).links := insertOrdered_self _ l slot.2.1.links
          unfold t; split <;> exact hl
        have slotSx : SynchronizedExcept slot.1 s.group := by
          have replSx := synchronizedExcept_replace syncEx pGrp rfl
          exact synchronizedExcept_of_groupLinks_subset replSx (fun a ha => ⟨a, p.sessions ▸ ha, rfl, rfl⟩)
        have pubSess : published.sessions = (replaceSession slot.1 t).sessions := by
          unfold published publishWindow; split <;> rfl
        have pubSx : SynchronizedExcept published s.group := by
          have replSx := synchronizedExcept_replace slotSx tGrp rfl
          exact synchronizedExcept_of_groupLinks_subset replSx (fun a ha => ⟨a, pubSess ▸ ha, rfl, rfl⟩)
        have tInPub : t ∈ published.sessions := by
          rw [pubSess]
          exact replaceSession_member p.member (tId.trans p.id.symm)
        have wInPub : w ∈ published.windows := by
          have hIns : w ∈ (insertWindow active w).windows := insertOrdered_self _ w active.windows
          unfold published publishWindow
          split <;> exact hIns
        have wPane : w.id = l.window ∧ ∃ pn ∈ w.panes, pn.startPath = rq.cwd.getD s.cwd := by
          refine ⟨rfl, ?_⟩
          refine ⟨_, List.mem_cons_self, ?_⟩
          simp [pCwd]
        simp only [show slot = prepareSlot st s i from rfl] at fork
        simp only [fork, Bool.false_eq_true, ite_false] at liveOut ⊢
        change Outcomes (match (if rq.detached then (published, t, []) else select published t i) with
          | (after, result, selected) => .ok (after, result, l,
              slot.2.2 ++ ["pane-created"] ++ selected ++ ["window-created", "window-linked"])) _ _ at liveOut ⊢
        cases detached : rq.detached with
        | true =>
          rw [detached] at liveOut
          simp only [ite_true] at liveOut ⊢
          dsimp only [Outcomes] at liveOut ⊢
          exact ⟨liveOut, pubSx, tInPub, tId, tGrp, lInT, w, wInPub, wPane⟩
        | false =>
          rw [detached] at liveOut
          simp only [Bool.false_eq_true, ite_false] at liveOut ⊢
          cases selEq : select published t i with
          | mk after rest =>
            rcases rest with ⟨sOut, selected⟩
            rw [selEq] at liveOut
            dsimp only [Outcomes] at liveOut ⊢
            have selProps : SynchronizedExcept after s.group ∧ sOut ∈ after.sessions ∧
                sOut.id = t.id ∧ sOut.group = t.group ∧ sOut.links = t.links ∧
                after.windows = published.windows := by
              unfold select at selEq
              by_cases cur : (i == t.current) = true
              · simp only [cur, ite_true, Prod.mk.injEq] at selEq
                obtain ⟨rfl, rfl, _⟩ := selEq
                exact ⟨pubSx, tInPub, rfl, rfl, rfl, rfl⟩
              · simp only [cur, Bool.false_eq_true, ite_false, Prod.mk.injEq] at selEq
                obtain ⟨rfl, rfl, _⟩ := selEq
                have sIdx : (selectIndex t i (some (published.nextWindow, published.clock + 1))).id = t.id ∧
                    (selectIndex t i (some (published.nextWindow, published.clock + 1))).group = t.group ∧
                    (selectIndex t i (some (published.nextWindow, published.clock + 1))).links = t.links := by
                  unfold selectIndex; split <;> exact ⟨rfl, rfl, rfl⟩
                refine ⟨synchronizedExcept_replace pubSx (sIdx.2.1.trans tGrp) rfl,
                  replaceSession_member tInPub sIdx.1, sIdx.1, sIdx.2.1, sIdx.2.2, rfl⟩
            exact ⟨liveOut, selProps.1, selProps.2.1, selProps.2.2.1.trans tId,
              selProps.2.2.2.1.trans tGrp, selProps.2.2.2.2.1.symm ▸ lInT,
              w, selProps.2.2.2.2.2.symm ▸ wInPub, wPane⟩

theorem atomicOutside_live {original : State} {step : Step} (start : Live original)
    (after : Live step.state) : Live (atomicOutside original step).state := by
  cases status : step.status <;> first
    | simpa [atomicOutside, status] using start
    | simpa [atomicOutside, status] using after

theorem finishGroupedSpawn_live (g : Given) (original : State) (inv : Invocation)
    (cmd : Parse.Cmd) {st : State} (s : Session) (link : Winlink) (events : List Event)
    (start : Live original) (after : Live st) :
    Outcomes (finishGroupedSpawn g original inv cmd st s link events) (fun step => Live step.state)
      (fun e => Live (atomicOutside original e).state) := by
  unfold finishGroupedSpawn
  have next := syncFrom_live after s.id
  cases rebuilt : syncFrom st s.id with
  | mk state ev =>
    rw [rebuilt] at next
    exact (printResult_outcomes ..).mono (fun _ eq => eq.1.symm ▸ next) (fun _ failure => by
      obtain ⟨_, _, rfl⟩ := failure
      exact start)

theorem finishGroupedSpawn_sync (g : Given) (original : State) (inv : Invocation)
    (cmd : Parse.Cmd) {st : State} {s : Session} {link : Winlink} {w : Window}
    (events : List Event)
    (start : Live original) (startSync : Synchronized original)
    (after : Live st) (afterSx : SynchronizedExcept st s.group)
    (memS : s ∈ st.sessions) (hl : link ∈ s.links) (hw : w ∈ st.windows) (widEq : link.window = w.id) :
    Outcomes (finishGroupedSpawn g original inv cmd st s link events)
      (fun step => Live step.state ∧ Synchronized step.state ∧
        (∃ s' ∈ step.state.sessions, s'.id = s.id ∧ link ∈ s'.links) ∧ w ∈ step.state.windows)
      (fun e => Live (atomicOutside original e).state ∧ Synchronized (atomicOutside original e).state ∧
        (atomicOutside original e).status ≠ .ok) := by
  unfold finishGroupedSpawn
  have nextLive := syncFrom_live after s.id
  have hSrc : sessionById st s.id = some s := by
    obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨s, memS, rfl⟩
    have eqX := registryId_inj Session.id after.1.registry.sessionIds (session_lookup hx).1 memS (session_lookup hx).2
    subst x; exact hx
  have nextSync := syncFrom_synchronizes (pin := none) after.1 hSrc (fun _ h => by cases h) afterSx
  have nextWin := syncFrom_keeps_src_and_window hw memS hl widEq
  cases rebuilt : syncFrom st s.id with
  | mk state ev =>
    rw [rebuilt] at nextLive nextSync nextWin
    exact (printResult_outcomes ..).mono
      (fun _ eq => by rw [eq.1]; exact ⟨nextLive, nextSync, nextWin.1, nextWin.2⟩)
      (fun _ failure => by
        obtain ⟨_, _, rfl⟩ := failure
        exact ⟨start, startSync, by simp [atomicOutside, outside]⟩)

theorem newGroupedWindow_spec (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st) :
    let step := newGroupedWindow g st inv cmd
    ((WellFormed step.state ∧ GroupsOK step.state ∧ Synchronized step.state) ∨
      GroupedNewWindowForkException g st cmd) ∧
    (step.status = .ok →
      (∃ target s name l scanned,
        resolve g st inv (flag cmd 't') .window { windowIndex := true } = .ok target ∧
        resolvedSession st target = .ok s ∧
        useName g st inv (sessionScope s) (flag cmd 'n') "window" = .ok name ∧
        existingWindow g st inv cmd s (targetIndex target) name = .ok (some l, scanned)) ∨
      (∃ target s name scanned path,
        resolve g st inv (flag cmd 't') .window { windowIndex := true } = .ok target ∧
        resolvedSession st target = .ok s ∧
        useName g st inv (sessionScope s) (flag cmd 'n') "window" = .ok name ∧
        existingWindow g st inv cmd s (targetIndex target) name = .ok (none, scanned) ∧
        expandDirectory g st inv (sessionScope s) (flag cmd 'c') = .ok path ∧
        let (prepared, old, rq) := prepareGroupedSpawn g st inv cmd s target name scanned path
        rq.cwd = some (paneDirectory st inv (some s) path) ∧
        rq.environment = environmentAssignments ∅ cmd ∧
        observeSpawn g prepared old rq prepared.nextPane =
          observeSpawn g st s (newWindowRequest g st st inv cmd s rq.index name path) st.nextPane ∧
        ∃ s' ∈ step.state.sessions, s'.id = s.id ∧
          ∃ l ∈ s'.links, ∃ w ∈ step.state.windows, w.id = l.window ∧
            ∃ p ∈ w.panes, p.startPath = paneDirectory st inv (some s) path)) := by
  let before := live_nil wf groups
  let okPost (step : Step) : Prop :=
    step.status = .ok →
      (∃ target s name l scanned,
        resolve g st inv (flag cmd 't') .window { windowIndex := true } = .ok target ∧
        resolvedSession st target = .ok s ∧
        useName g st inv (sessionScope s) (flag cmd 'n') "window" = .ok name ∧
        existingWindow g st inv cmd s (targetIndex target) name = .ok (some l, scanned)) ∨
      (∃ target s name scanned path,
        resolve g st inv (flag cmd 't') .window { windowIndex := true } = .ok target ∧
        resolvedSession st target = .ok s ∧
        useName g st inv (sessionScope s) (flag cmd 'n') "window" = .ok name ∧
        existingWindow g st inv cmd s (targetIndex target) name = .ok (none, scanned) ∧
        expandDirectory g st inv (sessionScope s) (flag cmd 'c') = .ok path ∧
        let (prepared, old, rq) := prepareGroupedSpawn g st inv cmd s target name scanned path
        rq.cwd = some (paneDirectory st inv (some s) path) ∧
        rq.environment = environmentAssignments ∅ cmd ∧
        observeSpawn g prepared old rq prepared.nextPane =
          observeSpawn g st s (newWindowRequest g st st inv cmd s rq.index name path) st.nextPane ∧
        ∃ s' ∈ step.state.sessions, s'.id = s.id ∧
          ∃ l ∈ s'.links, ∃ w ∈ step.state.windows, w.id = l.window ∧
            ∃ p ∈ w.panes, p.startPath = paneDirectory st inv (some s) path)
  let P (step : Step) : Prop :=
    ((Live step.state ∧ Synchronized step.state) ∨ GroupedNewWindowForkException g st cmd) ∧
    okPost step
  have ofFail : ∀ e, OrdinaryFailure st e → P (atomicOutside st e) := by
    intro e oe
    rcases oe with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨Or.inl ⟨before, sync⟩, by simp [okPost, atomicOutside, Sessions.failure]⟩
    · exact ⟨Or.inl ⟨before, sync⟩, by simp [okPost, atomicOutside, outside]⟩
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
        exact ⟨Or.inl ⟨before, sync⟩, by simp [okPost]⟩
  have full : P (newGroupedWindow g st inv cmd) := by
    unfold newGroupedWindow
    apply fin
    refine ((resolve_outcomes g st inv (flag cmd 't') .window {windowIndex := true}).mono
      (fun _ h => h) ofFail).bind_eq fun target targetFound _ => ?_
    by_cases invalid : (has cmd 'E' && !(positionals cmd).isEmpty && positionals cmd != [[]]) = true
    · simp only [invalid, ite_true]
      exact ⟨Or.inl ⟨before, sync⟩, by simp [okPost, atomicOutside, error, Sessions.failure]⟩
    · simp only [invalid, Bool.false_eq_true, ite_false]
      refine ((resolvedSession_outcomes st target).mono (fun _ h => h) ofFail).bind_eq
        fun s sessionFound member => ?_
      unfold newGroupedWindowBody
      refine ((useName_outcomes ..).mono (fun _ h => h) ofFail).bind_eq fun name nameFound _ => ?_
      refine ((existingWindow_outcomes ..).mono (fun _ h => h) ofFail).bind_eq
        fun ⟨existing, scanned⟩ existingFound _ => ?_
      cases existing with
      | some l =>
        dsimp only
        by_cases det : has cmd 'd' = true
        · simp only [det, ite_true]
          exact ⟨Or.inl ⟨before, sync⟩, fun _ => Or.inl ⟨target, s, name, l, scanned, targetFound, sessionFound, nameFound, existingFound⟩⟩
        · simp only [det, Bool.false_eq_true, ite_false]
          have opened := selectSlot_preserves_live before member l.index
          have openedSync := selectSlot_synchronized sync member l.index
          cases picked : selectSlot st s l.index with
          | mk state events =>
            rw [picked] at opened openedSync
            exact ⟨Or.inl ⟨recalculateSizes_live opened, recalculateSizes_synchronized openedSync⟩,
              fun _ => Or.inl ⟨target, s, name, l, scanned, targetFound, sessionFound, nameFound, existingFound⟩⟩
      | none =>
        dsimp only
        unfold spawnGroupedWindow
        refine ((expandDirectory_outcomes g st inv (sessionScope s) (flag cmd 'c')).mono
          (fun _ h => h) ofFail).bind_eq fun path pathFound _ => ?_
        have prep := prepareGroupedSpawn_spec g inv cmd target name scanned path before sync member
        cases chosen : prepareGroupedSpawn g st inv cmd s target name scanned path with
        | mk prepared rest =>
          rcases rest with ⟨old, rq⟩
          rw [chosen] at prep
          dsimp only at prep ⊢
          obtain ⟨liveP, memP, npP, _, idP, grpP, cwdP, _, rqCwd, rqEnv, rqOvr, rqEmp, sxP, branchP, obsEq⟩ := prep
          by_cases exc : GroupedNewWindowForkException g st cmd
          · have noSuccess : ∀ x : State × Session × Winlink × List String,
                spawnWindow g prepared old rq = .ok x → False := by
              intro x hOk
              have forkTrue : spawnForkFails g prepared rq = true := by
                unfold spawnForkFails
                rw [rqEmp, npP, exc.2.2]
                simp only [beq_self_eq_true, Bool.and_true]
                exact exc.2.1
              cases idx : spawnIndex g prepared old rq with
              | none =>
                unfold spawnWindow at hOk
                dsimp only at hOk
                unfold spawnIndex at idx
                rw [idx] at hOk
                cases hOk
              | some i =>
                cases ovr : ((linkAt old i).isSome && !rq.overwrite) with
                | true =>
                  unfold spawnWindow at hOk
                  dsimp only at hOk
                  unfold spawnIndex at idx
                  rw [idx] at hOk
                  simp only [ovr, ite_true] at hOk
                  cases hOk
                | false =>
                  rw [spawnWindow_at idx ovr] at hOk
                  have p := prepareSlot_spec (idx := i)
                    (StagedWF.of_open (OpenWF.of_wellFormed liveP.1.close []) old.id) memP
                  have forkSlot : spawnForkFails g (prepareSlot prepared old i).1 rq = true := by
                    simpa only [spawnForkFails, p.paneCounter] using forkTrue
                  rw [spawnAtSlot_failure_eq forkSlot] at hOk
                  cases hOk
            cases sp : spawnWindow g prepared old rq with
            | ok x => exact (noSuccess x sp).elim
            | error e =>
              have errSt : e.status = .error := spawnWindow_error_status sp
              dsimp only [bind, Except.bind, Outcomes]
              exact ⟨Or.inr exc, by simp [okPost, atomicOutside, errSt]⟩
          · have safeArg : (Synchronized prepared ∧ (spawnForkFails g prepared rq = true → rq.overwrite = false)) ∨
                (spawnForkFails g prepared rq = false ∧ ∃ i, rq.index = some i ∧ linkAt old i = none) := by
              rcases branchP with syncP | ⟨ab, i, idxEq, vac⟩
              · refine Or.inl ⟨syncP, ?_⟩
                intro forkTrue
                have parts := Bool.and_eq_true_iff.mp forkTrue
                have notEmpty : !(has cmd 'E' || positionals cmd == [[]]) = true := by
                  simpa [rqEmp] using parts.1
                have pid0 : g.panePid st.nextPane = 0 := by
                  simpa [npP] using beq_iff_eq.mp parts.2
                by_cases hk : has cmd 'k' = true
                · exact (exc ⟨Or.inl hk, notEmpty, pid0⟩).elim
                · rw [rqOvr]; exact Bool.eq_false_iff.mpr hk
              · refine Or.inr ⟨?_, i, idxEq, vac⟩
                cases hf : spawnForkFails g prepared rq with
                | false => rfl
                | true =>
                  have parts := Bool.and_eq_true_iff.mp hf
                  have notEmpty : !(has cmd 'E' || positionals cmd == [[]]) = true := by
                    simpa [rqEmp] using parts.1
                  have pid0 : g.panePid st.nextPane = 0 := by
                    simpa [npP] using beq_iff_eq.mp parts.2
                  exact (exc ⟨Or.inr ab, notEmpty, pid0⟩).elim
            have spRes := spawnWindow_sync_spec cmd rq liveP memP (grpP ▸ sxP) safeArg
            refine (spRes.mono (fun _ h => h) (fun e ⟨liveE, syncE, errSt⟩ =>
              ⟨Or.inl ⟨atomicOutside_live before liveE, by simpa [atomicOutside, errSt] using syncE⟩,
                by simp [okPost, atomicOutside, errSt]⟩)).bind fun ⟨state2, s2, link2, events2⟩ h2 => ?_
            obtain ⟨live2, sx2, mem2, id2, grp2, lIn2, w, hw, widEq, pn, hpn, hpath⟩ := h2
            have hpath' : pn.startPath = paneDirectory st inv (some s) path := by
              simpa [rqCwd] using hpath
            have finRes := finishGroupedSpawn_sync g st inv cmd (spawnEvents old link2 prepared.nextPane events2)
              before sync live2 (grp2.symm ▸ sx2) mem2 lIn2 hw widEq.symm
            exact finRes.mono
              (fun step ⟨liveF, syncF, ⟨s', hs', idS', lInS'⟩, wInF⟩ =>
                ⟨Or.inl ⟨liveF, syncF⟩, fun _ => Or.inr ⟨target, s, name, scanned, path,
                  targetFound, sessionFound, nameFound, existingFound, pathFound, by
                    rw [chosen]
                    exact ⟨rqCwd, rqEnv, obsEq, s', hs', idS'.trans (id2.trans idP),
                      link2, lInS', w, wInF, widEq, pn, hpn, hpath'⟩⟩⟩)
              (fun e ⟨liveE, syncE, neOk⟩ =>
                ⟨Or.inl ⟨liveE, syncE⟩, fun hOk => (neOk hOk).elim⟩)
  exact ⟨full.1.elim (fun ⟨live, sOut⟩ => Or.inl ⟨live.1.close, live.2, sOut⟩) Or.inr, full.2⟩

theorem newGroupedWindow_preserves (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (groups : GroupsOK st) (sync : Synchronized st) :
    (WellFormed (newGroupedWindow g st inv cmd).state ∧
      GroupsOK (newGroupedWindow g st inv cmd).state ∧
      Synchronized (newGroupedWindow g st inv cmd).state) ∨
      GroupedNewWindowForkException g st cmd :=
  (newGroupedWindow_spec g st inv cmd wf groups sync).1

end Tmuxspec.Server.Groups
