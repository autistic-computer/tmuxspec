import Tmuxspec.Server.SessionsWinlinkTreeThm
import Tmuxspec.Server.GroupsSelectionThm
import Tmuxspec.Server.GroupsCreationThm
import Tmuxspec.Server.GroupsKillThm
import Tmuxspec.Server.SessionsWfThm

namespace Tmuxspec.Server.Groups

open Sessions
open WinlinkTree
open Parse (bytes)

def LinksOrdered (st : State) : Prop :=
  ∀ s ∈ st.sessions, s.links.Pairwise (fun a b => a.index < b.index)

def TreesValid (st : State) : Prop :=
  LinksOrdered st ∧ WinlinkTreesOK st

theorem TreesValid.of_wellFormed {st : State} (wf : WellFormed st) (trees : WinlinkTreesOK st) :
    TreesValid st :=
  ⟨fun s hs => (wf.sessionsValid s hs).linkOrder, trees⟩

theorem treesValid_of_sessions {a b : State} (same : b.sessions = a.sessions)
    (valid : TreesValid a) : TreesValid b :=
  ⟨fun s hs => valid.1 s (same ▸ hs), fun s hs => valid.2 s (same ▸ hs)⟩

theorem treesValid_replace {st : State} {t : Session} (valid : TreesValid st)
    (ord : t.links.Pairwise (fun a b => a.index < b.index)) (tree : SessionTreeOK t) :
    TreesValid (replaceSession st t) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rcases replaceSession_member_cases hs with rfl | ⟨old, _⟩
    · exact ord
    · exact valid.1 s old
  · rcases replaceSession_member_cases hs with rfl | ⟨old, _⟩
    · exact tree
    · exact valid.2 s old

theorem treesValid_insert {st : State} {s : Session} (valid : TreesValid st)
    (ord : s.links.Pairwise (fun a b => a.index < b.index)) (tree : SessionTreeOK s) :
    TreesValid (insertSession st s) := by
  have perm : (insertSession st s).sessions.Perm (s :: st.sessions) :=
    insertOrdered_perm (fun a b : Session => List.Lex (· < ·) a.name b.name) s st.sessions
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | old
    · exact ord
    · exact valid.1 a old
  · rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | old
    · exact tree
    · exact valid.2 a old

theorem treesValid_remove {st : State} (valid : TreesValid st) (id : Nat) :
    TreesValid (removeSession st id) :=
  ⟨fun s hs => valid.1 s (List.mem_filter.mp hs).1,
   fun s hs => valid.2 s (List.mem_filter.mp hs).1⟩

theorem treesValid_map {st : State} (valid : TreesValid st) (f : Session → Session)
    (sameTree : ∀ s ∈ st.sessions, (f s).winlinkTree = s.winlinkTree)
    (sameKeys : ∀ s ∈ st.sessions, (f s).links.map Winlink.index = s.links.map Winlink.index) :
    TreesValid { st with sessions := st.sessions.map f } := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    have sorted : ((f s).links.map Winlink.index).Pairwise (· < ·) := by
      rw [sameKeys s hs]
      exact List.pairwise_map.mpr (valid.1 s hs)
    exact List.pairwise_map.mp sorted
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact sessionTreeOK_of_same (valid.2 s hs) (sameTree s hs) (sameKeys s hs)

theorem insertLink_ordered {s : Session} {l : Winlink}
    (ord : s.links.Pairwise (fun a b => a.index < b.index))
    (fresh : ∀ x ∈ s.links, x.index ≠ l.index) :
    (insertLink s l).links.Pairwise (fun a b => a.index < b.index) := by
  have keys : ((insertLink s l).links.map Winlink.index).Pairwise (· < ·) := by
    change ((insertOrdered (fun a b : Winlink => a.index < b.index) l s.links).map Winlink.index).Pairwise (· < ·)
    rw [insertOrdered_index_map l s.links ord fresh]
    exact insertKey_ordered l.index (List.pairwise_map.mpr ord)
  exact List.pairwise_map.mp keys

theorem eraseLink_ordered {s : Session} (idx : Nat)
    (ord : s.links.Pairwise (fun a b => a.index < b.index)) :
    (eraseLink s idx).links.Pairwise (fun a b => a.index < b.index) :=
  ord.sublist List.filter_sublist

theorem selectIndex_trees {s : Session} {idx : Nat} {stamp : Option (Nat × Nat)}
    (ord : s.links.Pairwise (fun a b => a.index < b.index)) (tree : SessionTreeOK s) :
    (selectIndex s idx stamp).links.Pairwise (fun a b => a.index < b.index) ∧
      SessionTreeOK (selectIndex s idx stamp) := by
  unfold selectIndex
  by_cases same : (idx == s.current) = true
  · simp only [same, ite_true]
    exact ⟨ord, tree⟩
  · simp only [same, Bool.false_eq_true, ite_false]
    exact ⟨ord, sessionTreeOK_of_same tree rfl rfl⟩

theorem select_trees {st : State} {s : Session} (valid : TreesValid st)
    (mem : s ∈ st.sessions) (idx : Nat) :
    TreesValid (select st s idx).1 ∧
      (select st s idx).2.1.links.Pairwise (fun a b => a.index < b.index) ∧
      SessionTreeOK (select st s idx).2.1 ∧
      (select st s idx).2.1 ∈ (select st s idx).1.sessions := by
  unfold select
  by_cases same : (idx == s.current) = true
  · simp only [same, ite_true]
    exact ⟨valid, valid.1 s mem, valid.2 s mem, mem⟩
  · simp only [same, Bool.false_eq_true, ite_false]
    have h := selectIndex_trees (idx := idx) (stamp := some (st.nextWindow, st.clock + 1))
      (valid.1 s mem) (valid.2 s mem)
    have idEq : (selectIndex s idx (some (st.nextWindow, st.clock + 1))).id = s.id := by
      unfold selectIndex
      simp only [same, Bool.false_eq_true, ite_false]
    exact ⟨treesValid_of_sessions rfl (treesValid_replace valid h.1 h.2), h.1, h.2,
      replaceSession_member mem idEq⟩

theorem clearAlertsOn_trees {st : State} (valid : TreesValid st) (wid : Nat) :
    TreesValid (clearAlertsOn st wid) :=
  treesValid_map valid _ (fun _ _ => rfl) (fun _ _ => rfl)

theorem eraseSlotAlerts_trees {st : State} (valid : TreesValid st) (sid idx : Nat) :
    TreesValid (eraseSlotAlerts st sid idx) :=
  treesValid_map valid _ (fun _ _ => by split <;> rfl) (fun _ _ => by split <;> rfl)

theorem invalidateLinks_trees {st : State} (valid : TreesValid st) (sid : Nat) :
    TreesValid (invalidateLinks st sid) :=
  treesValid_map valid _ (fun _ _ => rfl) (fun _ _ => rfl)

theorem selectSlot_trees {st : State} {s : Session} (valid : TreesValid st)
    (mem : s ∈ st.sessions) (idx : Nat) : TreesValid (selectSlot st s idx).1 := by
  unfold selectSlot
  cases h : linkAt s idx with
  | none => exact valid
  | some link =>
    by_cases same : (idx == s.current) = true
    · simp only [same, ite_true]
      exact valid
    · simp only [same, Bool.false_eq_true, ite_false]
      have sel := select_trees valid mem idx
      cases eq : select st s idx with
      | mk after rest =>
        rw [eq] at sel
        exact clearAlertsOn_trees sel.1 link.window

theorem releaseWindow_trees {st : State} (valid : TreesValid st) (wid : Nat) (pin : Option Nat := none) :
    TreesValid (releaseWindow st wid pin).1 :=
  treesValid_of_sessions (releaseWindow_sessions st wid pin) valid

theorem dropLink_trees {st : State} {s : Session} (valid : TreesValid st)
    (mem : s ∈ st.sessions) (l : Winlink) (pin : Option Nat := none) :
    TreesValid (dropLink st s l pin).1 ∧
      (dropLink st s l pin).2.1.links.Pairwise (fun a b => a.index < b.index) ∧
      SessionTreeOK (dropLink st s l pin).2.1 ∧
      linkAt (dropLink st s l pin).2.1 l.index = none ∧
      (dropLink st s l pin).2.1 ∈ (dropLink st s l pin).1.sessions := by
  have ord := eraseLink_ordered l.index (valid.1 s mem)
  have tree := eraseLink_treeOK l.index (valid.1 s mem) (valid.2 s mem)
  have absent : linkAt (eraseLink s l.index) l.index = none := by
    apply List.find?_eq_none.mpr
    intro x hx
    have h := (List.mem_filter.mp hx).2
    intro eq
    simp [beq_iff_eq.mp eq] at h
  have replaced := treesValid_replace valid ord tree
  have cleared : TreesValid (clearLinkMark (replaceSession st (eraseLink s l.index)) s.id l.index) :=
    treesValid_of_sessions rfl replaced
  have memAfter : eraseLink s l.index ∈ (releaseWindow (clearLinkMark (replaceSession st (eraseLink s l.index)) s.id l.index) l.window pin).1.sessions := by
    rw [releaseWindow_sessions]
    exact replaceSession_member mem rfl
  exact ⟨releaseWindow_trees cleared l.window pin, ord, tree, absent, memAfter⟩

theorem destroySession_trees {st : State} (valid : TreesValid st) (s : Session) (pin : Option Nat := none) :
    TreesValid (destroySession st s pin).1 := by
  unfold destroySession
  let gone := removeSession st s.id
  let gone := { gone with
    options := Options.options_free gone.options (.session s.id)
    marked := gone.marked.filter (·.session != s.id) }
  have base : TreesValid gone := treesValid_of_sessions rfl (treesValid_remove valid s.id)
  let links := sessionLinkOrder s
  have loop (ls : List Winlink) (acc : State × List String) (h : TreesValid acc.1) :
      TreesValid (ls.foldl (fun (state, events) link =>
        let linkedLater := (links.dropWhile (·.index != link.index)).drop 1
        let linkPin := if linkedLater.any (·.window == link.window) then some link.window else pin
        let (state, close) := releaseWindow state link.window linkPin
        (state, events ++ ["window-unlinked"] ++ close)) acc).1 := by
    induction ls generalizing acc with
    | nil => exact h
    | cons l rest ih =>
      rw [List.foldl_cons]
      rcases acc with ⟨state, events⟩
      apply ih
      exact releaseWindow_trees h l.window _
  exact loop links (gone, ["session-closed"]) base

theorem detach_trees {st : State} {s : Session} (valid : TreesValid st)
    (mem : s ∈ st.sessions) (l : Winlink) (pin : Option Nat := none) :
    TreesValid (detach st s l pin).1 := by
  unfold detach
  by_cases only : (s.links.length == 1) = true
  · simp only [only, ite_true]
    exact destroySession_trees valid s pin
  · simp only [only, Bool.false_eq_true, ite_false]
    by_cases isCur : (s.current == l.index) = true
    · simp only [isCur, ite_true]
      cases fb : ((lastIndex s).orElse fun () => nextIndex s true).filter (· != l.index) with
      | none => exact (dropLink_trees valid mem l pin).1
      | some idx =>
        have sel := select_trees valid mem idx
        dsimp only
        exact (dropLink_trees sel.1 sel.2.2.2 l pin).1
    · simp only [isCur, Bool.false_eq_true, ite_false]
      exact (dropLink_trees valid mem l pin).1

theorem drainLinks_trees {st : State} (valid : TreesValid st) (sid : Nat) (kept : List Winlink)
    (pin : Option Nat) (links : List Winlink) :
    TreesValid (drainLinks st sid kept pin links).1 := by
  induction links generalizing st with
  | nil => exact valid
  | cons l rest ih =>
    unfold drainLinks
    let nextPin := if rest.any (·.window == l.window) then some l.window else pin
    exact ih (releaseWindow_trees valid l.window nextPin)

theorem rebuildSession_trees {src dst : Session} (first : Winlink)
    (ord : src.links.Pairwise (fun a b => a.index < b.index)) :
    (rebuildSession src dst first).links.Pairwise (fun a b => a.index < b.index) ∧
      SessionTreeOK (rebuildSession src dst first) :=
  ⟨ord, ⟨fromKeys (src.links.map Winlink.index), rfl,
    fromKeys_inorder (List.pairwise_map.mpr ord), fromKeys_rb _⟩⟩

theorem rebuildPeer_trees {st : State} {src dst : Session} (valid : TreesValid st)
    (hs : src ∈ st.sessions) (pin : Option Nat) :
    TreesValid (rebuildPeer st src dst pin).1 := by
  unfold rebuildPeer
  cases first : src.links.head? with
  | none => exact valid
  | some link =>
    have reb := rebuildSession_trees (dst := dst) link (valid.1 src hs)
    have bound : TreesValid (bindReplica st src dst link) :=
      invalidateLinks_trees (treesValid_replace valid reb.1 reb.2) dst.id
    exact drainLinks_trees bound dst.id src.links pin (sessionLinkOrder dst)

theorem syncOne_trees {st : State} (valid : TreesValid st) (src dst : Nat) (pin : Option Nat := none) :
    TreesValid (syncOne st src dst pin).1 := by
  unfold syncOne
  by_cases same : (src == dst) = true
  · simp only [same, ite_true]
    exact valid
  · simp only [same, Bool.false_eq_true, ite_false]
    cases hs : sessionById st src with
    | none => exact valid
    | some source =>
      cases hr : sessionById st dst with
      | none => exact valid
      | some recipient =>
        by_cases empty : source.links.isEmpty = true
        · simp only [empty, ite_true]
          exact valid
        · simp only [empty, Bool.false_eq_true, ite_false]
          let prepared := (chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)
          have prep : TreesValid prepared.1 := by
            unfold prepared
            cases chooseOldCurrent source recipient with
            | none => exact valid
            | some idx => exact selectSlot_trees valid (session_lookup hr).1 idx
          change TreesValid (match sessionById prepared.1 src, sessionById prepared.1 dst with
            | some source, some recipient =>
              let rebuilt := rebuildPeer prepared.1 source recipient pin
              (rebuilt.1, prepared.2 ++ rebuilt.2)
            | _, _ => prepared).1
          cases h1 : sessionById prepared.1 src with
          | none => exact prep
          | some source' =>
            cases h2 : sessionById prepared.1 dst with
            | none => exact prep
            | some recipient' =>
              exact rebuildPeer_trees prep (session_lookup h1).1 pin

theorem syncFrom_trees {st : State} (valid : TreesValid st) (sid : Nat) (pin : Option Nat := none) :
    TreesValid (syncFrom st sid pin).1 := by
  unfold syncFrom
  cases hs : sessionById st sid with
  | none => exact valid
  | some s =>
    have loop (ps : List Session) (acc : State × List Event) (h : TreesValid acc.1) :
        TreesValid (ps.foldl (fun (state, events) peer =>
          let (state, emitted) := syncOne state sid peer.id pin
          (state, events ++ emitted)) acc).1 := by
      induction ps generalizing acc with
      | nil => exact h
      | cons p rest ih =>
        rw [List.foldl_cons]
        rcases acc with ⟨state, events⟩
        have next := syncOne_trees h sid p.id pin
        cases eq : syncOne state sid p.id pin with
        | mk after emitted =>
          rw [eq] at next
          dsimp only
          rw [eq]
          exact ih (after, events ++ emitted) next
    exact loop _ (st, []) valid

theorem syncTo_trees {st : State} (valid : TreesValid st) (sid : Nat) :
    TreesValid (syncTo st sid).1 := by
  unfold syncTo
  cases hs : sessionById st sid with
  | none => exact valid
  | some s =>
    simp only
    cases hp : (peers st s).find? (·.id != sid) with
    | none => exact valid
    | some source => simpa [hp] using syncOne_trees valid source.id sid

theorem destroyMember_trees {st : State} (valid : TreesValid st) (s : Session) (pin : Option Nat := none) :
    TreesValid (destroyMember st s pin).1 := by
  unfold destroyMember
  dsimp only
  have removed := invalidateLinks_trees (treesValid_remove valid s.id) s.id
  apply drainLinks_trees _ s.id [] pin (sessionLinkOrder s)
  exact treesValid_of_sessions rfl removed

theorem dispositionFrame_trees {st next : State} {pin : Option Nat}
    (frame : DispositionFrame pin st next) (valid : TreesValid st) : TreesValid next := by
  induction frame with
  | metadata edit eq fields =>
    rw [eq]
    constructor
    · intro row mem
      obtain ⟨old, present, rfl⟩ := List.mem_map.mp mem
      rw [fields]
      exact valid.1 old present
    · intro row mem
      obtain ⟨old, present, rfl⟩ := List.mem_map.mp mem
      exact sessionTreeOK_of_same (valid.2 old present)
        (by rw [fields]) (by rw [fields])
  | prune _ _ => exact destroyMember_trees valid _ pin
  | trans _ _ first last => exact last (first valid)

theorem destroyCandidate_trees {st : State} (valid : TreesValid st) (pin : Option Nat) (victim : Nat)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (destroyCandidate pin st victim dispose) (fun a => TreesValid a.1) DeferredOutside := by
  unfold destroyCandidate
  cases h : sessionById st victim with
  | none => exact valid
  | some s =>
    cases dispose with
    | none =>
      by_cases disp : dispositionNeeded st s = true
      · simp only [disp, ite_true]
        exact ⟨_, _, rfl⟩
      · simp only [disp, Bool.false_eq_true, ite_false]
        exact destroyMember_trees valid s pin
    | some dispose =>
      have next := dispositionFrame_trees (contract st s.id pin).1 valid
      dsimp only [completeDisposition]
      split
      · exact next
      · exact destroyMember_trees next _ pin

theorem destroyGroup_trees {st : State} (valid : TreesValid st) (s : Session) (pin : Option Nat := none)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (destroyGroup st s pin dispose) (fun a => TreesValid a.1) DeferredOutside := by
  unfold destroyGroup
  have loop (ps : List Session) (acc : State × List Event) (h : TreesValid acc.1) :
      Outcomes (ps.foldlM (fun (state, events) victim => do
        let (state, despawned) ← destroyCandidate pin state victim.id dispose
        return (state, events ++ despawned)) acc) (fun a => TreesValid a.1) DeferredOutside := by
    induction ps generalizing acc with
    | nil => exact h
    | cons p rest ih =>
      rw [List.foldlM_cons]
      rcases acc with ⟨state, events⟩
      refine Outcomes.bind (P := fun a => TreesValid a.1) ?_ (fun next ok => ih next ok)
      exact (destroyCandidate_trees h pin p.id dispose contract).bind fun ⟨next, _⟩ ok => ok
  exact loop _ (st, []) valid

theorem detachedSlot_trees {st : State} {s : Session} (valid : TreesValid st)
    (mem : s ∈ st.sessions) (l : Winlink) (pin : Option Nat) :
    TreesValid (detachedSlot st s l pin).1 := by
  unfold detachedSlot
  have d := detach_trees valid mem l pin
  cases eq : detach st s l pin with
  | mk state events =>
    rw [eq] at d
    dsimp only
    have e := eraseSlotAlerts_trees d s.id l.index
    by_cases ch : events.contains "session-window-changed" = true
    · simp only [ch, ite_true]
      cases (sessionById state s.id).bind fun live => linkAt live live.current with
      | none => exact e
      | some cur => exact clearAlertsOn_trees e cur.window
    · simp only [ch, Bool.false_eq_true, ite_false]
      exact e

theorem detachLink_trees {st : State} {s : Session} (valid : TreesValid st)
    (mem : s ∈ st.sessions) (l : Winlink) (pin : Option Nat := none)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (detachLink st s l pin dispose) (fun a => TreesValid a.1) DeferredOutside := by
  unfold detachLink
  by_cases only : (s.links.length == 1) = true
  · simp only [only, ite_true]
    exact destroyGroup_trees valid s pin dispose contract
  · simp only [only, Bool.false_eq_true, ite_false]
    have d := detachedSlot_trees valid mem l pin
    cases eq : detachedSlot st s l pin with
    | mk state _ =>
      rw [eq] at d
      have sf := syncFrom_trees d s.id pin
      cases sEq : syncFrom state s.id pin with
      | mk after _ =>
        rw [sEq] at sf
        exact sf

theorem shuffle_trees {st out : State} {s shifted : Session} {idx : Nat} {key : Nat → Nat}
    {anchor : Option Winlink} {before : Bool} (valid : TreesValid st) (mem : s ∈ st.sessions)
    (hit : shuffle st s anchor before = some (out, shifted, idx, key)) :
    TreesValid out ∧ shifted ∈ out.sessions ∧ linkAt shifted idx = none := by
  unfold shuffle at hit
  cases anchor with
  | none => simp [bind, Option.bind] at hit
  | some link =>
    simp only [bind, Option.bind] at hit
    split at hit
    · contradiction
    · cases vac : vacancy s (link.index + if before then 0 else 1) false with
      | none => simp [vac] at hit
      | some free =>
        simp only [vac] at hit
        split at hit
        · contradiction
        · have parts := Option.some.inj hit
          simp only [Prod.mk.injEq] at parts
          obtain ⟨rfl, rfl, rfl, rfl⟩ := parts
          have facts := vacancy_sound vac
          have noFree : ∀ l ∈ s.links, l.index ≠ free := find_none_key (key := Winlink.index) facts.1
          have ord : (shiftedSession s (fun idx => if link.index + (if before then 0 else 1) ≤ idx && idx < free then idx + 1 else idx)).links.Pairwise
              (fun a b => a.index < b.index) := by
            rw [shiftedSession, List.pairwise_map]
            exact (valid.1 s mem).imp_of_mem fun {_ b} _ hb lt =>
              shiftIndex_strict lt (noFree b hb)
          have tree := shiftedSession_treeOK (start := link.index + if before then 0 else 1)
            (valid.1 s mem) noFree (valid.2 s mem)
          have absent : linkAt (shiftedSession s (fun idx => if link.index + (if before then 0 else 1) ≤ idx && idx < free then idx + 1 else idx))
              (link.index + if before then 0 else 1) = none := by
            apply List.find?_eq_none.mpr
            intro a ha
            obtain ⟨old, ho, rfl⟩ := List.mem_map.mp ha
            have ne := shiftIndex_not_start (facts.2 rfl) (noFree old ho)
            intro eq
            exact ne (beq_iff_eq.mp eq)
          exact ⟨treesValid_of_sessions rfl (treesValid_replace valid ord tree),
            replaceSession_member mem rfl, absent⟩

theorem shuffleLinks_trees {st out : State} {s shifted : Session} {idx : Nat} {key : Nat → Nat}
    {anchor : Option Winlink} {before : Bool} (valid : TreesValid st) (mem : s ∈ st.sessions)
    (hit : shuffleLinks st s anchor before = some (out, shifted, idx, key)) :
    TreesValid out ∧ shifted ∈ out.sessions ∧ linkAt shifted idx = none := by
  unfold shuffleLinks at hit
  cases eq : shuffle st s anchor before with
  | none => simp [eq, bind, Option.bind] at hit
  | some plan =>
    rcases plan with ⟨mid, t, i, rekey⟩
    have h := shuffle_trees valid mem eq
    have parts := Option.some.inj (by simpa only [eq, bind, Option.bind, pure] using hit)
    simp only [Prod.mk.injEq] at parts
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parts
    exact ⟨treesValid_replace h.1 (h.1.1 t h.2.1) (sessionTreeOK_of_same (h.1.2 t h.2.1) rfl rfl),
      replaceSession_member h.2.1 rfl, h.2.2⟩

theorem renumber_trees (g : Given) {st : State} (valid : TreesValid st) (s : Session) :
    TreesValid (renumber g st s) := by
  unfold renumber
  dsimp only
  split
  · exact valid
  · have ord := newLinkIndices_pairwise s.links (baseIndex g st s)
    let links := newLinkIndices s.links (baseIndex g st s)
    let rekey := fun idx =>
      ((s.links.zip links).find? fun (old, _) => old.index == idx).map (·.2.index) |>.getD idx
    let history := s.lastWindows.filterMap fun idx => do
      let old ← linkAt s idx
      let link ← links.find? (·.window == old.window)
      return link.index
    have tree := rebuildIndex_treeOK s links (rekey s.current) history ord
    exact treesValid_of_sessions rfl (treesValid_replace valid ord tree)

theorem renumberOne_trees (g : Given) {st : State} (valid : TreesValid st) (s : Session) :
    TreesValid (renumberOne g st s) := by
  unfold renumberOne
  dsimp only
  split
  · exact valid
  · have base := renumber_trees g valid s
    cases found : sessionById (renumber g st s) s.id with
    | none => exact base
    | some updated =>
      have mem := (session_lookup found).1
      exact treesValid_replace base (base.1 updated mem)
        (sessionTreeOK_of_same (base.2 updated mem) rfl rfl)

theorem renumberIf_trees (g : Given) {st : State} (valid : TreesValid st) (sid : Nat) :
    TreesValid (renumberIf g st sid) := by
  unfold renumberIf
  cases h : sessionById st sid with
  | none => exact valid
  | some s =>
    dsimp only
    split
    · exact renumber_trees g valid s
    · exact valid

theorem renumberLocalIf_trees (g : Given) {st : State} (valid : TreesValid st) (sid : Nat) :
    TreesValid (renumberLocalIf g st sid) := by
  unfold renumberLocalIf
  cases h : sessionById st sid with
  | none => exact valid
  | some s =>
    dsimp only
    split
    · exact renumberOne_trees g valid s
    · exact valid

theorem renumberGroup_trees (g : Given) {st : State} (valid : TreesValid st) (sid : Nat) :
    TreesValid (renumberGroup g st sid) := by
  unfold renumberGroup
  cases h : sessionById st sid with
  | none => exact valid
  | some s =>
    dsimp only
    split
    · exact valid
    · have loop (ps : List Session) (state : State) (h : TreesValid state) :
          TreesValid (ps.foldl (renumberOne g) state) := by
        induction ps generalizing state with
        | nil => exact h
        | cons p rest ih => exact ih _ (renumberOne_trees g h p)
      exact loop _ st valid

theorem allocateSession_trees {st : State} (valid : TreesValid st) (id : Nat) (name : Bytes)
    (size : Option Bytes) (cwd : Bytes := bytes "/")
    (environment : List (Bytes × Option Bytes × Bool) := []) :
    TreesValid (allocateSession st id name size cwd environment).1 ∧
      (allocateSession st id name size cwd environment).2 ∈
        (allocateSession st id name size cwd environment).1.sessions := by
  have tree : SessionTreeOK {
      id, name, links := [], current := 0
      created := st.clock + 1, activity := st.clock + 1, cwd, environment,
      winlinkTree := some .empty } := empty_sessionTreeOK rfl rfl
  have base : TreesValid (allocateSession st id name none cwd environment).1 :=
    treesValid_of_sessions rfl (treesValid_insert (treesValid_of_sessions rfl valid) List.Pairwise.nil tree)
  refine ⟨?_, allocateSession_member st id name size cwd environment⟩
  cases size with
  | none => exact base
  | some dims => exact treesValid_of_sessions rfl base

theorem publishWindow_sessions (st : State) (s : Session) (w : Window) (pid : Nat) (named : Bool) :
    (publishWindow st s w pid named).sessions = (replaceSession st s).sessions := by
  unfold publishWindow
  split <;> rfl

theorem spawnWindow_trees (g : Given) {st : State} {s : Session} (rq : SpawnRequest)
    (valid : TreesValid st) (mem : s ∈ st.sessions) :
    Outcomes (spawnWindow g st s rq)
      (fun a => TreesValid a.1) (fun e => TreesValid e.state) := by
  unfold spawnWindow
  dsimp only
  cases idx : rq.index.orElse (fun () => vacancy s (baseIndex g st s) true) with
  | none => exact valid
  | some index =>
    dsimp only
    by_cases blocked : ((linkAt s index).isSome && !rq.overwrite) = true
    · simp only [blocked, ite_true]
      exact valid
    · simp only [blocked, Bool.false_eq_true, ite_false]
      have prep : TreesValid ((linkAt s index).elim (st, s, []) (dropLink st s)).1 ∧
          ((linkAt s index).elim (st, s, []) (dropLink st s)).2.1.links.Pairwise (fun a b => a.index < b.index) ∧
          SessionTreeOK ((linkAt s index).elim (st, s, []) (dropLink st s)).2.1 ∧
          linkAt ((linkAt s index).elim (st, s, []) (dropLink st s)).2.1 index = none ∧
          ((linkAt s index).elim (st, s, []) (dropLink st s)).2.1 ∈
            ((linkAt s index).elim (st, s, []) (dropLink st s)).1.sessions := by
        cases hit : linkAt s index with
        | none => exact ⟨valid, valid.1 s mem, valid.2 s mem, hit, mem⟩
        | some victim =>
          have h := dropLink_trees valid mem victim none
          have eq := (link_lookup hit).2
          simpa [eq] using h
      cases eq : (linkAt s index).elim (st, s, []) (dropLink st s) with
      | mk st1 rest =>
        rcases rest with ⟨s1, removed⟩
        rw [eq] at prep
        dsimp only [freshWindow, tick, freshPane]
        by_cases fork : (!rq.empty && g.panePid st1.nextPane == 0) = true
        · simp only [fork, ite_true]
          exact treesValid_of_sessions rfl prep.1
        · simp only [fork, Bool.false_eq_true, ite_false, freshActivePoint]
          have fresh : ∀ x ∈ s1.links, x.index ≠ index :=
            find_none_key (key := Winlink.index) prep.2.2.2.1
          have insOrd := insertLink_ordered (l := ⟨index, st1.nextWindow⟩) prep.2.1 fresh
          have insTree := insertLink_treeOK (l := ⟨index, st1.nextWindow⟩) prep.2.1 fresh prep.2.2.1
          let s2 := if s.links.isEmpty || ((linkAt s index).isSome && s.current == index) then
            { insertLink s1 ⟨index, st1.nextWindow⟩ with current := index } else insertLink s1 ⟨index, st1.nextWindow⟩
          have s2Ord : s2.links.Pairwise (fun a b => a.index < b.index) := by
            unfold s2; split <;> exact insOrd
          have s2Tree : SessionTreeOK s2 := by
            unfold s2; split
            · exact sessionTreeOK_of_same insTree rfl rfl
            · exact insTree
          have idEq : s2.id = s1.id := by unfold s2; split <;> rfl
          let stA := { st1 with
            nextWindow := st1.nextWindow + 1
            clock := st1.clock + 1 + 1
            nextPane := st1.nextPane + 1
            nextActivePoint := st1.nextActivePoint + 1 }
          have pub : TreesValid (publishWindow stA s2 (makeWindow g stA s1 rq st1.nextWindow st1.nextPane st1.nextActivePoint) st1.nextPane rq.name.isSome) := by
            apply treesValid_of_sessions (publishWindow_sessions ..)
            exact treesValid_replace (treesValid_of_sessions rfl prep.1) s2Ord s2Tree
          have s2Mem : s2 ∈ (publishWindow stA s2 (makeWindow g stA s1 rq st1.nextWindow st1.nextPane st1.nextActivePoint) st1.nextPane rq.name.isSome).sessions := by
            rw [publishWindow_sessions]
            exact replaceSession_member prep.2.2.2.2 idEq
          cases rq.detached with
          | true =>
            simp only [ite_true]
            exact pub
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            exact (select_trees pub s2Mem index).1

theorem recalculateSizes_trees (g : Given) {step : Step} (valid : TreesValid step.state) :
    TreesValid (recalculateSizes g step).state := by
  have windowKeeps (current : Step) (wid : Nat) :
      (recalculateWindow g current wid).state.sessions = current.state.sessions := by
    unfold recalculateWindow
    split
    · rfl
    · split
      · rfl
      · dsimp only; split <;> rfl
  have loop (ids : List Nat) (current : Step) :
      (ids.foldl (recalculateWindow g) current).state.sessions = current.state.sessions := by
    induction ids generalizing current with
    | nil => rfl
    | cons wid rest ih => rw [List.foldl_cons, ih, windowKeeps]
  unfold recalculateSizes
  split
  · exact treesValid_of_sessions (loop _ _) valid
  · exact valid

theorem installMark_trees {st : State} (valid : TreesValid st) (mark : Option TrackedMark) :
    TreesValid (installMark st mark) := by
  cases mark with
  | none => exact valid
  | some m =>
    unfold installMark rememberMark
    dsimp only
    cases found : sessionById { st with marked := visibleMark st m } m.origin with
    | none =>
      simp only [sessionById] at found ⊢
      rw [found]
      exact treesValid_of_sessions rfl valid
    | some s =>
      simp only [sessionById] at found ⊢
      rw [found]
      have mem := (session_lookup found).1
      exact treesValid_replace (treesValid_of_sessions rfl valid) (valid.1 s mem)
        (sessionTreeOK_of_same (valid.2 s mem) rfl rfl)

theorem swapBindings_trees {st : State} (valid : TreesValid st)
    (src dst : Session) (l r : Winlink) : TreesValid (swapBindings st src l dst r) := by
  apply treesValid_map valid
  · intro s _; rfl
  · intro s _
    simp only [swapSessionLinks, List.map_map]
    apply List.map_congr_left
    intro link _
    change (swapLink s.id src.id l dst.id r link).index = link.index
    unfold swapLink
    split
    · rfl
    · split <;> rfl

theorem appendMember_trees {st : State} {s : Session} (valid : TreesValid st)
    (mem : s ∈ st.sessions) (name : Bytes) : TreesValid (appendMember st s name).1 := by
  unfold appendMember
  split
  · exact valid
  · exact treesValid_replace valid (valid.1 s mem) (sessionTreeOK_of_same (valid.2 s mem) rfl rfl)

theorem appendMemberId_trees {st : State} (valid : TreesValid st) (sid : Nat) (name : Bytes) :
    TreesValid (appendMemberId st sid name).1 := by
  unfold appendMemberId
  cases found : sessionById st sid with
  | none => exact valid
  | some s => exact appendMember_trees valid (session_lookup found).1 name

theorem joinSessionGroup_trees {st : State} (valid : TreesValid st) (sid : Nat) (info : GroupTarget) :
    TreesValid (joinSessionGroup st sid info).1 := by
  unfold joinSessionGroup
  let s1 := info.initialMember.elim (st, []) (fun m => appendMemberId st m info.name)
  have h1 : TreesValid s1.1 := by
    unfold s1
    cases info.initialMember with
    | none => exact valid
    | some m => exact appendMemberId_trees valid m info.name
  let s2 := appendMemberId s1.1 sid info.name
  have h2 : TreesValid s2.1 := appendMemberId_trees h1 sid info.name
  let s3 := syncTo s2.1 sid
  have h3 : TreesValid s3.1 := syncTo_trees h2 sid
  change TreesValid (((sessionById s3.1 sid).bind fun s =>
    s.links.head?.map fun l => selectSlot s3.1 s l.index).getD (s3.1, [])).1
  cases found : sessionById s3.1 sid with
  | none => exact h3
  | some s =>
    simp only [Option.bind_some]
    cases head : s.links.head? with
    | none => exact h3
    | some l => exact selectSlot_trees h3 (session_lookup found).1 l.index

theorem finishAtomic_trees {x : CommandM Step} {st : State} (valid : TreesValid st)
    (h : Outcomes x (fun step => TreesValid step.state) (fun e => TreesValid (atomicOutside st e).state)) :
    TreesValid (atomicOutside st (finish x)).state := by
  cases x with
  | ok step =>
    change TreesValid step.state at h
    cases status : step.status with
    | ok => simpa [finish, atomicOutside, status] using h
    | error => simpa [finish, atomicOutside, status] using h
    | outside _ => simpa [finish, atomicOutside, status] using valid
  | error e => exact h

theorem ordinaryFailure_trees {st : State} {e : Step} (valid : TreesValid st)
    (h : OrdinaryFailure st e) : TreesValid (atomicOutside st e).state := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact valid

theorem deferredOutside_trees {st : State} {e : Step} (valid : TreesValid st)
    (h : DeferredOutside e) : TreesValid (atomicOutside st e).state := by
  obtain ⟨_, _, rfl⟩ := h
  exact valid

theorem atomicOutside_trees {st : State} {step : Step} (valid : TreesValid st)
    (h : TreesValid step.state) : TreesValid (atomicOutside st step).state := by
  cases status : step.status with
  | ok => simpa [atomicOutside, status] using h
  | error => simpa [atomicOutside, status] using h
  | outside _ => simpa [atomicOutside, status] using valid

end Tmuxspec.Server.Groups
