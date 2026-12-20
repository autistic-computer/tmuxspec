import Tmuxspec.Server.Maintenance
import Tmuxspec.Server.PanesWfThm
import Tmuxspec.Server.GroupsSelectionThm
import Tmuxspec.Server.GroupsSyncInvariantThm

namespace Tmuxspec.Server.Maintenance

structure Effect (before after : State) : Prop where
  wellFormed : WellFormed before → WellFormed after
  groupsOK : WellFormed before → Groups.GroupsOK before → Groups.GroupsOK after
  sync : WellFormed before → Groups.Synchronized before → Groups.Synchronized after
  clients : after.clients = before.clients
  clock : before.clock ≤ after.clock

theorem Effect.refl (st : State) : Effect st st :=
  ⟨id, fun _ => id, fun _ => id, rfl, Nat.le_refl _⟩

theorem Effect.trans {a b c : State} (ab : Effect a b) (bc : Effect b c) : Effect a c :=
  ⟨bc.wellFormed ∘ ab.wellFormed,
    fun wf groups => bc.groupsOK (ab.wellFormed wf) (ab.groupsOK wf groups),
    fun wf sync => bc.sync (ab.wellFormed wf) (ab.sync wf sync),
    bc.clients.trans ab.clients, Nat.le_trans ab.clock bc.clock⟩

theorem clearHistory_effect (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Effect st (clearHistory g st inv cmd).state := by
  apply Panes.withWindow_prop (.refl st)
  intro t w present
  split
  · exact .refl st
  · split
    · exact .refl st
    · exact ⟨fun wf => ⟨{ wf.toRegistryWF with }, { wf.toReferencesMatch with }, { wf.optionsMatch with }⟩,
        fun _ => id, fun _ => id, rfl, Nat.le_refl _⟩

theorem respawnResult_state (st : State) (window : Bool) (cmd : Parse.Cmd) (p : Pane) :
    (respawnResult st window cmd p).state = st := by
  unfold respawnResult
  split <;> rfl

theorem respawnPane_effect (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Effect st (respawnPane g st inv cmd).state := by
  apply Panes.withWindow_prop (.refl st)
  intro t w present
  simp only [Id.run, Bind.bind, Pure.pure]
  repeat' first | exact Effect.refl st | split
  rw [respawnResult_state]
  refine ⟨fun wf => ?_, fun _ => id, fun _ => id, rfl, Nat.le_refl _⟩
  apply (Panes.modifyPane_preserves wf (Panes.targetWindow_mem present) ?_).wf wf
  intro p
  rfl

theorem singlePaneWindow_valid (w : Window) (p : Pane) : (singlePaneWindow w p).Valid := by
  constructor <;> simp [singlePaneWindow, Layout.paneIds, Cell.paneIds, Cell.panes]

theorem singlePaneWindow_geometry (w : Window) (p : Pane) :
    Formats.floatingWindowSize (singlePaneWindow w p) = Formats.floatingWindowSize w ∧
    (singlePaneWindow w p).zoom = none ∧ (singlePaneWindow w p).floating = none := by
  simp [singlePaneWindow, Formats.floatingWindowSize, Cell.sx, Cell.sy]

private theorem keepPane_owners {st : State} {w : Window} {p : Pane} (wf : WellFormed st)
    (owner : w ∈ st.windows) (first : ∃ tail, w.panes.map Pane.id = p.id :: tail) :
    paneOwners (keepPane st w p).windows =
      (paneOwners st.windows).filter (fun x => x.2 != w.id || x.1 == p.id) := by
  let after := singlePaneWindow w { p with activePoint := st.nextActivePoint }
  change paneOwners (replaceWindow st after).windows = _
  simp only [paneOwners, replaceWindow, List.flatMap_map, List.filter_flatMap]
  apply Panes.flatMap_congr_members
  intro old mem
  by_cases different : old.id ≠ w.id
  · have other : (old.id != w.id) = true := by simpa using different
    have all : old.panes.filter (fun _ => true) = old.panes :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    simp [after, singlePaneWindow, different, other, List.filter_map, Function.comp_def, all]
  · have same := Panes.same_of_mem_nodup_map wf.windowIds mem owner (Classical.not_not.mp different)
    subst old
    obtain ⟨tail, order⟩ := first
    have unique := Panes.window_pane_ids_nodup wf owner
    rw [order] at unique
    have rest : tail.filter (· == p.id) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro id mem
      have distinct : id ≠ p.id := fun eq => (List.nodup_cons.mp unique).1 (eq ▸ mem)
      simp [distinct]
    have layout : w.panes.map (fun x => (x.id, w.id)) = (p.id :: tail).map (·, w.id) := by
      simpa only [List.map_map, Function.comp_def] using congrArg (List.map (·, w.id)) order
    simp only [after, singlePaneWindow, beq_self_eq_true, ite_true, List.map_cons, List.map_nil, layout]
    simp [List.filter_map, Function.comp_def, rest]

theorem keepPane_wellFormed {st : State} {w : Window} {p : Pane} (wf : WellFormed st)
    (owner : w ∈ st.windows) (first : ∃ tail, w.panes.map Pane.id = p.id :: tail) :
    WellFormed (keepPane st w p) := by
  let after := singlePaneWindow w { p with activePoint := st.nextActivePoint }
  let before := retirePaneRecords (freshActivePoint st).2 w p
  let next := replaceWindow before after
  let keep := fun x : Nat × Nat => x.2 != w.id || x.1 == p.id
  let opts := { next.options with panes := next.options.panes.filter (keep ∘ fun p => (p.id, p.window)) }
  have hOwners : paneOwners next.windows = (paneOwners st.windows).filter keep :=
    keepPane_owners wf owner first
  have filtered : List.Sublist ((paneOwners next.windows).map Prod.fst)
      ((paneOwners st.windows).map Prod.fst) := by
    rw [hOwners]
    exact List.filter_sublist.map _
  have keys : next.windows.map Window.id = st.windows.map Window.id :=
    map_replace_key Window.id Window.id after st.windows (fun _ _ h => h)
  have same (old : Window) : (if old.id == after.id then after else old).id = old.id := by
    split
    · exact (beq_iff_eq.mp ‹_›).symm
    · rfl
  change WellFormed { next with options := opts }
  refine replaceWindow_wellFormed (st := before) (w := after) (options := opts)
    { wf.toRegistryWF with } (singlePaneWindow_valid ..) (filtered.nodup wf.paneIds)
    (fun id mem => wf.paneBound id (filtered.subset mem)) ?_ ?_
  · refine ⟨?_, ?_, wf.clientSessions, ?_⟩
    · intro s hs l hl
      obtain ⟨old, mem, id⟩ := wf.linkWindows s hs l hl
      exact ⟨_, List.mem_map_of_mem mem, (same old).trans id⟩
    · intro w' mem
      obtain ⟨old, hm, rfl⟩ := List.mem_map.mp mem
      exact (same old).symm ▸ wf.windowLinks old hm
    · intro mark kept
      change st.marked.filter (fun m => m.pane == p.id || !(w.panes.map Pane.id).contains m.pane) =
        some mark at kept
      obtain ⟨oldMark, yes⟩ := Option.filter_eq_some_iff.mp kept
      obtain ⟨s, hs, l, hl, old, mem, sid, idx, wid, live⟩ := wf.markedPane mark oldMark
      refine ⟨s, hs, l, hl, _, List.mem_map_of_mem mem, sid, idx, (same old).trans wid, ?_⟩
      by_cases equal : old.id = w.id
      · have sameWindow := Panes.same_of_mem_nodup_map wf.windowIds mem owner equal
        subst old
        have present : (w.panes.map Pane.id).contains mark.pane = true :=
          List.contains_iff_mem.mpr live
        have keepId : mark.pane = p.id := by
          change (mark.pane == p.id || !(w.panes.map Pane.id).contains mark.pane) = true at yes
          rw [present, Bool.not_true, Bool.or_false] at yes
          exact beq_iff_eq.mp yes
        simp [after, singlePaneWindow, keepId]
      · simp [after, singlePaneWindow, equal, live]
  · refine ⟨wf.optionsMatch.sessions, ?_, ?_⟩
    · change (st.options.windows.map Prod.fst).Perm (next.windows.map Window.id)
      rw [keys]
      exact wf.optionsMatch.windows
    · change ((st.options.panes.filter (keep ∘ fun p => (p.id, p.window))).map
        (fun p => (p.id, p.window))).Perm (paneOwners next.windows)
      rw [hOwners, ← List.filter_map]
      exact wf.optionsMatch.panes.filter keep

private def ClientFrame (before after : State) : Prop :=
  after.clients = before.clients ∧ before.clock ≤ after.clock

private theorem ClientFrame.refl (st : State) : ClientFrame st st := ⟨rfl, Nat.le_refl _⟩

private theorem ClientFrame.trans {a b c : State} (ab : ClientFrame a b) (bc : ClientFrame b c) :
    ClientFrame a c :=
  ⟨bc.1.trans ab.1, Nat.le_trans ab.2 bc.2⟩

private theorem selectSlot_frame (st : State) (s : Session) (idx : Nat) :
    ClientFrame st (Groups.selectSlot st s idx).1 := by
  unfold Groups.selectSlot
  split
  · rename_i link _
    split
    · exact .refl st
    · change ClientFrame st (Groups.clearAlertsOn (Sessions.select st s idx).1 link.window)
      unfold Sessions.select
      split
      · exact ⟨rfl, Nat.le_refl _⟩
      · exact ⟨rfl, Nat.le_succ _⟩
  · exact .refl st

private theorem selectSlot_effect {st : State} {s : Session} (member : s ∈ st.sessions) (idx : Nat) :
    Effect st (Groups.selectSlot st s idx).1 :=
  ⟨fun wf => (Groups.selectSlot_open (Sessions.OpenWF.of_wellFormed wf []) member idx).close,
    fun wf groups => (Groups.selectSlot_preserves_live (Groups.live_nil wf groups) member idx).2,
    fun _ sync => Groups.selectSlot_synchronized sync member idx,
    (selectSlot_frame st s idx).1, (selectSlot_frame st s idx).2⟩

private theorem releaseWindow_frame (st : State) (wid : Nat) (pin : Option Nat) :
    ClientFrame st (Sessions.releaseWindow st wid pin).1 := by
  unfold Sessions.releaseWindow
  split <;> exact ⟨rfl, Nat.le_refl _⟩

private theorem drainLinks_frame (st : State) (sid : Nat) (kept links : List Winlink) (pin : Option Nat) :
    ClientFrame st (Groups.drainLinks st sid kept pin links).1 := by
  induction links generalizing st with
  | nil => exact .refl st
  | cons link rest ih =>
    unfold Groups.drainLinks
    dsimp only
    let next := (Sessions.releaseWindow st link.window
      (if rest.any (·.window == link.window) then some link.window else pin)).1
    have released : ClientFrame st next := releaseWindow_frame _ _ _
    exact released.trans (ih next)

private theorem rebuildPeer_frame (st : State) (source recipient : Session) (pin : Option Nat) :
    ClientFrame st (Groups.rebuildPeer st source recipient pin).1 := by
  unfold Groups.rebuildPeer
  split
  · exact .refl st
  · rename_i first _
    exact drainLinks_frame (Groups.bindReplica st source recipient first) recipient.id source.links _ pin

private theorem syncOne_frame (st : State) (src dst : Nat) (pin : Option Nat) :
    ClientFrame st (Groups.syncOne st src dst pin).1 := by
  unfold Groups.syncOne
  split
  · exact .refl st
  · split
    · rename_i source recipient _ _
      split
      · exact .refl st
      · let prepared := (Groups.chooseOldCurrent source recipient).elim (st, []) (Groups.selectSlot st recipient)
        have frame : ClientFrame st prepared.1 := by
          unfold prepared
          cases Groups.chooseOldCurrent source recipient
          · exact .refl st
          · exact selectSlot_frame ..
        change ClientFrame st (match sessionById prepared.1 src, sessionById prepared.1 dst with
          | some source, some recipient =>
            let rebuilt := Groups.rebuildPeer prepared.1 source recipient pin
            (rebuilt.1, prepared.2 ++ rebuilt.2)
          | _, _ => prepared).1
        split
        · exact frame.trans (rebuildPeer_frame ..)
        · exact frame
    · exact .refl st

private theorem syncFrom_frame (st : State) (sid : Nat) : ClientFrame st (Groups.syncFrom st sid).1 := by
  unfold Groups.syncFrom
  split
  · exact .refl st
  · have loop (peers : List Session) (acc : State × List Groups.Event) :
        ClientFrame acc.1 (peers.foldl (fun (state, events) peer =>
          let (state, emitted) := Groups.syncOne state sid peer.id
          (state, events ++ emitted)) acc).1 := by
      induction peers generalizing acc with
      | nil => exact .refl acc.1
      | cons peer rest ih =>
        rcases acc with ⟨state, events⟩
        rw [List.foldl_cons]
        have frame := syncOne_frame state sid peer.id none
        cases found : Groups.syncOne state sid peer.id with
        | mk after emitted =>
          rw [found] at frame
          simp only [found]
          exact frame.trans (ih (after, events ++ emitted))
    exact loop _ _

private theorem syncFrom_effect (st : State) (sid : Nat) : Effect st (Groups.syncFrom st sid).1 := by
  refine ⟨fun wf => Groups.syncFrom_wellFormed wf sid,
    fun wf groups => (Groups.syncFrom_preserves wf groups sid).2, ?_,
    (syncFrom_frame st sid).1, (syncFrom_frame st sid).2⟩
  intro wf sync
  cases found : sessionById st sid with
  | none => simpa [Groups.syncFrom, found] using sync
  | some source =>
    exact Groups.syncFrom_synchronizes (Sessions.OpenWF.of_wellFormed wf []) found (by simp)
      (sync.except source.group)

theorem respawnWindow_effect (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Effect st (respawnWindow g st inv cmd).state := by
  apply Panes.withWindow_prop (.refl st)
  intro t w owner
  simp only [Id.run, Bind.bind, Pure.pure]
  split
  · rename_i s hs
    split
    · rename_i link hl
      split
      · exact .refl st
      split
      · exact .refl st
      split
      · rename_i pane hp
        split
        · rename_i request _
          let next := respawned g s st request pane
          let kept := keepPane st w next
          have live := Panes.targetWindow_mem owner
          obtain ⟨tail, order⟩ := List.head?_eq_some_iff.mp hp
          have effect : Effect st kept :=
            ⟨fun wf => keepPane_wellFormed wf live ⟨tail.map Pane.id, by
              simpa [next, respawned] using congrArg (List.map Pane.id) order⟩,
              fun _ => id, fun _ => id, rfl, Nat.le_refl _⟩
          split
          · simpa only [respawnResult_state] using effect
          · have session : s ∈ st.sessions := by
              cases h : t.session with
              | none => simp [h] at hs
              | some id =>
                have found : sessionById st id = some s := by simpa [h] using hs
                exact List.mem_of_find?_eq_some found
            exact (effect.trans (selectSlot_effect (st := kept) session link.index)).trans (syncFrom_effect _ _)
        · exact .refl st
      · exact .refl st
    · exact .refl st
  · exact .refl st

theorem promptHistory_effect (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) (clear : Bool) :
    Effect st (promptHistory g st inv cmd clear).state := by
  unfold promptHistory
  dsimp only
  split
  · exact .refl st
  split
  · exact ⟨fun wf => ⟨{ wf.toRegistryWF with }, { wf.toReferencesMatch with }, { wf.optionsMatch with }⟩,
      fun _ => id, fun _ => id, rfl, Nat.le_refl _⟩
  · split <;> exact .refl st

theorem suspendClient_effect (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Effect st (suspendClient g st inv cmd).state := by
  unfold suspendClient
  split
  · exact .refl st
  · split <;> exact .refl st

theorem run_effect (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Effect st (run g st inv cmd).state := by
  have result : Effect st (perform g st inv cmd).state := by
    unfold perform
    dsimp only
    split
    · exact .refl st
    · split
      · exact clearHistory_effect ..
      · exact respawnPane_effect ..
      · exact respawnWindow_effect ..
      · exact promptHistory_effect ..
      · exact promptHistory_effect ..
      · exact suspendClient_effect ..
      · exact .refl st
  unfold run
  dsimp only
  split <;> exact result

end Tmuxspec.Server.Maintenance
