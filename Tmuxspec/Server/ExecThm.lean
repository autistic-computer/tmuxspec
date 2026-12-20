import Tmuxspec.Server.ExecQueue
import Tmuxspec.Server.MaintenanceThm
import Tmuxspec.Server.ExecQueueStateWf
import Tmuxspec.Server.QueueBufferThm
import Tmuxspec.Server.QueueThm
import Tmuxspec.Server.QueueInvariant
import Tmuxspec.Server.AlertsThm
import Tmuxspec.Server.ClientsThm
import Tmuxspec.Server.ClientsDispositionThm
import Tmuxspec.Server.SessionsWfThm
import Tmuxspec.Server.GroupsRunThm
import Tmuxspec.Server.PanesZoomThm
import Tmuxspec.Server.ExecReadOnlyThm
import Tmuxspec.Server.BaseThm
import Tmuxspec.Server.UpdateThm
import Tmuxspec.Server.BuffersThm
import Tmuxspec.Find.TargetThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

theorem coverage_complete :
    coverage.map (bytes ∘ Prod.fst) = Parse.table.toList.map Parse.Entry.name ∧
    (coverage.map Prod.fst).Nodup := by decide +kernel

def EnvironmentMatches (full : Full) : Prop :=
  ∀ id, id ∈ full.environment.sessions ↔ id ∈ full.state.sessions.map Session.id

namespace BufferOrder

open Buffers

theorem erase (store : Store) (ordered : store.liveOrdersDistinct) (name : Bytes) :
    (eraseName store name).liveOrdersDistinct :=
  ((eraseName_sublist store name).map Buffer.order).nodup ordered

theorem insert {store : Store} {buffer : Buffer} {events : List Event} {out : Mutation}
    (ordered : store.liveOrdersDistinct) (ran : insertBuffer store buffer events = .ok out) :
    out.store.liveOrdersDistinct := by
  rw [Store.liveOrdersDistinct, (insertBuffer_ok ran).1, List.map_cons, List.nodup_cons]
  refine ⟨?_, ordered⟩
  intro repeated
  obtain ⟨other, member, same⟩ := List.mem_map.mp repeated
  have present : store.records.any (fun row => row.order == buffer.order) = true :=
    List.any_eq_true.mpr ⟨other, member, by simp [same]⟩
  simp [insertBuffer, present] at ran

theorem add {store : Store} {limit : BufferLimit} {now : Nat} {namePrefix : Option Bytes}
    {data : Bytes} {out : Mutation} (ordered : store.liveOrdersDistinct)
    (ran : paste_add store limit now namePrefix data = .ok out) : out.store.liveOrdersDistinct := by
  cases empty : data.isEmpty with
  | true =>
    simp [paste_add, empty] at ran
    cases ran
    exact ordered
  | false =>
    have kept := prune_sublist (limit.value - 1) (paste_walk store)
    have inserted := paste_add_insert empty ran
    generalize prune (limit.value - 1) (paste_walk store) = parts at kept inserted
    obtain ⟨remaining, evicted⟩ := parts
    obtain ⟨name, _, result⟩ := inserted
    apply insert _ result
    exact (kept.map _).nodup (((paste_walk_perm store).map Buffer.order).nodup_iff.mpr ordered)

theorem set {store : Store} {limit : BufferLimit} {now : Nat} {name : Option Bytes}
    {data : Bytes} {out : Mutation} (ordered : store.liveOrdersDistinct)
    (ran : paste_set store limit now name data = .ok out) : out.store.liveOrdersDistinct := by
  cases empty : data.isEmpty with
  | true =>
    simp [paste_set, empty] at ran
    cases ran
    exact ordered
  | false =>
    cases name with
    | none => exact add ordered (by simpa [paste_set, empty] using ran)
    | some raw =>
      simp only [paste_set, empty, Bool.false_eq_true, ite_false, Option.map_some] at ran
      split at ran
      · contradiction
      · cases cleaned : cleanName (Parse.Lex.cString raw) with
        | error cause => simp [cleaned, Bind.bind, Except.bind] at ran
        | ok name =>
          have result : setNamed store now name data = .ok out := by
            simpa [cleaned, Bind.bind, Except.bind] using ran
          exact insert (erase store ordered name) result

theorem sameOrder {rows : List Buffer} (unique : (rows.map Buffer.order).Nodup)
    {a b : Buffer} (ha : a ∈ rows) (hb : b ∈ rows) (same : a.order = b.order) : a = b := by
  induction rows with
  | nil => simp at ha
  | cons first rest ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp ha with rfl | aTail
    · rcases List.mem_cons.mp hb with rfl | bTail
      · rfl
      · apply (fresh _).elim
        rw [same]
        exact List.mem_map_of_mem (f := Buffer.order) bTail
    · rcases List.mem_cons.mp hb with rfl | bTail
      · apply (fresh _).elim
        rw [← same]
        exact List.mem_map_of_mem (f := Buffer.order) aTail
      · exact ih unique aTail bTail

theorem rename {store : Store} {oldName newName : Option Bytes} {out : Mutation}
    (ordered : store.liveOrdersDistinct) (ran : paste_rename store oldName newName = .ok out) :
    out.store.liveOrdersDistinct := by
  obtain ⟨source, name, found, _, rfl⟩ := paste_rename_ok ran
  have sourceMem : source ∈ store.records := by
    unfold paste_get_name at found
    dsimp only at found
    split at found
    · contradiction
    · exact List.mem_of_find?_eq_some found
  unfold renameRecord
  split
  · exact ordered
  · let withoutDestination := eraseName store name
    let rest := eraseName withoutDestination source.name
    change (source.order :: rest.records.map Buffer.order).Nodup
    refine List.nodup_cons.mpr ⟨?_, erase withoutDestination (erase store ordered name) source.name⟩
    intro repeated
    obtain ⟨other, member, same⟩ := List.mem_map.mp repeated
    have sub := (eraseName_sublist withoutDestination source.name).trans (eraseName_sublist store name)
    have equal := sameOrder ordered (sub.mem member) sourceMem same
    subst other
    exact eraseName_fresh withoutDestination source.name (List.mem_map_of_mem member)

theorem finished {store : Store} {result : Except Failure Mutation}
    (ordered : store.liveOrdersDistinct)
    (kept : ∀ out, result = .ok out → out.store.liveOrdersDistinct) :
    (finish store result).store.liveOrdersDistinct := by
  cases result with
  | error cause => simpa [finish, failure_readOnly] using ordered
  | ok out => exact kept out rfl

theorem write {store : Store} (ordered : store.liveOrdersDistinct)
    (name clipboard : Option Bytes) (data : Bytes) (ctx : Context) :
    (writeBuffer store name data clipboard ctx).store.liveOrdersDistinct := by
  unfold writeBuffer
  split
  · simpa only [failure_readOnly] using ordered
  · rename_i result ran
    exact set ordered ran

theorem setCommand {store : Store} (ordered : store.liveOrdersDistinct)
    (options : SetOptions) (ctx : Context) :
    (set_buffer store options ctx).store.liveOrdersDistinct := by
  unfold set_buffer
  dsimp only
  split
  · apply finished ordered
    intro out ran
    cases found : requireForChange store options.name with
    | error cause => simp [found, Bind.bind, Except.bind] at ran
    | ok source => exact rename ordered (by simpa [found, Bind.bind, Except.bind] using ran)
  · simpa only [failure_readOnly] using ordered
  · split
    · exact ordered
    · apply write ordered

theorem deleteCommand {store : Store} (ordered : store.liveOrdersDistinct) (name : Option Bytes) :
    (delete_buffer store name).store.liveOrdersDistinct := by
  apply finished ordered
  intro out ran
  cases found : requireForChange store name with
  | error cause => simp [found, Except.map] at ran
  | ok buffer =>
    simp [found, Except.map] at ran
    cases ran
    exact erase store ordered buffer.name

theorem pasteCommand {store : Store} (ordered : store.liveOrdersDistinct) (name : Option Bytes)
    (delete : Bool) (options : PasteOptions) (pane : PaneInputState) :
    (paste_buffer store name delete options pane).store.liveOrdersDistinct := by
  cases target : pane.target with
  | missing error => simpa [paste_buffer, target, failure_readOnly] using ordered
  | exited => simpa [paste_buffer, target, failure_readOnly] using ordered
  | live =>
    cases found : selectBuffer store name with
    | none => cases name <;> simpa [paste_buffer, target, found, failure_readOnly] using ordered
    | some buffer =>
      cases delete
      · simpa [paste_buffer, target, found] using ordered
      · simpa [paste_buffer, target, found, paste_free] using erase store ordered buffer.name

theorem run {store : Store} {command : Parse.Cmd} {ctx : Context} {reply : Buffers.Reply}
    (ordered : store.liveOrdersDistinct) (ran : Buffers.run store command ctx = some reply) :
    reply.store.liveOrdersDistinct := by
  unfold Buffers.run at ran
  dsimp only at ran
  split at ran
  · cases ran; exact setCommand ordered _ _
  · split at ran
    · cases ran; exact deleteCommand ordered _
    · split at ran
      · cases ran; simpa only [show_buffer_readOnly] using ordered
      · split at ran
        · cases ran; simpa only [save_buffer_readOnly] using ordered
        · split at ran
          · cases ran
            unfold load_buffer
            split
            · simpa only [failure_readOnly] using ordered
            · apply write ordered
          · split at ran
            · cases ran; simpa only [list_buffers_readOnly] using ordered
            · split at ran
              · cases ran; exact pasteCommand ordered _ _ _ _
              · contradiction

end BufferOrder

structure WellFormed (full : Full) : Prop where
  server : Server.WellFormed full.state
  environment : EnvironmentMatches full
  buffers : full.buffers.namesDistinct ∧ full.buffers.liveOrdersDistinct
  keys : KeyStoreWellFormed full.keys

theorem reconcileEnvironment_matches (state : State) (env : Env.Store)
    (fresh : Nat → Env.Environment) :
    EnvironmentMatches { state, environment := reconcileEnvironment state env fresh } := by
  intro id
  change id ∈ (reconcileEnvironment state env fresh).sessions ↔ id ∈ state.sessions.map Session.id
  simp [reconcileEnvironment, List.map_map, Function.comp_def]

theorem familyEnvironment_matches (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (state : State) :
    EnvironmentMatches { full with state, environment := familyEnvironment params full inv cmd state } := by
  unfold familyEnvironment
  split <;> exact reconcileEnvironment_matches _ _ _

theorem initial_wellFormed (params : Params) : WellFormed (initial params) := by
  have old := Server.initial_wellFormed (givenWith params
    (fun _ => { global := params.globalEnvironment }) { global := params.globalEnvironment }) params.startup
  refine ⟨?_, ?_, by simp [initial, Buffers.Store.namesDistinct, Buffers.Store.liveOrdersDistinct], trivial⟩
  · exact ⟨⟨old.sessionIds, old.windowIds, old.paneIds, old.sessionOrder, old.windowOrder,
      old.sessionBound, old.windowBound, old.paneBound, old.sessionsValid, old.windowsValid⟩,
      ⟨old.linkWindows, old.windowLinks, old.clientSessions, old.markedPane⟩,
      ⟨old.optionsMatch.sessions, old.optionsMatch.windows, old.optionsMatch.panes⟩⟩
  · intro id
    simp [initial, Access.initializeAcl, Server.initial]

@[simp] theorem noteAttachment_id (now : Nat) (id : Option Nat) (s : Session) :
    (noteAttachment now id s).id = s.id := by
  unfold noteAttachment
  split <;> rfl

@[simp] theorem noteAttachment_name (now : Nat) (id : Option Nat) (s : Session) :
    (noteAttachment now id s).name = s.name := by
  unfold noteAttachment
  split <;> rfl

@[simp] theorem noteAttachment_links (now : Nat) (id : Option Nat) (s : Session) :
    (noteAttachment now id s).links = s.links := by
  unfold noteAttachment
  split <;> rfl

theorem noteAttachment_valid (now : Nat) (id : Option Nat) (s : Session) (valid : s.Valid) :
    (noteAttachment now id s).Valid := by
  unfold noteAttachment
  split
  · exact ⟨valid.linkOrder, valid.currentLink, valid.lastWindows⟩
  · exact valid

theorem appendClient_wellFormed {full : Full} {name : Bytes} {id : Option Nat} {utf8 : Bool}
    {peer : Peer} (wf : WellFormed full) (live : ∀ sid, id = some sid → ∃ s ∈ full.state.sessions, s.id = sid) :
    WellFormed (appendClient full name id utf8 peer) := by
  let now := full.state.clock + 1
  let next := (appendClient full name id utf8 peer).state
  have ids : next.sessions.map Session.id = full.state.sessions.map Session.id := by
    simp [next, appendClient, tick, List.map_map, Function.comp_def]
  have names : next.sessions.map Session.name = full.state.sessions.map Session.name := by
    simp [next, appendClient, tick, List.map_map, Function.comp_def]
  have existsSession (sid : Nat)
      (witness : ∃ s ∈ full.state.sessions, s.id = sid) : ∃ s ∈ next.sessions, s.id = sid := by
    obtain ⟨s, hs, eq⟩ := witness
    exact ⟨noteAttachment now id s, List.mem_map_of_mem hs, by simpa using eq⟩
  refine ⟨?_, ?_, wf.buffers, trivial⟩
  · change Server.WellFormed next
    refine { wf.server with
      sessionIds := ids.symm ▸ wf.server.sessionIds
      sessionOrder := ?_, sessionBound := ?_, sessionsValid := ?_
      linkWindows := ?_, windowLinks := ?_, clientSessions := ?_, markedPane := ?_
      optionsMatch := ⟨ids.symm ▸ wf.server.optionsMatch.sessions,
        wf.server.optionsMatch.windows, wf.server.optionsMatch.panes⟩ }
    · rw [← List.pairwise_map (f := Session.name), names, List.pairwise_map]
      exact wf.server.sessionOrder
    · intro row mem
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show row ∈ full.state.sessions.map _ from mem)
      change (noteAttachment now id s).id < full.state.nextSession
      simpa using wf.server.sessionBound s hs
    · intro row mem
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show row ∈ full.state.sessions.map _ from mem)
      exact noteAttachment_valid now id s (wf.server.sessionsValid s hs)
    · intro row mem link hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show row ∈ full.state.sessions.map _ from mem)
      exact wf.server.linkWindows s hs link (by simpa using hl)
    · intro w hw
      obtain ⟨s, hs, link, hl, eq⟩ := wf.server.windowLinks w hw
      exact ⟨noteAttachment now id s, List.mem_map_of_mem hs, link, by simpa using hl, eq⟩
    · intro c hc sid eq
      change c ∈ full.state.clients ++ [_] at hc
      rcases List.mem_append.mp hc with old | new
      · exact existsSession sid (wf.server.clientSessions c old sid eq)
      · rw [List.mem_singleton] at new
        rw [new] at eq
        exact existsSession sid (live sid eq)
    · intro mark hm
      obtain ⟨s, hs, link, hl, w, hw, es, el, ew, hp⟩ := wf.server.markedPane mark hm
      exact ⟨noteAttachment now id s, List.mem_map_of_mem hs, link, by simpa using hl, w, hw,
        by simpa using es, el, ew, hp⟩
  · intro sid
    change sid ∈ full.environment.sessions ↔ sid ∈ next.sessions.map Session.id
    rw [ids]
    exact wf.environment sid

theorem addClient_wellFormed {full next : Full} {name : Bytes} {session : Option Nat} {i : Nat} {utf8 : Bool} {peer : Peer}
    (wf : WellFormed full) (added : addClient full name session utf8 peer = some (next, i)) :
    WellFormed next := by
  unfold addClient at added
  split at added
  next valid =>
    have valid := (Bool.and_eq_true_iff.mp valid).2
    cases added
    apply appendClient_wellFormed wf
    intro sid eq
    subst session
    cases found : sessionById full.state sid with
    | none => simp [found] at valid
    | some s =>
      exact ⟨s, List.mem_of_find?_eq_some found,
        by simpa using List.find?_some found⟩
  next => contradiction

theorem options_wellFormed {st : State} (wf : Server.WellFormed st) (updated : Options.World)
    (styles : List (Nat × (Nat × Nat))) :
    Server.WellFormed { st with options := replaceOptions st.options updated, scrollbarStyles := styles } := by
  apply registry_with_options (st := { st with scrollbarStyles := styles })
    { wf.toRegistryWF with } { wf.toReferencesMatch with }
  constructor
  · simpa [replaceOptions, List.map_map, Function.comp_def] using wf.optionsMatch.sessions
  · simpa [replaceOptions, List.map_map, Function.comp_def] using wf.optionsMatch.windows
  · simpa [replaceOptions, List.map_map, Function.comp_def] using wf.optionsMatch.panes

def Preserves (full : Full) (out : Outcome) : Prop :=
  ∀ result, out = .step result → result.full = full

def ValidOutcome (out : Outcome) : Prop :=
  ∀ result, out = .step result → WellFormed result.full

def FullInvariant (full : Full) : Prop :=
  WellFormed full ∧ Groups.GroupsOK full.state ∧ Groups.Synchronized full.state

def ValidFullOutcome (out : Outcome) : Prop :=
  ∀ result, out = .step result → FullInvariant result.full

theorem groupsOK_of_groupsPreserved {a b : State} (gp : Clients.GroupsPreserved a b)
    (groups : Groups.GroupsOK a) : Groups.GroupsOK b := by
  intro x hx y hy ne named same
  obtain ⟨x0, hx0, xid, xgrp, xpos, _⟩ := gp x hx
  obtain ⟨y0, hy0, yid, ygrp, ypos, _⟩ := gp y hy
  rw [xpos, ypos]
  exact groups x0 hx0 y0 hy0 (by rw [← xid, ← yid]; exact ne)
    (by rwa [← xgrp]) (by rw [← xgrp, ← ygrp]; exact same)

theorem synchronized_of_groupsPreserved {a b : State} (gp : Clients.GroupsPreserved a b)
    (sync : Groups.Synchronized a) : Groups.Synchronized b := by
  intro x hx y hy named same
  obtain ⟨x0, hx0, _, xgrp, _, xlinks⟩ := gp x hx
  obtain ⟨y0, hy0, _, ygrp, _, ylinks⟩ := gp y hy
  rw [xlinks, ylinks]
  exact sync x0 hx0 y0 hy0 (by rwa [← xgrp]) (by rw [← xgrp, ← ygrp]; exact same)

theorem preserves_fullInvariant {full : Full} {out : Outcome} (inv : FullInvariant full)
    (frame : Preserves full out) : ValidFullOutcome out := by
  intro result h
  rw [frame result h]
  exact inv

theorem preserves_diagnose (full : Full) (diagnostic : Diagnostic) :
    Preserves full (diagnose full diagnostic) := by
  intro result h
  cases diagnostic with
  | error message => cases h; rfl
  | outside reason => cases h

theorem preserves_full (full : Full) (out : Outcome) : Preserves full (preserveFull full out) := by
  intro result h
  cases out <;> cases h
  rfl

theorem preserves_valid {full : Full} {out : Outcome} (wf : WellFormed full)
    (frame : Preserves full out) : ValidOutcome out := by
  intro result h
  rw [frame result h]
  exact wf

theorem checkFamily_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (wf : WellFormed full) :
    ValidOutcome (checkFamily params full inv cmd step) := by
  intro result h
  cases status : step.status with
  | outside reason => simp only [checkFamily, status] at h; cases h
  | ok | error =>
    by_cases good : @decide (Server.WellFormed step.state) (Sessions.decideState step.state) = true
    · simp only [checkFamily, status, good, ite_true] at h
      cases h
      exact ⟨@of_decide_eq_true _ (Sessions.decideState step.state) good,
        familyEnvironment_matches params full inv cmd step.state, wf.buffers, trivial⟩
    · simp only [checkFamily, status, good] at h
      cases h

theorem familyStepChecked_value (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    (familyStepChecked params full inv cmd).map (Sessions.checkedStepValue full.state) =
      familyStep params full inv cmd := by
  let g := givenForCommand params full inv cmd
  have mapped := Sessions.runWithGroupsChecked_value g full.state inv cmd
  unfold familyStepChecked familyStep
  change ((Sessions.runWithGroupsChecked g full.state inv cmd).orElse fun _ =>
    (Panes.runWithGroups g full.state inv cmd).map Except.ok).map _ =
    (Sessions.runWithGroups g full.state inv cmd).orElse fun _ => Panes.runWithGroups g full.state inv cmd
  rw [← mapped]
  cases Sessions.runWithGroupsChecked g full.state inv cmd with
  | some step => rfl
  | none => cases Panes.runWithGroups g full.state inv cmd <;> rfl

theorem familyStepChecked_legacy {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (ran : familyStepChecked params full inv cmd = some (.ok raw)) :
    familyStep params full inv cmd = some raw := by
  rw [← familyStepChecked_value, ran]
  rfl

theorem runFamily_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed full) :
    ValidOutcome (runFamily params full inv cmd) := by
  simp only [runFamily, ite_true]
  split
  · intro result h
    cases h
  · split
    · intro result h
      cases h
    · intro result h
      cases h
    · split
      · intro result h
        split at h
        · cases h
        all_goals cases h; exact wf
      · exact checkFamily_wellFormed wf

theorem runOptions_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed full) : ValidOutcome (runOptions params full inv cmd) := by
  intro result h
  unfold runOptions at h
  split at h
  · exact preserves_valid wf (preserves_diagnose _ _) _ h
  · rename_i t out pushed styles _
    let afterOpts := { full.state with
      options := replaceOptions full.state.options out.world, scrollbarStyles := styles }
    let next := if isOptionShow (Sessions.entryName cmd) then full else
      let restored := (restoreManualWindows params full.state afterOpts).state
      let state := OptionEffects.applyState (given params { full with state := restored }) restored pushed
      { full with state, keys := OptionEffects.applyKeyStore state pushed inv.client full.keys }
    have hNext : WellFormed next := by
      dsimp only [next]
      split
      · exact wf
      · refine ⟨OptionEffects.applyState_wellFormed _ _ _
          ((restoreManualWindows _ _ _).wellFormed (options_wellFormed wf.server _ _)), ?_, wf.buffers, trivial⟩
        unfold EnvironmentMatches restoreManualWindows
        rw [OptionEffects.applyState_sessions, (Clients.applyResizePlan_frame _ _ _).2]
        exact wf.environment
    dsimp only at h
    split at h
    · simp only [List.any_nil, Bool.false_eq_true, ite_false, complete] at h
      cases h
      exact hNext
    · split at h
      · cases h
      · simp only [complete] at h
        cases h
        exact hNext

theorem runOptions_fullInvariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (ok : FullInvariant full) : ValidFullOutcome (runOptions params full inv cmd) := by
  intro result h
  unfold runOptions at h
  split at h
  · exact preserves_fullInvariant ok (preserves_diagnose _ _) _ h
  · rename_i t out pushed styles _
    let afterOpts := { full.state with
      options := replaceOptions full.state.options out.world, scrollbarStyles := styles }
    let next := if isOptionShow (Sessions.entryName cmd) then full else
      let restored := (restoreManualWindows params full.state afterOpts).state
      let state := OptionEffects.applyState (given params { full with state := restored }) restored pushed
      { full with state, keys := OptionEffects.applyKeyStore state pushed inv.client full.keys }
    have hNext : FullInvariant next := by
      dsimp only [next]
      split
      · exact ok
      · refine ⟨⟨OptionEffects.applyState_wellFormed _ _ _
          ((restoreManualWindows _ _ _).wellFormed (options_wellFormed ok.1.server _ _)), ?_,
          ok.1.buffers, trivial⟩,
          Groups.groupsOK_of_sessions (by rw [OptionEffects.applyState_sessions]; exact (Clients.applyResizePlan_frame _ _ _).2) ok.2.1,
          Groups.synchronized_of_sessions (by rw [OptionEffects.applyState_sessions]; exact (Clients.applyResizePlan_frame _ _ _).2) ok.2.2⟩
        unfold EnvironmentMatches restoreManualWindows
        rw [OptionEffects.applyState_sessions, (Clients.applyResizePlan_frame _ _ _).2]
        exact ok.1.environment
    dsimp only at h
    split at h
    · simp only [List.any_nil, Bool.false_eq_true, ite_false, complete] at h
      cases h
      exact hNext
    · split at h
      · cases h
      · simp only [complete] at h
        cases h
        exact hNext

theorem runEnvironment_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed full) : ValidOutcome (runEnvironment params full inv cmd) := by
  intro result h
  unfold runEnvironment at h
  split at h
  · exact preserves_valid wf (preserves_diagnose _ _) _ h
  · unfold complete at h
    cases h
    dsimp only
    split
    · exact wf
    · exact ⟨wf.server, reconcileEnvironment_matches _ _ _, wf.buffers, trivial⟩

theorem runEnvironment_fullInvariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (ok : FullInvariant full) : ValidFullOutcome (runEnvironment params full inv cmd) := by
  intro result h
  unfold runEnvironment at h
  split at h
  · exact preserves_fullInvariant ok (preserves_diagnose _ _) _ h
  · unfold complete at h
    cases h
    dsimp only
    split
    · exact ok
    · exact ⟨⟨ok.1.server, reconcileEnvironment_matches _ _ _, ok.1.buffers, trivial⟩, ok.2.1, ok.2.2⟩

theorem runBuffer_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed full) : ValidOutcome (runBuffer params full inv cmd) := by
  intro result h
  unfold runBuffer at h
  split at h
  · exact preserves_valid wf (preserves_diagnose _ _) _ h
  · split at h
    · cases h
    next reply ran =>
      split at h
      · cases h
      · unfold complete at h
        cases h
        dsimp only
        split
        · exact wf
        · exact ⟨wf.server, wf.environment, ⟨Buffers.run_distinct wf.buffers.1 ran, BufferOrder.run wf.buffers.2 ran⟩, trivial⟩

theorem runBuffer_fullInvariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (ok : FullInvariant full) : ValidFullOutcome (runBuffer params full inv cmd) := by
  intro result h
  unfold runBuffer at h
  split at h
  · exact preserves_fullInvariant ok (preserves_diagnose _ _) _ h
  · split at h
    · cases h
    next reply ran =>
      split at h
      · cases h
      · unfold complete at h
        cases h
        dsimp only
        split
        · exact ok
        · exact ⟨⟨ok.1.server, ok.1.environment,
            ⟨Buffers.run_distinct ok.1.buffers.1 ran, BufferOrder.run ok.1.buffers.2 ran⟩, trivial⟩,
            ok.2.1, ok.2.2⟩

theorem boundEnvironment_sessions (full : Full) (env : Parse.Env) :
    (boundEnvironment full env).sessions = full.environment.sessions := by
  unfold boundEnvironment
  split <;> rfl

theorem finishKeys_wellFormed {full : Full} (wf : WellFormed full)
    (params : Params) (cmd : Parse.Cmd) (reply : Keys.Reply) :
    WellFormed (finishKeys params full cmd reply) := by
  unfold finishKeys
  dsimp only
  split
  · refine ⟨wf.server, ?_, wf.buffers, trivial⟩
    simpa only [EnvironmentMatches, boundEnvironment_sessions] using wf.environment
  · split
    · split
      · refine ⟨(resetKeyClients _ _ _).wellFormed wf.server, ?_, wf.buffers, trivial⟩
        simpa only [EnvironmentMatches, resetKeyClients, Clients.putClients, Clients.recount_ids]
          using wf.environment
      · exact ⟨wf.server, wf.environment, wf.buffers, trivial⟩
    · exact wf

theorem runKeys_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed full) : ValidOutcome (runKeys params full inv cmd) := by
  unfold runKeys
  split
  · exact preserves_valid wf (preserves_diagnose _ _)
  · split
    · intro _ ran; cases ran
    next reply _ =>
      have valid := finishKeys_wellFormed wf params cmd reply
      split
      · intro _ ran; cases ran
      · intro _ ran; cases ran; exact valid
      · split
        · intro _ ran; cases ran
        · split
          · split
            · exact preserves_valid wf (preserves_diagnose _ _)
            · intro _ ran; cases ran; exact valid
          · intro _ ran; cases ran; exact valid

theorem switchZoom_wellFormed (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (wf : Server.WellFormed step.state) :
    Server.WellFormed (switchZoom g st inv cmd step).1 := by
  unfold switchZoom
  dsimp only
  split
  · exact wf
  · split
    · exact wf
    · split
      · split
        · rename_i w found
          split
          · exact wf
          · have live := List.mem_of_find?_eq_some found
            let changed := switchWindowZoom g step.state w (Sessions.has cmd 'Z')
            change Server.WellFormed (replaceWindow step.state changed)
            have valid := wf.windowsValid w live
            apply replaceWindow_samePanes_wellFormed (w := changed) wf
              ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩
            intro old prior key
            have same : old = w := Panes.same_of_mem_nodup_map wf.windowIds prior live key
            subst old
            rfl
        · exact wf
      · exact wf

theorem runClients_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed full) : ValidOutcome (runClients params full inv cmd) := by
  intro result h
  unfold runClients at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    next response ran =>
      have sound := switchZoom_wellFormed (given params full) (clientSnapshot full params).state inv cmd
        (response.step inv) (response.reply.change.wellFormed ((clientSnapshot full params).wellFormed wf.server))
      cases hStatus : (response.step inv).status <;> simp only [hStatus] at h
      · cases h
        dsimp only
        split
        · exact wf
        · exact ⟨sound, reconcileEnvironment_matches _ _ _, wf.buffers, trivial⟩
      · cases h
        dsimp only
        split
        · exact wf
        · exact ⟨sound, reconcileEnvironment_matches _ _ _, wf.buffers, trivial⟩
      · cases h

theorem finishKeys_fullInvariant {full : Full} (ok : FullInvariant full)
    (params : Params) (cmd : Parse.Cmd) (reply : Keys.Reply) :
    FullInvariant (finishKeys params full cmd reply) := by
  refine ⟨finishKeys_wellFormed ok.1 params cmd reply, ?_⟩
  unfold finishKeys
  dsimp only
  split
  · exact ok.2
  · split
    · split
      · exact ⟨groupsOK_of_groupsPreserved (resetKeyClients _ _ _).groupsPreserved ok.2.1,
          synchronized_of_groupsPreserved (resetKeyClients _ _ _).groupsPreserved ok.2.2⟩
      · exact ok.2
    · exact ok.2

theorem runKeys_fullInvariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (ok : FullInvariant full) : ValidFullOutcome (runKeys params full inv cmd) := by
  unfold runKeys
  split
  · exact preserves_fullInvariant ok (preserves_diagnose _ _)
  · split
    · intro _ ran; cases ran
    next reply _ =>
      have valid := finishKeys_fullInvariant ok params cmd reply
      split
      · intro _ ran; cases ran
      · intro _ ran; cases ran; exact valid
      · split
        · intro _ ran; cases ran
        · split
          · split
            · exact preserves_fullInvariant ok (preserves_diagnose _ _)
            · intro _ ran; cases ran; exact valid
          · intro _ ran; cases ran; exact valid

theorem switchZoom_sessions (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : (switchZoom g st inv cmd step).1.sessions = step.state.sessions := by
  unfold switchZoom
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · split
        · split
          · rfl
          · rfl
        · rfl
      · rfl

theorem runClients_fullInvariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (ok : FullInvariant full) : ValidFullOutcome (runClients params full inv cmd) := by
  intro result h
  unfold runClients at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    next response ran =>
      have sound := switchZoom_wellFormed (given params full) (clientSnapshot full params).state inv cmd
        (response.step inv) (response.reply.change.wellFormed ((clientSnapshot full params).wellFormed ok.1.server))
      have gp := (clientSnapshot full params).groupsPreserved.trans response.reply.change.groupsPreserved
      have zoomSess := switchZoom_sessions (given params full) (clientSnapshot full params).state inv cmd
        (response.step inv)
      have gOk : Groups.GroupsOK (switchZoom (given params full) (clientSnapshot full params).state inv cmd
          (response.step inv)).1 :=
        Groups.groupsOK_of_sessions zoomSess (groupsOK_of_groupsPreserved gp ok.2.1)
      have gSync : Groups.Synchronized (switchZoom (given params full) (clientSnapshot full params).state inv cmd
          (response.step inv)).1 :=
        Groups.synchronized_of_sessions zoomSess (synchronized_of_groupsPreserved gp ok.2.2)
      cases hStatus : (response.step inv).status <;> simp only [hStatus] at h
      · cases h
        dsimp only
        split
        · exact ok
        · exact ⟨⟨sound, reconcileEnvironment_matches _ _ _, ok.1.buffers, trivial⟩, gOk, gSync⟩
      · cases h
        dsimp only
        split
        · exact ok
        · exact ⟨⟨sound, reconcileEnvironment_matches _ _ _, ok.1.buffers, trivial⟩, gOk, gSync⟩
      · cases h

theorem jsonLayout_sessions {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (ran : jsonLayout params full inv cmd = some step) :
    step.state.sessions = full.state.sessions := by
  unfold jsonLayout at ran
  split at ran
  · contradiction
  · cases hHead : (Sessions.positionals cmd).head? with
    | none => simp [hHead, bind, Option.bind] at ran
    | some raw =>
      simp only [hHead, bind, Option.bind] at ran
      split at ran
      · contradiction
      · injection ran with ran
        rw [← ran]
        simp only [Panes.withWindow, Panes.withTarget]
        split
        · split
          · unfold jsonLayoutWindow
            split
            · split <;> rfl
            · rfl
            · split <;> rfl
          · rfl
        · unfold Panes.failedTarget
          split <;> rfl
        · rfl

theorem runJson_wellFormed {full : Full} (wf : WellFormed full) (step : Step) :
    ValidOutcome (runJson full step) := by
  intro result h
  cases status : step.status with
  | outside reason => simp only [runJson, status] at h; cases h
  | ok | error =>
    simp only [runJson, status] at h
    split at h
    · rename_i sound
      cases h
      exact ⟨@of_decide_eq_true _ (Sessions.decideState step.state) sound,
        reconcileEnvironment_matches _ _ _, wf.buffers, trivial⟩
    · cases h

theorem dispositionGroups_of_invariants (before : State) {after : State}
    (groups : Groups.GroupsOK after) (sync : Groups.Synchronized after) :
    DispositionGroups before after :=
  fun a ha b hb named same => Or.inl
    ⟨fun distinct => groups a ha b hb distinct named same, sync a ha b hb named same⟩

theorem dispositionGroups_preserves {before after : State} (checked : DispositionGroups before after) :
    (Groups.GroupsOK before → Groups.GroupsOK after) ∧
      (Groups.Synchronized before → Groups.Synchronized after) := by
  have prior {old entry : Session} (shape : dispositionGroupEntry old = dispositionGroupEntry entry) :
      old.id = entry.id ∧ old.group = entry.group ∧ old.groupPosition = entry.groupPosition := by
    simp only [dispositionGroupEntry, Prod.mk.injEq] at shape
    exact ⟨shape.1, shape.2.1, shape.2.2.1⟩
  constructor
  · intro groups a ha b hb distinct named same
    rcases checked a ha b hb named same with good | ⟨a', ha', b', hb', oldA, oldB, _⟩
    · exact good.1 distinct
    · obtain ⟨ai, ag, ap⟩ := prior oldA
      obtain ⟨bi, bg, bp⟩ := prior oldB
      simpa only [ap, bp] using
        groups a' ha' b' hb' (by simpa [ai, bi]) (by simpa [ag]) (by simpa [ag, bg])
  · intro sync a ha b hb named same
    rcases checked a ha b hb named same with good | ⟨a', ha', b', hb', oldA, oldB, links⟩
    · exact good.2
    · have beforeLinks := sync a' ha' b' hb' (by simpa [(prior oldA).2.1])
        (by simpa [(prior oldA).2.1, (prior oldB).2.1])
      obtain ⟨al, bl⟩ := links.resolve_left (fun different => different beforeLinks)
      exact al.trans (beforeLinks.trans bl.symm)

theorem publishDisposition_checked_invariants {full : Full} {raw : Step} {result : Result}
    (ran : publishDisposition full raw = .step result) :
    Server.WellFormed result.full.state ∧
      (Groups.GroupsOK full.state → Groups.GroupsOK result.full.state) ∧
      (Groups.Synchronized full.state → Groups.Synchronized result.full.state) ∧
      Clients.ClientsWF result.full.state := by
  cases status : raw.status <;> simp only [publishDisposition, status, ite_true] at ran
  case outside => cases ran
  all_goals
    split at ran
    · rename_i sound
      cases ran
      have saved := @of_decide_eq_true _ (decideDispositionPublication full.state raw.state) (by simpa using sound)
      have frame := Clients.finishDisposition_frame raw.state (pin := none)
      have groups := dispositionGroups_preserves saved.2
      exact ⟨Clients.finishDisposition_wellFormed saved.1,
        fun before => Groups.dispositionFrame_groups frame (groups.1 before),
        fun before => Groups.dispositionFrame_sync frame (groups.2 before), Clients.finishDisposition_clientsWF raw.state⟩
    · cases ran

theorem publishDisposition_wellFormed {full : Full} (wf : WellFormed full) (step : Step) :
    ValidOutcome (publishDisposition full step) := by
  intro result ran
  have sound := (publishDisposition_checked_invariants ran).1
  cases status : step.status <;> simp only [publishDisposition, status, ite_true] at ran
  case outside => cases ran
  all_goals
    split at ran
    · cases ran
      exact ⟨sound, reconcileEnvironment_matches _ _ _, wf.buffers, trivial⟩
    · cases ran

theorem runMaintenance_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed full) : ValidOutcome (runMaintenance params full inv cmd) := by
  intro result ran
  let step := Maintenance.run (givenForCommand params full inv cmd) full.state inv cmd
  have sound := (Maintenance.run_effect (givenForCommand params full inv cmd) full.state inv cmd).wellFormed wf.server
  change publishFamily params full inv cmd step = .step result at ran
  cases status : step.status <;> simp only [publishFamily, status] at ran <;> cases ran
  all_goals exact ⟨sound, familyEnvironment_matches _ _ _ _ _, wf.buffers, trivial⟩

theorem executeCommand_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed full) :
    ValidOutcome (executeCommand params full inv cmd) := by
  cases row : coverageFor (Sessions.entryName cmd) with
  | none => simp only [executeCommand, row]; intro result h; cases h
  | some cover =>
    cases cover with
    | outside reason => simp only [executeCommand, row]; intro result h; cases h
    | modelled | partly _ =>
      simp only [executeCommand, row]
      split
      · exact runMaintenance_wellFormed wf
      split
      · intro result ran
        rw [runDisplayMessage_frame ran]
        exact wf
      split
      · exact runOptions_wellFormed wf
      · split
        · exact runEnvironment_wellFormed wf
        · split
          · exact runBuffer_wellFormed wf
          · split
            · exact runClients_wellFormed wf
            · split
              · exact runKeys_wellFormed wf
              · split
                · exact publishDisposition_wellFormed wf _
                · split
                  · exact runJson_wellFormed wf _
                  · exact runFamily_wellFormed wf

theorem execute_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed full) : ValidOutcome (execute params full inv cmd) := by
  intro result ran
  obtain ⟨raw, ran, settled⟩ := execute_step ran
  have valid := executeCommand_wellFormed wf raw ran
  rcases settled with rfl | rfl
  · exact valid
  · exact ⟨settleState_wellFormed valid.server, fun id => by simpa using valid.environment id,
      valid.buffers, valid.keys⟩

theorem settle_valid {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd} {out : Outcome}
    (valid : ValidOutcome out) : ValidOutcome (settle params full inv cmd out) := by
  intro result ran
  cases out with
  | step raw =>
    simp only [settle, Outcome.step.injEq] at ran
    subst ran
    have v := valid raw rfl
    exact ⟨settleState_wellFormed v.server, fun id => by simpa using v.environment id, v.buffers, v.keys⟩
  | outside _ | rejected _ => simp [settle] at ran

theorem settle_validFull {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd} {out : Outcome}
    (valid : ValidFullOutcome out) : ValidFullOutcome (settle params full inv cmd out) := by
  intro result ran
  cases out with
  | step raw =>
    simp only [settle, Outcome.step.injEq] at ran
    subst ran
    obtain ⟨v, groups, sync⟩ := valid raw rfl
    refine ⟨⟨settleState_wellFormed v.server, fun id => by simpa using v.environment id, v.buffers, v.keys⟩, ?_, ?_⟩
    · unfold Groups.GroupsOK at groups ⊢
      simpa only [settleState_sessions] using groups
    · unfold Groups.Synchronized at sync ⊢
      simpa only [settleState_sessions] using sync
  | outside _ | rejected _ => simp [settle] at ran

theorem execute_of_command {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {valid : Outcome → Prop} (keep : ∀ out, valid out → valid (settle params full inv cmd out))
    (h : executeCommand params full inv cmd = executeCommand params full inv cmd false ∧
      valid (executeCommand params full inv cmd false)) :
    execute params full inv cmd = execute params full inv cmd false ∧
      valid (execute params full inv cmd false) := by
  refine ⟨?_, ?_⟩
  · unfold execute
    rw [h.1]
  · unfold execute
    cases settles cmd
    · simpa only [Bool.false_eq_true, ite_false] using h.2
    · simpa only [ite_true] using keep _ h.2

theorem dispatchCandidate_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} (wf : WellFormed full) :
    ValidOutcome (dispatchCandidate params full inv argv) := by
  unfold dispatchCandidate
  split
  · exact preserves_valid wf (preserves_diagnose _ _)
  · exact execute_wellFormed wf

theorem executeCommand_valid_server {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (wf : Server.WellFormed full.state)
    (ran : executeCommand params full inv cmd = .step result) : Server.WellFormed result.full.state := by
  have diagnostic (error : Diagnostic) (h : diagnose full error = .step result) :
      Server.WellFormed result.full.state := by
    rw [preserves_diagnose full error result h]
    exact wf
  have options (h : runOptions params full inv cmd = .step result) :
      Server.WellFormed result.full.state := by
    unfold runOptions at h
    split at h
    · exact diagnostic _ h
    · rename_i t out pushed styles _
      let afterOpts := { full.state with
        options := replaceOptions full.state.options out.world, scrollbarStyles := styles }
      let next := if isOptionShow (Sessions.entryName cmd) then full else
        let restored := (restoreManualWindows params full.state afterOpts).state
        let state := OptionEffects.applyState (given params { full with state := restored }) restored pushed
        { full with state, keys := OptionEffects.applyKeyStore state pushed inv.client full.keys }
      have hNext : Server.WellFormed next.state := by
        dsimp only [next]
        split
        · exact wf
        · exact OptionEffects.applyState_wellFormed _ _ _
            ((restoreManualWindows _ _ _).wellFormed (options_wellFormed wf _ _))
      dsimp only at h
      split at h
      · simp only [List.any_nil, Bool.false_eq_true, ite_false, complete] at h
        cases h
        exact hNext
      · split at h
        · cases h
        · simp only [complete] at h
          cases h
          exact hNext
  have clients (h : runClients params full inv cmd = .step result) :
      Server.WellFormed result.full.state := by
    unfold runClients at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i response _
        have sound := switchZoom_wellFormed (given params full) (clientSnapshot full params).state inv cmd
          (response.step inv) (response.reply.change.wellFormed ((clientSnapshot full params).wellFormed wf))
        split at h <;> cases h <;> dsimp only <;> split <;> first | exact wf | exact sound
  have keys (h : runKeys params full inv cmd = .step result) :
      Server.WellFormed result.full.state := by
    have frame (reply : Keys.Reply) : Server.WellFormed (finishKeys params full cmd reply).state := by
      unfold finishKeys
      dsimp only
      repeat first | exact wf | apply Clients.Change.wellFormed; exact wf | split
    unfold runKeys at h
    split at h
    · exact diagnostic _ h
    · split at h
      · cases h
      next reply _ =>
        split at h
        · cases h
        · cases h
          exact frame reply
        · split at h
          · cases h
          · split at h
            · split at h
              · exact diagnostic _ h
              · cases h
                exact frame reply
            · cases h
              exact frame reply
  have json (step : Step) (h : runJson full step = .step result) :
      Server.WellFormed result.full.state := by
    cases status : step.status <;> simp only [runJson, status] at h
    case outside => cases h
    all_goals
      split at h
      · rename_i good
        cases h
        exact @of_decide_eq_true _ (Sessions.decideState step.state) good
      · cases h
  have family (h : runFamily params full inv cmd = .step result) :
      Server.WellFormed result.full.state := by
    simp only [runFamily, ite_true] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
      · split at h
        · split at h <;> cases h <;> exact wf
        · unfold checkFamily at h
          split at h
          · cases h
          all_goals
            split at h
            · rename_i good
              cases h
              exact @of_decide_eq_true _ (Sessions.decideState _) good
            · cases h
  unfold executeCommand at ran
  dsimp only at ran
  split at ran
  · cases ran
  · cases ran
  all_goals
    split at ran
    · have sound := (Maintenance.run_effect (givenForCommand params full inv cmd) full.state inv cmd).wellFormed wf
      unfold runMaintenance publishFamily at ran
      split at ran <;> cases ran <;> exact sound
    split at ran
    · rw [runDisplayMessage_frame ran]
      exact wf
    split at ran
    · exact options ran
    · split at ran
      · unfold runEnvironment at ran
        split at ran
        · exact diagnostic _ ran
        · cases ran
          dsimp only [complete]
          split <;> exact wf
      · split at ran
        · unfold runBuffer at ran
          split at ran
          · exact diagnostic _ ran
          · split at ran
            · cases ran
            · split at ran
              · cases ran
              · unfold complete at ran
                cases ran
                dsimp only
                split <;> exact wf
        · split at ran
          · exact clients ran
          · split at ran
            · exact keys ran
            · split at ran
              · exact (publishDisposition_checked_invariants ran).1
              · split at ran
                · exact json _ ran
                · exact family ran

theorem execute_valid_server {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (wf : Server.WellFormed full.state)
    (ran : execute params full inv cmd = .step result) : Server.WellFormed result.full.state := by
  obtain ⟨raw, hraw, settled⟩ := execute_step ran
  rcases settled with rfl | rfl
  · exact executeCommand_valid_server wf hraw
  · exact settleState_wellFormed (executeCommand_valid_server wf hraw)

theorem validate_step {result : Result} (wf : Server.WellFormed result.full.state) :
    validate (.step result) = .step result := by
  simp only [validate, @decide_eq_true _ (Sessions.decideState result.full.state) wf, ite_true]

theorem validate_eq_self {out : Outcome}
    (valid : ∀ result, out = .step result → Server.WellFormed result.full.state) :
    validate out = out := by
  cases out with
  | outside reason => rfl
  | rejected check => rfl
  | step result => exact validate_step (valid result rfl)

theorem dispatch_eq_candidate {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} (wf : WellFormed full) :
    dispatch params full inv argv = dispatchCandidate params full inv argv :=
  validate_eq_self fun result ran => (dispatchCandidate_wellFormed wf result ran).server

theorem dispatchParsed_eq_execute {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : WellFormed full) :
    dispatchParsed params full inv cmd = execute params full inv cmd :=
  validate_eq_self fun result ran => (execute_wellFormed wf result ran).server

theorem dispatch_wellFormed_by_check {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    (wf : WellFormed full) : ValidOutcome (dispatch params full inv argv) := by
  rw [dispatch_eq_candidate wf]
  exact dispatchCandidate_wellFormed wf

theorem dispatch_steps_have_valid_server {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {result : Result} (step : dispatch params full inv argv = .step result) :
    Server.WellFormed result.full.state := by
  unfold dispatch validate at step
  split at step
  · contradiction
  · contradiction
  · split at step
    next ok =>
      cases step
      exact @of_decide_eq_true _ (Sessions.decideState result.full.state) ok
    next => contradiction

theorem preserves_validate {full : Full} {out : Outcome} (preserves : Preserves full out) :
    Preserves full (validate out) := by
  intro result h
  cases out with
  | outside _ | rejected _ => cases h
  | step output =>
    change (if @decide (Server.WellFormed output.full.state) (Sessions.decideState output.full.state)
      then Outcome.step output else Outcome.rejected .publication) = Outcome.step result at h
    split at h
    · cases h
      exact preserves result rfl
    · contradiction

theorem dispatch_parse_error_readonly {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {error : Diagnostic} (failed : prepare full argv = .error error) :
    Preserves full (dispatch params full inv argv) := by
  simpa only [dispatch, dispatchCandidate, failed] using preserves_validate (preserves_diagnose full error)

theorem dispatch_outside {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} {reason : OutsideReason}
    (parsed : prepare full argv = .ok cmd)
    (row : coverageFor (Sessions.entryName cmd) = some (.outside reason)) :
    dispatch params full inv argv = beyond reason.text := by
  have out : executeCommand params full inv cmd true false = beyond reason.text := by
    simp only [executeCommand, row]
  have ran := execute_outside_iff.mpr out
  simp only [dispatch, dispatchCandidate, parsed]
  rw [ran]
  rfl

theorem dispatch_outside_lookup {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {name : Bytes} {args : List Parse.RawArg} {index : Nat} {entry : Parse.Entry}
    {reason : OutsideReason}
    (single : Parse.splitArguments 0 argv = [(0, .text name :: args)])
    (noAlias : Parse.Build.aliasFor (parserContext full) name = none)
    (lookup : Parse.lookup Parse.table name = .ok index) (indexed : Parse.table[index]? = some entry)
    (row : coverageFor entry.name = some (.outside reason)) :
    dispatch params full inv argv = beyond reason.text := by
  simp [dispatch, dispatchCandidate, prepare, single, noAlias, lookup, indexed, row,
    Bind.bind, Except.bind, Pure.pure, Except.pure, diagnose, unsupported, beyond] <;> rfl

theorem dispatch_unknown {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {name : Bytes} {args : List Parse.RawArg}
    (wf : Server.WellFormed full.state)
    (single : Parse.splitArguments 0 argv = [(0, .text name :: args)])
    (noAlias : Parse.Build.aliasFor (parserContext full) name = none)
    (unknown : Parse.Lookup.scan name Parse.table.toList.zipIdx = .none) :
    dispatch params full inv argv = fail full (bytes "unknown command: " ++ name) := by
  have prepared : prepare full argv = .error (.error (some (bytes "unknown command: " ++ name))) := by
    simp [prepare, single, noAlias, Parse.lookup, unknown, Bind.bind, Except.bind,
      Pure.pure, Except.pure] <;> rfl
  rw [dispatch, dispatchCandidate, prepared]
  exact validate_step wf

theorem validate_server {out : Outcome} {result : Result} (ran : validate out = .step result) :
    Server.WellFormed result.full.state := by
  cases out with
  | outside _ | rejected _ => cases ran
  | step raw =>
    change (if @decide (Server.WellFormed raw.full.state) (Sessions.decideState raw.full.state)
      then Outcome.step raw else Outcome.rejected .publication) = Outcome.step result at ran
    split at ran
    next yes =>
      cases ran
      exact @of_decide_eq_true _ (Sessions.decideState result.full.state) yes
    next => cases ran

theorem validate_valid {out : Outcome} (valid : ValidOutcome out) : ValidOutcome (validate out) := by
  intro result ran
  cases out with
  | outside _ | rejected _ => cases ran
  | step raw =>
    change (if @decide (Server.WellFormed raw.full.state) (Sessions.decideState raw.full.state)
      then Outcome.step raw else Outcome.rejected .publication) = Outcome.step result at ran
    split at ran
    · exact valid _ ran
    · cases ran

theorem queuedCommand_wellFormed {params : Params} {st : State}
    {data : Queue.QueueData} {keys : Keys.Store} {prep : Queue.Prepared} {inv : Invocation} {inputs : QueueInputs}
    (wf : Server.WellFormed st)
    (buffers : data.buffers.namesDistinct ∧ data.buffers.liveOrdersDistinct) :
    ValidOutcome (queuedCommand params st data prep inv inputs keys) := by
  have full : WellFormed (queueFull st data keys) := ⟨wf, reconcileEnvironment_matches _ _ _, buffers, trivial⟩
  intro result ran
  unfold queuedCommand queuedCommandWith at ran
  dsimp only at ran
  split at ran
  · exact validate_valid (execute_wellFormed full) result ran
  · exact dispatch_wellFormed_by_check full result ran

theorem queuedCommand_candidate_wellFormed {params : Params} {st : State}
    {data : Queue.QueueData} {keys : Keys.Store} {prep : Queue.Prepared} {inv : Invocation}
    {inputs : QueueInputs} (wf : Server.WellFormed st) (buffers : Queue.BufferOK data) :
    ValidOutcome (queuedCommandWith id params st data prep inv inputs keys) := by
  have full : WellFormed (queueFull st data keys) :=
    ⟨wf, reconcileEnvironment_matches _ _ _, buffers, trivial⟩
  unfold queuedCommandWith
  dsimp only
  split
  · exact execute_wellFormed full
  · exact dispatchCandidate_wellFormed full

theorem queuedCommandWith_preserves_server {params : Params} {st : State}
    {data : Queue.QueueData} {keys : Keys.Store} {prep : Queue.Prepared} {inv : Invocation}
    {result : Result} {inputs : QueueInputs} (wf : Server.WellFormed st)
    (ran : queuedCommandWith id params st data prep inv inputs keys = .step result) :
    Server.WellFormed result.full.state := by
  unfold queuedCommandWith at ran
  dsimp only at ran
  split at ran
  · exact execute_valid_server wf ran
  · unfold dispatchCandidate at ran
    split at ran
    · rw [preserves_diagnose _ _ _ ran]
      exact wf
    · exact execute_valid_server wf ran

theorem queuedCommand_eq_validate_candidate {params : Params} {st : State}
    {data : Queue.QueueData} {keys : Keys.Store} {prep : Queue.Prepared} {inv : Invocation}
    {inputs : QueueInputs} :
    queuedCommand params st data prep inv inputs keys =
      validate (queuedCommandWith id params st data prep inv inputs keys) := by
  unfold queuedCommand queuedCommandWith
  dsimp only
  split <;> rfl

theorem queuedCommand_eq_without_validate {params : Params} {st : State}
    {data : Queue.QueueData} {keys : Keys.Store} {prep : Queue.Prepared} {inv : Invocation}
    {inputs : QueueInputs} (wf : Server.WellFormed st) :
    queuedCommand params st data prep inv inputs keys =
      queuedCommandWith id params st data prep inv inputs keys := by
  rw [queuedCommand_eq_validate_candidate]
  exact validate_eq_self fun _ ran => queuedCommandWith_preserves_server wf ran

theorem queuedCommand_candidate_of_step {params : Params} {st : State}
    {data : Queue.QueueData} {keys : Keys.Store} {prep : Queue.Prepared} {inv : Invocation}
    {result : Result} {inputs : QueueInputs}
    (ran : queuedCommand params st data prep inv inputs keys = .step result) :
    queuedCommandWith id params st data prep inv inputs keys = .step result := by
  rw [queuedCommand_eq_validate_candidate] at ran
  cases outcome : queuedCommandWith id params st data prep inv inputs keys with
  | outside _ | rejected _ => simp only [outcome, validate] at ran; cases ran
  | step raw =>
    simp only [outcome, validate] at ran
    split at ran
    · exact ran
    · cases ran

theorem queuedCommand_preserves {params : Params} {st : State}
    {data : Queue.QueueData} {keys : Keys.Store} {prep : Queue.Prepared} {inv : Invocation} {result : Result} {inputs : QueueInputs}
    (ran : queuedCommand params st data prep inv inputs keys = .step result) :
    Server.WellFormed result.full.state := by
  unfold queuedCommand queuedCommandWith at ran
  dsimp only at ran
  split at ran
  · exact validate_server ran
  · exact dispatch_steps_have_valid_server ran

theorem modifyTree_ids (w : Options.World) (node : Options.Node) (f : Options.Tree → Options.Tree) :
    (Options.modifyTree w node f).sessions.map Prod.fst = w.sessions.map Prod.fst ∧
    (Options.modifyTree w node f).windows.map Prod.fst = w.windows.map Prod.fst ∧
    (Options.modifyTree w node f).panes.map (fun p => (p.id, p.window)) =
      w.panes.map (fun p => (p.id, p.window)) := by
  cases node with
  | server | globalSession | globalWindow => exact ⟨rfl, rfl, rfl⟩
  | session id =>
    refine ⟨?_, rfl, rfl⟩
    simp only [Options.modifyTree, List.map_map, Function.comp_def]
    congr 1; funext pair; split <;> rfl
  | window id =>
    refine ⟨rfl, ?_, rfl⟩
    simp only [Options.modifyTree, List.map_map, Function.comp_def]
    congr 1; funext pair; split <;> rfl
  | pane id =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [Options.modifyTree, List.map_map, Function.comp_def]
    congr 1; funext pane; split <;> rfl

theorem options_replace_ids (w : Options.World) (node : Options.Node) (entry : Options.Entry) :
    (Options.options_replace w node entry).sessions.map Prod.fst = w.sessions.map Prod.fst ∧
    (Options.options_replace w node entry).windows.map Prod.fst = w.windows.map Prod.fst ∧
    (Options.options_replace w node entry).panes.map (fun pane => (pane.id, pane.window)) =
      w.panes.map (fun pane => (pane.id, pane.window)) := by
  unfold Options.options_replace
  exact modifyTree_ids w node _

theorem options_replace_wellFormed {st : State} (wf : Server.WellFormed st)
    (node : Options.Node) (entry : Options.Entry) :
    Server.WellFormed { st with options := Options.options_replace st.options node entry } := by
  have ids := options_replace_ids st.options node entry
  refine registry_with_options wf.toRegistryWF wf.toReferencesMatch ⟨?_, ?_, ?_⟩
  · rw [ids.1]; exact wf.optionsMatch.sessions
  · rw [ids.2.1]; exact wf.optionsMatch.windows
  · rw [ids.2.2]; exact wf.optionsMatch.panes

theorem hookErrorStep_state (st : State) (message : Bytes) :
    (Queue.hookErrorStep st message).state = st := by
  unfold Queue.hookErrorStep
  split <;> rfl

theorem monitorStep_structSame (p : Queue.Params) {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {step : Step} {next : Queue.QueueData}
    (ran : Queue.monitorStep p st data prep = some (step, next)) :
    Queue.StructSame data next := by
  unfold Queue.monitorStep at ran
  dsimp only at ran
  split at ran
  · cases ran
  · simp only [Option.some.injEq] at ran
    split at ran
    · rename_i res hRes
      cases hReq : Queue.monitorRequest prep with
      | error e => simp [hReq, Bind.bind, Except.bind] at hRes
      | ok pair =>
        obtain ⟨owner, spec⟩ := pair
        simp only [hReq, Bind.bind, Except.bind] at hRes
        split at hRes
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRes
          cases hRes.trans ran
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        · split at hRes
          · cases hVal : (prep.command.args.head?.map Queue.valueText).mapM (Queue.expand p st data prep) with
            | error e => simp [hVal] at hRes
            | ok v =>
              simp only [hVal, Pure.pure, Except.pure, Except.ok.injEq] at hRes
              cases hRes.trans ran
              exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRes
            cases hRes.trans ran
            exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · cases ran
      exact Queue.StructSame.refl data

theorem monitorStep_preserves (p : Queue.Params) {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {step : Step} {next : Queue.QueueData}
    (wf : Server.WellFormed st)
    (ran : Queue.monitorStep p st data prep = some (step, next)) :
    Server.WellFormed step.state ∧ Queue.StructSame data next := by
  refine ⟨?_, monitorStep_structSame p ran⟩
  unfold Queue.monitorStep at ran
  dsimp only at ran
  split at ran
  · cases ran
  · simp only [Option.some.injEq] at ran
    split at ran
    · rename_i res hRes
      cases hReq : Queue.monitorRequest prep with
      | error e => simp [hReq, Bind.bind, Except.bind] at hRes
      | ok pair =>
        obtain ⟨owner, spec⟩ := pair
        simp only [hReq, Bind.bind, Except.bind] at hRes
        split at hRes
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRes
          cases hRes.trans ran
          exact wf
        · split at hRes
          · cases hVal : (prep.command.args.head?.map Queue.valueText).mapM (Queue.expand p st data prep) with
            | error e => simp [hVal] at hRes
            | ok v =>
              simp only [hVal, Pure.pure, Except.pure, Except.ok.injEq] at hRes
              cases hRes.trans ran
              exact options_replace_wellFormed wf owner _
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRes
            cases hRes.trans ran
            exact options_replace_wellFormed wf owner _
    · cases ran
      rw [hookErrorStep_state]; exact wf

theorem hookShowStep_preserves (p : Queue.Params) {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {step : Step} {next : Queue.QueueData}
    (ran : Queue.hookShowStep p st data prep = some (step, next)) :
    step.state = st ∧ next = data := by
  unfold Queue.hookShowStep at ran
  dsimp only at ran
  split at ran
  · cases ran
  · cases hF : prep.command.flag 'F' with
    | some template =>
      simp only [hF, Bind.bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      cases Queue.formattedHooks p st data prep template with
      | ok _ => exact ⟨rfl, rfl⟩
      | error _ => exact ⟨hookErrorStep_state st _, rfl⟩
    | none =>
      simp only [hF] at ran
      split at ran
      · cases ran
      · simp only [Bind.bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        cases Queue.quietHookResult (prep.command.has 'q') _ with
        | ok _ => exact ⟨rfl, rfl⟩
        | error _ => exact ⟨hookErrorStep_state st _, rfl⟩

theorem nextAlert_mem {s : Session} {previous : Bool} {idx : Nat}
    (found : Alerts.nextAlert s previous = some idx) :
    ∃ l ∈ s.links, l.index = idx := by
  unfold Alerts.nextAlert at found
  dsimp only at found
  cases h : ((if previous then s.links.reverse else s.links).filter
      (fun link => Alerts.mask s link.index != 0)).find?
      (fun link => if previous then link.index < s.current else s.current < link.index) with
  | some l =>
    simp only [h, Option.or, Option.map_some, Option.filter] at found
    by_cases hne : (l.index != s.current) = true
    · simp only [hne, ite_true, Option.some.injEq] at found
      subst found
      have hm := (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1
      by_cases hp : previous = true
      · simp only [hp, ite_true, List.mem_reverse] at hm
        exact ⟨l, hm, rfl⟩
      · simp only [hp, Bool.false_eq_true, ite_false] at hm
        exact ⟨l, hm, rfl⟩
    · simp [hne] at found
  | none =>
    simp only [h, Option.or] at found
    cases h2 : ((if previous then s.links.reverse else s.links).filter
        (fun link => Alerts.mask s link.index != 0)).head? with
    | none => simp [h2] at found
    | some l =>
      simp only [h2, Option.map_some, Option.filter] at found
      by_cases hne : (l.index != s.current) = true
      · simp only [hne, ite_true, Option.some.injEq] at found
        subst found
        obtain ⟨_, hCons⟩ := List.head?_eq_some_iff.mp h2
        have hMem : l ∈ (if previous then s.links.reverse else s.links).filter
            (fun link => Alerts.mask s link.index != 0) := by
          rw [hCons]; exact List.mem_cons_self ..
        have hm := (List.mem_filter.mp hMem).1
        by_cases hp : previous = true
        · simp only [hp, ite_true, List.mem_reverse] at hm
          exact ⟨l, hm, rfl⟩
        · simp only [hp, Bool.false_eq_true, ite_false] at hm
          exact ⟨l, hm, rfl⟩
      · simp [hne] at found

theorem alertNavigation_wellFormed (g : Given) {st : State} {s : Session}
    (wf : Server.WellFormed st) (mem : s ∈ st.sessions) (previous : Bool) :
    Server.WellFormed (Alerts.navigation g st s previous).state := by
  unfold Alerts.navigation
  cases h : Alerts.nextAlert s previous with
  | none => exact wf
  | some idx =>
    exact (Sessions.recalculateSizes_effect g _
      (Sessions.select_wellFormed wf mem (nextAlert_mem h))).2

theorem alertCommand_preserves (p : Queue.Params) {st : State} {prep : Queue.Prepared} {step : Step}
    (wf : Server.WellFormed st) (ran : Queue.alertCommand p st prep = some step) :
    Server.WellFormed step.state := by
  unfold Queue.alertCommand at ran
  dsimp only at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases hs : prep.target.session with
      | none => simp [hs] at ran
      | some sid =>
        cases hf : sessionById st sid with
        | none => simp [hs, hf] at ran
        | some s =>
          simp only [hs, hf, Bind.bind, Option.bind, Option.some.injEq] at ran
          rw [← ran]
          exact alertNavigation_wellFormed p.given wf (List.mem_of_find?_eq_some hf) _

theorem resolve_error_state (g : Given) (st : State) (inv : Invocation) (text : Option Bytes)
    (kind : Find.FindType) (flags : Find.Flags) {err : Step}
    (h : Sessions.resolve g st inv text kind flags = .error err) : err.state = st := by
  unfold Sessions.resolve at h
  cases hr : resolveTarget g st (Sessions.withLiveTarget st inv) text kind flags with
  | found _ => simp [hr] at h
  | failed _ _ _ =>
    simp only [hr] at h
    split at h
    · cases h
    · cases h; rfl
  | fatal => simp only [hr] at h; cases h; rfl

theorem alertNavigateStep_preserves (base : Queue.Params) {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {inv : Invocation} {step : Step}
    (wf : Server.WellFormed st) (ran : alertNavigateStep base st data prep inv = some step) :
    Server.WellFormed step.state := by
  unfold alertNavigateStep at ran
  dsimp only at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases hr : Sessions.resolve base.given st inv (prep.command.flag 't')
        (if prep.command.name == bytes "select-window" then .window else .session) with
      | error errStep =>
        simp only [hr, Option.some.injEq] at ran
        subst step
        exact (resolve_error_state _ _ _ _ _ _ hr).symm ▸ wf
      | ok target =>
        simp only [hr] at ran
        cases hs : target.session with
        | none =>
          simp only [hs, Option.some.injEq] at ran
          subst step; exact wf
        | some sid =>
          simp only [hs] at ran
          exact alertCommand_preserves base wf ran

theorem reconcileMasks_shape (before after : State) (byIndex reindexed : Bool) :
    Alerts.shape (Alerts.reconcileMasks before after byIndex reindexed) = Alerts.shape after := by
  apply Alerts.shape_map
  intro s
  cases sessionById before s.id with
  | none => rfl
  | some old =>
    dsimp only
    split <;> rfl

theorem clearWindow_shape (st : State) (window : Nat) :
    Alerts.shape (Alerts.clearWindow st window) = Alerts.shape st := by
  apply Alerts.shape_map
  intro s
  rfl

theorem selectWindow_shape (g : Given) (e : Alerts.Effect) (window : Nat) :
    Alerts.shape (Alerts.selectWindow g e window).state = Alerts.shape e.state := by
  unfold Alerts.selectWindow
  dsimp only
  exact (Alerts.noteActivity_shape _ _ _).trans (clearWindow_shape _ _)

theorem scheduleActivity_shape (g : Given) (e : Alerts.Effect) (window : Nat) :
    Alerts.shape (Alerts.scheduleActivity g e window).state = Alerts.shape e.state := by
  unfold Alerts.scheduleActivity
  dsimp only
  exact Alerts.noteActivity_shape _ _ _

theorem afterSelection_shape (g : Given) (before : State) (e : Alerts.Effect) :
    Alerts.shape (Alerts.afterSelection g before e).state = Alerts.shape e.state := by
  unfold Alerts.afterSelection
  dsimp only
  let base : Alerts.Effect := { e with timers := Alerts.refreshLinks e.state e.timers }
  let created := e.state.windows.filter (fun w => (windowById before w.id).isNone)
  let started := created.foldl (fun effect w => Alerts.scheduleActivity g effect w.id) base
  have h1 := Alerts.foldl_shape (Alerts.selectedWindows before e.state) started Alerts.Effect.state
    (Alerts.selectWindow g) (fun acc w => selectWindow_shape g acc w)
  have h2 := Alerts.foldl_shape created base Alerts.Effect.state
    (fun effect w => Alerts.scheduleActivity g effect w.id) (fun acc w => scheduleActivity_shape g acc w.id)
  exact h1.trans h2

theorem replaceSession_shape_of_wf {st : State} (wf : Server.WellFormed st)
    {s new : Session} (mem : s ∈ st.sessions) (sameId : new.id = s.id)
    (sameShape : Alerts.sessionShape new = Alerts.sessionShape s) :
    Alerts.shape (replaceSession st new) = Alerts.shape st := by
  unfold Alerts.shape replaceSession
  congr 1
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro row hRow
  by_cases h : row.id = new.id
  · have hEq : row.id = s.id := h.trans sameId
    have hRowEq : row = s := Sessions.registryId_inj Session.id wf.sessionIds hRow mem hEq
    subst hRowEq
    simp [sameId, sameShape]
  · have hb : (row.id == new.id) = false := beq_false_of_ne h
    simp [hb]

theorem clearSession_wellFormed {e : Alerts.Effect} (wf : Server.WellFormed e.state) (sid : Nat) :
    Server.WellFormed (Alerts.clearSession e sid).state := by
  unfold Alerts.clearSession
  cases h : sessionById e.state sid with
  | none => exact wf
  | some s =>
    dsimp only
    have hSh : Alerts.shape (replaceSession e.state { s with linkAlerts := [] }) = Alerts.shape e.state :=
      replaceSession_shape_of_wf wf (List.mem_of_find?_eq_some h) rfl rfl
    exact (Alerts.shape_wellFormed _).mp (hSh.symm ▸ (Alerts.shape_wellFormed e.state).mpr wf)

theorem attach_wellFormed (g : Given) {e : Alerts.Effect} (wf : Server.WellFormed e.state) (sid : Nat) :
    Server.WellFormed (Alerts.attach g e sid).state := by
  unfold Alerts.attach
  cases h : sessionById e.state sid with
  | none => exact wf
  | some s =>
    dsimp only
    let cleared : Alerts.Effect := { e with state := replaceSession e.state (Alerts.clearLink s s.current) }
    have h1 := Alerts.foldl_shape s.links cleared Alerts.Effect.state
      (fun acc link => Alerts.checkWindow g acc link.window)
      (fun acc link => Alerts.checkWindow_shape g acc link.window)
    have h2 : Alerts.shape cleared.state = Alerts.shape e.state :=
      replaceSession_shape_of_wf wf (List.mem_of_find?_eq_some h) rfl rfl
    exact (Alerts.shape_wellFormed _).mp ((h1.trans h2).symm ▸ (Alerts.shape_wellFormed e.state).mpr wf)

theorem commandAlertEffects_wellFormed (p : Queue.Params) (before : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (step : Step) (occurrences : List Events.Occurrence)
    (wf : Server.WellFormed step.state) :
    Server.WellFormed (Queue.commandAlertEffects p before data prep step occurrences).state := by
  unfold Queue.commandAlertEffects
  dsimp only
  split
  · exact wf
  · let swap := prep.command.name == bytes "swap-window"
    let reindexed := prep.command.name == bytes "move-window" && prep.command.has 'r' ||
      ([bytes "new-window", bytes "break-pane"].contains prep.command.name && (prep.command.has 'a' || prep.command.has 'b'))
    have wf1 : Server.WellFormed (Alerts.reconcileMasks before step.state swap reindexed) :=
      (Alerts.shape_wellFormed _).mp
        ((reconcileMasks_shape before step.state swap reindexed).symm ▸ (Alerts.shape_wellFormed step.state).mpr wf)
    let e1 : Alerts.Effect := ⟨Alerts.reconcileMasks before step.state swap reindexed, data.alerts, [], []⟩
    have wf2 : Server.WellFormed (Alerts.afterSelection p.given before e1).state :=
      (Alerts.shape_wellFormed _).mp
        ((afterSelection_shape p.given before e1).symm ▸ (Alerts.shape_wellFormed e1.state).mpr wf1)
    let e2 := Alerts.afterSelection p.given before e1
    have wf3 : Server.WellFormed (if prep.command.name == bytes "kill-session" && prep.command.has 'C' then
        prep.target.session.elim e2 (Alerts.clearSession e2) else e2).state := by
      split
      · cases prep.target.session with
        | none => exact wf2
        | some sid => exact clearSession_wellFormed wf2 sid
      · exact wf2
    let e3 := if prep.command.name == bytes "kill-session" && prep.command.has 'C' then
        prep.target.session.elim e2 (Alerts.clearSession e2) else e2
    have wf4 : Server.WellFormed (if [bytes "set-option", bytes "set-window-option"].contains prep.command.name &&
        prep.command.args.head?.any (fun arg => Queue.valueText arg == bytes "monitor-silence") then
        Alerts.resetAllTimers p.given e3 else e3).state := by
      split <;> exact wf3
    let e4 := if [bytes "set-option", bytes "set-window-option"].contains prep.command.name &&
        prep.command.args.head?.any (fun arg => Queue.valueText arg == bytes "monitor-silence") then
        Alerts.resetAllTimers p.given e3 else e3
    have hFold : ∀ (xs : List Events.Occurrence) (acc : Alerts.Effect),
        Server.WellFormed acc.state →
        Server.WellFormed (xs.foldl (fun effect row =>
          match row.2 with
          | .clientSessionChanged _ session _ => Alerts.attach p.given effect session
          | _ => effect) acc).state := by
      intro xs
      induction xs with
      | nil => intro acc h; exact h
      | cons row rest ih =>
        intro acc h
        apply ih
        dsimp only
        cases row.2 <;> first | exact h | exact attach_wellFormed p.given h _
    exact hFold occurrences e4 wf4

theorem stageCommandEvents_preserves (p : Queue.Params) (before : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (step : Step) (occurrences : List Events.Occurrence)
    (extra : List Hooks.Payload) (wf : Server.WellFormed step.state) :
    Server.WellFormed (Queue.stageCommandEvents p before data prep step occurrences extra).1.state :=
  commandAlertEffects_wellFormed p before data prep step occurrences wf

theorem stageCommandEvents_structSame (p : Queue.Params) (before : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (step : Step) (occurrences : List Events.Occurrence)
    (extra : List Hooks.Payload) :
    Queue.StructSame data (Queue.stageCommandEvents p before data prep step occurrences extra).2 := by
  unfold Queue.stageCommandEvents
  dsimp only
  let effect := Queue.commandAlertEffects p before data prep step occurrences
  let occs := Queue.eventsFromOccurrences p before occurrences
  let base : Queue.QueueData := { data with alerts := effect.timers, pendingHooks := some (effect.events ++ occs ++ extra) }
  have hBase : Queue.StructSame data base := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  exact hBase.trans (Queue.foldl_structSame effect.presentation Queue.presentAlert base Queue.presentAlert_structSame)

theorem reply_structSame (q : Queue.QueueData) (client : Option Nat) (line : Except (Option Bytes) Bytes) :
    Queue.StructSame q (Queue.reply q client line) := by
  unfold Queue.reply
  split
  · exact Queue.StructSame.refl q
  · cases client with
    | none => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    | some id =>
      dsimp only
      split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem removedPaneWaits_observes {data : Queue.QueueData} {before after : State} {pane id : Nat}
    (registered : (pane, id) ∈ data.paneWaits) (live : (paneById before pane).isSome = true) :
    (paneById after pane).isSome = true ∨
      { name := Queue.paneWaitName pane } ∈ removedPaneWaits data before after := by
  cases afterPane : paneById after pane with
  | some _ => exact Or.inl rfl
  | none =>
    right
    unfold removedPaneWaits
    apply List.mem_filterMap.mpr
    exact ⟨(pane, id), registered, by simp [live, afterPane]⟩

theorem finalizeDelegateResult_preserves (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    {st : State} {data : Queue.QueueData} {prep : Queue.Prepared} {inv : Invocation} {result : Result}
    (wf : Server.WellFormed st) (resWf : Server.WellFormed result.full.state) :
    Server.WellFormed (finalizeDelegateResult params inputs keys st data prep inv result).1.state := by
  unfold finalizeDelegateResult
  dsimp only
  split
  · exact wf
  · split
    · exact wf
    · split
      · exact wf
      · split
        · exact wf
        · apply stageCommandEvents_preserves
          unfold resizeCommand
          dsimp only [asStep]
          exact (Sizes.applyResizePlan _ _ _).1.wellFormed resWf

theorem finalizeDelegateResult_structSame (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    (st : State) (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation) (result : Result) :
    Queue.StructSame data (finalizeDelegateResult params inputs keys st data prep inv result).2 := by
  unfold finalizeDelegateResult
  dsimp only
  split
  · exact Queue.StructSame.refl data
  · split
    · exact Queue.StructSame.refl data
    · cases hOut : controlOutputs params st inv result with
      | none => exact Queue.StructSame.refl data
      | some triple =>
        obtain ⟨lines, errorLine, completion⟩ := triple
        dsimp only
        let emitted := if (cliBufferStdout data prep result lines).isSome && cliPrintAlreadyOpened data
          then completion ++ [bytes "Bad file descriptor: -"] else completion
        let data1 := if prep.client.isNone then
            emitted.foldl (fun q error => Queue.reply q none (.error (some error))) data else data
        have hRep : Queue.StructSame data data1 := by
          dsimp only [data1]
          split
          · exact Queue.foldl_structSame emitted (fun q error => Queue.reply q none (.error (some error))) data
              (fun q error => reply_structSame q none (.error (some error)))
          · exact Queue.StructSame.refl data
        split
        · exact Queue.StructSame.refl data
        · refine hRep.trans (Queue.StructSame.trans ?_ (stageCommandEvents_structSame _ _ _ _ _ _ _))
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem finishSpecialStep_preserves (params : Params) {st : State} {data : Queue.QueueData}
    {base : Queue.Params} {prep : Queue.Prepared} {inv : Invocation}
    {step : Step} {next : Queue.QueueData}
    (wf : Server.WellFormed st) (stepWf : Server.WellFormed step.state)
    (same : Queue.StructSame data next) :
    Server.WellFormed (finishSpecialStep params st data base prep inv step next).1.state ∧
    Queue.StructSame data (finishSpecialStep params st data base prep inv step next).2 := by
  unfold finishSpecialStep
  cases step.status with
  | outside _ => exact ⟨stepWf, Queue.StructSame.refl data⟩
  | ok | error =>
    dsimp only
    split
    · exact ⟨stageCommandEvents_preserves _ _ _ _ _ _ _ stepWf,
        same.trans (stageCommandEvents_structSame _ _ _ _ _ _ _)⟩
    · exact ⟨wf, Queue.StructSame.refl data⟩

theorem queueDelegate_preserves (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    {st : State} {data : Queue.QueueData} {prep : Queue.Prepared}
    {inv : Invocation} {step : Step} {next : Queue.QueueData}
    (wf : Server.WellFormed st)
    (ran : queueDelegate params inputs keys st data prep inv = some (step, next)) :
    Server.WellFormed step.state := by
  unfold queueDelegate queueDelegateWithCheck at ran
  dsimp only at ran
  cases hCmd : queuedCommandWith id params st data prep inv inputs keys with
  | rejected check =>
    simp only [hCmd, Option.some.injEq, Prod.mk.injEq] at ran
    rw [← ran.1]
    exact wf
  | outside reason =>
    simp only [hCmd] at ran
    cases hMon : Queue.monitorStep (delegateParams params inputs keys st data) st data prep with
    | some pair =>
      simp only [hMon, Option.some.injEq] at ran
      have hM := monitorStep_preserves _ wf hMon
      have hEq : step = (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv pair.1 pair.2).1 :=
        (congrArg Prod.fst ran).symm
      rw [hEq]
      exact (finishSpecialStep_preserves params wf hM.1 hM.2).1
    | none =>
      simp only [hMon] at ran
      cases hShow : Queue.hookShowStep (delegateParams params inputs keys st data) st data prep with
      | some pair =>
        simp only [hShow, Option.some.injEq] at ran
        have hS := hookShowStep_preserves _ hShow
        have hEq : step = (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv pair.1 pair.2).1 :=
          (congrArg Prod.fst ran).symm
        rw [hEq]
        exact (finishSpecialStep_preserves params wf (hS.1.symm ▸ wf) (hS.2.symm ▸ Queue.StructSame.refl data)).1
      | none =>
        simp only [hShow] at ran
        cases hNav : alertNavigateStep (delegateParams params inputs keys st data) st data prep inv with
        | none =>
          simp only [hNav, Option.some.injEq] at ran
          cases ran
          exact wf
        | some navStep =>
          simp only [hNav] at ran
          have navWf := alertNavigateStep_preserves _ wf hNav
          cases hSt : navStep.status with
          | outside _ =>
            simp only [hSt, Option.some.injEq] at ran
            cases ran
            exact navWf
          | ok | error =>
            simp only [hSt, Option.some.injEq] at ran
            let full := queueFull st data keys
            let navFull : Full :=
              { full with state := navStep.state, environment := reconcileEnvironment navStep.state full.environment }
            let navRes := familyResult navFull navStep
            have hEq : step = (finalizeDelegateResult params inputs keys st data prep inv navRes).1 :=
              (congrArg Prod.fst ran).symm
            rw [hEq]
            exact finalizeDelegateResult_preserves params inputs keys wf navWf
  | step result =>
    simp only [hCmd] at ran
    split at ran
    · cases ran
      exact wf
    · cases hShow : (if result.status == .ok then
          Queue.hookShowStep (delegateParams params inputs keys st data) st data prep else none) with
      | some pair =>
        simp only [hShow, Option.some.injEq] at ran
        split at hShow
        · have hS := hookShowStep_preserves _ hShow
          have hEq : step = (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv pair.1 pair.2).1 :=
            (congrArg Prod.fst ran).symm
          rw [hEq]
          exact (finishSpecialStep_preserves params wf (hS.1.symm ▸ wf) (hS.2.symm ▸ Queue.StructSame.refl data)).1
        · cases hShow
      | none =>
        simp only [hShow] at ran
        cases hNav : alertNavigateStep (delegateParams params inputs keys st data) st data prep inv with
        | some navStep =>
          simp only [hNav] at ran
          have navWf := alertNavigateStep_preserves _ wf hNav
          cases hSt : navStep.status with
          | outside _ =>
            simp only [hSt, Option.some.injEq] at ran
            cases ran
            exact navWf
          | ok | error =>
            simp only [hSt, Option.some.injEq] at ran
            let full := queueFull st data keys
            let navFull : Full :=
              { full with state := navStep.state, environment := reconcileEnvironment navStep.state full.environment }
            let navRes := familyResult navFull navStep
            have hEq : step = (finalizeDelegateResult params inputs keys st data prep inv navRes).1 :=
              (congrArg Prod.fst ran).symm
            rw [hEq]
            exact finalizeDelegateResult_preserves params inputs keys wf navWf
        | none =>
          simp only [hNav, Option.some.injEq] at ran
          have hEq : step = (finalizeDelegateResult params inputs keys st data prep inv result).1 :=
            (congrArg Prod.fst ran).symm
          rw [hEq]
          exact finalizeDelegateResult_preserves params inputs keys wf
            (queuedCommandWith_preserves_server wf hCmd)

theorem queueDelegate_safe (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    {st : State} {data : Queue.QueueData} {prep : Queue.Prepared}
    {inv : Invocation} {step : Step} {next : Queue.QueueData}
    (ran : queueDelegate params inputs keys st data prep inv = some (step, next)) :
    Queue.StructSame data next := by
  have finSafe : ∀ (s : Step) (d : Queue.QueueData),
      Queue.StructSame data d →
      Queue.StructSame data (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv s d).2 := by
    intro s d hd
    unfold finishSpecialStep
    cases s.status with
    | outside _ => exact Queue.StructSame.refl data
    | ok | error =>
      dsimp only
      split
      · exact hd.trans (stageCommandEvents_structSame _ _ _ _ _ _ _)
      · exact Queue.StructSame.refl data
  unfold queueDelegate queueDelegateWithCheck at ran
  dsimp only at ran
  cases hCmd : queuedCommandWith id params st data prep inv inputs keys with
  | rejected check =>
    simp only [hCmd, Option.some.injEq, Prod.mk.injEq] at ran
    rw [← ran.2]
    exact Queue.StructSame.refl data
  | outside reason =>
    simp only [hCmd] at ran
    cases hMon : Queue.monitorStep (delegateParams params inputs keys st data) st data prep with
    | some pair =>
      simp only [hMon, Option.some.injEq] at ran
      have hEq : next = (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv pair.1 pair.2).2 :=
        (congrArg Prod.snd ran).symm
      rw [hEq]
      exact finSafe pair.1 pair.2 (monitorStep_structSame _ hMon)
    | none =>
      simp only [hMon] at ran
      cases hShow : Queue.hookShowStep (delegateParams params inputs keys st data) st data prep with
      | some pair =>
        simp only [hShow, Option.some.injEq] at ran
        have hEq : next = (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv pair.1 pair.2).2 :=
          (congrArg Prod.snd ran).symm
        rw [hEq]
        exact finSafe pair.1 pair.2 ((hookShowStep_preserves _ hShow).2.symm ▸ Queue.StructSame.refl data)
      | none =>
        simp only [hShow] at ran
        cases hNav : alertNavigateStep (delegateParams params inputs keys st data) st data prep inv with
        | none =>
          simp only [hNav, Option.some.injEq] at ran
          cases ran
          exact Queue.StructSame.refl data
        | some navStep =>
          simp only [hNav] at ran
          cases hSt : navStep.status with
          | outside _ =>
            simp only [hSt, Option.some.injEq] at ran
            cases ran
            exact Queue.StructSame.refl data
          | ok | error =>
            simp only [hSt, Option.some.injEq] at ran
            let full := queueFull st data keys
            let navFull : Full :=
              { full with state := navStep.state, environment := reconcileEnvironment navStep.state full.environment }
            let navRes := familyResult navFull navStep
            have hEq : next = (finalizeDelegateResult params inputs keys st data prep inv navRes).2 :=
              (congrArg Prod.snd ran).symm
            rw [hEq]
            exact finalizeDelegateResult_structSame params inputs keys st data prep inv navRes
  | step result =>
    simp only [hCmd] at ran
    split at ran
    · cases ran
      exact Queue.StructSame.refl data
    · cases hShow : (if result.status == .ok then
          Queue.hookShowStep (delegateParams params inputs keys st data) st data prep else none) with
      | some pair =>
        simp only [hShow, Option.some.injEq] at ran
        split at hShow
        · have hEq : next = (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv pair.1 pair.2).2 :=
            (congrArg Prod.snd ran).symm
          rw [hEq]
          exact finSafe pair.1 pair.2 ((hookShowStep_preserves _ hShow).2.symm ▸ Queue.StructSame.refl data)
        · cases hShow
      | none =>
        simp only [hShow] at ran
        cases hNav : alertNavigateStep (delegateParams params inputs keys st data) st data prep inv with
        | some navStep =>
          simp only [hNav] at ran
          cases hSt : navStep.status with
          | outside _ =>
            simp only [hSt, Option.some.injEq] at ran
            cases ran
            exact Queue.StructSame.refl data
          | ok | error =>
            simp only [hSt, Option.some.injEq] at ran
            let full := queueFull st data keys
            let navFull : Full :=
              { full with state := navStep.state, environment := reconcileEnvironment navStep.state full.environment }
            let navRes := familyResult navFull navStep
            have hEq : next = (finalizeDelegateResult params inputs keys st data prep inv navRes).2 :=
              (congrArg Prod.snd ran).symm
            rw [hEq]
            exact finalizeDelegateResult_structSame params inputs keys st data prep inv navRes
        | none =>
          simp only [hNav, Option.some.injEq] at ran
          have hEq : next = (finalizeDelegateResult params inputs keys st data prep inv result).2 :=
            (congrArg Prod.snd ran).symm
          rw [hEq]
          exact finalizeDelegateResult_structSame params inputs keys st data prep inv result

theorem liveQueueParams_queueSafe (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState) :
    Queue.QueueSafe (liveQueueParams params inputs p q) := by
  intro exec hExec st data prep inv step next ran
  simp only [liveQueueParams, Option.some.injEq] at hExec
  subst exec
  have hS := queueDelegate_safe params inputs q.keys ran
  exact ⟨hS.toWorkStill, hS.contexts, hS.nextId, hS.cfgFinished⟩

theorem applyResizePlan_clients (st : State) (plan : Sizes.ResizePlan) (g : Option Given) :
    (Sizes.applyResizePlan st plan g).1.state.clients = st.clients := by
  induction plan generalizing st with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨id, size⟩ := pair
    unfold Sizes.applyResizePlan
    split
    · exact ih st
    · rename_i w found
      exact ih (Sizes.resizeOne st w (List.mem_of_find?_eq_some found) size g).state

theorem recalculate_clients (g : Given) (st : State) (plan : Sizes.ResizePlan) :
    (Sizes.recalculate g st plan).change.state.clients = st.clients :=
  applyResizePlan_clients st _ (some g)

theorem queuedRecalculation_clients (g : Given) (q : QueueState) (force : Bool := false) :
    (queuedRecalculation g q force).change.state.clients = q.state.clients := by
  unfold queuedRecalculation
  split
  · change ((Sizes.applyResizePlan _ _ (some g)).1.state.clients) = _
    exact (applyResizePlan_clients _ _ _).trans (recalculate_clients _ _ _)
  · exact recalculate_clients _ _ _

theorem recalculateWindow_clients (g : Given) (step : Step) (id : Nat) :
    (Sessions.recalculateWindow g step id).state.clients = step.state.clients := by
  unfold Sessions.recalculateWindow
  cases windowById step.state id with
  | none => rfl
  | some w =>
    dsimp only
    split
    · rfl
    · split <;> rfl

theorem recalculateSizes_clients (g : Given) (step : Step) :
    (Sessions.recalculateSizes g step).state.clients = step.state.clients := by
  unfold Sessions.recalculateSizes
  split
  · have aux : ∀ (ids : List Nat) (s : Step),
        (ids.foldl (Sessions.recalculateWindow g) s).state.clients = s.state.clients := by
      intro ids
      induction ids with
      | nil => intro s; rfl
      | cons id rest ih => intro s; exact (ih _).trans (recalculateWindow_clients g s id)
    exact aux _ step
  · rfl

theorem select_clients (st : State) (s : Session) (idx : Nat) :
    (Sessions.select st s idx).1.clients = st.clients := by
  unfold Sessions.select
  split <;> rfl

theorem alertNavigation_clients (g : Given) (st : State) (s : Session) (previous : Bool) :
    (Alerts.navigation g st s previous).state.clients = st.clients := by
  unfold Alerts.navigation
  cases Alerts.nextAlert s previous with
  | none => rfl
  | some idx =>
    dsimp only
    exact (recalculateSizes_clients g _).trans (select_clients st s idx)

theorem alertCommand_clients (p : Queue.Params) {st : State} {prep : Queue.Prepared} {step : Step}
    (ran : Queue.alertCommand p st prep = some step) : step.state.clients = st.clients := by
  unfold Queue.alertCommand at ran
  dsimp only at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases hs : prep.target.session with
      | none => simp [hs] at ran
      | some sid =>
        cases hf : sessionById st sid with
        | none => simp [hs, hf] at ran
        | some s =>
          simp only [hs, hf, Bind.bind, Option.bind, Option.some.injEq] at ran
          rw [← ran]
          exact alertNavigation_clients p.given st s _

theorem alertNavigateStep_clients (base : Queue.Params) {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {inv : Invocation} {step : Step}
    (ran : alertNavigateStep base st data prep inv = some step) : step.state.clients = st.clients := by
  unfold alertNavigateStep at ran
  dsimp only at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases hr : Sessions.resolve base.given st inv (prep.command.flag 't')
        (if prep.command.name == bytes "select-window" then .window else .session) with
      | error errStep =>
        simp only [hr, Option.some.injEq] at ran
        subst step
        change errStep.state.clients = st.clients
        exact congrArg State.clients (resolve_error_state _ _ _ _ _ _ hr)
      | ok target =>
        simp only [hr] at ran
        cases hs : target.session with
        | none => simp only [hs, Option.some.injEq] at ran; subst step; rfl
        | some sid => simp only [hs] at ran; exact alertCommand_clients base ran

private def clientClock (st : State) : List Client × Nat :=
  (st.clients, st.clock)

private theorem monitorStep_clients_clock (p : Queue.Params) {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {step : Step} {next : Queue.QueueData}
    (ran : Queue.monitorStep p st data prep = some (step, next)) : clientClock step.state = clientClock st := by
  unfold Queue.monitorStep at ran
  dsimp only at ran
  split at ran
  · cases ran
  · simp only [Option.some.injEq] at ran
    split at ran
    · rename_i res hRes
      cases hReq : Queue.monitorRequest prep with
      | error e => simp [hReq, Bind.bind, Except.bind] at hRes
      | ok pair =>
        obtain ⟨owner, spec⟩ := pair
        simp only [hReq, Bind.bind, Except.bind] at hRes
        split at hRes
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRes
          cases hRes.trans ran; rfl
        · split at hRes
          · cases hVal : (prep.command.args.head?.map Queue.valueText).mapM (Queue.expand p st data prep) with
            | error e => simp [hVal] at hRes
            | ok v =>
              simp only [hVal, Pure.pure, Except.pure, Except.ok.injEq] at hRes
              cases hRes.trans ran; rfl
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRes
            cases hRes.trans ran; rfl
    · cases ran
      rw [hookErrorStep_state]

theorem monitorStep_clients (p : Queue.Params) {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {step : Step} {next : Queue.QueueData}
    (ran : Queue.monitorStep p st data prep = some (step, next)) : step.state.clients = st.clients :=
  congrArg Prod.fst (monitorStep_clients_clock p ran)

theorem monitorStep_clock (p : Queue.Params) {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {step : Step} {next : Queue.QueueData}
    (ran : Queue.monitorStep p st data prep = some (step, next)) : step.state.clock = st.clock :=
  congrArg Prod.snd (monitorStep_clients_clock p ran)

theorem clients_of_shape {a b : State} (h : Alerts.shape a = Alerts.shape b) :
    a.clients = b.clients := by
  have hc := congrArg State.clients h
  exact hc

private theorem clientClock_of_shape {a b : State} (same : Alerts.shape a = Alerts.shape b) :
    clientClock a = clientClock b := by
  have exactShape := congrArg clientClock same
  exact exactShape

private theorem commandAlertEffects_clients_clock (p : Queue.Params) (before : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (step : Step) (occurrences : List Events.Occurrence) :
    clientClock (Queue.commandAlertEffects p before data prep step occurrences).state = clientClock step.state := by
  unfold Queue.commandAlertEffects
  dsimp only
  split
  · rfl
  · let swap := prep.command.name == bytes "swap-window"
    let reindexed := prep.command.name == bytes "move-window" && prep.command.has 'r' ||
      ([bytes "new-window", bytes "break-pane"].contains prep.command.name && (prep.command.has 'a' || prep.command.has 'b'))
    have hc1 : clientClock (Alerts.reconcileMasks before step.state swap reindexed) = clientClock step.state :=
      clientClock_of_shape (reconcileMasks_shape before step.state swap reindexed)
    let e1 : Alerts.Effect := ⟨Alerts.reconcileMasks before step.state swap reindexed, data.alerts, [], []⟩
    have hc2 : clientClock (Alerts.afterSelection p.given before e1).state = clientClock step.state :=
      (clientClock_of_shape (afterSelection_shape p.given before e1)).trans hc1
    let e2 := Alerts.afterSelection p.given before e1
    have hClear : ∀ (e : Alerts.Effect) (sid : Nat), clientClock (Alerts.clearSession e sid).state = clientClock e.state := by
      intro e sid
      unfold Alerts.clearSession
      cases sessionById e.state sid <;> rfl
    have hc3 : clientClock (if prep.command.name == bytes "kill-session" && prep.command.has 'C' then
        prep.target.session.elim e2 (Alerts.clearSession e2) else e2).state = clientClock step.state := by
      split
      · cases prep.target.session with
        | none => exact hc2
        | some sid => exact (hClear e2 sid).trans hc2
      · exact hc2
    let e3 := if prep.command.name == bytes "kill-session" && prep.command.has 'C' then
        prep.target.session.elim e2 (Alerts.clearSession e2) else e2
    have hc4 : clientClock (if [bytes "set-option", bytes "set-window-option"].contains prep.command.name &&
        prep.command.args.head?.any (fun arg => Queue.valueText arg == bytes "monitor-silence") then
        Alerts.resetAllTimers p.given e3 else e3).state = clientClock step.state := by
      split <;> exact hc3
    let e4 := if [bytes "set-option", bytes "set-window-option"].contains prep.command.name &&
        prep.command.args.head?.any (fun arg => Queue.valueText arg == bytes "monitor-silence") then
        Alerts.resetAllTimers p.given e3 else e3
    have hAttach : ∀ (e : Alerts.Effect) (sid : Nat), clientClock (Alerts.attach p.given e sid).state = clientClock e.state := by
      intro e sid
      unfold Alerts.attach
      cases sessionById e.state sid with
      | none => rfl
      | some s =>
        dsimp only
        exact (clientClock_of_shape (Alerts.foldl_shape s.links
          { e with state := replaceSession e.state (Alerts.clearLink s s.current) }
          Alerts.Effect.state (fun acc link => Alerts.checkWindow p.given acc link.window)
          (fun acc link => Alerts.checkWindow_shape p.given acc link.window))).trans rfl
    have hFold : ∀ (xs : List Events.Occurrence) (acc : Alerts.Effect),
        clientClock (xs.foldl (fun effect row =>
          match row.2 with
          | .clientSessionChanged _ session _ => Alerts.attach p.given effect session
          | _ => effect) acc).state = clientClock acc.state := by
      intro xs
      induction xs with
      | nil => intro acc; rfl
      | cons row rest ih =>
        intro acc
        refine (ih _).trans ?_
        dsimp only
        cases row.2 <;> first | rfl | exact hAttach acc _
    exact (hFold occurrences e4).trans hc4

theorem commandAlertEffects_clients (p : Queue.Params) (before : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (step : Step) (occurrences : List Events.Occurrence) :
    (Queue.commandAlertEffects p before data prep step occurrences).state.clients = step.state.clients :=
  congrArg Prod.fst (commandAlertEffects_clients_clock p before data prep step occurrences)

theorem commandAlertEffects_clock (p : Queue.Params) (before : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (step : Step) (occurrences : List Events.Occurrence) :
    (Queue.commandAlertEffects p before data prep step occurrences).state.clock = step.state.clock :=
  congrArg Prod.snd (commandAlertEffects_clients_clock p before data prep step occurrences)

theorem stageCommandEvents_info (p : Queue.Params) (before : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (step : Step) (occurrences : List Events.Occurrence)
    (extra : List Hooks.Payload) :
    (Queue.stageCommandEvents p before data prep step occurrences extra).1.state.clients = step.state.clients ∧
    (Queue.stageCommandEvents p before data prep step occurrences extra).1.status = step.status ∧
    (Queue.stageCommandEvents p before data prep step occurrences extra).1.events = step.events :=
  ⟨commandAlertEffects_clients p before data prep step occurrences, rfl, rfl⟩

theorem finishSpecialStep_clients (params : Params) (st : State) (data : Queue.QueueData)
    (base : Queue.Params) (prep : Queue.Prepared) (inv : Invocation)
    (step : Step) (next : Queue.QueueData)
    (hStat : (finishSpecialStep params st data base prep inv step next).1.status = .ok ∨
      (finishSpecialStep params st data base prep inv step next).1.status = .error) :
    (finishSpecialStep params st data base prep inv step next).1.state.clients = step.state.clients := by
  revert hStat
  unfold finishSpecialStep
  cases hSt : step.status with
  | outside _ => intro hStat; simp only [hSt] at hStat; rcases hStat with h | h <;> cases h
  | ok | error =>
    dsimp only
    split
    · intro _; exact (stageCommandEvents_info base st next prep _ [] []).1
    · intro hStat; rcases hStat with h | h <;> cases h

theorem finalizeDelegateResult_info (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    (st : State) (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation) (result : Result)
    (hStat : (finalizeDelegateResult params inputs keys st data prep inv result).1.status = .ok ∨
      (finalizeDelegateResult params inputs keys st data prep inv result).1.status = .error) :
    (finalizeDelegateResult params inputs keys st data prep inv result).1.state.clients = result.full.state.clients ∧
    (finalizeDelegateResult params inputs keys st data prep inv result).1.status =
      (if result.status == .ok then .ok else .error) ∧
    (finalizeDelegateResult params inputs keys st data prep inv result).1.events = result.events := by
  revert hStat
  unfold finalizeDelegateResult
  dsimp only
  split
  · intro hStat; rcases hStat with h | h <;> cases h
  · split
    · intro hStat; rcases hStat with h | h <;> cases h
    · split
      · intro hStat; rcases hStat with h | h <;> cases h
      · split
        · intro hStat; rcases hStat with h | h <;> cases h
        · intro _
          refine ⟨(stageCommandEvents_info ..).1.trans ?_, (stageCommandEvents_info ..).2.1,
            (stageCommandEvents_info ..).2.2⟩
          unfold resizeCommand
          dsimp only [asStep]
          exact applyResizePlan_clients result.full.state _ _

theorem queueDelegate_clientSafe (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    {st : State} {data : Queue.QueueData} {prep : Queue.Prepared}
    {inv : Invocation} {step : Step} {next : Queue.QueueData}
    (ran : queueDelegate params inputs keys st data prep inv = some (step, next))
    (hStat : step.status = .ok ∨ step.status = .error) :
    Queue.StructSame data next ∧
    (st.clients.length ≤ step.state.clients.length ∨
      (data.queues.all (fun entry => entry.2.all (fun it => it.id == prep.parent.id)) = true ∧
       data.jobs = [] ∧
       step.status = .ok ∧
       (queueMetadata prep.command.name).afterHook = false ∧
       step.events.all (fun name => !(bytes "after-").isPrefixOf name) = true)) := by
  refine ⟨queueDelegate_safe params inputs keys ran, ?_⟩
  unfold queueDelegate queueDelegateWithCheck at ran
  dsimp only at ran
  cases hCmd : queuedCommandWith id params st data prep inv inputs keys with
  | rejected check =>
    simp only [hCmd, Option.some.injEq, Prod.mk.injEq] at ran
    rw [← ran.1] at hStat
    simp at hStat
  | outside reason =>
    simp only [hCmd] at ran
    cases hMon : Queue.monitorStep (delegateParams params inputs keys st data) st data prep with
    | some pair =>
      simp only [hMon, Option.some.injEq] at ran
      have hEq : step = (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv pair.1 pair.2).1 :=
        (congrArg Prod.fst ran).symm
      rw [hEq] at hStat ⊢
      rw [finishSpecialStep_clients _ _ _ _ _ _ _ _ hStat, monitorStep_clients _ hMon]
      exact Or.inl (Nat.le_refl _)
    | none =>
      simp only [hMon] at ran
      cases hShow : Queue.hookShowStep (delegateParams params inputs keys st data) st data prep with
      | some pair =>
        simp only [hShow, Option.some.injEq] at ran
        have hEq : step = (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv pair.1 pair.2).1 :=
          (congrArg Prod.fst ran).symm
        rw [hEq] at hStat ⊢
        rw [finishSpecialStep_clients _ _ _ _ _ _ _ _ hStat, (hookShowStep_preserves _ hShow).1]
        exact Or.inl (Nat.le_refl _)
      | none =>
        simp only [hShow] at ran
        cases hNav : alertNavigateStep (delegateParams params inputs keys st data) st data prep inv with
        | none =>
          simp only [hNav, Option.some.injEq] at ran
          cases ran; rcases hStat with h | h <;> cases h
        | some navStep =>
          simp only [hNav] at ran
          cases hSt : navStep.status with
          | outside _ =>
            simp only [hSt, Option.some.injEq] at ran
            cases ran; rw [hSt] at hStat; rcases hStat with h | h <;> cases h
          | ok | error =>
            simp only [hSt, Option.some.injEq] at ran
            let full := queueFull st data keys
            let navFull : Full :=
              { full with state := navStep.state, environment := reconcileEnvironment navStep.state full.environment }
            let navRes := familyResult navFull navStep
            have hEq : step = (finalizeDelegateResult params inputs keys st data prep inv navRes).1 :=
              (congrArg Prod.fst ran).symm
            rw [hEq] at hStat ⊢
            rw [(finalizeDelegateResult_info _ _ _ _ _ _ _ _ hStat).1]
            change st.clients.length ≤ navStep.state.clients.length ∨ _
            rw [alertNavigateStep_clients _ hNav]
            exact Or.inl (Nat.le_refl _)
  | step result =>
    simp only [hCmd] at ran
    split at ran
    · simp only [Option.some.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, _⟩ := ran
      rcases hStat with h | h <;> cases h
    · rename_i hGuard
      cases hShow : (if result.status == .ok then
          Queue.hookShowStep (delegateParams params inputs keys st data) st data prep else none) with
      | some pair =>
        simp only [hShow, Option.some.injEq] at ran
        split at hShow
        · have hEq : step = (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv pair.1 pair.2).1 :=
            (congrArg Prod.fst ran).symm
          rw [hEq] at hStat ⊢
          rw [finishSpecialStep_clients _ _ _ _ _ _ _ _ hStat, (hookShowStep_preserves _ hShow).1]
          exact Or.inl (Nat.le_refl _)
        · cases hShow
      | none =>
        simp only [hShow] at ran
        cases hNav : alertNavigateStep (delegateParams params inputs keys st data) st data prep inv with
        | some navStep =>
          simp only [hNav] at ran
          cases hSt : navStep.status with
          | outside _ =>
            simp only [hSt, Option.some.injEq] at ran
            cases ran; rw [hSt] at hStat; rcases hStat with h | h <;> cases h
          | ok | error =>
            simp only [hSt, Option.some.injEq] at ran
            let full := queueFull st data keys
            let navFull : Full :=
              { full with state := navStep.state, environment := reconcileEnvironment navStep.state full.environment }
            let navRes := familyResult navFull navStep
            have hEq : step = (finalizeDelegateResult params inputs keys st data prep inv navRes).1 :=
              (congrArg Prod.fst ran).symm
            rw [hEq] at hStat ⊢
            rw [(finalizeDelegateResult_info _ _ _ _ _ _ _ _ hStat).1]
            change st.clients.length ≤ navStep.state.clients.length ∨ _
            rw [alertNavigateStep_clients _ hNav]
            exact Or.inl (Nat.le_refl _)
        | none =>
          simp only [hNav, Option.some.injEq] at ran
          have hEq : step = (finalizeDelegateResult params inputs keys st data prep inv result).1 :=
            (congrArg Prod.fst ran).symm
          rw [hEq] at hStat ⊢
          obtain ⟨hCl, hResSt, hResEv⟩ := finalizeDelegateResult_info _ _ _ _ _ _ _ _ hStat
          by_cases hRem : result.full.state.clients.length < st.clients.length
          · right
            have hRemT : decide (result.full.state.clients.length < st.clients.length) = true := decide_eq_true hRem
            have hGuardF := Bool.eq_false_iff.mpr hGuard
            simp only [hRemT, Bool.true_or, Bool.true_and, Bool.or_eq_false_iff] at hGuardF
            obtain ⟨⟨hQAny, hJobsEmpty⟩, ⟨⟨⟨hErrF, hAfterF⟩, hEvAny⟩, _⟩⟩ := hGuardF
            have hAllQ : data.queues.all (fun entry => entry.2.all (fun it => it.id == prep.parent.id)) = true := by
              rw [List.all_eq_true]
              intro entry hE
              rw [List.all_eq_true]
              intro it hIt
              by_cases hId : it.id == prep.parent.id
              · exact hId
              · exfalso
                have hNe : (it.id != prep.parent.id) = true := by simp [bne, hId]
                have hTrue : data.queues.any (fun x => x.2.any (fun item => item.id != prep.parent.id)) = true :=
                  List.any_eq_true.mpr ⟨entry, hE, List.any_eq_true.mpr ⟨it, hIt, hNe⟩⟩
                rw [hTrue] at hQAny; cases hQAny
            have hJobs : data.jobs = [] := by
              cases hJ : data.jobs with
              | nil => rfl
              | cons _ _ => simp [hJ] at hJobsEmpty
            have hOk : result.status = .ok := by
              cases hRs : result.status with
              | ok => rfl
              | error => simp [hRs] at hErrF
            have hEvAll : result.events.all (fun name => !(bytes "after-").isPrefixOf name) = true := by
              rw [List.all_eq_true]
              intro name hN
              cases hP : (bytes "after-").isPrefixOf name with
              | false => rfl
              | true =>
                have hTrue : result.events.any ((bytes "after-").isPrefixOf ·) = true :=
                  List.any_eq_true.mpr ⟨name, hN, hP⟩
                rw [hTrue] at hEvAny; cases hEvAny
            exact ⟨hAllQ, hJobs, by rw [hResSt, hOk]; rfl, hAfterF, hResEv ▸ hEvAll⟩
          · left
            rw [hCl]
            omega

theorem liveQueueParams_clientSafe (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState)
    (hLit : p.literalCaller = true) (hMeta : p.metadata = queueMetadata) :
    Queue.DelegateClientSafe (liveQueueParams params inputs p q) := by
  refine ⟨hLit, rfl, ?_⟩
  intro exec hExec st data prep inv step next ran hStat
  simp only [liveQueueParams, Option.some.injEq] at hExec
  subst exec
  have hSafe := queueDelegate_clientSafe params inputs q.keys ran hStat
  simpa only [liveQueueParams, hMeta] using hSafe

theorem queueParams_queueSafe (params : Params) (inputs : QueueInputs) (full : Full) :
    Queue.QueueSafe (queueParams params inputs full) := by
  intro exec hExec st data prep inv step next ran
  simp only [queueParams, Option.some.injEq] at hExec
  subst exec
  have hS := queueDelegate_safe params inputs full.keys ran
  exact ⟨hS.toWorkStill, hS.contexts, hS.nextId, hS.cfgFinished⟩

theorem queueParams_preserves (params : Params) (inputs : QueueInputs) (full : Full) :
    Queue.Preserves (queueParams params inputs full) Server.WellFormed :=
  fun _ _ _ _ _ _ => queueDelegate_preserves params inputs full.keys

def QueueOK (q : Queue.QueueData) : Prop :=
  q.WellFormed ∧ q.cfgFinished = true

def QueueResult.Holds (P : State → Prop) : QueueResult → Prop
  | .done q | .blocked q => P q.state
  | .outside _ | .rejected _ | .exhausted => True

def QueueResult.HoldsQueue (Q : Queue.QueueData → Prop) : QueueResult → Prop
  | .done q | .blocked q => Q q.queue
  | .outside _ | .rejected _ | .exhausted => True

theorem queueResultWithKeys_holds {P : State → Prop} {out : Queue.Result}
    (wf : out.Holds P) (keys : Keys.Store) (clientKeys : ClientKeyQueue := {}) :
    (queueResultWithKeys keys out clientKeys).Holds P := by
  cases out <;> exact wf

theorem queueResultWithKeys_holdsQueue {Q : Queue.QueueData → Prop} {out : Queue.Result}
    (wf : out.HoldsQueue Q) (keys : Keys.Store) (clientKeys : ClientKeyQueue := {}) :
    (queueResultWithKeys keys out clientKeys).HoldsQueue Q := by
  cases out <;> exact wf

theorem advancingFailure_holds {P : State → Prop} {out : Queue.Result}
    (wf : out.Holds P) (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (act : Queue.Action) (check skip : Bool) :
    (advancingFailure params inputs p q act check skip out).Holds P := by
  cases out <;> try exact wf
  simp only [advancingFailure]
  split <;> trivial

theorem advancingFailure_holdsQueue {P : Queue.QueueData → Prop} {out : Queue.Result}
    (wf : out.HoldsQueue P) (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (act : Queue.Action) (check skip : Bool) :
    (advancingFailure params inputs p q act check skip out).HoldsQueue P := by
  cases out <;> try exact wf
  simp only [advancingFailure]
  split <;> trivial

theorem queued_queueOK (full : Full) : QueueOK (queued full).queue := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  all_goals simp [queued, Queue.QueueData.allItems, Queue.QueueData.openSources,
    Queue.QueueData.waitRefs, Queue.get]

theorem clearOutput_structSame (q : QueueState) (client : Option Nat) (cli : Bool := false) :
    Queue.StructSame q.queue (clearOutput q client cli).queue :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem routeQueueReplies_structSame (before after : Queue.QueueData) (act : Queue.Action) :
    Queue.StructSame after (routeQueueReplies before after act) := by
  cases act with
  | fire key item rest =>
    cases key with
    | none =>
      simp only [routeQueueReplies]
      split
      · split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      · exact Queue.StructSame.refl _
    | some _ => exact Queue.StructSame.refl _
  | complete job =>
    simp only [routeQueueReplies]
    split
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact Queue.StructSame.refl _
  | _ => exact Queue.StructSame.refl _

theorem routeQueueReplies_buffers (before after : Queue.QueueData) (act : Queue.Action) :
    (routeQueueReplies before after act).buffers = after.buffers := by
  cases act with
  | fire key item rest =>
    cases key with
    | none =>
      simp only [routeQueueReplies]
      split
      · split <;> rfl
      · rfl
    | some _ => rfl
  | complete job =>
    simp only [routeQueueReplies]
    split <;> rfl
  | _ => rfl

private theorem queueKeyBinding_state (q : QueueState) (item : Queue.Item) (event : Keys.Key)
    (target : Find.FindState) (client : Client) (commands : List Parse.Cmd) :
    (queueKeyBinding q item event target client commands).state = q.state := by
  unfold queueKeyBinding
  split <;> rfl

private theorem queueKeyBinding_optional_state (q : QueueState) (item : Queue.Item)
    (event : Keys.Key) (target : Find.FindState) (client : Client)
    (commands : Option (List Parse.Cmd)) :
    (commands.elim q (queueKeyBinding q item event target client)).state = q.state := by
  cases commands <;> simp [Option.elim, queueKeyBinding_state]

private theorem optionalInsertClientKey_state (q : QueueState) (item : Queue.Item)
    (input : Option QueuedClientKey) :
    (input.elim q (insertClientKey q item)).state = q.state := by
  cases input <;> rfl

private theorem noteClientKeyActivity_state {p : Queue.Params} {g : Given} {q : QueueState}
    {client : Client} {index wid : Nat} {next : QueueState}
    (ran : noteClientKeyActivity p g q client index wid = .ok next) :
    next.state = q.state := by
  unfold noteClientKeyActivity at ran
  split at ran
  · cases ran; rfl
  · obtain ⟨next', hEvents, hReturn⟩ := Queue.except_bind_ok ran
    cases hReturn
    unfold Queue.submitEvents at hEvents
    obtain ⟨data, _, hReturn⟩ := Queue.except_bind_ok hEvents
    cases hReturn
    rfl

private theorem enqueueClientKeys_state {params : Params} {inputs : QueueInputs} {p : Queue.Params}
    {q next : QueueState} {action : Queue.Action}
    (ran : enqueueClientKeys params inputs p q action = .ok next) : next.state = q.state := by
  unfold enqueueClientKeys at ran
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ran
  repeat' first | split at ran | (cases ran; rfl)
  all_goals cases ran

private theorem fireClientKey_preserves {params : Params} {p : Queue.Params}
    {q next : QueueState} {item : Queue.Item} {input : QueuedClientKey} {P : State → Prop}
    (keep : ∀ g index plan, P (applyClientKey g q.state index plan).state)
    (before : P q.state) (ran : fireClientKey params p q item input = .ok next) :
    P next.state := by
  let cleared := { q with clientKeys.pending := q.clientKeys.pending.filter (·.1 != item.id) }
  let staged := input.next.elim cleared (insertClientKey cleared item)
  have same : staged.state = q.state := optionalInsertClientKey_state cleared item input.next
  unfold fireClientKey at ran
  change (do
    let some (client, i) := staged.state.clients.zipIdx.find? (fun row : Client × Nat =>
      row.1.name == input.name && row.1.created == input.created) | return staged
    let full := noteState staged
    let some result ← planClientKey params full i input.key | return staged
    let g := given params full
    let st := (applyClientKey g staged.state i result).state
    if sentTriggersAlert g st result.sent
        (staged.queue.hookMonitors.isEmpty && staged.queue.eventWaiters.all (·.pane.isSome)) then
      throw (bytes "pane output affects alerts or hooks")
    let keys := result.table.elim staged.keys fun table => (Keys.key_bindings_get_table staged.keys table true).1
    let written := { staged with state := st, keys, queue.sent := staged.queue.sent ++ result.sent }
    let bound := result.commands.elim written (queueKeyBinding written item input.key result.target client)
    let some wid := result.target.window | return bound
    noteClientKeyActivity p g bound client i wid) = .ok next at ran
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ran
  cases clientFound : staged.state.clients.zipIdx.find? (fun row : Client × Nat =>
      row.1.name == input.name && row.1.created == input.created) with
  | none => simp only [clientFound, Except.ok.injEq] at ran; subst next; rwa [same]
  | some found =>
    obtain ⟨client, index⟩ := found
    simp only [clientFound] at ran
    let full := noteState staged
    cases planned : planClientKey params full index input.key with
    | error _ => simp [full, planned] at ran
    | ok plan =>
      cases plan with
      | none => simp only [full, planned, Except.ok.injEq] at ran; subst next; rwa [same]
      | some plan =>
        simp only [full, planned] at ran
        split at ran
        · cases ran
        · let g := given params full
          let st := (applyClientKey g staged.state index plan).state
          let keys := plan.table.elim staged.keys fun table =>
            (Keys.key_bindings_get_table staged.keys table true).1
          let written := { staged with state := st, keys, queue.sent := staged.queue.sent ++ plan.sent }
          let bound := plan.commands.elim written (queueKeyBinding written item input.key plan.target client)
          have boundState : bound.state = st :=
            queueKeyBinding_optional_state written item input.key plan.target client plan.commands
          have done : P st := by
            change P (applyClientKey g staged.state index plan).state
            rw [same]
            exact keep g index plan
          cases target : plan.target.window with
          | none =>
            simp only [target, Except.ok.injEq] at ran
            subst next
            rw [boundState]
            exact done
          | some wid =>
            simp only [target] at ran
            have fired : noteClientKeyActivity p g bound client index wid = .ok next := ran
            rw [noteClientKeyActivity_state fired, boundState]
            exact done

theorem stageClientKeys_preserves {params : Params} {inputs : QueueInputs} {p : Queue.Params}
    {q next : QueueState} {action : Queue.Action} {P : State → Prop}
    (keep : ∀ g index plan, P (applyClientKey g q.state index plan).state)
    (before : P q.state) (ran : stageClientKeys params inputs p q action = .ok next) :
    P next.state := by
  unfold stageClientKeys at ran
  split at ran
  · cases ran; exact before
  split at ran
  · split at ran
    · cases ran; exact before
    split at ran
    · split at ran
      · cases ran; exact before
      · exact fireClientKey_preserves keep before ran
    · split at ran
      · cases ran
      · split at ran
        · cases ran
        · rw [enqueueClientKeys_state ran]; exact before
    · cases ran; exact before
  · split at ran
    · cases ran
    · split at ran
      · cases ran
      · split at ran
        · cases ran; exact before
        · split at ran
          · cases ran
          · cases ran; exact before
  · cases ran; exact before

theorem advanceQueueCore_preserves (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan) (check skip : Bool)
    {P : State → Prop} (preserves : Queue.Preserves (liveQueueParams params inputs p q check skip) P)
    (wf : P q.state) :
    match advanceQueueCore params inputs p q action scan check skip with
    | .ok (next, _) => P next.state
    | .error result => result.Holds P := by
  let live := liveQueueParams params inputs p q check skip
  have core := Queue.advance_preserves live _ preserves q.toQState action scan wf
  unfold advanceQueueCore
  cases h : Queue.advance live q.toQState action scan with
  | ok pair =>
    obtain ⟨next, scan⟩ := pair
    simpa only [live, h] using core
  | error result =>
    rw [h] at core
    simpa only [live, h] using advancingFailure_holds core params inputs live q action check skip

theorem advanceQueue_state_preserves (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan) (check skip : Bool)
    {P : State → Prop}
    (preserves : ∀ config current, Queue.Preserves (liveQueueParams config inputs p current check skip) P)
    (keyInput : ∀ g index plan, P (applyClientKey g q.state index plan).state)
    (wf : P q.state) :
    match advanceQueue params inputs p q action scan check skip with
    | .ok (next, _) => P next.state
    | .error result => result.Holds P := by
  let localParams := clientKeyParams params q action
  let live := liveQueueParams localParams inputs p q
  unfold advanceQueue
  cases ran : stageClientKeys localParams inputs live q action with
  | error _ => simp [localParams, live, ran, Except.mapError, Except.bind, Bind.bind, QueueResult.Holds]
  | ok staged =>
    have stepped := stageClientKeys_preserves keyInput wf ran
    simpa only [localParams, live, ran, Except.mapError, Except.bind, Bind.bind] using
      advanceQueueCore_preserves localParams inputs p staged action scan check skip
        (preserves localParams staged) stepped

theorem advanceQueue_preserves (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan)
    (wf : Server.WellFormed q.state) :
    match advanceQueue params inputs p q action scan with
    | .ok (next, _) => Server.WellFormed next.state
    | .error result => result.Holds Server.WellFormed :=
  advanceQueue_state_preserves params inputs p q action scan true false
    (fun config current _ _ _ _ _ _ => queueDelegate_preserves config inputs current.keys)
    (fun g i plan => (applyClientKey g q.state i plan).wellFormed wf) wf

private theorem advanceQueueCore_queueWellFormed (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (scan : Queue.Scan) (ok : QueueOK q.queue) :
    match advanceQueueCore params inputs p q (Queue.action p q.queue scan) scan with
    | .ok (next, _) => QueueOK next.queue
    | .error result => result.HoldsQueue QueueOK := by
  let live := liveQueueParams params inputs p q
  have hAct : Queue.action live q.queue scan = Queue.action p q.queue scan := by
    unfold Queue.action
    rfl
  have core := Queue.advance_wellFormed live q.toQState scan
    (liveQueueParams_queueSafe params inputs p q) ok.1 ok.2
  rw [hAct] at core
  unfold advanceQueueCore
  cases h : Queue.advance live q.toQState (Queue.action p q.queue scan) scan with
  | ok pair =>
    obtain ⟨next, scan'⟩ := pair
    rw [h] at core
    have same := routeQueueReplies_structSame q.queue next.queue (Queue.action p q.queue scan)
    have wf := ((Queue.wellFormedWith_none_iff next.queue).mpr core.1).of_structSame same
    simpa only [live, h, QueueOK] using
      And.intro ((Queue.wellFormedWith_none_iff _).mp wf) (same.cfgFinished.trans core.2)
  | error result =>
    rw [h] at core
    simp only [live, h]
    exact advancingFailure_holdsQueue core _ _ _ _ _ _ _

theorem stageClientKeys_clients_length {params : Params} {inputs : QueueInputs} {p : Queue.Params}
    {q next : QueueState} {action : Queue.Action}
    (ran : stageClientKeys params inputs p q action = .ok next) :
    next.state.clients.length = q.state.clients.length :=
  stageClientKeys_preserves (P := fun st => st.clients.length = q.state.clients.length)
    (fun g i plan => by rw [(applyClientKey_activity g q.state i plan).2, List.length_modify])
    rfl ran

private theorem advanceQueueCore_fire_scan (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState) (scan : Queue.Scan) (key : Option Nat)
    (item : Queue.Item) (rest : List (Option Nat)) (check skip : Bool) :
    advanceQueueCore params inputs p q (.fire key item rest) scan check skip =
      advanceQueueCore params inputs p q (.fire key item rest) { scan with keys := rest } check skip := rfl

theorem stageClientKeys_complete {params : Params} {inputs : QueueInputs} {p : Queue.Params}
    {q staged : QueueState} {job : Queue.Job}
    (ran : stageClientKeys params inputs p q (.complete job) = .ok staged) :
    staged = q ∨ staged = markExitJob q ∨
      staged = { markExitJob q with queue := { (markExitJob q).queue with cliLive := false, cliJobAfterLoss := true } } := by
  unfold stageClientKeys at ran
  split at ran
  · cases ran; exact .inl rfl
  try dsimp only at ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  split at ran
  · cases ran; exact .inr (.inl rfl)
  split at ran
  · cases ran
  · cases ran; exact .inr (.inr rfl)

theorem stageClientKeys_schedule {params : Params} {inputs : QueueInputs} {live : Queue.Params}
    {q staged : QueueState} (p : Queue.Params) (scan : Queue.Scan)
    {surplus : Option Nat → Nat} (wf : q.queue.WellFormed surplus)
    (ran : stageClientKeys params inputs live q (Queue.action p q.queue scan) = .ok staged) :
    staged.queue.WellFormed surplus ∧ staged.queue.cfgFinished = q.queue.cfgFinished ∧
    (q.queue.WellFormed → Queue.QueueClientBound q.state.clients.length q.queue →
      Queue.QueueClientBound staged.state.clients.length staged.queue) ∧
    ∃ updated, ∀ params inputs check skip,
      advanceQueueCore params inputs p staged (Queue.action p q.queue scan) scan check skip =
        advanceQueueCore params inputs p staged (Queue.action p staged.queue updated) updated check skip := by
  have length := stageClientKeys_clients_length ran
  cases selected : Queue.action p q.queue scan with
  | fire key item rest =>
    rw [selected] at ran
    obtain ⟨head, _⟩ := Queue.action_fire_spec p q.queue scan key item rest selected
    have frame := stageClientKeys_fire_frame wf head ran
    refine ⟨frame.wellFormed wf, frame.config wf, ?_, { scan with keys := rest }, ?_⟩
    · intro wf bound
      rw [length]
      exact frame.bounded wf bound
    · intro params inputs check skip
      rw [keyStage_retains_action selected (frame.head wf)]
      exact advanceQueueCore_fire_scan params inputs p staged scan key item rest check skip
  | complete job =>
    rw [selected] at ran
    rcases stageClientKeys_complete ran with rfl | rfl | rfl
    · exact ⟨wf, rfl, fun _ bound => bound, scan, fun _ _ _ _ => by rw [selected]⟩
    · have same : Queue.StructSame q.queue (markExitJob q).queue :=
        ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      have act : Queue.action p (markExitJob q).queue scan = Queue.action p q.queue scan := rfl
      exact ⟨(Queue.wellFormedWith_none_iff _).mp (((Queue.wellFormedWith_none_iff _).mpr wf).of_structSame same),
        rfl, fun _ bound => bound.of_structSame same, scan, fun params inputs check skip =>
          congrArg (fun a => advanceQueueCore params inputs p _ a scan check skip) (act.trans selected).symm⟩
    · have same : Queue.StructSame q.queue
          { (markExitJob q).queue with cliLive := false, cliJobAfterLoss := true } :=
        ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      have act : Queue.action p { (markExitJob q).queue with cliLive := false, cliJobAfterLoss := true } scan =
          Queue.action p q.queue scan := rfl
      exact ⟨(Queue.wellFormedWith_none_iff _).mp (((Queue.wellFormedWith_none_iff _).mpr wf).of_structSame same),
        rfl, fun _ bound => bound.of_structSame same, scan, fun params inputs check skip =>
          congrArg (fun a => advanceQueueCore params inputs p _ a scan check skip) (act.trans selected).symm⟩
  | rescan | stop | outside _ =>
    rw [selected] at ran
    have same : q = staged := by simpa [stageClientKeys] using ran
    subst staged
    exact ⟨wf, rfl, fun _ bound => bound, scan, fun _ _ _ _ => by rw [selected]⟩

theorem advanceQueue_queueWellFormed (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (scan : Queue.Scan) (ok : QueueOK q.queue) :
    match advanceQueue params inputs p q (Queue.action p q.queue scan) scan with
    | .ok (next, _) => QueueOK next.queue
    | .error result => result.HoldsQueue QueueOK := by
  let action := Queue.action p q.queue scan
  let localParams := clientKeyParams params q action
  let live := liveQueueParams localParams inputs p q
  unfold advanceQueue
  cases ran : stageClientKeys localParams inputs live q action with
  | error _ =>
    simp [action, localParams, live, ran, Except.mapError, Except.bind, Bind.bind, QueueResult.HoldsQueue]
  | ok staged =>
    obtain ⟨wf, config, _, updated, same⟩ := stageClientKeys_schedule p scan ok.1 ran
    have core := advanceQueueCore_queueWellFormed localParams inputs p staged updated ⟨wf, config.trans ok.2⟩
    simpa only [action, localParams, live, ran, Except.mapError, Except.bind, Bind.bind,
      same localParams inputs true false] using core

theorem runText_intermediate_wellFormed (params : Params) (inputs : QueueInputs)
    (initial : QueueState) (q : QueueState) (action : Queue.Action) (scan : Queue.Scan)
    (wf : Server.WellFormed q.state) :
    match advanceQueue params inputs (queueParams params inputs (noteState initial)) q action scan with
    | .ok (next, _) => Server.WellFormed next.state
    | .error outcome => outcome.Holds Server.WellFormed :=
  advanceQueue_preserves _ _ _ q action scan wf

theorem drainCommands_preserves (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (fuel : Nat) (q : QueueState) (scan : Queue.Scan)
    (wf : Server.WellFormed q.state) :
    (drainCommands params inputs p fuel q scan).Holds Server.WellFormed := by
  induction fuel generalizing q scan with
  | zero =>
    unfold drainCommands
    split
    · apply queueResultWithKeys_holds
      unfold Queue.stopped
      split <;> exact wf
    all_goals trivial
  | succ fuel ih =>
    have next := advanceQueue_preserves params inputs p q (Queue.action p q.queue scan) scan wf
    unfold drainCommands
    split
    · next pair rest h => rw [h] at next; exact ih pair rest next
    · next result h => rw [h] at next; exact next

theorem drainCommands_queueWellFormed (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (fuel : Nat) (q : QueueState) (scan : Queue.Scan)
    (ok : QueueOK q.queue) :
    (drainCommands params inputs p fuel q scan).HoldsQueue QueueOK := by
  induction fuel generalizing q scan with
  | zero =>
    unfold drainCommands
    split
    · apply queueResultWithKeys_holdsQueue
      unfold Queue.stopped
      split <;> exact ok
    all_goals trivial
  | succ fuel ih =>
    have next := advanceQueue_queueWellFormed params inputs p q scan ok
    unfold drainCommands
    split
    · next pair rest h => rw [h] at next; exact ih pair rest next
    · next result h => rw [h] at next; exact next

theorem exitSweep_length (g : Given) (lost : Bool) (st : State) :
    (exitSweep g lost st).1.state.clients.length = st.clients.length := by
  unfold exitSweep
  split
  · rfl
  · split
    · split
      · next same => simpa using congrArg List.length (beq_iff_eq.mp same)
      · rfl
    · rfl

def unshiftRemoved (removed len j : Nat) : Nat :=
  if j == len - 1 then removed
  else if removed ≤ j && j < len - 1 then j + 1
  else j

theorem shiftRemoved_leftInv {removed len : Nat} (hLt : removed < len) (i : Nat) :
    unshiftRemoved removed len (shiftRemoved removed len i) = i := by
  unfold shiftRemoved unshiftRemoved
  by_cases h1 : i = removed
  · subst h1; simp
  · have hb1 : (i == removed) = false := beq_false_of_ne h1
    simp only [hb1, Bool.false_eq_true, ite_false]
    by_cases h2 : removed < i ∧ i < len
    · have hb2 : (decide (removed < i) && decide (i < len)) = true := by simp [h2]
      simp only [hb2, ite_true]
      have hne : (i - 1 == len - 1) = false := by simp only [beq_eq_false_iff_ne]; omega
      have hmid : (decide (removed ≤ i - 1) && decide (i - 1 < len - 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hne, Bool.false_eq_true, ite_false, hmid, ite_true]
      omega
    · have hb2 : (decide (removed < i) && decide (i < len)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hb2, Bool.false_eq_true, ite_false]
      have hne : (i == len - 1) = false := by simp only [beq_eq_false_iff_ne]; omega
      have hnot : (decide (removed ≤ i) && decide (i < len - 1)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hne, Bool.false_eq_true, ite_false, hnot, ite_false]

theorem shiftRemoved_rightInv {removed len : Nat} (hLt : removed < len) (j : Nat) :
    shiftRemoved removed len (unshiftRemoved removed len j) = j := by
  unfold shiftRemoved unshiftRemoved
  by_cases h1 : j = len - 1
  · subst h1; simp
  · have hb1 : (j == len - 1) = false := beq_false_of_ne h1
    simp only [hb1, Bool.false_eq_true, ite_false]
    by_cases h2 : removed ≤ j ∧ j < len - 1
    · have hb2 : (decide (removed ≤ j) && decide (j < len - 1)) = true := by simp [h2]
      simp only [hb2, ite_true]
      have hne : (j + 1 == removed) = false := by simp only [beq_eq_false_iff_ne]; omega
      have hmid : (decide (removed < j + 1) && decide (j + 1 < len)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hne, Bool.false_eq_true, ite_false, hmid, ite_true]
      omega
    · have hb2 : (decide (removed ≤ j) && decide (j < len - 1)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hb2, Bool.false_eq_true, ite_false]
      have hne : (j == removed) = false := by simp only [beq_eq_false_iff_ne]; omega
      have hnot : (decide (removed < j) && decide (j < len)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hne, Bool.false_eq_true, ite_false, hnot, ite_false]

theorem reindexClient_injective {removed len : Nat} (hLt : removed < len) :
    Function.Injective (reindexClient removed len) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · cases h
  · cases h
  · simp only [reindexClient, Option.map_some, Option.some.injEq] at h
    have := congrArg (unshiftRemoved removed len) h
    rw [shiftRemoved_leftInv hLt, shiftRemoved_leftInv hLt] at this
    exact congrArg some this

theorem reindexClient_surjective {removed len : Nat} (hLt : removed < len) :
    Function.Surjective (reindexClient removed len) := by
  intro y
  cases y with
  | none => exact ⟨none, rfl⟩
  | some j => exact ⟨some (unshiftRemoved removed len j), by simp [reindexClient, shiftRemoved_rightInv hLt]⟩

theorem get_map_bijective {α β : Type} [BEq α] [LawfulBEq α] (f : α → α) (inj : Function.Injective f)
    (entries : List (α × β)) (k : α) :
    Queue.get (entries.map fun (a, b) => (f a, b)) (f k) = Queue.get entries k := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨a, b⟩ := pair
    by_cases h : a = k
    · subst h; simp [Queue.get]
    · have h1 : (a == k) = false := beq_false_of_ne h
      have h2 : (f a == f k) = false := beq_false_of_ne (fun eq => h (inj eq))
      simpa [Queue.get, h1, h2] using ih

theorem nodup_map_of_inj {α β : Type} {f : α → β} (inj : Function.Injective f) {xs : List α}
    (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨hNot, hRest⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, ih hRest⟩
    intro hIn
    obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hIn
    exact hNot (inj hEq ▸ hy)

theorem reindexQueue_wellFormed {removed len : Nat} (hLt : removed < len) (q : Queue.QueueData)
    (ok : QueueOK q) : QueueOK (reindexQueue removed len q) := by
  obtain ⟨wf, hCfg⟩ := ok
  let f := reindexClient removed len
  let g := reindexItem removed len
  have hInj : Function.Injective f := reindexClient_injective hLt
  have hSurj : Function.Surjective f := reindexClient_surjective hLt
  have hAll : (reindexQueue removed len q).allItems = q.allItems.map g := by
    unfold Queue.QueueData.allItems reindexQueue
    simp only [List.flatMap_map, List.map_flatMap]
    rfl
  have hItemAt : ∀ id, Queue.itemAt (reindexQueue removed len q) id = (Queue.itemAt q id).map g := by
    intro id
    unfold Queue.itemAt reindexQueue
    dsimp only
    induction q.queues with
    | nil => rfl
    | cons entry rest ih =>
      simp only [List.map_cons, List.findSome?_cons]
      have hFind : (entry.2.map g).find? (fun item => item.id == id) =
          (entry.2.find? (fun item => item.id == id)).map g := by
        induction entry.2 with
        | nil => rfl
        | cons it rs ihr =>
          simp only [List.map_cons, List.find?_cons]
          have hId : (g it).id = it.id := rfl
          rw [hId]
          cases (it.id == id)
          · exact ihr
          · rfl
      rw [hFind]
      cases entry.2.find? (fun item => item.id == id)
      · exact ih
      · rfl
  have hOpen : ∀ k, (reindexQueue removed len q).openSources (f k) = q.openSources k := by
    intro k
    unfold Queue.QueueData.openSources
    rw [hAll]
    have hJobs : (q.jobs.map (reindexJob removed len)).countP (Queue.sourceJobFor (f k)) =
        q.jobs.countP (Queue.sourceJobFor k) := by
      rw [List.countP_map]
      congr 1; funext j
      unfold Queue.sourceJobFor reindexJob reindexPrepared
      dsimp only [Function.comp_def]
      cases j.work with
      | source _ =>
        change (f j.prepared.client == f k) = (j.prepared.client == k)
        by_cases h : j.prepared.client = k
        · subst h; simp
        · simp [beq_false_of_ne h, beq_false_of_ne (fun eq => h (hInj eq))]
      | _ => rfl
    have hCbs : (q.allItems.map g).countP (Queue.sourceCallbackFor (f k)) =
        q.allItems.countP (Queue.sourceCallbackFor k) := by
      rw [List.countP_map]
      congr 1; funext item
      unfold Queue.sourceCallbackFor g reindexItem reindexBody
      dsimp only [Function.comp_def]
      cases item.body with
      | command _ => rfl
      | callback cb =>
        cases cb with
        | sourceComplete o =>
          change (f o == f k) = (o == k)
          by_cases h : o = k
          · subst h; simp
          · simp [beq_false_of_ne h, beq_false_of_ne (fun eq => h (hInj eq))]
        | _ => rfl
    change (q.jobs.map (reindexJob removed len)).countP (Queue.sourceJobFor (f k)) +
        (q.allItems.map g).countP (Queue.sourceCallbackFor (f k)) =
      q.jobs.countP (Queue.sourceJobFor k) + q.allItems.countP (Queue.sourceCallbackFor k)
    rw [hJobs, hCbs]
  have hWaitRefs : (reindexQueue removed len q).waitRefs = q.waitRefs := by
    unfold Queue.QueueData.waitRefs reindexQueue
    dsimp only
    congr 1; congr 1
    rw [List.filter_map, List.map_map]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hCfg⟩
  · rw [hAll, List.map_map]
    exact wf.distinct
  · intro item hm cmd hCmd
    rw [hAll] at hm
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hm
    cases hb : orig.body with
    | command c =>
      exact wf.contexts orig hOrig c hb
    | callback cb =>
      simp [g, reindexItem, reindexBody, hb] at hCmd
  · intro name ch hCh id hId
    obtain ⟨orig, hAt, hPh⟩ := wf.waiters name ch hCh id hId
    exact ⟨g orig, by rw [hItemAt, hAt]; rfl, hPh⟩
  · intro job hJ hBg
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hJ
    obtain ⟨item, hAt, hPh⟩ := wf.foreground orig hOrig hBg
    refine ⟨g item, ?_, hPh⟩
    rw [hItemAt]
    change Option.map g (Queue.itemAt q orig.prepared.parent.id) = some (g item)
    rw [hAt]; rfl
  · intro key
    obtain ⟨k, rfl⟩ := hSurj key
    rw [hOpen k]
    change (Queue.get (q.sourceDepth.map fun (a, b) => (f a, b)) (f k)).getD 0 = q.openSources k
    rw [get_map_bijective f hInj q.sourceDepth k]
    exact wf.sourceDepth k
  · intro waiter hW
    obtain ⟨item, hAt, hPh⟩ := wf.events waiter hW
    exact ⟨g item, by rw [hItemAt, hAt]; rfl, hPh⟩
  · change ((q.queues.map fun p => (f p.1, p.2.map g)).map Prod.fst).Nodup
    rw [List.map_map]
    have hEq : (q.queues.map (Prod.fst ∘ fun p => (f p.1, p.2.map g))) =
        (q.queues.map Prod.fst).map f := by
      simp [List.map_map, Function.comp_def]
    rw [hEq]
    exact nodup_map_of_inj hInj wf.queueKeys
  · exact wf.channelKeys
  · intro item hm
    rw [hAll] at hm
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hm
    exact wf.idBound orig hOrig
  · change ((q.jobs.map (reindexJob removed len)).map Queue.Job.id).Nodup
    rw [List.map_map]
    exact wf.jobIds
  · intro job hJ
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hJ
    exact wf.jobBound orig hOrig
  · intro job hJ hBg
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hJ
    exact wf.jobContexts orig hOrig hBg
  · intro entry hE item hi
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hE
    rw [← List.map_drop] at hi
    obtain ⟨it, hIt, rfl⟩ := List.mem_map.mp hi
    exact wf.tailFresh orig hOrig it hIt
  · intro item hm hNF
    rw [hAll] at hm
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hm
    obtain ⟨cmd, hCmd⟩ := wf.nonFreshCommand orig hOrig hNF
    exact ⟨cmd, by simp [g, reindexItem, reindexBody, hCmd]⟩
  · rw [hWaitRefs]; exact wf.uniqueWaits
  · intro job hJ batch hW
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hJ
    obtain ⟨hBg, entry, hE, ⟨itP, hItP, hIdP⟩, ⟨itT, hItT, hIdT⟩⟩ := wf.sourceJobs orig hOrig batch hW
    exact ⟨hBg, (f entry.1, entry.2.map g), List.mem_map_of_mem hE,
      ⟨g itP, List.mem_map_of_mem hItP, hIdP⟩, ⟨g itT, List.mem_map_of_mem hItT, hIdT⟩⟩

theorem settleQueue_preserves (params : Params) (inputs : QueueInputs) (q : QueueState)
    (wf : Server.WellFormed q.state) (before : Option State) :
    Server.WellFormed (settleQueue params inputs q before).state := by
  let finished := finishAccessExits q
  let exiting := settlementLosses q
  let lostQueue := exiting.foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
  let latest := latestAfterRemoval finished.state lostQueue.latestWindowClients
  let baseQueue := { lostQueue with latestWindowClients := latest }
  let base := { q with state := finished.state, queue := baseQueue }
  let g := queueSizing params base
  let recalc := settleRecalc g q base
  let swept := exitSweep g (exitLost q) recalc.change.state
  let manual := drainResizePlan params { q with state := swept.1.state, queue := baseQueue }
  exact (Clients.applyResizePlan _ manual (some g)).1.wellFormed
    (swept.1.wellFormed (recalc.change.wellFormed (finished.wellFormed wf)))

theorem clientLost_foldl_ok (exiting : List (Nat × Nat × Bytes)) (data : Queue.QueueData)
    (ok : QueueOK data) :
    QueueOK (exiting.foldl (fun d (index, _, _) => Queue.clientLost d index) data) := by
  induction exiting generalizing data with
  | nil => exact ok
  | cons row rest ih =>
    obtain ⟨index, _, _⟩ := row
    obtain ⟨hWf, hCfg⟩ := Queue.clientLost_wellFormed ok.1 index
    exact ih _ ⟨hWf, hCfg.trans ok.2⟩

theorem structSame_queueOK {q1 q2 : Queue.QueueData} (ok : QueueOK q1) (same : Queue.StructSame q1 q2) :
    QueueOK q2 :=
  ⟨(Queue.wellFormedWith_none_iff q2).mp (((Queue.wellFormedWith_none_iff q1).mpr ok.1).of_structSame same),
   same.cfgFinished.trans ok.2⟩

theorem retireQueue_queueOK (retires : Nat → Bool) :
    ∀ (index len : Nat) (data : Queue.QueueData), index ≤ len → QueueOK data →
      QueueOK (retireQueue retires len index data)
  | 0, _, _, _, ok => by simpa only [retireQueue] using ok
  | index + 1, len, data, hLe, ok => by
    rw [retireQueue]
    split
    · have okShift := structSame_queueOK (reindexQueue_wellFormed (Nat.lt_of_succ_le hLe) data ok)
        (failDeadQueue_structSame (len - 1) (reindexQueue index len data))
      obtain ⟨hWf, hCfg⟩ := purgeDeadClient_wellFormed (len - 1) _ okShift.1
      have same : Queue.StructSame (purgeDeadClient (len - 1) (failDeadQueue (len - 1) (reindexQueue index len data)))
          { purgeDeadClient (len - 1) (failDeadQueue (len - 1) (reindexQueue index len data)) with
            caller := (reindexQueue index len data).caller } :=
        ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      exact retireQueue_queueOK retires index (len - 1) _ (by omega)
        (structSame_queueOK ⟨hWf, hCfg.trans okShift.2⟩ same)
    · exact retireQueue_queueOK retires index len data (by omega) ok

theorem settleQueue_queueWellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (ok : QueueOK q.queue) (before : Option State) :
    QueueOK (settleQueue params inputs q before).queue := by
  let exiting := settlementLosses q
  let lostQueue := exiting.foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
  let baseQueue := { lostQueue with latestWindowClients := latestAfterRemoval (finishAccessExits q).state lostQueue.latestWindowClients }
  have hLost : QueueOK lostQueue := clientLost_foldl_ok exiting q.queue ok
  have hBase : QueueOK baseQueue := structSame_queueOK hLost ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have hRetired : QueueOK (settledQueue q baseQueue) :=
    retireQueue_queueOK _ _ _ _ (Nat.le_refl _) hBase
  have hSame : Queue.StructSame (settledQueue q baseQueue) (settleQueue params inputs q before).queue :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  exact structSame_queueOK hRetired hSame

theorem holds_ite_result {P : QueueResult → Prop} {c : Bool} {a b : QueueResult}
    (ht : P a) (hf : P b) : P (if c then a else b) := by
  cases c <;> assumption

theorem rekeyAfter_structSame (recipients : Option State) (start drained : QueueState) :
    Queue.StructSame drained.queue (rekeyAfter recipients start drained).queue :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem rekeyAfter_queueStateOK {recipients : Option State} {start drained : QueueState}
    (ok : QueueStateOK drained.state drained.queue) :
    QueueStateOK (rekeyAfter recipients start drained).state (rekeyAfter recipients start drained).queue :=
  have same := rekeyAfter_structSame recipients start drained
  have kept := structSame_queueOK ⟨ok.1, ok.2.1⟩ same
  ⟨kept.1, kept.2, ok.2.2.of_structSame same⟩

theorem rekeyResult_holds {P : State → Prop} (recipients : Option State) (start : QueueState)
    {out : QueueResult} : (rekeyResult recipients start out).Holds P ↔ out.Holds P := by
  cases out <;> rfl

theorem rekeyResult_holdsQueue_struct {P : Queue.QueueData → Prop}
    (keep : ∀ {a b}, P a → Queue.StructSame a b → P b)
    (recipients : Option State) (start : QueueState) {out : QueueResult}
    (holds : out.HoldsQueue P) : (rekeyResult recipients start out).HoldsQueue P := by
  cases out with
  | done q => exact keep holds (rekeyAfter_structSame recipients start q)
  | blocked q => exact keep holds (rekeyAfter_structSame recipients start q)
  | outside _ | rejected _ | exhausted => trivial

theorem rekeyResult_holdsState (recipients : Option State) (start : QueueState) {out : QueueResult}
    (holds : out.HoldsState QueueStateOK) : (rekeyResult recipients start out).HoldsState QueueStateOK := by
  cases out with
  | done q => exact rekeyAfter_queueStateOK holds
  | blocked q => exact rekeyAfter_queueStateOK holds
  | outside _ | rejected _ | exhausted => trivial

theorem rekeyResult_bufferOK (recipients : Option State) (start : QueueState) {out : QueueResult}
    (ok : out.HoldsQueue Queue.BufferOK) : (rekeyResult recipients start out).HoldsQueue Queue.BufferOK := by
  cases out <;> first | trivial | exact ok

theorem withNotices_holds {P : State → Prop} (written : List (Nat × Bytes)) {out : QueueResult}
    (holds : out.Holds P) : (withNotices written out).Holds P := by
  cases out <;> first | trivial | exact holds

theorem queueStateOK_notices {st : State} {q : Queue.QueueData} (notices : List (Nat × Bytes))
    (ok : QueueStateOK st q) : QueueStateOK st { q with notices } := by
  have same : Queue.StructSame q { q with notices } := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have okQ := structSame_queueOK ⟨ok.1, ok.2.1⟩ same
  exact ⟨okQ.1, okQ.2, ok.2.2.of_structSame same⟩

theorem withNotices_holdsState (written : List (Nat × Bytes)) {out : QueueResult}
    (holds : out.HoldsState QueueStateOK) : (withNotices written out).HoldsState QueueStateOK := by
  cases out with
  | done q => exact queueStateOK_notices _ holds
  | blocked q => exact queueStateOK_notices _ holds
  | outside _ | rejected _ | exhausted => trivial

theorem withNotices_queueOK (written : List (Nat × Bytes)) {out : QueueResult}
    (ok : out.HoldsQueue QueueOK) : (withNotices written out).HoldsQueue QueueOK := by
  cases out with
  | done q => exact structSame_queueOK ok ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | blocked q => exact structSame_queueOK ok ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | outside _ | rejected _ | exhausted => trivial

theorem withNotices_bufferOK (written : List (Nat × Bytes)) {out : QueueResult}
    (ok : out.HoldsQueue Queue.BufferOK) : (withNotices written out).HoldsQueue Queue.BufferOK := by
  cases out <;> first | trivial | exact ok

theorem quietNotices_structSame (q : QueueState) : Queue.StructSame q.queue (quietNotices q).queue :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem rekeyIndex_same_client {current recipients : State} {j : Nat} {c : Client}
    (found : current.clients[j]? = some c) (survives : ∃ d ∈ recipients.clients, d.created = c.created) :
    ∃ d, recipients.clients[rekeyIndex current recipients j]? = some d ∧ d.created = c.created := by
  obtain ⟨d, mem, same⟩ := survives
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp mem
  have some_row : (recipients.clients.zipIdx.find? fun row => row.1.created == c.created).isSome := by
    rw [List.find?_isSome]
    exact ⟨(d, i), List.mem_zipIdx_iff_getElem?.mpr at_i, by simp [same]⟩
  obtain ⟨row, hrow⟩ := Option.isSome_iff_exists.mp some_row
  have hit := List.find?_some hrow
  have mem_row := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hrow)
  unfold rekeyIndex
  rw [found]
  simp only [hrow, Option.map_some, Option.getD_some]
  exact ⟨row.1, mem_row, by simpa using hit⟩

theorem created_index_inj {clients : List Client} {k i : Nat} {a b : Client}
    (distinct : (clients.map Client.created).Nodup) (first : clients[k]? = some a) (second : clients[i]? = some b)
    (same : a.created = b.created) : k = i := by
  have valid : k < (clients.map Client.created).length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp first).1
  have left : (clients.map Client.created)[k]? = some a.created := by simp [List.getElem?_map, first]
  have right : (clients.map Client.created)[i]? = some b.created := by simp [List.getElem?_map, second]
  exact (List.Nodup.getElem?_inj valid distinct).mp (left.trans ((congrArg some same).trans right.symm))

theorem rekeyIndex_own_index {current recipients : State} {i j : Nat} {c d : Client}
    (wf : Clients.ClientIdentityWF recipients) (found : current.clients[j]? = some c)
    (at_i : recipients.clients[i]? = some d) (same : d.created = c.created) :
    rekeyIndex current recipients j = i := by
  obtain ⟨e, he, same'⟩ := rekeyIndex_same_client found ⟨d, List.mem_iff_getElem?.mpr ⟨i, at_i⟩, same⟩
  exact created_index_inj wf.distinct he at_i (same'.trans same.symm)

theorem rekeyIndex_hits_iff {current recipients : State} {i j k : Nat} {c d : Client}
    (wf : Clients.ClientIdentityWF recipients)
    (kept : (current.clients.map Client.created).Sublist (recipients.clients.map Client.created))
    (found : current.clients[j]? = some c) (at_i : recipients.clients[i]? = some d) (same : d.created = c.created)
    (bound : k < current.clients.length) :
    rekeyIndex current recipients k = i ↔ k = j := by
  have distinct := List.Nodup.sublist kept wf.distinct
  obtain ⟨c', found'⟩ : ∃ c', current.clients[k]? = some c' := ⟨_, List.getElem?_eq_getElem bound⟩
  have survives : ∃ e ∈ recipients.clients, e.created = c'.created := by
    have mem : c'.created ∈ recipients.clients.map Client.created :=
      kept.subset (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨k, found'⟩))
    obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
    exact ⟨e, he, eq⟩
  constructor
  · intro hit
    obtain ⟨e, he, same'⟩ := rekeyIndex_same_client found' survives
    rw [hit, at_i] at he
    have de := Option.some.inj he
    exact created_index_inj distinct found' found (same'.symm.trans ((congrArg Client.created de).symm.trans same))
  · rintro rfl
    exact rekeyIndex_own_index wf found at_i same

theorem filter_rekeyed {α β : Type} [BEq α] (l : List (α × β)) (g : α × β → α × β) (a b : α)
    (keeps : ∀ e, (g e).2 = e.2) (hits : ∀ e ∈ l, ((g e).1 == a) = (e.1 == b)) :
    ((l.map g).filter (·.1 == a)).map (·.2) = (l.filter (·.1 == b)).map (·.2) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    have h := hits e (List.mem_cons.mpr (Or.inl rfl))
    have rest' := ih fun e m => hits e (List.mem_cons.mpr (Or.inr m))
    simp only [List.map_cons, List.filter_cons, h]
    cases hb : (e.1 == b) <;> simp [rest', keeps]

theorem rekeyAfter_replies_own_index {recipients : State} {start drained : QueueState} {i j : Nat} {c d : Client}
    (wf : Clients.ClientIdentityWF recipients)
    (kept : (start.state.clients.map Client.created).Sublist (recipients.clients.map Client.created))
    (found : start.state.clients[j]? = some c) (at_i : recipients.clients[i]? = some d) (same : d.created = c.created)
    (bound : ∀ e ∈ drained.queue.replies.drop start.queue.replies.length, ∀ k, e.1 = some k →
      k < start.state.clients.length) :
    ∃ tail, (rekeyAfter (some recipients) start drained).queue.replies =
        drained.queue.replies.take start.queue.replies.length ++ tail ∧
      (tail.filter (·.1 == some i)).map (·.2) =
        ((drained.queue.replies.drop start.queue.replies.length).filter (·.1 == some j)).map (·.2) := by
  refine ⟨_, rfl, filter_rekeyed _ _ _ _ (fun _ => rfl) fun e mem => ?_⟩
  rcases e with ⟨_ | k, line⟩
  · simp
  · have hit := rekeyIndex_hits_iff wf kept found at_i same (bound _ mem k rfl)
    rw [Bool.eq_iff_iff]
    simp only [Option.map, Option.getD, beq_iff_eq, Option.some.injEq]
    exact hit

theorem rekeyAfter_notices_own_index {recipients : State} {start drained : QueueState} {i j : Nat} {c d : Client}
    (wf : Clients.ClientIdentityWF recipients)
    (kept : (start.state.clients.map Client.created).Sublist (recipients.clients.map Client.created))
    (found : start.state.clients[j]? = some c) (at_i : recipients.clients[i]? = some d) (same : d.created = c.created)
    (bound : ∀ e ∈ drained.queue.notices.drop start.queue.notices.length, e.1 < start.state.clients.length) :
    ∃ tail, (rekeyAfter (some recipients) start drained).queue.notices =
        drained.queue.notices.take start.queue.notices.length ++ tail ∧
      (tail.filter (·.1 == i)).map (·.2) =
        ((drained.queue.notices.drop start.queue.notices.length).filter (·.1 == j)).map (·.2) := by
  refine ⟨_, rfl, filter_rekeyed _ _ _ _ (fun _ => rfl) fun e mem => ?_⟩
  rcases e with ⟨k, line⟩
  have hit := rekeyIndex_hits_iff wf kept found at_i same (bound _ mem)
  rw [Bool.eq_iff_iff]
  simp only [Option.getD, beq_iff_eq]
  exact hit

theorem settleAndDrain_preserves (params : Params) (inputs : QueueInputs) (before : Option State)
    (fuel : Nat) (q : QueueState) (blocked : Bool)
    (wf : Server.WellFormed q.state) :
    (settleAndDrain params inputs before fuel q blocked).Holds Server.WellFormed := by
  induction fuel generalizing q blocked with
  | zero =>
    unfold settleAndDrain
    dsimp only
    by_cases held : exitHeld params q = true
    · simp only [held, ↓reduceIte] <;> trivial
    simp only [held, Bool.false_eq_true, ↓reduceIte]
    exact holds_ite_result (settleQueue_preserves params inputs q wf before)
      (settleQueue_preserves params inputs q wf before)
  | succ fuel ih =>
    unfold settleAndDrain
    dsimp only
    by_cases order : (clientRetirementOrder q || exitHeld params q) = true
    · simp only [order, ↓reduceIte] <;> trivial
    simp only [order, Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    let sized := settleQueue params inputs q before
    cases result : OptionEffects.finishRenames (formatContext params (noteState sized).environment) sized.state
    case error => trivial
    rename_i renames
    dsimp only
    let settled : QueueState := rekeyAfter before sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue }
    let p := liveQueueParams params inputs (queueParams params inputs (noteState settled)) settled
    have wfSettled := renames.wellFormed (settleQueue_preserves params inputs q wf before)
    generalize (if accessFinished q then retiredSessionClientPayloads p.given q (finishAccessExits q).state settled.state
      ((settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue).latestWindowClients
      (latestAfterRemoval (finishAccessExits q).state
        ((settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue).latestWindowClients) else []) = exitPayloads
    split
    · exact holds_ite_result wfSettled wfSettled
    · split
      · trivial
      · next afterAlerts hPost =>
        have wfAlerts : Server.WellFormed afterAlerts.state := by
          unfold Queue.postAlerts at hPost
          simp only [Bind.bind, Except.bind] at hPost
          split at hPost
          · cases hPost
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hPost
            rw [← hPost]
            have hSh := Alerts.settleSelections_shape p.given ⟨settled.state, settled.queue.alerts, [], []⟩
            exact (Alerts.shape_wellFormed _).mp (hSh.symm ▸ (Alerts.shape_wellFormed _).mpr wfSettled)
        split
        · trivial
        · next afterEvents hSub =>
          have wfEv : Server.WellFormed afterEvents.state := by
            unfold Queue.submitEvents at hSub
            simp only [Bind.bind, Except.bind] at hSub
            split at hSub
            · cases hSub
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hSub
              rw [← hSub]
              exact wfAlerts
          split
          · exact wfEv
          · split
            · next drained hRes =>
              have hDr := drainCommands_preserves params inputs p p.fuel
                ⟨afterEvents, settled.keys, settled.clientKeys⟩ (Queue.startScan afterEvents.state) wfEv
              rw [hRes] at hDr
              exact withNotices_holds _ (ih _ false hDr)
            · next drained hRes =>
              have hDr := drainCommands_preserves params inputs p p.fuel
                ⟨afterEvents, settled.keys, settled.clientKeys⟩ (Queue.startScan afterEvents.state) wfEv
              rw [hRes] at hDr
              exact withNotices_holds _ (ih _ true hDr)
            · trivial
            · trivial
            · trivial

theorem settleAndDrain_queueWellFormed (params : Params) (inputs : QueueInputs) (before : Option State)
    (fuel : Nat) (q : QueueState) (blocked : Bool)
    (ok : QueueOK q.queue) :
    (settleAndDrain params inputs before fuel q blocked).HoldsQueue QueueOK := by
  induction fuel generalizing q blocked with
  | zero =>
    unfold settleAndDrain
    dsimp only
    by_cases held : exitHeld params q = true
    · simp only [held, ↓reduceIte] <;> trivial
    simp only [held, Bool.false_eq_true, ↓reduceIte]
    exact holds_ite_result (settleQueue_queueWellFormed params inputs q ok before)
      (settleQueue_queueWellFormed params inputs q ok before)
  | succ fuel ih =>
    unfold settleAndDrain
    dsimp only
    by_cases order : (clientRetirementOrder q || exitHeld params q) = true
    · simp only [order, ↓reduceIte] <;> trivial
    simp only [order, Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    let sized := settleQueue params inputs q before
    cases result : OptionEffects.finishRenames (formatContext params (noteState sized).environment) sized.state
    case error => trivial
    rename_i renames
    dsimp only
    let settled : QueueState := rekeyAfter before sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue }
    let p := liveQueueParams params inputs (queueParams params inputs (noteState settled)) settled
    have same : Queue.StructSame sized.queue settled.queue :=
      Queue.StructSame.trans (b := renames.recordNotices inputs.notes sized.queue) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        (rekeyAfter_structSame before sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue })
    have okSettled : QueueOK settled.queue :=
      structSame_queueOK (settleQueue_queueWellFormed params inputs q ok before) same
    generalize (if accessFinished q then retiredSessionClientPayloads p.given q (finishAccessExits q).state settled.state
      ((settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue).latestWindowClients
      (latestAfterRemoval (finishAccessExits q).state
        ((settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue).latestWindowClients) else []) = exitPayloads
    split
    · exact holds_ite_result okSettled okSettled
    · split
      · trivial
      · next afterAlerts hPost =>
        obtain ⟨_, hWfA, hCfgA⟩ := Queue.postAlerts_wellFormed _ _ _ afterAlerts okSettled.1 hPost
        have okA : QueueOK afterAlerts.queue := ⟨hWfA, hCfgA.trans okSettled.2⟩
        split
        · trivial
        · next afterEvents hSub =>
          obtain ⟨_, hWfE, hCfgE⟩ := Queue.submitEvents_wellFormed _ _ _ afterEvents okA.1 hSub
          have okE : QueueOK afterEvents.queue := ⟨hWfE, hCfgE.trans okA.2⟩
          split
          · exact okE
          · split
            · next drained hRes =>
              have hDr := drainCommands_queueWellFormed params inputs p p.fuel
                ⟨afterEvents, settled.keys, settled.clientKeys⟩ (Queue.startScan afterEvents.state) okE
              rw [hRes] at hDr
              exact withNotices_queueOK _ (ih _ false (structSame_queueOK (structSame_queueOK hDr (rekeyAfter_structSame _ _ _)) (quietNotices_structSame _)))
            · next drained hRes =>
              have hDr := drainCommands_queueWellFormed params inputs p p.fuel
                ⟨afterEvents, settled.keys, settled.clientKeys⟩ (Queue.startScan afterEvents.state) okE
              rw [hRes] at hDr
              exact withNotices_queueOK _ (ih _ true (structSame_queueOK (structSame_queueOK hDr (rekeyAfter_structSame _ _ _)) (quietNotices_structSame _)))
            · trivial
            · trivial
            · trivial

theorem settleResult_preserves (params : Params) (inputs : QueueInputs) (before : Option State)
    {out : QueueResult} (wf : out.Holds Server.WellFormed) :
    (settleResult params inputs before out).Holds Server.WellFormed := by
  cases out with
  | done q => exact settleAndDrain_preserves params inputs before 16 q false wf
  | blocked q => exact settleAndDrain_preserves params inputs before 16 q true wf
  | outside _ | rejected _ | exhausted => trivial

theorem settleResult_queueWellFormed (params : Params) (inputs : QueueInputs) (before : Option State)
    {out : QueueResult} (ok : out.HoldsQueue QueueOK) :
    (settleResult params inputs before out).HoldsQueue QueueOK := by
  cases out with
  | done q => exact settleAndDrain_queueWellFormed params inputs before 16 q false ok
  | blocked q => exact settleAndDrain_queueWellFormed params inputs before 16 q true ok
  | outside _ | rejected _ | exhausted => trivial

def FullQueueWF : QueueResult → Prop
  | .done q | .blocked q => WellFormed (noteState q)
  | .outside _ | .rejected _ | .exhausted => True

theorem checkQueueStores_wellFormed {out : QueueResult}
    (wf : out.Holds Server.WellFormed) : FullQueueWF (checkQueueStores out) := by
  cases out with
  | done q =>
    change FullQueueWF (@ite _ _ (bufferInvariant q.queue.buffers) _ _)
    split
    · next buffers => exact ⟨wf, reconcileEnvironment_matches _ _ _, buffers, trivial⟩
    · trivial
  | blocked q =>
    change FullQueueWF (@ite _ _ (bufferInvariant q.queue.buffers) _ _)
    split
    · next buffers => exact ⟨wf, reconcileEnvironment_matches _ _ _, buffers, trivial⟩
    · trivial
  | outside reason => trivial
  | rejected _ => trivial
  | exhausted => trivial

theorem checkQueueStores_queueWellFormed {out : QueueResult}
    (ok : out.HoldsQueue QueueOK) : (checkQueueStores out).HoldsQueue QueueOK := by
  cases out with
  | done q =>
    change (QueueResult.HoldsQueue QueueOK (@ite _ _ (bufferInvariant q.queue.buffers) _ _))
    split
    · exact ok
    · trivial
  | blocked q =>
    change (QueueResult.HoldsQueue QueueOK (@ite _ _ (bufferInvariant q.queue.buffers) _ _))
    split
    · exact ok
    · trivial
  | outside reason => trivial
  | rejected _ => trivial
  | exhausted => trivial

private theorem advanceQueueCore_queueStateOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (scan : Queue.Scan)
    (hLit : p.literalCaller = true) (hMeta : p.metadata = queueMetadata)
    (ok : QueueStateOK q.state q.queue) :
    match advanceQueueCore params inputs p q (Queue.action p q.queue scan) scan with
    | .ok (next, _) => QueueStateOK next.state next.queue
    | .error result => result.HoldsState QueueStateOK := by
  let live := liveQueueParams params inputs p q
  have hAct : Queue.action live q.queue scan = Queue.action p q.queue scan := rfl
  have coreWf := Queue.advance_wellFormed live q.toQState scan
    (liveQueueParams_queueSafe params inputs p q) ok.1 ok.2.1
  have coreBound := Queue.QueueClientBound.advance (scan := scan)
    (liveQueueParams_clientSafe params inputs p q hLit hMeta) ok.1 ok.2.1 ok.2.2
  rw [hAct] at coreWf coreBound
  unfold advanceQueueCore
  cases h : Queue.advance live q.toQState (Queue.action p q.queue scan) scan with
  | ok pair =>
    obtain ⟨next, scan'⟩ := pair
    rw [h] at coreWf coreBound
    have same := routeQueueReplies_structSame q.queue next.queue (Queue.action p q.queue scan)
    have wf := ((Queue.wellFormedWith_none_iff next.queue).mpr coreWf.1).of_structSame same
    simpa only [live, h, QueueStateOK] using And.intro ((Queue.wellFormedWith_none_iff _).mp wf)
      (And.intro (same.cfgFinished.trans coreWf.2) (coreBound.of_structSame same))
  | error result =>
    rw [h] at coreWf coreBound
    simp only [live, h]
    cases result with
    | done final => exact ⟨coreWf.1, coreWf.2, coreBound⟩
    | blocked final => exact ⟨coreWf.1, coreWf.2, coreBound⟩
    | outside _ => simp only [advancingFailure]; split <;> trivial
    | exhausted => trivial

theorem advanceQueue_queueStateOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (scan : Queue.Scan)
    (hLit : p.literalCaller = true) (hMeta : p.metadata = queueMetadata)
    (ok : QueueStateOK q.state q.queue) :
    match advanceQueue params inputs p q (Queue.action p q.queue scan) scan with
    | .ok (next, _) => QueueStateOK next.state next.queue
    | .error result => result.HoldsState QueueStateOK := by
  let action := Queue.action p q.queue scan
  let localParams := clientKeyParams params q action
  let live := liveQueueParams localParams inputs p q
  unfold advanceQueue
  cases ran : stageClientKeys localParams inputs live q action with
  | error _ =>
    simp [action, localParams, live, ran, Except.mapError, Except.bind, Bind.bind, QueueResult.HoldsState]
  | ok staged =>
    obtain ⟨wf, config, bound, updated, same⟩ := stageClientKeys_schedule p scan ok.1 ran
    have core := advanceQueueCore_queueStateOK localParams inputs p staged updated hLit hMeta
      ⟨wf, config.trans ok.2.1, bound ok.1 ok.2.2⟩
    simpa only [action, localParams, live, ran, Except.mapError, Except.bind, Bind.bind,
      same localParams inputs true false] using core

theorem drainCommands_queueStateOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (fuel : Nat) (q : QueueState) (scan : Queue.Scan)
    (hLit : p.literalCaller = true) (hMeta : p.metadata = queueMetadata)
    (ok : QueueStateOK q.state q.queue) :
    (drainCommands params inputs p fuel q scan).HoldsState QueueStateOK := by
  induction fuel generalizing q scan with
  | zero =>
    unfold drainCommands
    split
    · unfold Queue.stopped
      split <;> exact ok
    all_goals trivial
  | succ fuel ih =>
    have next := advanceQueue_queueStateOK params inputs p q scan hLit hMeta ok
    unfold drainCommands
    split
    · next pair rest h => rw [h] at next; exact ih pair rest next
    · next result h => rw [h] at next; exact next

theorem clientLost_foldl_bound {n : Nat} (exiting : List (Nat × Nat × Bytes)) (data : Queue.QueueData)
    (b : Queue.QueueClientBound n data) :
    Queue.QueueClientBound n (exiting.foldl (fun d (index, _, _) => Queue.clientLost d index) data) := by
  induction exiting generalizing data with
  | nil => exact b
  | cons row rest ih =>
    obtain ⟨index, _, _⟩ := row
    exact ih _ (b.clientLost index)

theorem retireQueue_clientBound (retires : Nat → Bool) :
    ∀ (index len : Nat) (data : Queue.QueueData), index ≤ len → Queue.QueueClientBound len data →
      Queue.QueueClientBound (len - (List.range index).countP retires) (retireQueue retires len index data)
  | 0, len, data, _, b => by simpa [retireQueue] using b
  | index + 1, len, data, hLe, b => by
    rw [retireQueue, List.range_succ, List.countP_append]
    split
    · next hR =>
      have bShift := (reindexQueue_clientBound (Nat.lt_of_succ_le hLe) data b).of_structSame
        (failDeadQueue_structSame (len - 1) (reindexQueue index len data))
      have bPurge := purgeDeadClient_clientBound (len - 1) (failDeadQueue (len - 1) (reindexQueue index len data))
        (by rwa [Nat.sub_add_cancel (by omega)])
      have bOver : Queue.QueueClientBound (len - 1)
          { purgeDeadClient (len - 1) (failDeadQueue (len - 1) (reindexQueue index len data)) with
            caller := (reindexQueue index len data).caller } :=
        bPurge.of_fields rfl rfl (Nat.le_refl _)
      have next := retireQueue_clientBound retires index (len - 1) _ (by omega) bOver
      have one : [index].countP retires = 1 := by simp [hR]
      rw [one, show len - ((List.range index).countP retires + 1) =
        len - 1 - (List.range index).countP retires by omega]
      exact next
    · next hR =>
      have count : [index].countP retires = 0 := by simp [hR]
      rw [count, Nat.add_zero]
      exact retireQueue_clientBound retires index len data (by omega) b

theorem filter_not_length_add_countP {α : Type} (f : α → Bool) :
    ∀ l : List α, (l.filter fun a => !f a).length + l.countP f = l.length
  | [] => rfl
  | a :: rest => by
    have ih := filter_not_length_add_countP f rest
    cases h : f a <;> simp [h] <;> omega

theorem finishAccessExits_length (q : QueueState) :
    (finishAccessExits q).state.clients.length =
      q.state.clients.length - (List.range q.state.clients.length).countP (retiringIndex q) := by
  unfold finishAccessExits
  split
  · change ((q.state.clients.zipIdx.filter fun row => !retiringIndex q row.2).map Prod.fst).length = _
    have total : (q.state.clients.zipIdx.filter fun row => !retiringIndex q row.2).length +
        q.state.clients.zipIdx.countP (fun row : Client × Nat => retiringIndex q row.2) =
          q.state.clients.zipIdx.length :=
      filter_not_length_add_countP (fun row : Client × Nat => retiringIndex q row.2) _
    have count : q.state.clients.zipIdx.countP (fun row : Client × Nat => retiringIndex q row.2) =
        (List.range q.state.clients.length).countP (retiringIndex q) := by
      have mapped : (q.state.clients.zipIdx.map Prod.snd).countP (retiringIndex q) =
          (List.range q.state.clients.length).countP (retiringIndex q) := by
        rw [List.zipIdx_map_snd, List.range_eq_range']
      rw [List.countP_map] at mapped
      exact mapped
    rw [List.length_map]
    rw [List.length_zipIdx, count] at total
    omega
  · next hAcc =>
    have none : (List.range q.state.clients.length).countP (retiringIndex q) = 0 := by
      rw [List.countP_eq_zero]
      intro a mem hit
      exact hAcc (List.any_eq_true.mpr ⟨a, mem, hit⟩)
    simp [Clients.unchanged, none]

theorem settleQueue_clients_length (params : Params) (inputs : QueueInputs) (q : QueueState)
    (before : Option State) :
    (settleQueue params inputs q before).state.clients.length =
      q.state.clients.length - (List.range q.state.clients.length).countP (retiringIndex q) := by
  unfold settleQueue settleRecalc
  dsimp only
  rw [applyResizePlan_clients, exitSweep_length]
  cases accessControlLoss q
  · simp only [Bool.false_eq_true, ite_false, queuedRecalculation_clients, finishAccessExits_length]
  · simp only [ite_true, recalculate_clients, finishAccessExits_length]

theorem settleQueue_queueStateOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (ok : QueueStateOK q.state q.queue) (before : Option State) :
    QueueStateOK (settleQueue params inputs q before).state (settleQueue params inputs q before).queue := by
  have hQOK := settleQueue_queueWellFormed params inputs q ⟨ok.1, ok.2.1⟩ before
  refine ⟨hQOK.1, hQOK.2, ?_⟩
  let exiting := settlementLosses q
  let lostQueue := exiting.foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
  let baseQueue := { lostQueue with latestWindowClients := latestAfterRemoval (finishAccessExits q).state lostQueue.latestWindowClients }
  have hSame : Queue.StructSame (settledQueue q baseQueue) (settleQueue params inputs q before).queue :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have hClients := settleQueue_clients_length params inputs q before
  have hBound : Queue.QueueClientBound (settleQueue params inputs q before).state.clients.length
      (settledQueue q baseQueue) := by
    rw [hClients]
    exact retireQueue_clientBound _ _ _ _ (Nat.le_refl _)
      ((clientLost_foldl_bound exiting q.queue ok.2.2).of_structSame ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)
  exact hBound.of_structSame hSame

theorem retiringIndex_iff (q : QueueState) (index : Nat) :
    retiringIndex q index = true ↔
      ∃ c, q.state.clients[index]? = some c ∧ c.accessExit.isSome = true := by
  unfold retiringIndex
  simp only [Option.any_eq_true]

theorem settleQueue_exiting_retires (params : Params) (inputs : QueueInputs) (q : QueueState)
    (before : Option State) {index : Nat} {c : Client} {reason : Bytes}
    (found : q.state.clients[index]? = some c) (exiting : c.accessExit = some reason) :
    (index, c.returnCode, reason) ∈ retiringRequests q ∧
      ((c.detachNoticePending = true ∨ c.session.isSome = true) →
        ((finishAccessExits q).state, Events.Event.clientDetached c.name) ∈
          detachOccurrences q (finishAccessExits q).state) ∧
      (settleQueue params inputs q before).state.clients.length < q.state.clients.length := by
  have retires : retiringIndex q index = true :=
    (retiringIndex_iff q index).mpr ⟨c, found, by simp [exiting]⟩
  have row : (c, index) ∈ q.state.clients.zipIdx := List.mem_zipIdx_iff_getElem?.mpr found
  have request : (index, c.returnCode, reason) ∈ retiringRequests q := by
    unfold retiringRequests Access.exitRequests
    refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨(c, index), row, by simp [exiting]⟩, retires⟩
  have bound : index < q.state.clients.length := by
    have := List.getElem?_eq_some_iff.mp found
    exact this.1
  have counted : 0 < (List.range q.state.clients.length).countP (retiringIndex q) :=
    List.countP_pos_iff.mpr ⟨index, List.mem_range.mpr bound, retires⟩
  refine ⟨request, fun detaching => ?_, ?_⟩
  · have hDet : retiringClientDetaches c = true := by
      unfold retiringClientDetaches
      rcases detaching with h | h <;> simp [h]
    unfold detachOccurrences
    exact List.mem_filterMap.mpr ⟨(index, c.returnCode, reason), request, by simp [found, hDet]⟩
  · rw [settleQueue_clients_length]
    omega

theorem settleAndDrain_queueStateOK (params : Params) (inputs : QueueInputs) (before : Option State)
    (fuel : Nat) (q : QueueState) (blocked : Bool)
    (ok : QueueStateOK q.state q.queue) :
    (settleAndDrain params inputs before fuel q blocked).HoldsState QueueStateOK := by
  induction fuel generalizing q blocked with
  | zero =>
    unfold settleAndDrain
    dsimp only
    by_cases held : exitHeld params q = true
    · simp only [held, ↓reduceIte] <;> trivial
    simp only [held, Bool.false_eq_true, ↓reduceIte]
    exact holds_ite_result (settleQueue_queueStateOK params inputs q ok before)
      (settleQueue_queueStateOK params inputs q ok before)
  | succ fuel ih =>
    unfold settleAndDrain
    dsimp only
    by_cases order : (clientRetirementOrder q || exitHeld params q) = true
    · simp only [order, ↓reduceIte] <;> trivial
    simp only [order, Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    let sized := settleQueue params inputs q before
    cases result : OptionEffects.finishRenames (formatContext params (noteState sized).environment) sized.state
    case error => trivial
    rename_i renames
    dsimp only
    let settled : QueueState := rekeyAfter before sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue }
    let p := liveQueueParams params inputs (queueParams params inputs (noteState settled)) settled
    have okSized := settleQueue_queueStateOK params inputs q ok before
    have same : Queue.StructSame sized.queue settled.queue :=
      Queue.StructSame.trans (b := renames.recordNotices inputs.notes sized.queue) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        (rekeyAfter_structSame before sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue })
    have bound : Queue.QueueClientBound settled.state.clients.length settled.queue := by
      change Queue.QueueClientBound renames.state.clients.length settled.queue
      rw [renames.clients]
      exact okSized.2.2.of_structSame same
    have kept := structSame_queueOK ⟨okSized.1, okSized.2.1⟩ same
    have okSettled : QueueStateOK settled.state settled.queue := ⟨kept.1, kept.2, bound⟩
    generalize (if accessFinished q then retiredSessionClientPayloads p.given q (finishAccessExits q).state settled.state
      ((settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue).latestWindowClients
      (latestAfterRemoval (finishAccessExits q).state
        ((settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue).latestWindowClients) else []) = exitPayloads
    split
    · exact holds_ite_result okSettled okSettled
    · split
      · trivial
      · next afterAlerts hPost =>
        obtain ⟨_, hWfA, hCfgA⟩ := Queue.postAlerts_wellFormed _ _ _ afterAlerts okSettled.1 hPost
        have hClA : afterAlerts.state.clients = settled.state.clients := by
          unfold Queue.postAlerts at hPost
          obtain ⟨_, _, hRet⟩ := Queue.except_bind_ok hPost
          cases hRet
          exact clients_of_shape (Alerts.settleSelections_shape p.given ⟨settled.state, settled.queue.alerts, [], []⟩)
        have bA : Queue.QueueClientBound afterAlerts.state.clients.length afterAlerts.queue := by
          rw [hClA]
          exact (okSettled.2.2.postAlerts okSettled.1.idBound hPost).1
        have okA : QueueStateOK afterAlerts.state afterAlerts.queue := ⟨hWfA, hCfgA.trans okSettled.2.1, bA⟩
        split
        · trivial
        · next afterEvents hSub =>
          obtain ⟨_, hWfE, hCfgE⟩ := Queue.submitEvents_wellFormed _ _ _ afterEvents okA.1 hSub
          have hStE : afterEvents.state = afterAlerts.state := by
            unfold Queue.submitEvents at hSub
            obtain ⟨_, _, hRet⟩ := Queue.except_bind_ok hSub
            cases hRet; rfl
          have bE : Queue.QueueClientBound afterEvents.state.clients.length afterEvents.queue := by
            rw [hStE]
            exact okA.2.2.submitEvents okA.1.idBound hSub
          have okE : QueueStateOK afterEvents.state afterEvents.queue := ⟨hWfE, hCfgE.trans okA.2.1, bE⟩
          split
          · exact okE
          · split
            · next drained hRes =>
              have hDr := drainCommands_queueStateOK params inputs p p.fuel
                ⟨afterEvents, settled.keys, settled.clientKeys⟩ (Queue.startScan afterEvents.state) rfl rfl okE
              rw [hRes] at hDr
              exact withNotices_holdsState _ (ih _ false (queueStateOK_notices _ (rekeyAfter_queueStateOK hDr)))
            · next drained hRes =>
              have hDr := drainCommands_queueStateOK params inputs p p.fuel
                ⟨afterEvents, settled.keys, settled.clientKeys⟩ (Queue.startScan afterEvents.state) rfl rfl okE
              rw [hRes] at hDr
              exact withNotices_holdsState _ (ih _ true (queueStateOK_notices _ (rekeyAfter_queueStateOK hDr)))
            · trivial
            · trivial
            · trivial

theorem settleResult_queueStateOK (params : Params) (inputs : QueueInputs) (before : Option State)
    {out : QueueResult} (ok : out.HoldsState QueueStateOK) :
    (settleResult params inputs before out).HoldsState QueueStateOK := by
  cases out with
  | done q => exact settleAndDrain_queueStateOK params inputs before 16 q false ok
  | blocked q => exact settleAndDrain_queueStateOK params inputs before 16 q true ok
  | outside _ | rejected _ | exhausted => trivial

theorem checkQueueStores_queueStateOK {out : QueueResult}
    (ok : out.HoldsState QueueStateOK) : (checkQueueStores out).HoldsState QueueStateOK := by
  cases out with
  | done q =>
    change (QueueResult.HoldsState QueueStateOK (@ite _ _ (bufferInvariant q.queue.buffers) _ _))
    split
    · exact ok
    · trivial
  | blocked q =>
    change (QueueResult.HoldsState QueueStateOK (@ite _ _ (bufferInvariant q.queue.buffers) _ _))
    split
    · exact ok
    · trivial
  | outside reason => trivial
  | rejected _ => trivial
  | exhausted => trivial

theorem authorizeSubmission_state (q : Queue.QState) (first : Nat) :
    (authorizeSubmission q first).state = q.state := by
  unfold authorizeSubmission
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem authorizeSubmission_callerNone (q : Queue.QState) (first : Nat)
    (noCaller : q.queue.caller = none) :
    authorizeSubmission q first = q := by
  unfold authorizeSubmission
  simp [noCaller, Queue.clientAt]

theorem get_mem [BEq α] [LawfulBEq α] {xs : List (α × β)} {k : α} {v : β}
    (h : Queue.get xs k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [Queue.get] at h
  | cons pair rest ih =>
    obtain ⟨a, b⟩ := pair
    by_cases hEq : a = k
    · subst hEq; simp [Queue.get] at h; subst h; exact List.mem_cons_self ..
    · have hb : (a == k) = false := beq_false_of_ne hEq
      have hTail : Queue.get rest k = some v := by simpa [Queue.get, hb] using h
      exact List.mem_cons_of_mem _ (ih hTail)

theorem mkItems_ids_ge (q : Queue.QueueData) (client : Option Nat) (ctx : Nat) (bodies : List Queue.Body) :
    ∀ item ∈ (Queue.mkItems q client ctx bodies).2, q.nextId ≤ item.id := by
  intro item hm
  unfold Queue.mkItems at hm
  dsimp only at hm
  obtain ⟨pair, hPair, rfl⟩ := List.mem_map.mp hm
  have hZ := List.mem_zipIdx hPair
  exact hZ.1

theorem mkItems_nextId_ge (q : Queue.QueueData) (client : Option Nat) (ctx : Nat) (bodies : List Queue.Body) :
    q.nextId ≤ (Queue.mkItems q client ctx bodies).1.nextId :=
  Nat.le_add_right _ _

theorem mkItems_queues (q : Queue.QueueData) (client : Option Nat) (ctx : Nat) (bodies : List Queue.Body) :
    (Queue.mkItems q client ctx bodies).1.queues = q.queues := rfl

theorem filter_append_lt_first (d : Queue.QueueData) (client : Option Nat) (sid first : Nat)
    (bodies : List Queue.Body) (hBound : ∀ item ∈ d.allItems, item.id < first)
    (hFirst : first ≤ d.nextId) :
    (Queue.items (Queue.append d client sid bodies) client).filter (fun item => item.id < first) =
      Queue.items d client := by
  have hItems : Queue.items (Queue.append d client sid bodies) client =
      Queue.items d client ++ (Queue.mkItems d client sid bodies).2 := by
    simp [Queue.append, Queue.setItems, Queue.items, Queue.get_put_same, mkItems_queues]
  rw [hItems, List.filter_append]
  have hOld : (Queue.items d client).filter (fun item => item.id < first) = Queue.items d client := by
    apply List.filter_eq_self.mpr
    intro item hm
    have hAll : item ∈ d.allItems := by
      unfold Queue.items at hm
      cases hg : Queue.get d.queues client with
      | none => simp [hg] at hm
      | some xs =>
        simp only [hg, Option.getD_some] at hm
        exact List.mem_flatMap.mpr ⟨(client, xs), get_mem hg, hm⟩
    exact decide_eq_true (hBound item hAll)
  have hNew : ((Queue.mkItems d client sid bodies).2).filter (fun item => item.id < first) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro item hm
    have hGe := mkItems_ids_ge d client sid bodies item hm
    simp only [decide_eq_true_eq]
    omega
  rw [hOld, hNew, List.append_nil]

theorem put_same_allItems (entries : List (Option Nat × List Queue.Item)) (key : Option Nat)
    (nodup : (entries.map Prod.fst).Nodup) :
    ((Queue.put entries key (Queue.get entries key |>.getD [])).flatMap Prod.snd) =
      entries.flatMap Prod.snd := by
  induction entries with
  | nil => simp [Queue.put, Queue.get]
  | cons pair rest ih =>
    obtain ⟨k, xs⟩ := pair
    obtain ⟨_, hRest⟩ := List.nodup_cons.mp nodup
    by_cases hEq : k = key
    · subst hEq
      simp [Queue.put, Queue.get]
    · have hBeq : (k == key) = false := beq_false_of_ne hEq
      have hGet : Queue.get ((k, xs) :: rest) key = Queue.get rest key := by
        simp [Queue.get, hBeq]
      rw [hGet]
      simp only [Queue.put, hBeq, Bool.false_eq_true, ite_false, List.flatMap_cons]
      rw [ih hRest]

theorem put_same_queues_mem (entries : List (Option Nat × List Queue.Item)) (key : Option Nat)
    (nodup : (entries.map Prod.fst).Nodup) :
    ∀ entry ∈ Queue.put entries key (Queue.get entries key |>.getD []),
      entry ∈ entries ∨ entry = (key, []) := by
  induction entries with
  | nil =>
    intro entry hm
    simp only [Queue.put, Queue.get, List.find?_nil, Option.map_none, Option.getD_none, List.mem_singleton] at hm
    exact Or.inr hm
  | cons pair rest ih =>
    obtain ⟨k, xs⟩ := pair
    obtain ⟨_, hRest⟩ := List.nodup_cons.mp nodup
    by_cases hEq : k = key
    · subst hEq
      intro entry hm
      simpa [Queue.put, Queue.get] using Or.inl hm
    · have hBeq : (k == key) = false := beq_false_of_ne hEq
      have hGet : Queue.get ((k, xs) :: rest) key = Queue.get rest key := by
        simp [Queue.get, hBeq]
      rw [hGet]
      intro entry hm
      simp only [Queue.put, hBeq, Bool.false_eq_true, ite_false, List.mem_cons] at hm
      rcases hm with rfl | hTail
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih hRest entry hTail with hIn | hEmpty
        · exact Or.inl (List.mem_cons_of_mem _ hIn)
        · exact Or.inr hEmpty

theorem put_same_mem_queues (entries : List (Option Nat × List Queue.Item)) (key : Option Nat)
    (nodup : (entries.map Prod.fst).Nodup) :
    ∀ entry ∈ entries, entry ∈ Queue.put entries key (Queue.get entries key |>.getD []) := by
  induction entries with
  | nil => intro entry hm; cases hm
  | cons pair rest ih =>
    obtain ⟨k, xs⟩ := pair
    obtain ⟨_, hRest⟩ := List.nodup_cons.mp nodup
    by_cases hEq : k = key
    · subst hEq
      intro entry hm
      simpa [Queue.put, Queue.get] using hm
    · have hBeq : (k == key) = false := beq_false_of_ne hEq
      have hGet : Queue.get ((k, xs) :: rest) key = Queue.get rest key := by
        simp [Queue.get, hBeq]
      rw [hGet]
      intro entry hm
      simp only [Queue.put, hBeq, Bool.false_eq_true, ite_false, List.mem_cons] at hm ⊢
      rcases hm with rfl | hTail
      · exact Or.inl rfl
      · exact Or.inr (ih hRest entry hTail)

theorem put_same_findSome (entries : List (Option Nat × List Queue.Item)) (key : Option Nat)
    (nodup : (entries.map Prod.fst).Nodup) (f : Queue.Item → Bool) :
    (Queue.put entries key (Queue.get entries key |>.getD [])).findSome? (fun p => p.2.find? f) =
      entries.findSome? (fun p => p.2.find? f) := by
  induction entries with
  | nil => simp [Queue.put, Queue.get]
  | cons pair rest ih =>
    obtain ⟨k, xs⟩ := pair
    obtain ⟨_, hRest⟩ := List.nodup_cons.mp nodup
    by_cases hEq : k = key
    · subst hEq
      simp [Queue.put, Queue.get]
    · have hBeq : (k == key) = false := beq_false_of_ne hEq
      have hGet : Queue.get ((k, xs) :: rest) key = Queue.get rest key := by
        simp [Queue.get, hBeq]
      rw [hGet]
      simp only [Queue.put, hBeq, Bool.false_eq_true, ite_false, List.findSome?_cons]
      cases xs.find? f <;> simp [ih hRest]

theorem put_keys_nodup (entries : List (Option Nat × List Queue.Item)) (key : Option Nat)
    (xs : List Queue.Item) (nodup : (entries.map Prod.fst).Nodup) :
    ((Queue.put entries key xs).map Prod.fst).Nodup := by
  induction entries with
  | nil => simp [Queue.put]
  | cons pair rest ih =>
    obtain ⟨k, ys⟩ := pair
    obtain ⟨hNotMem, hRest⟩ := List.nodup_cons.mp nodup
    by_cases hEq : k = key
    · subst hEq
      simpa [Queue.put] using nodup
    · have hBeq : (k == key) = false := beq_false_of_ne hEq
      simp only [Queue.put, hBeq, Bool.false_eq_true, ite_false, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hRest⟩
      intro hIn
      have hSub : ∀ a ∈ (Queue.put rest key xs).map Prod.fst, a ∈ rest.map Prod.fst ∨ a = key := by
        clear hIn hNotMem hRest nodup ih
        induction rest with
        | nil => intro a ha; simp [Queue.put] at ha; exact Or.inr ha
        | cons p2 r2 ih2 =>
          intro a ha
          by_cases he : p2.1 = key
          · subst he; simp [Queue.put] at ha; exact Or.inl (by simpa using ha)
          · have hb : (p2.1 == key) = false := beq_false_of_ne he
            simp only [Queue.put, hb, Bool.false_eq_true, ite_false, List.map_cons, List.mem_cons] at ha
            rcases ha with rfl | ht
            · exact Or.inl (List.mem_cons_self ..)
            · rcases ih2 a ht with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · exact Or.inr h2
      rcases hSub k hIn with hMem | hEq'
      · exact hNotMem hMem
      · exact hEq hEq'

theorem resetAfterAppend_wellFormed (d : Queue.QueueData) (client : Option Nat) (sid first : Nat)
    (bodies : List Queue.Body) (wf : d.WellFormed)
    (hBound : ∀ item ∈ d.allItems, item.id < first) (hFirst : first ≤ d.nextId) :
    let appended := Queue.append d client sid bodies
    let prior := Queue.setItems appended client
      ((Queue.items appended client).filter (fun item => item.id < first))
    prior.WellFormed ∧ prior.cfgFinished = d.cfgFinished := by
  dsimp only
  rw [filter_append_lt_first d client sid first bodies hBound hFirst]
  let prior := Queue.setItems (Queue.append d client sid bodies) client (Queue.items d client)
  have hQ : prior.queues = Queue.put d.queues client (Queue.items d client) := by
    simp only [prior, Queue.setItems, Queue.append, mkItems_queues]
    exact Queue.put_put_same d.queues client _ _
  have hAll : prior.allItems = d.allItems := by
    change prior.queues.flatMap Prod.snd = d.queues.flatMap Prod.snd
    rw [hQ]
    exact put_same_allItems d.queues client wf.queueKeys
  have hItemAt : ∀ id, Queue.itemAt prior id = Queue.itemAt d id := by
    intro id
    change prior.queues.findSome? _ = d.queues.findSome? _
    rw [hQ]
    exact put_same_findSome d.queues client wf.queueKeys _
  have hNext : d.nextId ≤ prior.nextId := by
    change d.nextId ≤ (Queue.mkItems d client sid bodies).1.nextId
    exact mkItems_nextId_ge d client sid bodies
  have hOpen : ∀ k, prior.openSources k = d.openSources k := by
    intro k
    unfold Queue.QueueData.openSources
    rw [hAll]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [hAll]; exact wf.distinct
  · rw [hAll]; exact wf.contexts
  · intro name ch hCh id hId
    rw [hItemAt]
    exact wf.waiters name ch hCh id hId
  · intro job hJ hBg
    rw [hItemAt]
    exact wf.foreground job hJ hBg
  · intro key
    rw [hOpen]
    exact wf.sourceDepth key
  · intro waiter hW
    rw [hItemAt]
    exact wf.events waiter hW
  · rw [hQ]; exact put_keys_nodup d.queues client _ wf.queueKeys
  · exact wf.channelKeys
  · intro item hm
    rw [hAll] at hm
    exact Nat.lt_of_lt_of_le (wf.idBound item hm) hNext
  · exact wf.jobIds
  · intro job hm
    exact Nat.lt_of_lt_of_le (wf.jobBound job hm) hNext
  · exact wf.jobContexts
  · intro entry hm item hi
    rw [hQ] at hm
    rcases put_same_queues_mem d.queues client wf.queueKeys entry hm with hIn | hEmpty
    · exact wf.tailFresh entry hIn item hi
    · rw [hEmpty] at hi; cases hi
  · rw [hAll]; exact wf.nonFreshCommand
  · exact wf.uniqueWaits
  · intro job hJ batch hW
    obtain ⟨hBg, entry, hE, hP, hT⟩ := wf.sourceJobs job hJ batch hW
    refine ⟨hBg, entry, ?_, hP, hT⟩
    rw [hQ]
    exact put_same_mem_queues d.queues client wf.queueKeys entry hE

theorem authorizeAppend_queueOK (st : State) (d : Queue.QueueData) (client : Option Nat) (sid first : Nat)
    (bodies : List Queue.Body) (ok : QueueOK d) (hCaller : d.caller = client)
    (hBound : ∀ item ∈ d.allItems, item.id < first) (hFirst : first ≤ d.nextId)
    (okApp : QueueOK (Queue.append d client sid bodies)) :
    QueueOK (authorizeSubmission ⟨st, Queue.append d client sid bodies⟩ first).queue := by
  unfold authorizeSubmission
  dsimp only
  have hC : (Queue.append d client sid bodies).caller = client := hCaller
  rw [hC]
  split
  · exact okApp
  · split
    · exact okApp
    · rename_i peer _ msg _
      obtain ⟨hWfP, hCfgP⟩ := resetAfterAppend_wellFormed d client sid first bodies ok.1 hBound hFirst
      obtain ⟨hWfA, hCfgA, _⟩ := Queue.append_wf ((Queue.wellFormedWith_none_iff _).mpr hWfP)
        client first [.callback (.parseError msg false)]
        (by intro b hb c hbc; simp only [List.mem_singleton] at hb; subst hb; cases hbc)
        (by intro b hb o hbo; simp only [List.mem_singleton] at hb; subst hb; cases hbo)
      exact ⟨(Queue.wellFormedWith_none_iff _).mp hWfA, hCfgA.trans (hCfgP.trans ok.2)⟩

theorem parseInto_caller (p : Queue.Params) (ctx : Parse.Ctx) (q : Queue.QueueData)
    (verbose : Bool) (text : Bytes) :
    (Queue.parseInto p ctx q verbose text).1.caller = q.caller := rfl

theorem authorizeSubmit_queueOK (p : Queue.Params) (q : QueueState) (client : Option Nat)
    (text : Bytes) (ok : QueueOK q.queue) {cli : Bool} :
    let clear := clearOutput q client cli
    let control := (Queue.clientAt q.state client).any Client.control
    QueueOK (authorizeSubmission (Queue.submit p clear.toQState client text { control }) q.queue.nextId).queue := by
  dsimp only
  let clear := clearOutput q client cli
  let control := (Queue.clientAt q.state client).any Client.control
  have okClear : QueueOK clear.queue := structSame_queueOK ok (clearOutput_structSame q client cli)
  obtain ⟨hWfSub, hCfgSub⟩ := Queue.submit_wellFormed p clear.toQState client text { control } okClear.1
  unfold Queue.submit at hWfSub hCfgSub ⊢
  dsimp only at hWfSub hCfgSub ⊢
  let current := Queue.validCurrent (toFind p.given q.state) ({ control } : Queue.Context).current
  let pctx := { p.parseContext q.state { client := client, current := current } current with
    file := none, firstLine := 0,
    flags := { (p.parseContext q.state { client := client, current := current } current).flags with oneGroup := true } }
  have hPS := Queue.parseInto_structSame p pctx clear.queue false text
  let parsed := Queue.parseInto p pctx clear.queue false text
  have hWf1 : parsed.1.WellFormedWith none :=
    ((Queue.wellFormedWith_none_iff clear.queue).mpr okClear.1).of_structSame hPS
  let ctx' := Queue.submissionContext p client
    { control, current, savedTarget := Queue.saveContextTarget q.state current }
  obtain ⟨hWf2, _, _, hCfg2⟩ := Queue.freshContext_wf hWf1 ctx'
  let fc := Queue.freshContext parsed.1 ctx'
  have hFirst : q.queue.nextId ≤ fc.1.nextId := by
    change q.queue.nextId ≤ parsed.1.nextId + 1
    rw [hPS.nextId]
    exact Nat.le_succ _
  have hBound : ∀ item ∈ fc.1.allItems, item.id < q.queue.nextId := by
    intro item hm
    have hAllEq : fc.1.allItems = q.queue.allItems := by
      change parsed.1.allItems = q.queue.allItems
      unfold Queue.QueueData.allItems
      rw [hPS.queues]
      rfl
    rw [hAllEq] at hm
    exact ok.1.idBound item hm
  have hCallerEq : fc.1.caller = client := parseInto_caller p pctx clear.queue false text
  have okFc : QueueOK fc.1 := ⟨(Queue.wellFormedWith_none_iff _).mp hWf2, hCfg2.trans (hPS.cfgFinished.trans okClear.2)⟩
  exact authorizeAppend_queueOK q.state fc.1 client fc.2 q.queue.nextId _ okFc hCallerEq hBound hFirst
    ⟨hWfSub, hCfgSub.trans okClear.2⟩

theorem authorizeSubmitArgv_queueOK (p : Queue.Params) (q : QueueState) (client : Option Nat)
    (argv : List Bytes) (ok : QueueOK q.queue) {cli : Bool} :
    let clear := clearOutput q client cli
    QueueOK (authorizeSubmission (Queue.submitArgv p clear.toQState client argv) q.queue.nextId).queue := by
  dsimp only
  let clear := clearOutput q client cli
  have okClear : QueueOK clear.queue := structSame_queueOK ok (clearOutput_structSame q client cli)
  obtain ⟨hWfSub, hCfgSub⟩ := Queue.submitArgv_wellFormed p clear.toQState client argv okClear.1
  unfold Queue.submitArgv at hWfSub hCfgSub ⊢
  dsimp only [QueueState.toQState] at hWfSub hCfgSub ⊢
  let b := p.parseContext clear.state { client := client } {}
  generalize p.build
    { home := b.home, userHomes := b.userHomes, aliases := b.aliases, expand := b.expand,
      file := none, firstLine := 0,
      flags := { parseOnly := b.flags.parseOnly, noAlias := b.flags.noAlias, oneGroup := true } }
    clear.queue.env clear.queue.nextGroup (Parse.splitArguments 0 argv) = res at hWfSub hCfgSub ⊢
  cases res with
  | ok pair =>
    obtain ⟨cmds, cursor⟩ := pair
    let d1 : Queue.QueueData := { clear.queue with env := cursor.env, nextGroup := cursor.nextGroup }
    have hS : Queue.StructSame clear.queue d1 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    have hWf1 : d1.WellFormedWith none := ((Queue.wellFormedWith_none_iff clear.queue).mpr okClear.1).of_structSame hS
    obtain ⟨hWf2, _, _, hCfg2⟩ := Queue.freshContext_wf hWf1 (Queue.submissionContext p client {})
    let fc := Queue.freshContext d1 (Queue.submissionContext p client {})
    have hFirst : q.queue.nextId ≤ fc.1.nextId := Nat.le_succ _
    have hBound : ∀ item ∈ fc.1.allItems, item.id < q.queue.nextId := fun item hm => ok.1.idBound item hm
    have okFc : QueueOK fc.1 := ⟨(Queue.wellFormedWith_none_iff _).mp hWf2, hCfg2.trans okClear.2⟩
    exact authorizeAppend_queueOK clear.state fc.1 client fc.2 q.queue.nextId _ okFc rfl hBound hFirst
      ⟨hWfSub, hCfgSub.trans okClear.2⟩
  | error pair =>
    obtain ⟨error, env⟩ := pair
    let d1 : Queue.QueueData := { clear.queue with env }
    have hS : Queue.StructSame clear.queue d1 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    have hWf1 : d1.WellFormedWith none := ((Queue.wellFormedWith_none_iff clear.queue).mpr okClear.1).of_structSame hS
    obtain ⟨hWf2, _, _, hCfg2⟩ := Queue.freshContext_wf hWf1 (Queue.submissionContext p client {})
    let fc := Queue.freshContext d1 (Queue.submissionContext p client {})
    have hFirst : q.queue.nextId ≤ fc.1.nextId := Nat.le_succ _
    have hBound : ∀ item ∈ fc.1.allItems, item.id < q.queue.nextId := fun item hm => ok.1.idBound item hm
    have okFc : QueueOK fc.1 := ⟨(Queue.wellFormedWith_none_iff _).mp hWf2, hCfg2.trans okClear.2⟩
    exact authorizeAppend_queueOK clear.state fc.1 client fc.2 q.queue.nextId _ okFc rfl hBound hFirst
      ⟨hWfSub, hCfgSub.trans okClear.2⟩

theorem runText_wellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (text : Bytes)
    (wf : Server.WellFormed q.state) : FullQueueWF (runText params inputs q client text) := by
  apply checkQueueStores_wellFormed
  apply settleResult_preserves
  apply drainCommands_preserves
  rw [authorizeSubmission_state]
  exact wf

theorem runText_queueWellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (text : Bytes) (ok : QueueOK q.queue) :
    (runText params inputs q client text).HoldsQueue QueueOK := by
  apply checkQueueStores_queueWellFormed
  apply settleResult_queueWellFormed
  apply drainCommands_queueWellFormed
  exact authorizeSubmit_queueOK _ q client text ok

theorem submit_plain (p : Queue.Params) (q : Queue.QState) (client : Option Nat)
    (text : Bytes) (argv : List Bytes)
    (noControl : (Queue.clientAt q.state client).any (·.control) = false)
    (plain : let ctx := p.parseContext q.state { client := client } {}
      let ctx := { ctx with
        file := none
        firstLine := 0
        flags := { ctx.flags with oneGroup := true } }
      Parse.parseText ctx q.queue.env (Parse.Lex.cString text) =
        ⟨Parse.splitArguments 0 argv, q.queue.env, none⟩) :
    Queue.submit p q client text = Queue.submitArgv p q client argv := by
  have current : Queue.validCurrent (toFind p.given q.state) {} = {} := by
    simp [Queue.validCurrent, Find.validState]
  have saved : Queue.saveContextTarget q.state {} = none := rfl
  unfold Queue.submit Queue.submitArgv Queue.parseInto Queue.parseText
  dsimp only
  rw [current]
  simp only [saved, Option.or_self, plain, noControl, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, List.append_nil]
  split <;> simp_all only

theorem text_run_agree (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (text : Bytes) (argv : List Bytes)
    (noControl : (Queue.clientAt q.state client).any (·.control) = false)
    (plain : let p := queueParams params inputs (noteState q)
      let ctx := p.parseContext q.state { client := client } {}
      let ctx := { ctx with
        file := none
        firstLine := 0
        flags := { ctx.flags with oneGroup := true } }
      Parse.parseText ctx q.queue.env (Parse.Lex.cString text) =
        ⟨Parse.splitArguments 0 argv, q.queue.env, none⟩) :
    runText params inputs q client text = runArgv params inputs q client argv := by
  unfold runText runArgv
  rw [noControl]
  exact congrArg (fun submitted => checkQueueStores
    (settleResult params inputs (some q.state) (runSubmitted params inputs (queueParams params inputs (noteState q)) submitted q.keys q.queue.nextId false q.clientKeys)))
    (submit_plain _ (clearOutput q client client.isNone).toQState _ _ _ noControl plain)

theorem runArgv_wellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (argv : List Bytes)
    (wf : Server.WellFormed q.state) : FullQueueWF (runArgv params inputs q client argv) := by
  apply checkQueueStores_wellFormed
  apply settleResult_preserves
  apply drainCommands_preserves
  rw [authorizeSubmission_state]
  exact wf

theorem runArgv_queueWellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (argv : List Bytes) (ok : QueueOK q.queue) :
    (runArgv params inputs q client argv).HoldsQueue QueueOK := by
  apply checkQueueStores_queueWellFormed
  apply settleResult_queueWellFormed
  apply drainCommands_queueWellFormed
  exact authorizeSubmitArgv_queueOK _ q client argv ok

theorem runLockEvent_wellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (event : LockEvent)
    (wf : Server.WellFormed q.state) : FullQueueWF (runLockEvent params inputs q event) := by
  unfold runLockEvent
  dsimp only
  split
  all_goals first
    | trivial
    | (apply checkQueueStores_wellFormed
       apply settleResult_preserves
       exact (lockEventResult _ _ _).reply.change.wellFormed wf)

theorem runLockEvent_queueWellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (event : LockEvent) (ok : QueueOK q.queue) :
    (runLockEvent params inputs q event).HoldsQueue QueueOK := by
  unfold runLockEvent
  dsimp only
  split
  all_goals first
    | trivial
    | (apply checkQueueStores_queueWellFormed
       apply settleResult_queueWellFormed
       refine ⟨(Queue.wellFormedWith_none_iff _).mp
         (((Queue.wellFormedWith_none_iff _).mpr ok.1).of_structSame
           ((clearOutput_structSame q none).trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)), ok.2⟩)

theorem runAlertInput_wellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (input : Alerts.Input) (wf : Server.WellFormed q.state) :
    FullQueueWF (runAlertInput params inputs q input) := by
  unfold runAlertInput
  dsimp only
  split
  · trivial
  · next submitted hSub =>
    have hSh := Queue.submitInput_shape _ (clearOutput q none).toQState input submitted hSub
    have wfSub : Server.WellFormed submitted.state :=
      (Alerts.shape_wellFormed _).mp (hSh.symm ▸ (Alerts.shape_wellFormed q.state).mpr wf)
    apply checkQueueStores_wellFormed
    apply settleResult_preserves
    apply drainCommands_preserves
    rw [authorizeSubmission_state]
    exact wfSub

theorem resetUnchanged_wellFormed (q : Queue.QueueData) (client : Option Nat) (wf : q.WellFormed) :
    (Queue.setItems q client (Queue.items q client)).WellFormed ∧
    (Queue.setItems q client (Queue.items q client)).cfgFinished = q.cfgFinished := by
  let prior := Queue.setItems q client (Queue.items q client)
  have hQ : prior.queues = Queue.put q.queues client (Queue.items q client) := rfl
  have hAll : prior.allItems = q.allItems := by
    change prior.queues.flatMap Prod.snd = q.queues.flatMap Prod.snd
    rw [hQ]
    exact put_same_allItems q.queues client wf.queueKeys
  have hItemAt : ∀ id, Queue.itemAt prior id = Queue.itemAt q id := by
    intro id
    change prior.queues.findSome? _ = q.queues.findSome? _
    rw [hQ]
    exact put_same_findSome q.queues client wf.queueKeys _
  have hOpen : ∀ k, prior.openSources k = q.openSources k := by
    intro k; unfold Queue.QueueData.openSources; rw [hAll]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [hAll]; exact wf.distinct
  · rw [hAll]; exact wf.contexts
  · intro name ch hCh id hId; rw [hItemAt]; exact wf.waiters name ch hCh id hId
  · intro job hJ hBg; rw [hItemAt]; exact wf.foreground job hJ hBg
  · intro key; rw [hOpen]; exact wf.sourceDepth key
  · intro waiter hW; rw [hItemAt]; exact wf.events waiter hW
  · rw [hQ]; exact put_keys_nodup q.queues client _ wf.queueKeys
  · exact wf.channelKeys
  · intro item hm; rw [hAll] at hm; exact wf.idBound item hm
  · exact wf.jobIds
  · exact wf.jobBound
  · exact wf.jobContexts
  · intro entry hm item hi
    rw [hQ] at hm
    rcases put_same_queues_mem q.queues client wf.queueKeys entry hm with hIn | hEmpty
    · exact wf.tailFresh entry hIn item hi
    · rw [hEmpty] at hi; cases hi
  · rw [hAll]; exact wf.nonFreshCommand
  · exact wf.uniqueWaits
  · intro job hJ batch hW
    obtain ⟨hBg, entry, hE, hP, hT⟩ := wf.sourceJobs job hJ batch hW
    refine ⟨hBg, entry, ?_, hP, hT⟩
    rw [hQ]
    exact put_same_mem_queues q.queues client wf.queueKeys entry hE

theorem authorizeSubmission_noNewClientItems (submitted : Queue.QState) (first : Nat)
    (ok : QueueOK submitted.queue)
    (noNew : ∀ c, submitted.queue.caller = some c →
      ∀ item ∈ Queue.items submitted.queue (some c), item.id < first) :
    QueueOK (authorizeSubmission submitted first).queue := by
  unfold authorizeSubmission
  dsimp only
  cases hC : submitted.queue.caller with
  | none => simp [Queue.clientAt] at *; exact ok
  | some c =>
    cases hAt : Queue.clientAt submitted.state (some c) with
    | none => exact ok
    | some peer =>
      simp only [hAt]
      split
      · exact ok
      · rename_i msg _
        have hFilt : (Queue.items submitted.queue (some c)).filter (fun item => item.id < first) =
            Queue.items submitted.queue (some c) := by
          apply List.filter_eq_self.mpr
          intro item hm
          exact decide_eq_true (noNew c hC item hm)
        rw [hFilt]
        obtain ⟨hWfP, hCfgP⟩ := resetUnchanged_wellFormed submitted.queue (some c) ok.1
        obtain ⟨hWfA, hCfgA, _⟩ := Queue.append_wf ((Queue.wellFormedWith_none_iff _).mpr hWfP)
          (some c) first [.callback (.parseError msg false)]
          (by intro b hb k hk; simp only [List.mem_singleton] at hb; subst hb; cases hk)
          (by intro b hb o ho; simp only [List.mem_singleton] at hb; subst hb; cases ho)
        exact ⟨(Queue.wellFormedWith_none_iff _).mp hWfA, hCfgA.trans (hCfgP.trans ok.2)⟩

theorem clientItems_lt_of_wf {q : Queue.QueueData} (wf : q.WellFormed) (c : Nat) :
    ∀ item ∈ Queue.items q (some c), item.id < q.nextId := by
  intro item hm
  unfold Queue.items at hm
  cases hg : Queue.get q.queues (some c) with
  | none => simp [hg] at hm
  | some xs =>
    simp only [hg, Option.getD_some] at hm
    exact wf.idBound item (List.mem_flatMap.mpr ⟨(some c, xs), get_mem hg, hm⟩)

theorem items_append_none (q : Queue.QueueData) (ctx : Nat) (bodies : List Queue.Body) (c : Nat) :
    Queue.items (Queue.append q none ctx bodies) (some c) = Queue.items q (some c) := by
  have hNe : (none : Option Nat) ≠ some c := by intro h; cases h
  unfold Queue.append Queue.setItems Queue.items
  dsimp only
  rw [Queue.get_put_ne _ _ _ _ hNe, mkItems_queues]

theorem items_changePhase_ids (q : Queue.QueueData) (id : Nat) (phase : Queue.Phase) (key : Option Nat) :
    ∀ item ∈ Queue.items (Queue.changePhase q id phase) key,
      ∃ old ∈ Queue.items q key, old.id = item.id := by
  intro item hm
  unfold Queue.items at hm ⊢
  unfold Queue.changePhase at hm
  have hGet : ∀ (qs : List (Option Nat × List Queue.Item)),
      Queue.get (qs.map fun (k, list) =>
        (k, list.map fun it => if it.id == id then { it with phase } else it)) key =
      (Queue.get qs key).map (List.map fun it => if it.id == id then { it with phase } else it) := by
    intro qs
    induction qs with
    | nil => rfl
    | cons entry rest ih =>
      obtain ⟨k, xs⟩ := entry
      by_cases h : k = key
      · subst h; simp [Queue.get]
      · have hb : (k == key) = false := beq_false_of_ne h
        simpa [Queue.get, hb] using ih
  dsimp only at hm
  rw [hGet] at hm
  cases hg : Queue.get q.queues key with
  | none => simp [hg] at hm
  | some xs =>
    simp only [hg, Option.map_some, Option.getD_some] at hm ⊢
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hm
    refine ⟨orig, hOrig, ?_⟩
    split <;> rfl

theorem items_continueItems_ids (q : Queue.QueueData) (ids : List Nat) (key : Option Nat) :
    ∀ item ∈ Queue.items (Queue.continueItems q ids) key,
      ∃ old ∈ Queue.items q key, old.id = item.id := by
  have hFold : ∀ (xs : List Nat) (acc : Queue.QueueData) (item : Queue.Item),
      item ∈ Queue.items (xs.foldl (fun d i => Queue.changePhase d i .continued) acc) key →
      ∃ old ∈ Queue.items acc key, old.id = item.id := by
    intro xs
    induction xs with
    | nil => intro acc item hm; exact ⟨item, hm, rfl⟩
    | cons i rest ih =>
      intro acc item hm
      obtain ⟨mid, hMid, hEq⟩ := ih (Queue.changePhase acc i .continued) item hm
      obtain ⟨old, hOld, hId⟩ := items_changePhase_ids acc i .continued key mid hMid
      exact ⟨old, hOld, hId.trans hEq⟩
  exact hFold ids q

theorem except_bind_eq_ok {e : Except ε α} {f : α → Except ε β} {b : β}
    (h : (e >>= f) = .ok b) : ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem foldlM_except_inv {P : σ → Prop} (f : σ → α → Except ε σ)
    (step : ∀ s a s', P s → f s a = .ok s' → P s') :
    ∀ (xs : List α) (s out : σ), P s → xs.foldlM f s = .ok out → P out := by
  intro xs
  induction xs with
  | nil => intro s out hp h; cases h; exact hp
  | cons a rest ih =>
    intro s out hp h
    obtain ⟨mid, h1, h2⟩ := except_bind_eq_ok h
    exact ih mid out (step s a mid hp h1) h2

theorem enqueueHook_none_clientItems (p : Queue.Params) (st : State) (q out : Queue.QueueData)
    (name : Bytes) (target : Find.FindState) (formats : Hooks.Fields)
    (onlyOwner : Option Options.Node) (expandText : Bool)
    (ran : Queue.enqueueHook p st q name target formats none onlyOwner expandText = .ok out) :
    ∀ c, Queue.items out (some c) = Queue.items q (some c) := by
  have hP : ∀ (parseCtx : Parse.Ctx) (qd : Queue.QueueData) (tx : Bytes) (c : Nat),
      Queue.items (Queue.parseInto p parseCtx qd false tx).1 (some c) = Queue.items qd (some c) := by
    intro parseCtx qd tx c
    have hS := Queue.parseInto_structSame p parseCtx qd false tx
    unfold Queue.items; rw [hS.queues]
  unfold Queue.enqueueHook at ran
  cases onlyOwner <;>
  · dsimp only at ran
    split at ran
    · obtain ⟨res, hF, hRet⟩ := except_bind_eq_ok ran
      cases hRet
      have hInv := foldlM_except_inv
        (P := fun (acc : Queue.QueueData × Option Nat) =>
          acc.2 = none ∧ ∀ c, Queue.items acc.1 (some c) = Queue.items q (some c))
        _ (fun s a s' hs hStep => by
          obtain ⟨d, tail⟩ := s
          obtain ⟨hTail, hD⟩ := hs
          subst hTail
          dsimp only at hStep
          cases hExpFlag : expandText with
          | true =>
            simp only [hExpFlag, ite_true] at hStep
            split at hStep
            · cases hStep
            · simp only [Bind.bind, Except.bind] at hStep
              split at hStep
              · split at hStep
                · cases hStep; exact ⟨rfl, fun c => (hP _ d _ c).trans (hD c)⟩
                · cases hStep
              · cases hStep; exact ⟨rfl, fun c => (items_append_none _ _ _ c).trans ((hP _ d _ c).trans (hD c))⟩
          | false =>
            simp only [hExpFlag, Bool.false_eq_true, ite_false, Bind.bind, Except.bind] at hStep
            split at hStep
            · split at hStep
              · cases hStep
                split
                · exact ⟨rfl, hD⟩
                · exact ⟨rfl, fun c => (hP _ d _ c).trans (hD c)⟩
              · cases hStep
            · cases hStep
              split
              · exact ⟨rfl, fun c => (items_append_none d _ _ c).trans (hD c)⟩
              · exact ⟨rfl, fun c => (items_append_none _ _ _ c).trans ((hP _ d _ c).trans (hD c))⟩)
        _ _ res ⟨rfl, fun _ => rfl⟩ hF
      exact hInv.2
    · cases ran; intro _; rfl

theorem notifyEventWaiters_clientIds (p : Queue.Params) (st : State) (q out : Queue.QueueData)
    (ev : Hooks.Payload) (ran : Queue.notifyEventWaiters p st q ev = .ok out) :
    ∀ c item, item ∈ Queue.items out (some c) → ∃ old ∈ Queue.items q (some c), old.id = item.id := by
  unfold Queue.notifyEventWaiters at ran
  obtain ⟨outP, hF, hRet⟩ := except_bind_eq_ok ran
  cases hRet
  have hPrint : ∀ (fs : List (Bytes × Bytes)) (qd : Queue.QueueData) (cl : Option Nat) (c : Nat),
      Queue.items (fs.foldl (fun q (pair : Bytes × Bytes) => Queue.print st q cl (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd) (some c) =
        Queue.items qd (some c) := by
    intro fs
    induction fs with
    | nil => intro qd cl c; rfl
    | cons f rs ih =>
      intro qd cl c
      refine (ih _ cl c).trans ?_
      have hS := Queue.print_structSame st qd cl (f.1 ++ ([61] : Bytes) ++ f.2)
      unfold Queue.items; rw [hS.queues]
  exact foldlM_except_inv
    (P := fun (acc : Queue.QueueData × List Queue.EventWaiter) =>
      ∀ c item, item ∈ Queue.items acc.1 (some c) → ∃ old ∈ Queue.items q (some c), old.id = item.id)
    _ (fun acc w mid hAcc hStep => by
      obtain ⟨qd, kept⟩ := acc
      dsimp only at hStep
      split at hStep
      · cases hStep; exact hAcc
      · have hQ1 : ∀ c, Queue.items (if w.verbose = true then (Queue.eventPrintFields ev).foldl
            (fun q pair => Queue.print st q ((Queue.itemAt qd w.item).bind Queue.Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd
            else qd) (some c) = Queue.items qd (some c) := by
          intro c
          split
          · exact hPrint _ qd _ c
          · rfl
        have hFinish : ∀ (e : Except Bytes Bool),
            (e >>= fun ok => if ok = true then pure (Queue.continueItems (if w.verbose = true then (Queue.eventPrintFields ev).foldl
                (fun q pair => Queue.print st q ((Queue.itemAt qd w.item).bind Queue.Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd
                else qd) [w.item], kept)
              else pure (if w.verbose = true then (Queue.eventPrintFields ev).foldl
                (fun q pair => Queue.print st q ((Queue.itemAt qd w.item).bind Queue.Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd
                else qd, w :: kept)) = .ok mid →
            ∀ c item, item ∈ Queue.items mid.1 (some c) → ∃ old ∈ Queue.items q (some c), old.id = item.id := by
          intro e hE
          obtain ⟨ok, _, hAfter⟩ := except_bind_eq_ok hE
          cases ok with
          | true =>
            simp only [ite_true] at hAfter
            cases hAfter
            intro c item hm
            obtain ⟨o, ho, heo⟩ := items_continueItems_ids _ [w.item] (some c) item hm
            rw [hQ1 c] at ho
            obtain ⟨old, hOld, hId⟩ := hAcc c o ho
            exact ⟨old, hOld, hId.trans heo⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false] at hAfter
            cases hAfter
            intro c item hm
            rw [hQ1 c] at hm
            exact hAcc c item hm
        cases hWf : w.filter with
        | none =>
          simp only [hWf] at hStep
          exact hFinish (.ok true) hStep
        | some template =>
          simp only [hWf] at hStep
          split at hStep
          · exact hFinish (.error (bytes "wait-for event filter expansion")) hStep
          · exact hFinish (.ok _) hStep)
    _ _ outP (fun _ item hm => ⟨item, hm, rfl⟩) hF

theorem enqueueEvent_clientIds (p : Queue.Params) (st : State) (q out : Queue.QueueData)
    (ev : Hooks.Payload) (hooks : Bool) (ran : Queue.enqueueEvent p st q ev hooks = .ok out) :
    ∀ c item, item ∈ Queue.items out (some c) → ∃ old ∈ Queue.items q (some c), old.id = item.id := by
  unfold Queue.enqueueEvent at ran
  dsimp only at ran
  split at ran
  · obtain ⟨mid, h1, h2⟩ := except_bind_eq_ok ran
    intro c item hm
    obtain ⟨old, hOld, hId⟩ := notifyEventWaiters_clientIds p st mid out ev h2 c item hm
    rw [enqueueHook_none_clientItems p _ q mid _ _ _ none false h1 c] at hOld
    exact ⟨old, hOld, hId⟩
  · exact notifyEventWaiters_clientIds p st q out ev ran

theorem enqueueEvents_foldlM_clientIds (p : Queue.Params) (st : State) (evs : List Hooks.Payload)
    (q out : Queue.QueueData)
    (ran : evs.foldlM (fun data event => Queue.enqueueEvent p st data event) q = .ok out) :
    ∀ c item, item ∈ Queue.items out (some c) → ∃ old ∈ Queue.items q (some c), old.id = item.id :=
  foldlM_except_inv
    (P := fun d => ∀ c item, item ∈ Queue.items d (some c) → ∃ old ∈ Queue.items q (some c), old.id = item.id)
    _ (fun d ev mid hD hStep c item hm => by
      obtain ⟨m, hM, hEq⟩ := enqueueEvent_clientIds p st d mid ev true hStep c item hm
      obtain ⟨old, hOld, hId⟩ := hD c m hM
      exact ⟨old, hOld, hId.trans hEq⟩)
    evs q out (fun _ item hm => ⟨item, hm, rfl⟩) ran

theorem submitEvents_clientIds (p : Queue.Params) (q next : Queue.QState) (evs : List Hooks.Payload)
    (ran : Queue.submitEvents p q evs = .ok next) :
    ∀ c item, item ∈ Queue.items next.queue (some c) → ∃ old ∈ Queue.items q.queue (some c), old.id = item.id := by
  unfold Queue.submitEvents at ran
  obtain ⟨data, hF, hRet⟩ := except_bind_eq_ok ran
  cases hRet
  exact enqueueEvents_foldlM_clientIds p q.state evs q.queue data hF

theorem postAlerts_clientIds (p : Queue.Params) (q next : Queue.QState) (eff : Alerts.Effect)
    (ran : Queue.postAlerts p q eff = .ok next) :
    ∀ c item, item ∈ Queue.items next.queue (some c) → ∃ old ∈ Queue.items q.queue (some c), old.id = item.id := by
  unfold Queue.postAlerts at ran
  obtain ⟨data, hF, hRet⟩ := except_bind_eq_ok ran
  cases hRet
  let d0 : Queue.QueueData := { q.queue with alerts := eff.timers }
  let d1 := eff.presentation.foldl Queue.presentAlert d0
  have hS : Queue.StructSame q.queue d1 :=
    (⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ : Queue.StructSame q.queue d0).trans
      (Queue.foldl_structSame eff.presentation Queue.presentAlert d0 Queue.presentAlert_structSame)
  intro c item hm
  obtain ⟨old, hOld, hId⟩ := enqueueEvents_foldlM_clientIds p eff.state eff.events d1 data hF c item hm
  have hEq : Queue.items d1 (some c) = Queue.items q.queue (some c) := by
    unfold Queue.items; rw [hS.queues]
  rw [hEq] at hOld
  exact ⟨old, hOld, hId⟩

theorem sampleMonitor_clientIds (p : Queue.Params) (st : State) (q : Queue.QueueData)
    (mon : Hooks.Monitor) (out : Queue.QueueData × Hooks.Monitor)
    (ran : Queue.sampleMonitor p st q mon = .ok out) :
    ∀ c item, item ∈ Queue.items out.1 (some c) → ∃ old ∈ Queue.items q (some c), old.id = item.id := by
  unfold Queue.sampleMonitor at ran
  dsimp only at ran
  split at ran
  · cases ran; intro c item hm; exact ⟨item, hm, rfl⟩
  · obtain ⟨out2, hF, hRet⟩ := except_bind_eq_ok ran
    cases hRet
    exact foldlM_except_inv
      (P := fun (acc : Queue.QueueData × Hooks.Count × List (Find.FindState × Bytes)) =>
        ∀ c item, item ∈ Queue.items acc.1 (some c) → ∃ old ∈ Queue.items q (some c), old.id = item.id)
      _ (fun acc t mid hAcc hStep => by
        obtain ⟨qd, count, values⟩ := acc
        dsimp only at hStep
        cases hExp : p.expand p.given st qd { current := t } t [] mon.spec.template with
        | none => simp [hExp] at hStep
        | some val =>
          simp only [hExp] at hStep
          split at hStep
          · obtain ⟨q1, hH, hAfterH⟩ := except_bind_eq_ok hStep
            obtain ⟨q2, hN, hAfterN⟩ := except_bind_eq_ok hAfterH
            cases hAfterN
            intro c item hm
            obtain ⟨o, ho, heo⟩ := notifyEventWaiters_clientIds p st q1 q2 _ hN c item hm
            rw [enqueueHook_none_clientItems p st qd q1 _ _ _ (some mon.owner) true hH c] at ho
            obtain ⟨old, hOld, hId⟩ := hAcc c o ho
            exact ⟨old, hOld, hId.trans heo⟩
          · cases hStep
            exact hAcc)
      _ _ out2 (fun _ item hm => ⟨item, hm, rfl⟩) hF

theorem sampleMonitors_clientIds (p : Queue.Params) (st : State) (q out : Queue.QueueData)
    (ran : Queue.sampleMonitors p st q = .ok out) :
    ∀ c item, item ∈ Queue.items out (some c) → ∃ old ∈ Queue.items q (some c), old.id = item.id := by
  unfold Queue.sampleMonitors at ran
  obtain ⟨outP, hF, hRet⟩ := except_bind_eq_ok ran
  cases hRet
  exact foldlM_except_inv
    (P := fun (acc : Queue.QueueData × List Hooks.Monitor) =>
      ∀ c item, item ∈ Queue.items acc.1 (some c) → ∃ old ∈ Queue.items q (some c), old.id = item.id)
    _ (fun acc m mid hAcc hStep => by
      obtain ⟨qd, samples⟩ := acc
      dsimp only at hStep
      obtain ⟨pair, h1, hRet1⟩ := except_bind_eq_ok hStep
      cases hRet1
      intro c item hm
      obtain ⟨o, ho, heo⟩ := sampleMonitor_clientIds p st qd m pair h1 c item hm
      obtain ⟨old, hOld, hId⟩ := hAcc c o ho
      exact ⟨old, hOld, hId.trans heo⟩)
    _ _ outP (fun _ item hm => ⟨item, hm, rfl⟩) hF

theorem submitInput_clientIds (p : Queue.Params) (q next : Queue.QState) (input : Alerts.Input)
    (ran : Queue.submitInput p q input = .ok next) :
    ∀ c item, item ∈ Queue.items next.queue (some c) → ∃ old ∈ Queue.items q.queue (some c), old.id = item.id := by
  unfold Queue.submitInput at ran
  dsimp only at ran
  let settled := Alerts.settleSelections p.given ⟨q.state, q.queue.alerts, [], []⟩
  cases hDel : Alerts.deliver p.given settled.state settled.timers input with
  | none =>
    simp only [settled, hDel] at ran
    cases ran
  | some delivered =>
    simp only [settled, hDel] at ran
    obtain ⟨mid, hPost, hAfter⟩ := except_bind_eq_ok ran
    cases input with
    | activity _ | bell _ =>
      cases hAfter
      exact postAlerts_clientIds p q next _ hPost
    | tick _ =>
      obtain ⟨data, hSam, hRet⟩ := except_bind_eq_ok hAfter
      cases hRet
      intro c item hm
      obtain ⟨m, hM, hEq⟩ := sampleMonitors_clientIds p mid.state mid.queue data hSam c item hm
      obtain ⟨old, hOld, hId⟩ := postAlerts_clientIds p q mid _ hPost c m hM
      exact ⟨old, hOld, hId.trans hEq⟩

theorem runAlertInput_queueWellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (input : Alerts.Input) (wf : Server.WellFormed q.state) (ok : QueueOK q.queue) :
    (runAlertInput params inputs q input).HoldsQueue QueueOK := by
  unfold runAlertInput
  dsimp only
  let clear := clearOutput q none
  have okClear : QueueOK clear.queue := structSame_queueOK ok (clearOutput_structSame q none)
  split
  · trivial
  · next submitted hSub =>
    obtain ⟨_, hWfS, hCfgS⟩ := Queue.submitInput_wellFormed _ clear.toQState input submitted wf okClear.1 hSub
    have okSub : QueueOK submitted.queue := ⟨hWfS, hCfgS.trans okClear.2⟩
    have hAuth := authorizeSubmission_noNewClientItems submitted q.queue.nextId okSub fun c _ item hm => by
      obtain ⟨old, hOld, hId⟩ := submitInput_clientIds _ clear.toQState submitted input hSub c item hm
      exact hId ▸ clientItems_lt_of_wf okClear.1 c old hOld
    apply checkQueueStores_queueWellFormed
    apply settleResult_queueWellFormed
    exact drainCommands_queueWellFormed params inputs _ _ ⟨authorizeSubmission submitted q.queue.nextId, q.keys, q.clientKeys⟩
      (Queue.startScan (authorizeSubmission submitted q.queue.nextId).state) hAuth

theorem runExternalEvents_wellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (events : List Hooks.Payload) (wf : Server.WellFormed q.state) :
    FullQueueWF (runExternalEvents params inputs q events) := by
  unfold runExternalEvents
  dsimp only
  split
  · trivial
  · next submitted hSub =>
    have hSt : submitted.state = q.state := by
      unfold Queue.submitEvents at hSub
      obtain ⟨_, _, hRet⟩ := except_bind_eq_ok hSub
      cases hRet; rfl
    apply checkQueueStores_wellFormed
    apply settleResult_preserves
    apply drainCommands_preserves
    rw [authorizeSubmission_state, hSt]
    exact wf

theorem runExternalEvents_queueWellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (events : List Hooks.Payload) (ok : QueueOK q.queue) :
    (runExternalEvents params inputs q events).HoldsQueue QueueOK := by
  unfold runExternalEvents
  dsimp only
  let clear := clearOutput q none
  have okClear : QueueOK clear.queue := structSame_queueOK ok (clearOutput_structSame q none)
  split
  · trivial
  · next submitted hSub =>
    obtain ⟨_, hWfS, hCfgS⟩ := Queue.submitEvents_wellFormed _ clear.toQState events submitted okClear.1 hSub
    have okSub : QueueOK submitted.queue := ⟨hWfS, hCfgS.trans okClear.2⟩
    have hAuth := authorizeSubmission_noNewClientItems submitted q.queue.nextId okSub fun c _ item hm => by
      obtain ⟨old, hOld, hId⟩ := submitEvents_clientIds _ clear.toQState submitted events hSub c item hm
      exact hId ▸ clientItems_lt_of_wf okClear.1 c old hOld
    apply checkQueueStores_queueWellFormed
    apply settleResult_queueWellFormed
    exact drainCommands_queueWellFormed params inputs _ _ ⟨authorizeSubmission submitted q.queue.nextId, q.keys, q.clientKeys⟩
      (Queue.startScan (authorizeSubmission submitted q.queue.nextId).state) hAuth

theorem runText_queueStateOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (text : Bytes)
    (hClient : ∀ cid, client = some cid → cid < q.state.clients.length)
    (ok : QueueStateOK q.state q.queue) :
    (runText params inputs q client text).HoldsState QueueStateOK := by
  unfold runText runSubmitted
  dsimp only
  apply checkQueueStores_queueStateOK
  apply settleResult_queueStateOK
  apply drainCommands_queueStateOK _ _ _ _ _ _ rfl rfl
  have hQOK := authorizeSubmit_queueOK (queueParams params inputs (noteState q)) q client text ⟨ok.1, ok.2.1⟩
    (cli := client.isNone)
  have hClearB : Queue.QueueClientBound q.state.clients.length (clearOutput q client client.isNone).queue :=
    ok.2.2.of_structSame (clearOutput_structSame q client client.isNone)
  have hSubB : Queue.QueueClientBound q.state.clients.length
      (Queue.submit (queueParams params inputs (noteState q)) (clearOutput q client client.isNone).toQState client text
        { control := (Queue.clientAt q.state client).any Client.control }).queue :=
    hClearB.submit hClient
  have hAuthB := authorizeSubmission_clientBound
    (Queue.submit (queueParams params inputs (noteState q)) (clearOutput q client client.isNone).toQState client text
      { control := (Queue.clientAt q.state client).any Client.control }) q.queue.nextId hSubB
  refine ⟨hQOK.1, hQOK.2, ?_⟩
  rw [authorizeSubmission_state]
  exact hAuthB

theorem runArgv_queueStateOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (argv : List Bytes)
    (hClient : ∀ cid, client = some cid → cid < q.state.clients.length)
    (ok : QueueStateOK q.state q.queue) :
    (runArgv params inputs q client argv).HoldsState QueueStateOK := by
  unfold runArgv runSubmitted
  dsimp only
  apply checkQueueStores_queueStateOK
  apply settleResult_queueStateOK
  apply drainCommands_queueStateOK _ _ _ _ _ _ rfl rfl
  have hQOK := authorizeSubmitArgv_queueOK (queueParams params inputs (noteState q)) q client argv ⟨ok.1, ok.2.1⟩
    (cli := client.isNone)
  have hClearB : Queue.QueueClientBound q.state.clients.length (clearOutput q client client.isNone).queue :=
    ok.2.2.of_structSame (clearOutput_structSame q client client.isNone)
  have hSubB : Queue.QueueClientBound q.state.clients.length
      (Queue.submitArgv (queueParams params inputs (noteState q)) (clearOutput q client client.isNone).toQState client argv).queue :=
    hClearB.submitArgv hClient
  have hAuthB := authorizeSubmission_clientBound
    (Queue.submitArgv (queueParams params inputs (noteState q)) (clearOutput q client client.isNone).toQState client argv)
    q.queue.nextId hSubB
  refine ⟨hQOK.1, hQOK.2, ?_⟩
  rw [authorizeSubmission_state]
  exact hAuthB

theorem lockResize_clients (g : Given) (st : State) :
    (Locks.resize g st).change.state.clients = st.clients := by
  unfold Locks.resize
  cases Clients.planResize g st (st.windows.map Window.id) with
  | error _ => rfl
  | ok plan => exact applyResizePlan_clients st _ (some g)

theorem lockWithResize_clients_length {st : State} (g : Given) (res : Locks.Result st) :
    (Locks.withResize res (Locks.resize g)).reply.change.state.clients.length =
      res.reply.change.state.clients.length := by
  unfold Locks.withResize
  split
  · change (Locks.resize g res.reply.change.state).change.state.clients.length = _
    rw [lockResize_clients]
  · rfl

theorem lockSelected_clients_length (g : Given) (st : State) (scope : Locks.Scope) (ev : List Bytes) :
    (Locks.lockSelected g st scope ev).reply.change.state.clients.length = st.clients.length := by
  unfold Locks.lockSelected
  split
  · rfl
  · change (st.clients.zipIdx.map (Locks.recountClient ∘ Locks.lockRow g st scope)).length = st.clients.length
    simp

theorem lockEventResult_clients_length (g : Given) (st : State) (event : LockEvent) :
    (lockEventResult g st event).reply.change.state.clients.length = st.clients.length := by
  cases event with
  | activity session now => rfl
  | expire session now =>
    rw [lockEventResult, lockWithResize_clients_length]
    unfold Locks.expire
    cases sessionById st session with
    | none => rfl
    | some s =>
      dsimp only
      split
      · split
        · rfl
        · exact lockSelected_clients_length g (Locks.clearDeadline st session).state (.session (some session)) []
      · rfl
  | unlock client now live length =>
    rw [lockEventResult, lockWithResize_clients_length]
    unfold Locks.unlock
    dsimp only
    split
    · rfl
    · cases st.clients[client]? with
      | none => rfl
      | some c =>
        dsimp only
        split
        · rfl
        · split
          · change (((st.clients.modify client _).zipIdx.map (Locks.recountClient ∘ Prod.fst)).length) = st.clients.length
            simp
          · change (st.clients.modify client _).length = st.clients.length
            simp

theorem runLockEvent_queueStateOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (event : LockEvent) (ok : QueueStateOK q.state q.queue) :
    (runLockEvent params inputs q event).HoldsState QueueStateOK := by
  unfold runLockEvent
  dsimp only
  split
  all_goals first
    | trivial
    | (apply checkQueueStores_queueStateOK
       apply settleResult_queueStateOK
       have hSame : Queue.StructSame q.queue
           { (clearOutput q none).queue with
             notices := if inputs.notes then
               (renderAdditional q.state (lockEventResult (queueSizing params q) q.state event).reply.change.state
                 (q.state.clients.zipIdx.filterMap fun (c, i) =>
                   if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none)
                 (resizedOccurrences (queueSizing params q) q.state
                   (lockEventResult (queueSizing params q) q.state event).reply.change.state
                   (lockEventResult (queueSizing params q) q.state event).reply.appliedSizes)).flatMap
                 fun (i, lines) => lines.map (i, ·)
               else []
             terminalEffects := (lockEventResult (queueSizing params q) q.state event).terminal
             deferredSizes := (lockEventResult (queueSizing params q) q.state event).reply.recordSizes q.queue.deferredSizes } :=
         (clearOutput_structSame q none).trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
       refine ⟨(Queue.wellFormedWith_none_iff _).mp (((Queue.wellFormedWith_none_iff _).mpr ok.1).of_structSame hSame),
         ok.2.1, ?_⟩
       rw [lockEventResult_clients_length]
       exact ok.2.2.of_structSame hSame)

theorem runAlertInput_queueStateOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (input : Alerts.Input) (wf : Server.WellFormed q.state) (ok : QueueStateOK q.state q.queue) :
    (runAlertInput params inputs q input).HoldsState QueueStateOK := by
  unfold runAlertInput runSubmitted
  dsimp only
  let clear := clearOutput q none
  have okClear : QueueOK clear.queue := structSame_queueOK ⟨ok.1, ok.2.1⟩ (clearOutput_structSame q none)
  have bClear : Queue.QueueClientBound q.state.clients.length clear.queue :=
    ok.2.2.of_structSame (clearOutput_structSame q none)
  split
  · trivial
  · next submitted hSub =>
    obtain ⟨_, hWfS, hCfgS⟩ := Queue.submitInput_wellFormed _ clear.toQState input submitted wf okClear.1 hSub
    have okSub : QueueOK submitted.queue := ⟨hWfS, hCfgS.trans okClear.2⟩
    have hAuth := authorizeSubmission_noNewClientItems submitted q.queue.nextId okSub fun c _ item hm => by
      obtain ⟨old, hOld, hId⟩ := submitInput_clientIds _ clear.toQState submitted input hSub c item hm
      exact hId ▸ clientItems_lt_of_wf okClear.1 c old hOld
    have hCl : submitted.state.clients = q.state.clients :=
      clients_of_shape (Queue.submitInput_shape _ clear.toQState input submitted hSub)
    have bSub : Queue.QueueClientBound submitted.state.clients.length submitted.queue := by
      rw [hCl]
      exact bClear.submitInput okClear.1.idBound hSub
    have bAuth := authorizeSubmission_clientBound submitted q.queue.nextId bSub
    apply checkQueueStores_queueStateOK
    apply settleResult_queueStateOK
    apply drainCommands_queueStateOK params inputs _ _ _ _ rfl rfl
    refine ⟨hAuth.1, hAuth.2, ?_⟩
    rw [authorizeSubmission_state]
    exact bAuth

theorem runExternalEvents_queueStateOK (params : Params) (inputs : QueueInputs) (q : QueueState)
    (events : List Hooks.Payload) (ok : QueueStateOK q.state q.queue) :
    (runExternalEvents params inputs q events).HoldsState QueueStateOK := by
  unfold runExternalEvents runSubmitted
  dsimp only
  let clear := clearOutput q none
  have okClear : QueueOK clear.queue := structSame_queueOK ⟨ok.1, ok.2.1⟩ (clearOutput_structSame q none)
  have bClear : Queue.QueueClientBound q.state.clients.length clear.queue :=
    ok.2.2.of_structSame (clearOutput_structSame q none)
  split
  · trivial
  · next submitted hSub =>
    obtain ⟨_, hWfS, hCfgS⟩ := Queue.submitEvents_wellFormed _ clear.toQState events submitted okClear.1 hSub
    have okSub : QueueOK submitted.queue := ⟨hWfS, hCfgS.trans okClear.2⟩
    have hAuth := authorizeSubmission_noNewClientItems submitted q.queue.nextId okSub fun c _ item hm => by
      obtain ⟨old, hOld, hId⟩ := submitEvents_clientIds _ clear.toQState submitted events hSub c item hm
      exact hId ▸ clientItems_lt_of_wf okClear.1 c old hOld
    have hSt : submitted.state = q.state := by
      unfold Queue.submitEvents at hSub
      obtain ⟨_, _, hRet⟩ := except_bind_eq_ok hSub
      cases hRet; rfl
    have bSub : Queue.QueueClientBound submitted.state.clients.length submitted.queue := by
      rw [hSt]
      exact bClear.submitEvents okClear.1.idBound hSub
    have bAuth := authorizeSubmission_clientBound submitted q.queue.nextId bSub
    apply checkQueueStores_queueStateOK
    apply settleResult_queueStateOK
    apply drainCommands_queueStateOK params inputs _ _ _ _ rfl rfl
    refine ⟨hAuth.1, hAuth.2, ?_⟩
    rw [authorizeSubmission_state]
    exact bAuth

theorem drainDeadClient_preserves (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (dead fuel : Nat) (q : QueueState) (wf : Server.WellFormed q.state) :
    (drainDeadClient params inputs p dead fuel q).Holds Server.WellFormed := by
  induction fuel generalizing q with
  | zero =>
    unfold drainDeadClient
    cases (Queue.items q.queue (some dead)).head? with
    | none => exact wf
    | some item =>
      dsimp only
      split
      · exact wf
      · trivial
  | succ fuel ih =>
    unfold drainDeadClient
    cases (Queue.items q.queue (some dead)).head? with
    | none => exact wf
    | some item =>
      dsimp only
      split
      · exact wf
      · have next := advanceQueueCore_preserves params inputs p q
          (.fire (some dead) item [some dead]) ⟨[some dead], false⟩ true false
          (fun _ _ _ _ _ _ => queueDelegate_preserves params inputs q.keys) wf
        split
        · next pair rest h => rw [h] at next; exact ih (silenced q pair) next
        · next result h => rw [h] at next; exact next

theorem lossSweep_wellFormed (params : Params) (inputs : QueueInputs) (recipients : State) (q : QueueState)
    (wf : Server.WellFormed q.state) : Server.WellFormed (lossSweep params inputs recipients q).1.state :=
  (exitSweep (queueSizing params q) true q.state).1.wellFormed wf

theorem lossSweep_groupsPreserved (params : Params) (inputs : QueueInputs) (recipients : State) (q : QueueState) :
    Clients.GroupsPreserved q.state (lossSweep params inputs recipients q).1.state :=
  (exitSweep (queueSizing params q) true q.state).1.groupsPreserved

theorem lossSweep_queueStateOK (params : Params) (inputs : QueueInputs) (recipients : State) (q : QueueState)
    (ok : QueueStateOK q.state q.queue) :
    QueueStateOK (lossSweep params inputs recipients q).1.state (lossSweep params inputs recipients q).1.queue := by
  have same : Queue.StructSame q.queue (lossSweep params inputs recipients q).1.queue :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have okSwept := structSame_queueOK ⟨ok.1, ok.2.1⟩ same
  have len : (lossSweep params inputs recipients q).1.state.clients.length = q.state.clients.length :=
    exitSweep_length _ _ _
  refine ⟨okSwept.1, okSwept.2, ?_⟩
  rw [len]
  exact ok.2.2.of_structSame same

theorem withNotices_fullQueueWF (written : List (Nat × Bytes)) {out : QueueResult}
    (wf : FullQueueWF out) : FullQueueWF (withNotices written out) := by
  cases out <;> first | trivial | exact wf

theorem disconnectClient_wellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Nat) (wf : Server.WellFormed q.state) :
    FullQueueWF (disconnectClient params inputs q client) := by
  unfold disconnectClient
  cases hCl : q.state.clients[client]? with
  | none => trivial
  | some old =>
    dsimp only
    have wfDrop : Server.WellFormed (dropClientAt q.state client).state :=
      (dropClientAt q.state client).wellFormed wf
    have hMidStep : ∀ (mid : QueueState) (evs : List Hooks.Payload), Server.WellFormed mid.state →
        FullQueueWF (match Queue.submitEvents
            (liveQueueParams params inputs (queueParams params inputs (noteState mid)) mid) mid.toQState evs with
        | .error reason => QueueResult.outside reason
        | .ok submitted =>
          checkQueueStores (settleResult params inputs (some q.state)
            (rekeyResult (some q.state) mid
              (runSubmitted params inputs
                (liveQueueParams params inputs (queueParams params inputs (noteState mid)) mid)
                submitted mid.keys mid.queue.nextId false mid.clientKeys)))) := by
      intro mid evs wfM
      split
      · trivial
      · next submitted hSub =>
        have hSt : submitted.state = mid.state := by
          unfold Queue.submitEvents at hSub
          obtain ⟨_, _, hRet⟩ := except_bind_eq_ok hSub
          cases hRet; rfl
        apply checkQueueStores_wellFormed
        apply settleResult_preserves
        apply (rekeyResult_holds (some q.state) mid).mpr
        apply drainCommands_preserves
        rw [authorizeSubmission_state, hSt]
        exact wfM
    generalize (if inputs.notes && old.session.isSome then
        (renderAdditional q.state (dropClientAt q.state client).state
          (q.state.clients.zipIdx.filterMap fun (c, i) =>
            if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none)
          [(q.state, .clientDetached old.name)]).flatMap
          fun (i, lines) => lines.map (i, ·)
      else []) = detachNotices
    let lost := Queue.clientLost (clearOutput q none).queue client
    let after := (dropClientAt q.state client).state
    let reindexed := { reindexQueue client q.state.clients.length lost with
      latestWindowClients := latestAfterRemoval after lost.latestWindowClients
      notices := lost.notices ++ detachNotices }
    let detached : QueueState := ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩
    let p := liveQueueParams params inputs (queueParams params inputs (noteState detached)) detached
    split
    · trivial
    · trivial
    · trivial
    · next mid hRes =>
      have hDr := drainDeadClient_preserves params inputs p (q.state.clients.length - 1) p.fuel detached wfDrop
      rw [hRes] at hDr
      split
      · trivial
      · exact withNotices_fullQueueWF _ (hMidStep (quietNotices (lossSweep params inputs q.state
          { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue }).1) _
          (lossSweep_wellFormed params inputs q.state
            { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue } hDr))
    · next mid hRes =>
      have hDr := drainDeadClient_preserves params inputs p (q.state.clients.length - 1) p.fuel detached wfDrop
      rw [hRes] at hDr
      split
      · trivial
      · exact withNotices_fullQueueWF _ (hMidStep (quietNotices (lossSweep params inputs q.state
          { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue }).1) _
          (lossSweep_wellFormed params inputs q.state
            { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue } hDr))

theorem disconnectClient_deadClient_purged (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Nat) (hLt : client < q.state.clients.length) (ok : QueueStateOK q.state q.queue)
    (detachNotices : List (Nat × Bytes)) :
    let lost := Queue.clientLost (clearOutput q none).queue client
    let after := (dropClientAt q.state client).state
    let dead := q.state.clients.length - 1
    let reindexed := { reindexQueue client q.state.clients.length lost with
      latestWindowClients := latestAfterRemoval after lost.latestWindowClients
      notices := lost.notices ++ detachNotices }
    let detached : QueueState := ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩
    let p := liveQueueParams params inputs (queueParams params inputs (noteState detached)) detached
    (drainDeadClient params inputs p dead p.fuel detached).HoldsState (fun st d =>
      let cleaned := purgeDeadClient dead d
      st = after ∧
      QueueStateOK st cleaned ∧
      Queue.get cleaned.queues (some dead) = none ∧
      cleaned.openSources (some dead) = 0 ∧
      (∀ j ∈ cleaned.jobs,
        (j.background = false → j.prepared.parent.id ∉ (Queue.items d (some dead)).map Queue.Item.id) ∧
        (∀ batch, j.work = .source batch → j.prepared.client ≠ some dead) ∧
        (j.background = true → ∀ cmd, j.work = .commands cmd → j.prepared.targetClient ≠ some dead)) ∧
      cleaned.caller ≠ some dead ∧
      ∀ r ∈ cleaned.retval, r.1 ≠ dead) := by
  dsimp only
  let lost := Queue.clientLost (clearOutput q none).queue client
  let after := (dropClientAt q.state client).state
  let dead := q.state.clients.length - 1
  let reindexed := { reindexQueue client q.state.clients.length lost with
    latestWindowClients := latestAfterRemoval after lost.latestWindowClients
    notices := lost.notices ++ detachNotices }
  let detached : QueueState := ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩
  let p := liveQueueParams params inputs (queueParams params inputs (noteState detached)) detached
  have hAfterLen : after.clients.length = dead := List.length_eraseIdx_of_lt hLt
  have hDeadSucc : dead + 1 = q.state.clients.length := by omega
  have okClear : QueueOK (clearOutput q none).queue := structSame_queueOK ⟨ok.1, ok.2.1⟩ (clearOutput_structSame q none)
  have bClear : Queue.QueueClientBound q.state.clients.length (clearOutput q none).queue :=
    ok.2.2.of_structSame (clearOutput_structSame q none)
  obtain ⟨hWfL, hCfgL⟩ := Queue.clientLost_wellFormed okClear.1 client
  have bLost : Queue.QueueClientBound q.state.clients.length lost := bClear.clientLost client
  have okR : QueueOK (reindexQueue client q.state.clients.length lost) :=
    reindexQueue_wellFormed hLt lost ⟨hWfL, hCfgL.trans okClear.2⟩
  have bR : Queue.QueueClientBound q.state.clients.length (reindexQueue client q.state.clients.length lost) :=
    reindexQueue_clientBound hLt lost bLost
  have okReidx : QueueOK reindexed :=
    structSame_queueOK okR ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have bReidx : Queue.QueueClientBound (dead + 1) reindexed := by
    rw [hDeadSucc]
    exact bR.of_structSame ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have hDr := drainDeadClient_state_and_bound params inputs p dead p.fuel detached
    (fun q0 => liveQueueParams_queueSafe params inputs p q0) (by rw [hAfterLen]; exact Nat.le_refl _)
    okReidx.1 okReidx.2 bReidx
  have hFgDead : ∀ (d : Queue.QueueData) (j : Queue.Job),
      j ∈ (purgeDeadClient dead d).jobs → j.background = false →
      j.prepared.parent.id ∉ (Queue.items d (some dead)).map Queue.Item.id := by
    intro d j hJ hBg hMem
    have hF := (List.mem_filter.mp hJ).2
    simp [hBg] at hF
    obtain ⟨it, hit, hId⟩ := List.mem_map.mp hMem
    exact hF.1 it hit hId
  cases hRes : drainDeadClient params inputs p dead p.fuel detached with
  | outside _ | rejected _ | exhausted => trivial
  | done mid =>
    rw [hRes] at hDr
    obtain ⟨hSt, hWfM, hCfgM, hBM⟩ := hDr
    obtain ⟨hQ, hOpen, hCall, hRet, hJobs⟩ := purgeDeadClient_clean dead mid.queue
    refine ⟨hSt, ⟨(purgeDeadClient_wellFormed dead mid.queue hWfM).1, hCfgM, ?_⟩,
      hQ, hOpen, fun j hj => ⟨hFgDead mid.queue j hj, (hJobs j hj).1, (hJobs j hj).2⟩, hCall, hRet⟩
    rw [hSt, hAfterLen]
    exact purgeDeadClient_clientBound dead mid.queue hBM
  | blocked mid =>
    rw [hRes] at hDr
    obtain ⟨hSt, hWfM, hCfgM, hBM⟩ := hDr
    obtain ⟨hQ, hOpen, hCall, hRet, hJobs⟩ := purgeDeadClient_clean dead mid.queue
    refine ⟨hSt, ⟨(purgeDeadClient_wellFormed dead mid.queue hWfM).1, hCfgM, ?_⟩,
      hQ, hOpen, fun j hj => ⟨hFgDead mid.queue j hj, (hJobs j hj).1, (hJobs j hj).2⟩, hCall, hRet⟩
    rw [hSt, hAfterLen]
    exact purgeDeadClient_clientBound dead mid.queue hBM

theorem disconnectClient_queueWellFormed (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Nat) (ok : QueueStateOK q.state q.queue) :
    (disconnectClient params inputs q client).HoldsState QueueStateOK := by
  unfold disconnectClient
  cases hCl : q.state.clients[client]? with
  | none => trivial
  | some old =>
    dsimp only
    have hLt : client < q.state.clients.length :=
      match Nat.lt_or_ge client q.state.clients.length with
      | .inl h => h
      | .inr h => by simp [List.getElem?_eq_none h] at hCl
    have hMidStep : ∀ (cleaned : QueueState) (evs : List Hooks.Payload),
        QueueStateOK cleaned.state cleaned.queue →
        (match Queue.submitEvents
            (liveQueueParams params inputs (queueParams params inputs (noteState cleaned)) cleaned)
            cleaned.toQState evs with
        | .error reason => QueueResult.outside reason
        | .ok submitted =>
          checkQueueStores (settleResult params inputs (some q.state)
            (rekeyResult (some q.state) cleaned
              (runSubmitted params inputs
                (liveQueueParams params inputs (queueParams params inputs (noteState cleaned)) cleaned)
                submitted cleaned.keys cleaned.queue.nextId false cleaned.clientKeys)))).HoldsState QueueStateOK := by
      intro cleaned evs okC
      split
      · trivial
      · next submitted hSub =>
        obtain ⟨_, hWfS, hCfgS⟩ := Queue.submitEvents_wellFormed _ cleaned.toQState evs submitted okC.1 hSub
        have okSub : QueueOK submitted.queue := ⟨hWfS, hCfgS.trans okC.2.1⟩
        have hAuth := authorizeSubmission_noNewClientItems submitted cleaned.queue.nextId okSub fun c _ item hm => by
          obtain ⟨oldItem, hOld, hId⟩ := submitEvents_clientIds _ cleaned.toQState submitted evs hSub c item hm
          exact hId ▸ clientItems_lt_of_wf okC.1 c oldItem hOld
        have hSt : submitted.state = cleaned.state := by
          unfold Queue.submitEvents at hSub
          obtain ⟨_, _, hRet⟩ := except_bind_eq_ok hSub
          cases hRet; rfl
        have bSub : Queue.QueueClientBound submitted.state.clients.length submitted.queue := by
          rw [hSt]
          exact okC.2.2.submitEvents okC.1.idBound hSub
        have bAuth := authorizeSubmission_clientBound submitted cleaned.queue.nextId bSub
        apply checkQueueStores_queueStateOK
        apply settleResult_queueStateOK
        apply rekeyResult_holdsState
        apply drainCommands_queueStateOK params inputs _ _ _ _ rfl rfl
        refine ⟨hAuth.1, hAuth.2, ?_⟩
        rw [authorizeSubmission_state]
        exact bAuth
    generalize (if inputs.notes && old.session.isSome then
        (renderAdditional q.state (dropClientAt q.state client).state
          (q.state.clients.zipIdx.filterMap fun (c, i) =>
            if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none)
          [(q.state, .clientDetached old.name)]).flatMap
          fun (i, lines) => lines.map (i, ·)
      else []) = detachNotices
    have hPurge := disconnectClient_deadClient_purged params inputs q client hLt ok detachNotices
    dsimp only at hPurge
    split
    · trivial
    · trivial
    · trivial
    · next mid hRes =>
      rw [hRes] at hPurge
      split
      · trivial
      · exact withNotices_holdsState _ (hMidStep (quietNotices (lossSweep params inputs q.state
          { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue }).1) _
          (queueStateOK_notices _ (lossSweep_queueStateOK params inputs q.state
            { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue } hPurge.2.1)))
    · next mid hRes =>
      rw [hRes] at hPurge
      split
      · trivial
      · exact withNotices_holdsState _ (hMidStep (quietNotices (lossSweep params inputs q.state
          { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue }).1) _
          (queueStateOK_notices _ (lossSweep_queueStateOK params inputs q.state
            { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue } hPurge.2.1)))

theorem noteState_wellFormed (q : QueueState) (wf : Server.WellFormed q.state)
    (buffers : q.queue.buffers.namesDistinct ∧ q.queue.buffers.liveOrdersDistinct) :
    WellFormed (noteState q) :=
  ⟨wf, reconcileEnvironment_matches _ _ _, buffers, trivial⟩

theorem finalizeDelegateResult_buffers (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    (st : State) (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation) (result : Result)
    (before : Queue.BufferOK data)
    (after : result.full.buffers.namesDistinct ∧ result.full.buffers.liveOrdersDistinct) :
    Queue.BufferOK (finalizeDelegateResult params inputs keys st data prep inv result).2 := by
  unfold finalizeDelegateResult
  dsimp only
  split
  · exact before
  · split
    · exact before
    · split
      · exact before
      · split
        · exact before
        · unfold Queue.BufferOK
          rw [Queue.stageCommandEvents_buffers]
          exact after

theorem finishSpecialStep_buffers (params : Params) (st : State) (data : Queue.QueueData)
    (base : Queue.Params) (prep : Queue.Prepared) (inv : Invocation) (step : Step) (next : Queue.QueueData)
    (same : next.buffers = data.buffers) :
    (finishSpecialStep params st data base prep inv step next).2.buffers = data.buffers := by
  unfold finishSpecialStep
  cases step.status <;> dsimp only
  · split <;> first | rfl | exact (Queue.stageCommandEvents_buffers ..).trans same
  · split <;> first | rfl | exact (Queue.stageCommandEvents_buffers ..).trans same

theorem monitorStep_buffers (p : Queue.Params) {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {step : Step} {next : Queue.QueueData}
    (ran : Queue.monitorStep p st data prep = some (step, next)) :
    next.buffers = data.buffers := by
  unfold Queue.monitorStep at ran
  dsimp only at ran
  split at ran
  · cases ran
  · simp only [Option.some.injEq] at ran
    split at ran
    · rename_i res hRes
      cases hReq : Queue.monitorRequest prep with
      | error e => simp [hReq, Bind.bind, Except.bind] at hRes
      | ok pair =>
        obtain ⟨owner, spec⟩ := pair
        simp only [hReq, Bind.bind, Except.bind] at hRes
        split at hRes
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRes
          cases hRes.trans ran
          rfl
        · split at hRes
          · cases hVal : (prep.command.args.head?.map Queue.valueText).mapM (Queue.expand p st data prep) with
            | error e => simp [hVal] at hRes
            | ok v =>
              simp only [hVal, Pure.pure, Except.pure, Except.ok.injEq] at hRes
              cases hRes.trans ran
              rfl
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRes
            cases hRes.trans ran
            rfl
    · cases ran
      rfl

theorem queueDelegate_buffers (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    {st : State} {data : Queue.QueueData} {prep : Queue.Prepared} {inv : Invocation}
    {step : Step} {next : Queue.QueueData} (wf : Server.WellFormed st)
    (ok : Queue.BufferOK data)
    (ran : queueDelegate params inputs keys st data prep inv = some (step, next)) :
    Queue.BufferOK next := by
  have returned {pair : Step × Queue.QueueData} (h : some pair = some (step, next))
      (kept : Queue.BufferOK pair.2) : Queue.BufferOK next := by
    have same : pair.2 = next := congrArg Prod.snd (Option.some.inj h)
    exact Eq.mp (congrArg Queue.BufferOK same) kept
  have special {base : Queue.Params} {raw : Step} {next : Queue.QueueData}
      (same : next.buffers = data.buffers) :
      Queue.BufferOK (finishSpecialStep params st data base prep inv raw next).2 := by
    unfold Queue.BufferOK at ok ⊢
    rwa [finishSpecialStep_buffers _ _ _ _ _ _ _ _ same]
  have nav (raw : Step) :
      Queue.BufferOK (finalizeDelegateResult params inputs keys st data prep inv
        (familyResult { queueFull st data keys with
          state := raw.state
          environment := reconcileEnvironment raw.state (queueFull st data keys).environment } raw)).2 :=
    finalizeDelegateResult_buffers _ _ _ _ _ _ _ _ ok ok
  unfold queueDelegate queueDelegateWithCheck at ran
  dsimp only at ran
  split at ran
  · exact returned ran ok
  · split at ran
    · rename_i pair done
      obtain ⟨raw, updated⟩ := pair
      exact returned ran (special (monitorStep_buffers _ done))
    · split at ran
      · rename_i pair done
        obtain ⟨raw, updated⟩ := pair
        exact returned ran (special (congrArg Queue.QueueData.buffers (hookShowStep_preserves _ done).2))
      · split at ran
        · split at ran <;> apply returned ran <;> first | exact ok | exact nav _
        · exact returned ran ok
  · rename_i result invoked
    split at ran
    · exact returned ran ok
    · split at ran
      · rename_i pair shown
        obtain ⟨raw, updated⟩ := pair
        split at shown
        · exact returned ran (special (congrArg Queue.QueueData.buffers (hookShowStep_preserves _ shown).2))
        · cases shown
      · split at ran
        · split at ran <;> apply returned ran <;> first | exact ok | exact nav _
        · exact returned ran (finalizeDelegateResult_buffers _ _ _ _ _ _ _ _ ok
            (queuedCommand_candidate_wellFormed wf ok _ invoked).buffers)

private theorem insertClientKey_buffers (q : QueueState) (item : Queue.Item) (input : QueuedClientKey) :
    (insertClientKey q item input).queue.buffers = q.queue.buffers := by
  simp [insertClientKey]

private theorem optionalInsertClientKey_buffers (q : QueueState) (item : Queue.Item)
    (input : Option QueuedClientKey) :
    (input.elim q (insertClientKey q item)).queue.buffers = q.queue.buffers := by
  cases input <;> simp [Option.elim, insertClientKey_buffers]

private theorem queueKeyBinding_buffers (q : QueueState) (item : Queue.Item)
    (event : Keys.Key) (target : Find.FindState) (client : Client)
    (commands : Option (List Parse.Cmd)) :
    (commands.elim q (queueKeyBinding q item event target client)).queue.buffers = q.queue.buffers := by
  cases commands with
  | none => rfl
  | some commands =>
    simp only [Option.elim_some, queueKeyBinding]
    split <;> simp [Queue.freshContext]

private theorem noteClientKeyActivity_buffers {p : Queue.Params} {g : Given} {q : QueueState}
    {client : Client} {index wid : Nat} {next : QueueState}
    (ran : noteClientKeyActivity p g q client index wid = .ok next) :
    next.queue.buffers = q.queue.buffers := by
  unfold noteClientKeyActivity at ran
  split at ran
  · cases ran; rfl
  · obtain ⟨next', hEvents, hReturn⟩ := Queue.except_bind_ok ran
    cases hReturn
    have same := Queue.submitEvents_buffers _ _ _ next' hEvents
    exact same

theorem stageClientKeys_buffers {params : Params} {inputs : QueueInputs} {p : Queue.Params}
    {q next : QueueState} {action : Queue.Action}
    (ran : stageClientKeys params inputs p q action = .ok next) :
    next.queue.buffers = q.queue.buffers := by
  unfold stageClientKeys at ran
  split at ran
  · cases ran; rfl
  split at ran
  · split at ran
    · cases ran; rfl
    split at ran
    · split at ran
      · cases ran; rfl
      · unfold fireClientKey at ran
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ran
        split at ran
        · split at ran
          · cases ran
          · rename_i plan _
            cases plan with
            | none => rw [← Except.ok.inj ran]; simp only [optionalInsertClientKey_buffers]
            | some plan =>
              dsimp only at ran
              split at ran
              · cases ran
              · split at ran
                · rw [noteClientKeyActivity_buffers ran]
                  simp only [queueKeyBinding_buffers, optionalInsertClientKey_buffers]
                · rw [← Except.ok.inj ran]
                  simp only [queueKeyBinding_buffers, optionalInsertClientKey_buffers]
        · rw [← Except.ok.inj ran]; simp only [optionalInsertClientKey_buffers]
    · split at ran
      · cases ran
      split at ran
      · cases ran
      unfold enqueueClientKeys at ran
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ran
      repeat' first | split at ran | (cases ran; first | rfl | exact insertClientKey_buffers _ _ _)
      all_goals cases ran
    · cases ran; rfl
  · split at ran
    · cases ran
    · split at ran
      · cases ran
      · split at ran
        · cases ran; rfl
        · split at ran
          · cases ran
          · cases ran; rfl
  · cases ran; rfl

private theorem advanceQueueCore_bufferOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan)
    (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    match advanceQueueCore params inputs p q action scan with
    | .ok (next, _) => Queue.BufferOK next.queue
    | .error result => result.HoldsQueue Queue.BufferOK := by
  let live := liveQueueParams params inputs p q
  have delegate : Queue.DelegateBufferSafe live :=
    fun _ _ _ _ _ _ => queueDelegate_buffers params inputs q.keys
  have kept := Queue.advance_bufferOK (q := q.toQState) delegate action scan wf ok
  unfold advanceQueueCore
  cases ran : Queue.advance live q.toQState action scan with
  | ok pair =>
    obtain ⟨next, rest⟩ := pair
    simpa only [live, ran, Queue.BufferOK, routeQueueReplies_buffers] using kept
  | error result =>
    rw [ran] at kept
    have held : result.HoldsQueue Queue.BufferOK := by cases result <;> exact kept
    simpa only [live, ran] using advancingFailure_holdsQueue held params inputs live q action true false

theorem advanceQueue_bufferOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan)
    (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    match advanceQueue params inputs p q action scan with
    | .ok (next, _) => Queue.BufferOK next.queue
    | .error result => result.HoldsQueue Queue.BufferOK := by
  let localParams := clientKeyParams params q action
  let live := liveQueueParams localParams inputs p q
  unfold advanceQueue
  cases ran : stageClientKeys localParams inputs live q action with
  | error _ => simp [localParams, live, ran, Except.mapError, Except.bind, Bind.bind, QueueResult.HoldsQueue]
  | ok staged =>
    have kept := stageClientKeys_preserves (fun g i plan =>
      (applyClientKey g q.state i plan).wellFormed wf) wf ran
    have buf : Queue.BufferOK staged.queue := by simpa [Queue.BufferOK, stageClientKeys_buffers ran] using ok
    simpa only [localParams, live, ran, Except.mapError, Except.bind, Bind.bind] using
      advanceQueueCore_bufferOK localParams inputs p staged action scan kept buf

theorem drainCommands_bufferOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (fuel : Nat) (q : QueueState) (scan : Queue.Scan)
    (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    (drainCommands params inputs p fuel q scan).HoldsQueue Queue.BufferOK := by
  induction fuel generalizing q scan with
  | zero =>
    unfold drainCommands
    split
    · unfold Queue.stopped
      split <;> exact ok
    all_goals trivial
  | succ fuel ih =>
    have step := advanceQueue_bufferOK params inputs p q (Queue.action p q.queue scan) scan wf ok
    have valid := advanceQueue_preserves params inputs p q (Queue.action p q.queue scan) scan wf
    unfold drainCommands
    split
    · next q' scan' ran =>
      rw [ran] at step valid
      exact ih q' scan' valid step
    · next _ ran =>
      rw [ran] at step
      exact step

theorem retireQueue_buffers (retires : Nat → Bool) :
    ∀ (index len : Nat) (data : Queue.QueueData), (retireQueue retires len index data).buffers = data.buffers
  | 0, _, _ => by rw [retireQueue]
  | index + 1, len, data => by
    rw [retireQueue]
    split
    · rw [retireQueue_buffers retires index]
      rfl
    · exact retireQueue_buffers retires index len data

theorem settleQueue_buffers (params : Params) (inputs : QueueInputs) (q : QueueState)
    (before : Option State) : (settleQueue params inputs q before).queue.buffers = q.queue.buffers := by
  unfold settleQueue
  dsimp only
  unfold settledQueue
  rw [retireQueue_buffers]
  exact Queue.foldl_frame Queue.QueueData.buffers _ (fun _ _ => Queue.clientLost_buffers ..) _ _

theorem settleAndDrain_bufferOK (params : Params) (inputs : QueueInputs) (before : Option State)
    (fuel : Nat) (q : QueueState) (blocked : Bool)
    (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    (settleAndDrain params inputs before fuel q blocked).HoldsQueue Queue.BufferOK := by
  induction fuel generalizing q blocked with
  | zero =>
    unfold settleAndDrain
    dsimp only
    by_cases held : exitHeld params q = true
    · simp only [held, ↓reduceIte] <;> trivial
    simp only [held, Bool.false_eq_true, ↓reduceIte]
    have buf : Queue.BufferOK (settleQueue params inputs q before).queue := by
      simpa only [Queue.BufferOK, settleQueue_buffers] using ok
    split <;> exact buf
  | succ fuel ih =>
    unfold settleAndDrain
    dsimp only
    by_cases order : (clientRetirementOrder q || exitHeld params q) = true
    · simp only [order, ↓reduceIte] <;> trivial
    simp only [order, Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    let sized := settleQueue params inputs q before
    cases result : OptionEffects.finishRenames (formatContext params (noteState sized).environment) sized.state
    case error => trivial
    rename_i renames
    dsimp only
    let settled : QueueState := rekeyAfter before sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue }
    let p := liveQueueParams params inputs (queueParams params inputs (noteState settled)) settled
    have buf : Queue.BufferOK settled.queue := by
      simpa only [Queue.BufferOK, settled, rekeyAfter, OptionEffects.RenamePass.recordNotices, sized, settleQueue_buffers] using ok
    have valid := renames.wellFormed (settleQueue_preserves params inputs q wf before)
    generalize (if accessFinished q then retiredSessionClientPayloads p.given q (finishAccessExits q).state settled.state
      ((settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue).latestWindowClients
      (latestAfterRemoval (finishAccessExits q).state
        ((settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue).latestWindowClients) else []) = exitPayloads
    split
    · exact holds_ite_result buf buf
    · split
      · trivial
      · next alerts hPost =>
        have hBuf := Queue.postAlerts_buffers p settled.toQState _ alerts hPost
        have hState : Server.WellFormed alerts.state := by
          unfold Queue.postAlerts at hPost
          obtain ⟨_, _, returned⟩ := except_bind_eq_ok hPost
          cases returned
          apply (Alerts.shape_wellFormed _).mp
          rw [Alerts.settleSelections_shape]
          exact (Alerts.shape_wellFormed _).mpr valid
        split
        · trivial
        · next events hSub =>
          have sameBuf := (Queue.submitEvents_buffers p alerts _ events hSub).trans hBuf
          have bufEv : Queue.BufferOK events.queue := by
            simpa only [Queue.BufferOK, sameBuf] using buf
          have validEv : Server.WellFormed events.state := by
            unfold Queue.submitEvents at hSub
            obtain ⟨_, _, returned⟩ := except_bind_eq_ok hSub
            cases returned
            exact hState
          split
          · exact bufEv
          · have kept := drainCommands_bufferOK params inputs p p.fuel
                ⟨events, settled.keys, settled.clientKeys⟩ (Queue.startScan events.state) validEv bufEv
            have sound := drainCommands_preserves params inputs p p.fuel
                ⟨events, settled.keys, settled.clientKeys⟩ (Queue.startScan events.state) validEv
            split
            · next drained ran => rw [ran] at kept sound; exact withNotices_bufferOK _ (ih _ false sound kept)
            · next drained ran => rw [ran] at kept sound; exact withNotices_bufferOK _ (ih _ true sound kept)
            all_goals trivial

theorem settleResult_bufferOK (params : Params) (inputs : QueueInputs) (before : Option State)
    {out : QueueResult} (wf : out.Holds Server.WellFormed) (ok : out.HoldsQueue Queue.BufferOK) :
    (settleResult params inputs before out).HoldsQueue Queue.BufferOK := by
  cases out <;> first | trivial | exact settleAndDrain_bufferOK _ _ _ _ _ _ wf ok

theorem checkQueueStores_eq_self {out : QueueResult}
    (ok : out.HoldsQueue Queue.BufferOK) : checkQueueStores out = out := by
  cases out with
  | outside reason => rfl
  | rejected _ => rfl
  | exhausted => rfl
  | done q =>
    exact @ite_eq_left _ (bufferInvariant q.queue.buffers) ok _ _ _
  | blocked q =>
    exact @ite_eq_left _ (bufferInvariant q.queue.buffers) ok _ _ _

theorem fullQueueWF_of_parts {out : QueueResult} (wf : out.Holds Server.WellFormed)
    (ok : out.HoldsQueue Queue.BufferOK) : FullQueueWF out := by
  cases out with
  | done q | blocked q => exact noteState_wellFormed q wf ok
  | outside _ | rejected _ | exhausted => trivial

theorem finishQueue_preserves_stores (params : Params) (inputs : QueueInputs) (before : Option State)
    {out : QueueResult} (wf : out.Holds Server.WellFormed) (ok : out.HoldsQueue Queue.BufferOK) :
    FullQueueWF (checkQueueStores (settleResult params inputs before out)) := by
  have kept := settleResult_bufferOK params inputs before wf ok
  rw [checkQueueStores_eq_self kept]
  exact fullQueueWF_of_parts (settleResult_preserves _ _ _ wf) kept

theorem authorizeSubmission_buffers (submitted : Queue.QState) (first : Nat) :
    (authorizeSubmission submitted first).queue.buffers = submitted.queue.buffers := by
  unfold authorizeSubmission
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem runSubmitted_bufferOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (submitted : Queue.QState) (keys : Keys.Store) (first : Nat)
    {clientKeys : ClientKeyQueue}
    (wf : Server.WellFormed submitted.state) (ok : Queue.BufferOK submitted.queue) :
    (runSubmitted params inputs p submitted keys first false clientKeys).HoldsQueue Queue.BufferOK := by
  apply drainCommands_bufferOK
  · rw [authorizeSubmission_state]; exact wf
  · simpa only [Queue.BufferOK, authorizeSubmission_buffers] using ok

theorem finishSubmitted_preserves_stores (params : Params) (inputs : QueueInputs) (q : QueueState)
    (p : Queue.Params) (submitted : Queue.QState) (wf : Server.WellFormed submitted.state)
    (ok : Queue.BufferOK submitted.queue) :
    FullQueueWF (checkQueueStores (settleResult params inputs (some q.state)
      (runSubmitted params inputs p submitted q.keys q.queue.nextId false q.clientKeys))) := by
  apply finishQueue_preserves_stores
  · apply drainCommands_preserves
    rw [authorizeSubmission_state]
    exact wf
  · exact runSubmitted_bufferOK _ _ _ _ _ _ wf ok

theorem runText_preserves_stores (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (line : Bytes) (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    FullQueueWF (runText params inputs q client line) := by
  apply finishSubmitted_preserves_stores _ _ q
  · exact wf
  · simpa only [Queue.BufferOK, Queue.submit_buffers, clearOutput] using ok

theorem runArgv_preserves_stores (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (args : List Bytes) (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    FullQueueWF (runArgv params inputs q client args) := by
  apply finishSubmitted_preserves_stores _ _ q
  · exact wf
  · simpa only [Queue.BufferOK, Queue.submitArgv_buffers, clearOutput] using ok

theorem runLockEvent_preserves_stores (params : Params) (inputs : QueueInputs) (q : QueueState)
    (event : LockEvent) (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    FullQueueWF (runLockEvent params inputs q event) := by
  unfold runLockEvent
  dsimp only
  split
  all_goals first
    | trivial
    | exact finishQueue_preserves_stores _ _ _ ((lockEventResult _ _ _).reply.change.wellFormed wf) ok

theorem runAlertInput_preserves_stores (params : Params) (inputs : QueueInputs) (q : QueueState)
    (input : Alerts.Input) (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    FullQueueWF (runAlertInput params inputs q input) := by
  unfold runAlertInput
  dsimp only
  split
  · trivial
  · next next submitted =>
    have shape := Queue.submitInput_shape _ (clearOutput q none).toQState input next submitted
    have wfNext : Server.WellFormed next.state :=
      (Alerts.shape_wellFormed _).mp (shape.symm ▸ (Alerts.shape_wellFormed q.state).mpr wf)
    apply finishSubmitted_preserves_stores _ _ q _ _ wfNext
    simpa only [Queue.BufferOK, Queue.submitInput_buffers _ _ _ _ submitted, clearOutput] using ok

theorem finishEvents_preserves_stores (params : Params) (inputs : QueueInputs) (q : QueueState)
    (p : Queue.Params) (before : State) (events : List Hooks.Payload)
    (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    FullQueueWF (match Queue.submitEvents p q.toQState events with
      | .error reason => QueueResult.outside reason
      | .ok submitted =>
        checkQueueStores (settleResult params inputs (some before)
          (runSubmitted params inputs p submitted q.keys q.queue.nextId false q.clientKeys))) := by
  split
  · trivial
  · next next submitted =>
    have buf := Queue.submitEvents_buffers p q.toQState events next submitted
    have state : next.state = q.state := by
      unfold Queue.submitEvents at submitted
      obtain ⟨_, _, returned⟩ := except_bind_eq_ok submitted
      cases returned
      rfl
    apply finishQueue_preserves_stores
    · apply drainCommands_preserves
      rw [authorizeSubmission_state, state]
      exact wf
    · apply runSubmitted_bufferOK _ _ _ _ _ _ (state ▸ wf)
      simpa only [Queue.BufferOK, buf] using ok

theorem finishEventsRekeyed_preserves_stores (params : Params) (inputs : QueueInputs) (q : QueueState)
    (p : Queue.Params) (before : State) (events : List Hooks.Payload)
    (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    FullQueueWF (match Queue.submitEvents p q.toQState events with
      | .error reason => QueueResult.outside reason
      | .ok submitted =>
        checkQueueStores (settleResult params inputs (some before)
          (rekeyResult (some before) q
            (runSubmitted params inputs p submitted q.keys q.queue.nextId false q.clientKeys)))) := by
  split
  · trivial
  · next next submitted =>
    have buf := Queue.submitEvents_buffers p q.toQState events next submitted
    have state : next.state = q.state := by
      unfold Queue.submitEvents at submitted
      obtain ⟨_, _, returned⟩ := except_bind_eq_ok submitted
      cases returned
      rfl
    apply finishQueue_preserves_stores
    · apply (rekeyResult_holds (some before) q).mpr
      apply drainCommands_preserves
      rw [authorizeSubmission_state, state]
      exact wf
    · apply rekeyResult_bufferOK
      apply runSubmitted_bufferOK _ _ _ _ _ _ (state ▸ wf)
      simpa only [Queue.BufferOK, buf] using ok

theorem runExternalEvents_preserves_stores (params : Params) (inputs : QueueInputs) (q : QueueState)
    (events : List Hooks.Payload) (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    FullQueueWF (runExternalEvents params inputs q events) :=
  finishEvents_preserves_stores _ _ (clearOutput q none) _ q.state events wf ok

theorem drainDeadClient_bufferOK (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (dead fuel : Nat) (q : QueueState) (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    (drainDeadClient params inputs p dead fuel q).HoldsQueue Queue.BufferOK := by
  induction fuel generalizing q with
  | zero =>
    unfold drainDeadClient
    split
    · exact ok
    · split <;> first | exact ok | trivial
  | succ fuel ih =>
    unfold drainDeadClient
    split
    · exact ok
    · next item _ =>
      split
      · exact ok
      · have step := advanceQueueCore_bufferOK params inputs p q
            (.fire (some dead) item [some dead]) ⟨[some dead], false⟩ wf ok
        have sound := advanceQueueCore_preserves params inputs p q
            (.fire (some dead) item [some dead]) ⟨[some dead], false⟩ true false
            (fun _ _ _ _ _ _ => queueDelegate_preserves params inputs q.keys) wf
        split
        · next next scan ran =>
          rw [ran] at step sound
          exact ih (silenced q next) sound step
        · next _ ran =>
          rw [ran] at step
          exact step

theorem disconnectClient_preserves_stores (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Nat) (wf : Server.WellFormed q.state) (ok : Queue.BufferOK q.queue) :
    FullQueueWF (disconnectClient params inputs q client) := by
  unfold disconnectClient
  cases found : q.state.clients[client]? with
  | none => trivial
  | some old =>
    dsimp only
    let lost := Queue.clientLost (clearOutput q none).queue client
    let after := (dropClientAt q.state client).state
    generalize (if inputs.notes && old.session.isSome then
        (renderAdditional q.state (dropClientAt q.state client).state
          (q.state.clients.zipIdx.filterMap fun (c, i) =>
            if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none)
          [(q.state, .clientDetached old.name)]).flatMap
          fun (i, lines) => lines.map (i, ·)
      else []) = detachNotices
    let reindexed := { reindexQueue client q.state.clients.length lost with
      latestWindowClients := latestAfterRemoval after lost.latestWindowClients
      notices := lost.notices ++ detachNotices }
    let detached : QueueState := ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩
    let p := liveQueueParams params inputs (queueParams params inputs (noteState detached)) detached
    have wfDrop := (dropClientAt q.state client).wellFormed wf
    have okDrop : Queue.BufferOK detached.queue := by
      simpa only [Queue.BufferOK, detached, reindexed, reindexQueue, lost, Queue.clientLost_buffers, clearOutput] using ok
    have kept := drainDeadClient_bufferOK params inputs p (q.state.clients.length - 1) p.fuel detached wfDrop okDrop
    have sound := drainDeadClient_preserves params inputs p (q.state.clients.length - 1) p.fuel detached wfDrop
    split
    · trivial
    · trivial
    · trivial
    all_goals
      rename_i mid ran
      rw [ran] at kept sound
      split
      · trivial
      · exact withNotices_fullQueueWF _ (finishEventsRekeyed_preserves_stores _ _ (quietNotices (lossSweep params inputs q.state
          { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue }).1) _ _ _
          (lossSweep_wellFormed params inputs q.state
            { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue } sound) kept)

inductive Reachable (params : Params) : Full → Prop where
  | initial : Reachable params (Exec.initial params)
  | boot : Reachable params (noteState (queued (Exec.initial params)))
  | client {full next : Full} {name : Bytes} {session : Option Nat} {i : Nat} {utf8 : Bool} {peer : Peer} :
      Reachable params full → addClient full name session utf8 peer = some (next, i) → Reachable params next
  | queueClient {q : QueueState} {next : Full} {name : Bytes} {session : Option Nat} {i : Nat} {utf8 : Bool} {peer : Peer} :
      Reachable params (noteState q) → addClient (noteState q) name session utf8 peer = some (next, i) →
      Reachable params (noteState { q with state := next.state, keys := next.keys })
  | stepCandidate {full : Full} {inv : Invocation} {argv : List Bytes} {result : Result} :
      Reachable params full → inv.client.all (fun i => full.state.clients[i]?.isSome) = true →
      dispatchCandidate params full inv argv = .step result → Reachable params result.full
  | text {q : QueueState} {inputs : QueueInputs} {client : Option Nat} {line : Bytes} {next : QueueState} :
      Reachable params (noteState q) → client.all (fun i => q.state.clients[i]?.isSome) = true →
      (runText params inputs q client line = .done next ∨ runText params inputs q client line = .blocked next) →
      Reachable params (noteState next)
  | argv {q : QueueState} {inputs : QueueInputs} {client : Option Nat} {args : List Bytes} {next : QueueState} :
      Reachable params (noteState q) → client.all (fun i => q.state.clients[i]?.isSome) = true →
      (runArgv params inputs q client args = .done next ∨ runArgv params inputs q client args = .blocked next) →
      Reachable params (noteState next)
  | lockEvent {q next : QueueState} {inputs : QueueInputs} {event : LockEvent} :
      Reachable params (noteState q) →
      (runLockEvent params inputs q event = .done next ∨
       runLockEvent params inputs q event = .blocked next) →
      Reachable params (noteState next)
  | alertInput {q next : QueueState} {inputs : QueueInputs} {input : Alerts.Input} :
      Reachable params (noteState q) →
      (runAlertInput params inputs q input = .done next ∨
       runAlertInput params inputs q input = .blocked next) →
      Reachable params (noteState next)
  | externalEvents {q next : QueueState} {inputs : QueueInputs} {events : List Hooks.Payload} :
      Reachable params (noteState q) →
      (runExternalEvents params inputs q events = .done next ∨
       runExternalEvents params inputs q events = .blocked next) →
      Reachable params (noteState next)
  | disconnect {q next : QueueState} {inputs : QueueInputs} {client : Nat} :
      Reachable params (noteState q) →
      (disconnectClient params inputs q client = .done next ∨
       disconnectClient params inputs q client = .blocked next) →
      Reachable params (noteState next)

theorem reachable_wellFormed {params : Params} {full : Full} (h : Reachable params full) :
    WellFormed full := by
  induction h with
  | initial => exact initial_wellFormed params
  | boot =>
    have wf := initial_wellFormed params
    exact noteState_wellFormed _ wf.server wf.buffers
  | client _ added ih => exact addClient_wellFormed ih added
  | @queueClient q next name session i utf8 peer _ added ih =>
    exact noteState_wellFormed _ (addClient_wellFormed ih added).server ih.buffers
  | stepCandidate _ _ ran ih => exact dispatchCandidate_wellFormed ih _ ran
  | @text q inputs client line next _ _ ran ih =>
    have wf := runText_preserves_stores params inputs q client line ih.server ih.buffers
    rcases ran with done | blocked
    · rwa [done] at wf
    · rwa [blocked] at wf
  | @argv q inputs client args next _ _ ran ih =>
    have wf := runArgv_preserves_stores params inputs q client args ih.server ih.buffers
    rcases ran with done | blocked
    · rwa [done] at wf
    · rwa [blocked] at wf
  | @lockEvent q next inputs event _ ran ih =>
    have wf := runLockEvent_preserves_stores params inputs q event ih.server ih.buffers
    rcases ran with done | blocked
    · rwa [done] at wf
    · rwa [blocked] at wf
  | @alertInput q next inputs input _ ran ih =>
    have wf := runAlertInput_preserves_stores params inputs q input ih.server ih.buffers
    rcases ran with done | blocked
    · rwa [done] at wf
    · rwa [blocked] at wf
  | @externalEvents q next inputs events _ ran ih =>
    have wf := runExternalEvents_preserves_stores params inputs q events ih.server ih.buffers
    rcases ran with done | blocked
    · rwa [done] at wf
    · rwa [blocked] at wf
  | @disconnect q next inputs client _ ran ih =>
    have wf := disconnectClient_preserves_stores params inputs q client ih.server ih.buffers
    rcases ran with done | blocked
    · rwa [done] at wf
    · rwa [blocked] at wf

theorem Reachable.step {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    {result : Result} (reached : Reachable params full)
    (client : inv.client.all (fun i => full.state.clients[i]?.isSome) = true)
    (ran : dispatch params full inv argv = .step result) : Reachable params result.full :=
  Reachable.stepCandidate reached client ((dispatch_eq_candidate (reachable_wellFormed reached)).symm.trans ran)

theorem reachable_ids_fresh {params : Params} {full : Full} (h : Reachable params full) :
    (∀ s ∈ full.state.sessions, s.id < full.state.nextSession) ∧
    (∀ w ∈ full.state.windows, w.id < full.state.nextWindow) ∧
    (∀ id ∈ (paneOwners full.state.windows).map Prod.fst, id < full.state.nextPane) :=
  let wf := (reachable_wellFormed h).server
  ⟨wf.sessionBound, wf.windowBound, wf.paneBound⟩

theorem projectedActivePanes {g : Given} {st : State} (wf : Server.WellFormed st) :
    ∀ w ∈ (toFind g st).windows, ∃ p ∈ w.panes, w.active = some p.id := by
  intro w hw
  obtain ⟨original, hm, rfl⟩ := List.mem_map.mp (show w ∈ st.windows.map _ from hw)
  have hp := (wf.windowsValid original hm).activePane
  rw [← findWindow_paneIds g st] at hp
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp hp
  exact ⟨p, hp, congrArg some eq.symm⟩

theorem fromClient_valid_of_active (srv : Find.Server)
    (active : ∀ w ∈ srv.windows, ∃ p ∈ w.panes, w.active = some p.id)
    (client : Option Nat) (flags : Find.Flags) (state : Find.FindState)
    (h : Find.fromClient srv client flags = some state) : Find.validState srv state = true := by
  cases hd : Find.Resolution.clientDefault srv client flags with
  | none => simp [Find.fromClient, hd] at h
  | some pair =>
    obtain ⟨sid, index⟩ := pair
    simp [Find.fromClient, hd] at h
    cases hs : Find.Resolution.sessionById srv sid with
    | none => simp [Find.Resolution.stateFromCurrent, hs] at h
    | some s =>
      cases hi : s.current with
      | none => simp [Find.Resolution.stateFromCurrent, hs, hi] at h
      | some i =>
        cases hl : Find.Resolution.linkAt s i with
        | none => simp [Find.Resolution.stateFromCurrent, hs, hi, hl] at h
        | some l =>
          cases hw : Find.Resolution.windowById srv l.window with
          | none => simp [Find.Resolution.stateFromCurrent, hs, hi, hl, hw] at h
          | some w =>
            obtain ⟨p, hp, ha⟩ := active w (List.mem_of_find?_eq_some hw)
            have hm : Find.Resolution.windowHasPane w p.id = true := List.any_eq_true.mpr ⟨p, hp, by simp⟩
            simp [Find.Resolution.stateFromCurrent, hs, hi, hl, hw] at h
            subst state
            simp [Find.validState, ha, hs, hl, hw, hm]

theorem resolve_wellFormed_ne_fatal {g : Given} {st : State} (wf : Server.WellFormed st)
    (inv : Invocation) (input : Option Bytes) (type : Find.FindType) (flags : Find.Flags) :
    resolveTarget g st inv input type flags ≠ .fatal := by
  let srv := toFind g st
  let ctx : Find.Context := ⟨inv.client, inv.current⟩
  have selected (state : Find.FindState)
      (mem : Find.Resolution.selectCurrent srv ctx flags = some state) :
      Find.validState srv state = true := by
    unfold Find.Resolution.selectCurrent at mem
    split at mem
    next marked =>
      cases mem
      cases hf : flags.defaultMarked <;> simp [hf, Find.checkMarked] at marked
      exact marked
    next =>
      split at mem
      next current => cases mem; exact current
      next =>
        exact fromClient_valid_of_active srv (projectedActivePanes wf)
          inv.client flags state mem
  change Find.resolve g.find srv ctx input type flags ≠ .fatal
  unfold Find.resolve
  split
  next => simp
  next state found =>
    simp only [selected state found, ite_true]
    cases Find.Resolution.resolveWithCurrent _ _ _ _ <;> simp [Find.Resolution.toOutcome]

theorem reachable_resolve_total {params : Params} {full : Full} (h : Reachable params full)
    (inv : Invocation) (input : Option Bytes) (type : Find.FindType) (flags : Find.Flags) :
    resolveTarget (given params full) full.state inv input type flags ≠ .fatal :=
  resolve_wellFormed_ne_fatal (reachable_wellFormed h).server inv input type flags

theorem familyOutside_ne_invariant (reason : Bytes) {rejection : InvariantCheck} :
    familyOutside reason ≠ .rejected rejection := by
  intro h
  cases h

theorem beyond_ne_invariant (reason : String) {rejection : InvariantCheck} : beyond reason ≠ .rejected rejection :=
  familyOutside_ne_invariant _

theorem diagnose_ne_invariant (full : Full) (error : Diagnostic) {rejection : InvariantCheck} :
    diagnose full error ≠ .rejected rejection := by
  cases error
  · intro h; contradiction
  · exact familyOutside_ne_invariant _

theorem runOptions_ne_invariant (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) {rejection : InvariantCheck} : runOptions params full inv cmd ≠ .rejected rejection := by
  unfold runOptions
  split
  · exact diagnose_ne_invariant _ _
  · dsimp only
    split
    · simp only [List.any_nil, Bool.false_eq_true, ite_false]
      intro h; contradiction
    · split
      · exact beyond_ne_invariant _
      · intro h; contradiction

theorem runEnvironment_ne_invariant (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) {rejection : InvariantCheck} : runEnvironment params full inv cmd ≠ .rejected rejection := by
  unfold runEnvironment
  split
  · exact diagnose_ne_invariant _ _
  · intro h; contradiction

theorem runBuffer_ne_invariant (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) {rejection : InvariantCheck} : runBuffer params full inv cmd ≠ .rejected rejection := by
  unfold runBuffer
  split
  · exact diagnose_ne_invariant _ _
  · split
    · exact beyond_ne_invariant _
    · split
      · exact beyond_ne_invariant _
      · intro h; contradiction

theorem checkFamily_ne_invariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} {rejection : InvariantCheck} (wf : Server.WellFormed step.state) :
    checkFamily params full inv cmd step ≠ .rejected rejection := by
  unfold checkFamily
  cases step.status
  <;> simp only [@decide_eq_true _ (Sessions.decideState step.state) wf, ite_true]
  · intro h; contradiction
  · intro h; contradiction
  · exact familyOutside_ne_invariant _

theorem familyStepChecked_readonly_sound {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (readOnly : isFamilyReadOnly cmd = true) (before : Server.WellFormed full.state) :
    familyStepChecked params full inv cmd = (familyStep params full inv cmd false).map Except.ok := by
  let g := givenForCommand params full inv cmd
  have plain : Sessions.entryName cmd = bytes "has-session" ∨ Sessions.entryName cmd = bytes "list-sessions" ∨
      Sessions.entryName cmd = bytes "list-windows" ∨ Sessions.entryName cmd = bytes "list-panes" ∨
      Sessions.entryName cmd = bytes "display-message" ∨ Sessions.entryName cmd = bytes "select-pane" := by
    rcases family_read_names readOnly with a | b | c | d | e | f
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr f.1))))
  have noGroup := groupCommand_readonly_none (givenForCommand params full inv cmd) full.state inv cmd plain
  cases chosen : Sessions.command (Sessions.entryName cmd) with
  | none => simp [familyStepChecked, familyStep, Sessions.runWithGroupsChecked, runSessionUnchecked, noGroup, chosen]
  | some run =>
    let boundary := Sessions.commandBoundary full.state cmd (run g full.state inv cmd)
    have ran : familyStep params full inv cmd false = some boundary := by
      simp [familyStep, runSessionUnchecked, noGroup, chosen, boundary, g]
    have good : Server.WellFormed boundary.state := by
      rw [familyStep_raw_readonly readOnly ran]
      exact before
    rw [ran]
    simp [familyStepChecked, Sessions.runWithGroupsChecked, noGroup, chosen, Sessions.checkStep, ← show
      boundary = Sessions.commandBoundary full.state cmd (run (givenForCommand params full inv cmd) full.state inv cmd) from rfl, good]

theorem runFamily_readonly_ne_invariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {rejection : InvariantCheck} (readOnly : isFamilyReadOnly cmd = true)
    (before : Server.WellFormed full.state) :
    runFamily params full inv cmd ≠ .rejected rejection := by
  simp only [runFamily, ite_true, familyStepChecked_readonly_sound readOnly before]
  split
  · exact beyond_ne_invariant _
  · cases ran : familyStep params full inv cmd false with
    | none => exact beyond_ne_invariant _
    | some step =>
      simp only [Option.map_some, readOnly, ite_true]
      cases step.status <;> intro h <;> cases h

theorem runFamily_ne_invariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {rejection : InvariantCheck}
    (sound : ∀ step, familyStep params full inv cmd = some step → Server.WellFormed step.state)
    (ready : familyStepChecked params full inv cmd ≠ some (.error rejection)) :
    runFamily params full inv cmd ≠ .rejected rejection := by
  cases restricted : familyRestriction inv cmd with
  | some reason => simpa only [runFamily, restricted] using beyond_ne_invariant reason
  | none =>
    cases ran : familyStepChecked params full inv cmd with
    | none => simpa only [runFamily, restricted, ite_true, ran] using beyond_ne_invariant "command implementation"
    | some chosen =>
      cases chosen with
      | error check =>
        intro rejected
        have same : check = rejection := Outcome.rejected.inj (by simpa only [runFamily, restricted, ite_true, ran] using rejected)
        exact ready (same ▸ ran)
      | ok step =>
        simp only [runFamily, restricted, ite_true, ran]
        split
        · cases step.status <;> intro h <;> cases h
        · exact checkFamily_ne_invariant (sound step (familyStepChecked_legacy ran))

theorem preserveFull_invariant (full : Full) (out : Outcome) {rejection : InvariantCheck}
    (h : preserveFull full out = .rejected rejection) : out = .rejected rejection := by
  cases out with
  | step result => cases h
  | outside reason => cases h
  | rejected check => exact h

theorem runClients_ne_invariant (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) {rejection : InvariantCheck} : runClients params full inv cmd ≠ .rejected rejection := by
  unfold runClients
  split
  · exact beyond_ne_invariant _
  · dsimp only
    split
    · exact beyond_ne_invariant _
    · split
      · exact familyOutside_ne_invariant _
      all_goals intro h; cases h

theorem publishJson_ne_invariant (full : Full) (step : Step) {rejection : InvariantCheck} :
    publishJson full step ≠ .rejected rejection := by
  cases status : step.status with
  | outside reason => simpa only [publishJson, status] using familyOutside_ne_invariant reason
  | ok | error => simp [publishJson, status]

theorem runJson_ne_invariant (full : Full) (step : Step) {rejection : InvariantCheck}
    (wf : Server.WellFormed step.state) :
    runJson full step ≠ .rejected rejection := by
  cases status : step.status <;>
    simp only [runJson, status, @decide_eq_true _ (Sessions.decideState step.state) wf, ite_true] <;>
    intro h <;> cases h

theorem publishDisposition_ne_invariant (full : Full) (step : Step) (check : Bool := true)
    {rejection : InvariantCheck} (wf : check = true → (Server.WellFormed step.state ∧ Groups.GroupsOK step.state ∧ Groups.Synchronized step.state)) :
    publishDisposition full step check ≠ .rejected rejection := by
  cases status : step.status with
  | outside reason => simpa only [publishDisposition, status] using familyOutside_ne_invariant reason
  | ok | error =>
    cases check
    · simp [publishDisposition, status]
    · have good := wf rfl
      simp [publishDisposition, status, @decide_eq_true _ (decideDispositionPublication full.state step.state)
        ⟨good.1, dispositionGroups_of_invariants full.state good.2.1 good.2.2⟩]

theorem runKeys_ne_invariant (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) {rejection : InvariantCheck} : runKeys params full inv cmd ≠ .rejected rejection := by
  unfold runKeys
  split
  · exact diagnose_ne_invariant _ _
  · split
    · exact beyond_ne_invariant "key command"
    · split
      · exact familyOutside_ne_invariant _
      · intro h; cases h
      · split
        · exact beyond_ne_invariant "key listing status line"
        · split
          · split
            · exact diagnose_ne_invariant _ _
            · intro h; cases h
          · intro h; cases h

theorem runMaintenance_ne_invariant (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) {rejection : InvariantCheck} :
    runMaintenance params full inv cmd ≠ .rejected rejection := by
  unfold runMaintenance publishFamily
  split
  · exact familyOutside_ne_invariant _
  all_goals intro ran; cases ran

theorem execute_ne_invariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {check : Bool} {rejection : InvariantCheck}
    (disposition : ∀ step, windowDispositionStep params full inv cmd = some step →
      check = true → (Server.WellFormed step.state ∧ Groups.GroupsOK step.state ∧ Groups.Synchronized step.state))
    (json : ∀ step, checkedPaneStep params full inv cmd = some step →
      check = true → Server.WellFormed step.state)
    (family : runFamily params full inv cmd check ≠ .rejected rejection) :
    execute params full inv cmd check ≠ .rejected rejection := by
  have routed : executeCommand params full inv cmd check ≠ .rejected rejection := by
    cases row : coverageFor (Sessions.entryName cmd) with
    | none => simpa only [executeCommand, row] using beyond_ne_invariant "missing coverage row"
    | some cover =>
      cases cover with
      | outside reason => simpa only [executeCommand, row] using beyond_ne_invariant reason.text
      | modelled | partly _ =>
        simp only [executeCommand, row]
        split
        · exact runMaintenance_ne_invariant _ _ _ _
        split
        · exact runDisplayMessage_ne_invariant _ _ _ _
        split
        · exact runOptions_ne_invariant _ _ _ _
        · split
          · exact runEnvironment_ne_invariant _ _ _ _
          · split
            · exact runBuffer_ne_invariant _ _ _ _
            · split
              · exact runClients_ne_invariant _ _ _ _
              · split
                · exact runKeys_ne_invariant _ _ _ _
                · split
                  · next step ran => exact publishDisposition_ne_invariant _ _ check (disposition step ran)
                  · split
                    · next step ran =>
                      split
                      · next checked => exact runJson_ne_invariant _ _ (json step ran checked)
                      · exact publishJson_ne_invariant _ _
                    · exact family
  exact fun ran => routed (execute_rejected_iff.mp ran)

theorem commandBoundary_preserves_bundle {st : State} {cmd : Parse.Cmd} {raw : Step}
    (before : Server.WellFormed st ∧ Groups.GroupsOK st ∧ Groups.Synchronized st)
    (after : Server.WellFormed raw.state ∧ Groups.GroupsOK raw.state ∧ Groups.Synchronized raw.state) :
    let cb := Sessions.commandBoundary st cmd raw
    (Server.WellFormed cb.state ∧ Groups.GroupsOK cb.state ∧ Groups.Synchronized cb.state) ∧
      Sessions.checkedStep st cmd raw = cb := by
  let cb := Sessions.commandBoundary st cmd raw
  have cbGood : Server.WellFormed cb.state ∧ Groups.GroupsOK cb.state ∧ Groups.Synchronized cb.state := by
    unfold cb Sessions.commandBoundary
    cases hs : raw.status with
    | ok => exact after
    | outside _ => exact before
    | error =>
      by_cases ec : Sessions.errorChangesState cmd raw = true
      · simp only [ec, ite_true]; exact after
      · simp only [ec, Bool.false_eq_true, ite_false]; exact before
  refine ⟨cbGood, ?_⟩
  have decTrue : @decide (Server.WellFormed cb.state) (Sessions.decideState cb.state) = true :=
    @decide_eq_true (Server.WellFormed cb.state) (Sessions.decideState cb.state) cbGood.1
  rw [Sessions.checkedStep_eq]
  change (if Sessions.boundaryFault cb || @decide (Server.WellFormed cb.state) (Sessions.decideState cb.state) then cb
    else Sessions.outside st "server state invariant check") = cb
  simp [decTrue]

theorem session_runWithGroups_sound {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) (sync : Groups.Synchronized st)
    (safe : ¬ Groups.GroupedInputException g st inv cmd) :
    Sessions.runWithGroups g st inv cmd = runSessionUnchecked g st inv cmd ∧
      Sessions.runWithGroupsChecked g st inv cmd = (runSessionUnchecked g st inv cmd).map Except.ok ∧
      ∀ step, runSessionUnchecked g st inv cmd = some step →
        Server.WellFormed step.state ∧ Groups.GroupsOK step.state ∧ Groups.Synchronized step.state := by
  cases routed : Sessions.groupCommand (Sessions.entryName cmd) g st inv cmd with
  | some raw =>
    have rawRan : Sessions.rawWithGroups g st inv cmd = some raw := by
      simp [Sessions.rawWithGroups, routed]
    have rawGood := (Groups.groups_run_preserves wf groups sync rawRan).resolve_right safe
    have noFault := Groups.boundaryFault_of_wellFormed rawGood.1
    refine ⟨?_, ?_, ?_⟩
    · simp [Sessions.runWithGroups_eq, runSessionUnchecked, routed, noFault]
    · simp [Sessions.runWithGroupsChecked, Sessions.checkGroupedStep, runSessionUnchecked, routed, noFault]
    · intro step ran
      simp only [runSessionUnchecked, routed, Option.some.injEq] at ran
      rw [← ran]
      unfold Sessions.atomicOutside
      cases raw.status with
      | ok => exact rawGood
      | error => exact rawGood
      | outside _ => exact ⟨wf, groups, sync⟩
  | none =>
    cases choice : Sessions.command (Sessions.entryName cmd) with
    | none =>
      refine ⟨by simp [Sessions.runWithGroups_eq, Sessions.run, runSessionUnchecked, routed, choice],
        by simp [Sessions.runWithGroupsChecked, runSessionUnchecked, routed, choice], ?_⟩
      intro step ran
      simp [runSessionUnchecked, routed, choice] at ran
    | some exec =>
      have rawRan : Sessions.rawWithGroups g st inv cmd = some (exec g st inv cmd) := by
        simp [Sessions.rawWithGroups, routed, choice]
      have rawGood := (Groups.groups_run_preserves wf groups sync rawRan).resolve_right safe
      have cb := commandBoundary_preserves_bundle (cmd := cmd) ⟨wf, groups, sync⟩ rawGood
      refine ⟨?_, ?_, ?_⟩
      · simp [Sessions.runWithGroups_eq, Sessions.run, runSessionUnchecked, routed, choice, cb.2]
      · have good : Server.WellFormed (Sessions.commandBoundary st cmd (exec g st inv cmd)).state := cb.1.1
        simp [Sessions.runWithGroupsChecked, Sessions.checkStep, runSessionUnchecked, routed, choice, good]
      · intro step ran
        simp only [runSessionUnchecked, routed, choice, Option.map_some, Option.some.injEq] at ran
        rw [← ran]
        exact cb.1

theorem session_runWithGroups_ungrouped_plain {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (wf : Server.WellFormed st) (ungrouped : Ungrouped st)
    (plain : Sessions.Plain g st cmd) :
    Sessions.runWithGroups g st inv cmd = runSessionUnchecked g st inv cmd ∧
      Sessions.runWithGroupsChecked g st inv cmd = (runSessionUnchecked g st inv cmd).map Except.ok ∧
      ∀ step, runSessionUnchecked g st inv cmd = some step →
        Server.WellFormed step.state ∧ Groups.GroupsOK step.state ∧ Groups.Synchronized step.state := by
  have groups := Groups.allUngrouped_groupsOK ungrouped
  have sync := Groups.allUngrouped_synchronized ungrouped
  by_cases groupedNew : Sessions.entryName cmd = bytes "new-session" ∧ (Sessions.flag cmd 't').isSome = true
  · apply session_runWithGroups_sound wf groups sync
    intro exc
    rcases exc with ⟨_, targetArg, _, _, s, _, _, _, m, hm, mg⟩ | ⟨hName, _⟩ | ⟨hName, _⟩ | ⟨hName, _⟩ | ⟨hName, _⟩
    · rw [ungrouped m hm] at mg
      cases mg
    all_goals
      rw [groupedNew.1] at hName
      exact absurd hName (by decide +kernel)
  · have legacy : Sessions.entryName cmd = bytes "new-session" → Sessions.flag cmd 't' = none := by
      intro hName
      cases ht : Sessions.flag cmd 't' with
      | none => rfl
      | some v => exact (groupedNew ⟨hName, by simp [ht]⟩).elim
    have routed := Groups.ungrouped_dispatch ungrouped legacy (g := g) (inv := inv)
    cases choice : Sessions.command (Sessions.entryName cmd) with
    | none =>
      refine ⟨by simp [Sessions.runWithGroups_eq, Sessions.run, runSessionUnchecked, routed, choice],
        by simp [Sessions.runWithGroupsChecked, runSessionUnchecked, routed, choice], ?_⟩
      intro step ran
      simp [runSessionUnchecked, routed, choice] at ran
    | some exec =>
      have notExc := Sessions.not_exceptional_of (inv := inv) wf plain
      have rawStep := (Groups.plain_command_allUngrouped wf ungrouped choice).resolve_right notExc
      have rawGood : Server.WellFormed (exec g st inv cmd).state ∧
          Groups.GroupsOK (exec g st inv cmd).state ∧ Groups.Synchronized (exec g st inv cmd).state :=
        ⟨rawStep.1.1.close, rawStep.1.2, rawStep.2⟩
      have cb := commandBoundary_preserves_bundle (cmd := cmd) ⟨wf, groups, sync⟩ rawGood
      refine ⟨?_, ?_, ?_⟩
      · simp [Sessions.runWithGroups_eq, Sessions.run, runSessionUnchecked, routed, choice, cb.2]
      · have good : Server.WellFormed (Sessions.commandBoundary st cmd (exec g st inv cmd)).state := cb.1.1
        simp [Sessions.runWithGroupsChecked, Sessions.checkStep, runSessionUnchecked, routed, choice, good]
      · intro step ran
        simp only [runSessionUnchecked, routed, choice, Option.map_some, Option.some.injEq] at ran
        rw [← ran]
        exact cb.1

end Tmuxspec.Server.Exec
