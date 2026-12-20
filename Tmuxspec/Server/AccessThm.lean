import Tmuxspec.Server.Access

namespace Tmuxspec.Server.Access

def RegistryWF (owner : Nat) (acl : Registry) : Prop :=
  (acl.map Prod.fst).Nodup ∧ acl.lookup (user 0) = some false ∧
    acl.lookup (user owner) = some false

theorem initial_wf (owner : Nat) : RegistryWF owner (initial owner) := by
  by_cases zero : owner = 0
  · subst owner
    simp [RegistryWF, initial]
  · have different : (((false, owner) : Key) == (false, 0)) = false :=
      beq_eq_false_iff_ne.mpr (by simpa using zero)
    simp [RegistryWF, initial, zero, List.lookup_cons, different, user, Ne.symm zero]

theorem lookup_erase_other (acl : Registry) {target removed : Key} (other : target ≠ removed) :
    (erase acl removed).lookup target = acl.lookup target := by
  induction acl with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨key, mode⟩ := row
    have distinct : (target == removed) = false := beq_eq_false_iff_ne.mpr other
    simp only [erase] at ih ⊢
    by_cases same : key = removed
    · subst key
      simp [List.lookup_cons, distinct, ih]
    · simp [List.lookup_cons, same, ih]

theorem lookup_put_other (acl : Registry) {target changed : Key} (other : target ≠ changed)
    (mode : Bool) : (put acl changed mode).lookup target = acl.lookup target := by
  simp [put, List.lookup_cons, beq_eq_false_iff_ne.mpr other, lookup_erase_other acl other]

theorem erase_nodup (acl : Registry) (key : Key) (wf : (acl.map Prod.fst).Nodup) :
    ((erase acl key).map Prod.fst).Nodup :=
  ((List.filter_sublist (p := fun row : Key × Bool => row.1 != key)).map Prod.fst).nodup wf

theorem erase_absent (acl : Registry) (key : Key) : key ∉ (erase acl key).map Prod.fst := by
  intro found
  obtain ⟨row, member, equal⟩ := List.mem_map.mp found
  have keep := (List.mem_filter.mp member).2
  simp [equal] at keep

theorem erase_put_absent (acl : Registry) (key : Key) (mode : Bool)
    (absent : acl.lookup key = none) : erase (put acl key mode) key = acl := by
  have same : erase acl key = acl := List.filter_eq_self.mpr (by
    intro row member
    have different := List.lookup_eq_none_iff.mp absent row member
    simpa [ne_comm] using different)
  unfold put
  rw [same]
  simpa [erase, same] using same

def Editable (owner : Nat) (edit : Edit) : Prop :=
  match edit with
  | .keep => True
  | .add key _ _ | .remove key => key ≠ user 0 ∧ key ≠ user owner

theorem choose_editable {st : State} {cmd : Parse.Cmd} {key : Key} {name : Bytes} {edit : Edit}
    (chosen : choose st cmd key name = .ok edit) : Editable st.serverUid edit := by
  simp only [choose] at chosen
  split at chosen
  · contradiction
  · rename_i allowed
    have unprotected : key ≠ user 0 ∧ key ≠ user st.serverUid := by
      obtain ⟨grp, id⟩ := key
      cases grp <;> simp_all [protectedKey, user]
    repeat first
      | contradiction
      | (injection chosen with h; subst edit; exact unprotected)
      | (injection chosen with h; subst edit; trivial)
      | split at chosen

theorem apply_list_wf {st : State} {edit : Edit} (wf : RegistryWF st.serverUid st.accessList)
    (allowed : Editable st.serverUid edit) :
    RegistryWF st.serverUid (apply st edit).state.accessList := by
  cases edit with
  | keep => exact wf
  | add key mode revisit =>
    change RegistryWF st.serverUid (put st.accessList key mode)
    exact ⟨List.nodup_cons.mpr ⟨erase_absent _ _, erase_nodup _ _ wf.1⟩,
      (lookup_put_other _ (Ne.symm allowed.1) _).trans wf.2.1,
      (lookup_put_other _ (Ne.symm allowed.2) _).trans wf.2.2⟩
  | remove key =>
    exact ⟨erase_nodup _ _ wf.1, (lookup_erase_other _ (Ne.symm allowed.1)).trans wf.2.1,
      (lookup_erase_other _ (Ne.symm allowed.2)).trans wf.2.2⟩

theorem plan_editable {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd} {edit : Edit}
    (result : plan g st inv cmd = .update edit) : Editable st.serverUid edit := by
  unfold plan at result
  simp only [Id.run, Pure.pure] at result
  repeat first
    | contradiction
    | (rename_i other chosen; injection result with equal; subst edit; exact choose_editable chosen)
    | split at result

theorem access_list_wf (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : RegistryWF st.serverUid st.accessList) :
    RegistryWF st.serverUid (runAccess g st inv cmd).change.state.accessList := by
  unfold runAccess
  cases h : plan g st inv cmd <;> first | exact wf | exact apply_list_wf wf (plan_editable h)

theorem access_add_remove {st : State} {g : Given} {inv : Invocation}
    {add remove : Parse.Cmd} {key : Key} {mode revisit : Bool}
    (absent : st.accessList.lookup key = none)
    (added : plan g st inv add = .update (.add key mode revisit))
    (removed : let next := (runAccess g st inv add).change.state
      plan g next inv remove = .update (.remove key)) :
    (runAccess g (runAccess g st inv add).change.state inv remove).change.state.accessList =
      st.accessList := by
  have first : runAccess g st inv add = Clients.success (apply st (.add key mode revisit)) := by
    rw [runAccess, added]
  rw [first] at removed ⊢
  rw [runAccess, removed]
  exact erase_put_absent st.accessList key mode absent

theorem run_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {result : Clients.Result st} (ran : run g st inv cmd = some result) (wf : WellFormed st) :
    WellFormed (result.step inv).state :=
  result.change.wellFormed wf

theorem run_clientsWF {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {result : Clients.Result st} (ran : run g st inv cmd = some result)
    (wf : WellFormed st) (cf : Clients.ClientsWF st) : Clients.ClientsWF (result.step inv).state :=
  result.change.clientsWF wf cf

open Parse (bytes)
open Clients (clientHas setClientFlag)

structure AccountInput (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (key : Key) (canonical : Bytes) where
  entry : Sessions.entryName cmd = bytes "server-access"
  unlisted : Sessions.has cmd 'l' = false
  raw : Bytes
  expanded : Bytes
  operand : (Sessions.positionals cmd).head? = some raw
  expansion : expandName g st inv raw = some expanded
  kind : Sessions.has cmd 'g' = key.1
  account : (if key.1 then g.aclGroupByName (Parse.Lex.cString expanded)
    else g.aclUserByName (Parse.Lex.cString expanded)) = some (key.2, canonical)

theorem run_account {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd} {key : Key}
    {name : Bytes} (input : AccountInput g st inv cmd key name) :
    run g st inv cmd = some (match choose st cmd key name with
      | .ok edit => Clients.success (apply st edit)
      | .error err => Clients.fail st err) := by
  have pair : (key.1, key.2) = key := rfl
  simp [run, runAccess, plan, input.entry, input.unlisted, input.operand, input.expansion,
    input.kind, input.account, pair]
  cases h : choose st cmd key name <;> simp [h]

structure PlainFlags (cmd : Parse.Cmd) (adding deleting : Bool) : Prop where
  add : Sessions.has cmd 'a' = adding
  remove : Sessions.has cmd 'd' = deleting
  noRead : Sessions.has cmd 'r' = false
  noWrite : Sessions.has cmd 'w' = false

theorem run_plain_add {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd} {key : Key}
    {name : Bytes} (input : AccountInput g st inv cmd key name) (flags : PlainFlags cmd true false)
    (allowed : protectedKey st.serverUid key = false) (absent : st.accessList.lookup key = none) :
    run g st inv cmd = some (Clients.success (apply st (.add key false false))) := by
  rw [run_account input]
  simp [choose, allowed, absent, flags.add, flags.remove, flags.noRead, flags.noWrite]

theorem run_plain_remove {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd} {key : Key}
    {name : Bytes} (input : AccountInput g st inv cmd key name) (flags : PlainFlags cmd false true)
    (allowed : protectedKey st.serverUid key = false)
    (present : (st.accessList.lookup key).isSome = true) :
    run g st inv cmd = some (Clients.success (apply st (.remove key))) := by
  rw [run_account input]
  simp [choose, allowed, present, flags.add, flags.remove, flags.noRead, flags.noWrite]

def plainAddedState (st : State) (key : Key) : State :=
  { st with accessList := put st.accessList key false }

theorem plain_add_state (st : State) (key : Key) :
    (apply st (.add key false false)).state = plainAddedState st key := by
  simp [apply, writeRegistry, plainAddedState]

theorem run_add_remove {g : Given} {st : State} {inv : Invocation} {add remove : Parse.Cmd}
    {key : Key} {addName removeName : Bytes}
    (addInput : AccountInput g st inv add key addName)
    (removeInput : AccountInput g (plainAddedState st key) inv remove key removeName)
    (addFlags : PlainFlags add true false) (removeFlags : PlainFlags remove false true)
    (allowed : protectedKey st.serverUid key = false) (absent : st.accessList.lookup key = none) :
    ∃ first : Clients.Result st, ∃ last : Clients.Result first.change.state,
      run g st inv add = some first ∧ first.status = .ok ∧ first.change.state.clients = st.clients ∧
      run g first.change.state inv remove = some last ∧ last.status = .ok ∧
      last.change.state.accessList = st.accessList ∧
      last.change.state.clients = st.clients.map (recheck st.accessList) := by
  let first := Clients.success (apply st (.add key false false))
  have middle : first.change.state = plainAddedState st key := plain_add_state st key
  have target : AccountInput g first.change.state inv remove key removeName := middle.symm ▸ removeInput
  have present : (first.change.state.accessList.lookup key).isSome = true := by
    rw [middle]
    simp [plainAddedState, put]
  have permitted : protectedKey first.change.state.serverUid key = false := by
    rw [middle]
    exact allowed
  refine ⟨first, Clients.success (apply first.change.state (.remove key)),
    run_plain_add addInput addFlags allowed absent, rfl, ?_,
    run_plain_remove target removeFlags permitted present, rfl, ?_, ?_⟩
  · rw [middle]
    rfl
  · change erase first.change.state.accessList key = _
    rw [middle]
    exact erase_put_absent st.accessList key false absent
  · change first.change.state.clients.map (recheck (erase first.change.state.accessList key)) = _
    rw [middle]
    change st.clients.map (recheck (erase (put st.accessList key false) key)) = _
    rw [erase_put_absent st.accessList key false absent]

theorem run_refuses_protected {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {key : Key} {name : Bytes} (input : AccountInput g st inv cmd key name)
    (protectedId : key = user 0 ∨ key = user st.serverUid) :
    run g st inv cmd = some (Clients.fail st (name ++ bytes " owns the server, can't change access")) := by
  rw [run_account input]
  rcases protectedId with rfl | rfl <;> simp [choose, protectedKey, user]

theorem lookup_erase_self (acl : Registry) (key : Key) : (erase acl key).lookup key = none := by
  apply List.lookup_eq_none_iff.mpr
  intro row member
  have kept := (List.mem_filter.mp member).2
  simpa [ne_comm] using kept

theorem permission_after_user_removal (acl : Registry) (uid : Nat) (gid : Option Nat) :
    permission (erase acl (user uid)) uid gid =
      if uid == 4294967295 then none
      else (gid.filter (· != 4294967295)).bind (fun id => acl.lookup (group id)) := by
  have other (id : Nat) : group id ≠ user uid := by simp [group, user]
  simp only [permission, lookup_erase_self, Option.orElse_none]
  cases h : gid.filter (· != 4294967295)
  · rfl
  · simp [lookup_erase_other acl (other _)]

theorem finishExits_clients (st : State) :
    (finishExits st).state.clients = st.clients.filter (·.accessExit.isNone) := by
  simp only [finishExits, Clients.retainClients, Clients.putClients, Clients.recount]
  change List.map Prod.fst (st.clients.zipIdx.filter ((·.accessExit.isNone) ∘ Prod.fst)) = _
  rw [← List.filter_map, List.zipIdx_map_fst]

theorem run_removal_rechecks {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {key : Key} {name : Bytes} (input : AccountInput g st inv cmd key name)
    (flags : PlainFlags cmd false true) (allowed : protectedKey st.serverUid key = false)
    (present : (st.accessList.lookup key).isSome = true) :
    ∃ out : Clients.Result st, run g st inv cmd = some out ∧ out.status = .ok ∧
      out.change.state.accessList = erase st.accessList key ∧
      out.change.state.clients = st.clients.map (recheck (erase st.accessList key)) :=
  ⟨_, run_plain_remove input flags allowed present, rfl, rfl, rfl⟩

theorem run_remove_attached {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {uid i sid : Nat} {name : Bytes} {c : Client}
    (input : AccountInput g st inv cmd (user uid) name) (flags : PlainFlags cmd false true)
    (allowed : protectedKey st.serverUid (user uid) = false)
    (present : (st.accessList.lookup (user uid)).isSome = true)
    (client : st.clients[i]? = some c) (sameUid : c.uid = uid) (attached : c.session = some sid)
    (noGroup : (c.peerGid.filter (· != 4294967295)).bind
      (fun id => st.accessList.lookup (group id)) = none) (undetached : Clients.detachExit c = false) :
    ∃ out : Clients.Result st, run g st inv cmd = some out ∧ out.status = .ok ∧
      out.change.state.clients[i]? = some { c with accessExit := some denial } ∧
      { c with accessExit := some denial } ∉ (finishExits out.change.state).state.clients := by
  let out := Clients.success (apply st (.remove (user uid)))
  refine ⟨out, run_plain_remove input flags allowed present, rfl, ?_, ?_⟩
  · change (st.clients.map (recheck (erase st.accessList (user uid))))[i]? = _
    simp only [List.getElem?_map, client, Option.map_some]
    unfold recheck
    rw [sameUid, permission_after_user_removal, noGroup]
    by_cases reserved : (uid == 4294967295) = true <;> simp [reserved, undetached]
  · rw [finishExits_clients]
    simp

theorem recheck_keeps_detach (acl : Registry) {c : Client} (marked : Clients.detachExit c = true) :
    (recheck acl c).accessExit = some [] := by
  have pending : c.accessExit = some [] := by
    unfold Clients.detachExit at marked
    exact eq_of_beq (Bool.and_eq_true_iff.mp marked).1
  unfold recheck
  split
  · rw [if_pos marked]
    exact pending
  · exact pending

theorem sessionExit_keeps_access {c : Client} {message : Bytes} (marked : c.accessExit = some message) :
    (Clients.sessionExit c).accessExit = some message := by
  simp [Clients.sessionExit, marked]

theorem exitingClient_keeps_access (after : State) (keepSession : Bool) {c : Client} {message : Bytes}
    (marked : c.accessExit = some message) :
    (Clients.exitingClient after keepSession c).accessExit = some message := by
  simp [Clients.exitingClient, Clients.sessionExit, marked]

theorem sessionExit_keeps_detach {c : Client} (marked : Clients.detachExit c = true) :
    Clients.detachExit (Clients.sessionExit c) = true := by
  unfold Clients.detachExit at marked
  have pending : c.accessExit = some [] := eq_of_beq (Bool.and_eq_true_iff.mp marked).1
  simp [Clients.detachExit, Clients.sessionExit, pending, (Bool.and_eq_true_iff.mp marked).2]

theorem exitingClient_keeps_detach (after : State) (keepSession : Bool) {c : Client}
    (marked : Clients.detachExit c = true) :
    Clients.detachExit (Clients.exitingClient after keepSession c) = true := by
  unfold Clients.detachExit at marked
  have pending : c.accessExit = some [] := eq_of_beq (Bool.and_eq_true_iff.mp marked).1
  simp [Clients.detachExit, Clients.exitingClient, Clients.sessionExit, pending,
    (Bool.and_eq_true_iff.mp marked).2]

theorem recheck_after_session_loss (acl : Registry) (after : State) (keepSession : Bool) {c : Client}
    (marked : Clients.detachExit c = true) :
    (recheck acl (Clients.exitingClient after keepSession c)).accessExit = some [] :=
  recheck_keeps_detach acl (exitingClient_keeps_detach after keepSession marked)

theorem exitingClient_detaches (after : State) {c : Client} (unmarked : c.accessExit = none) :
    Clients.detachExit (Clients.exitingClient after true c) = true := by
  simp [Clients.detachExit, Clients.exitingClient, Clients.sessionExit, unmarked]

theorem sessionExit_pending (c : Client) : Clients.pendingSessionExit (Clients.sessionExit c) = true := by
  simp [Clients.pendingSessionExit, Clients.sessionExit]

theorem exitingClient_kill_pending (after : State) {c : Client} (attached : c.session.isSome = true) :
    Clients.pendingSessionExit (Clients.exitingClient after false c) = true := by
  cases here : c.session with
  | none => simp [here] at attached
  | some id => simp [Clients.pendingSessionExit, Clients.exitingClient, Clients.sessionExit, here, Option.filter]

theorem exitingClient_detach_line (after : State) {c : Client} {id : Nat} {s : Session}
    (unmarked : c.accessExit = none) (fresh : c.exitDetach = false) (attached : c.session = some id)
    (found : sessionById after id = some s) (message : Bytes) :
    Clients.exitLine (Clients.exitingClient after true c) message =
      bytes "detached (from session " ++ s.name ++ bytes ")" := by
  simp [Clients.exitLine, Clients.detachExit, Clients.exitingClient, Clients.sessionExit, unmarked, fresh,
    attached, found]

theorem exitLine_after_session_loss (acl : Registry) (after : State) (keepSession : Bool) {c : Client}
    (marked : Clients.detachExit c = true) (message original : Bytes) :
    Clients.exitLine (recheck acl (Clients.exitingClient after keepSession c)) message =
      Clients.exitLine c original := by
  have detaching : c.exitDetach = true := by
    unfold Clients.detachExit at marked
    exact (Bool.and_eq_true_iff.mp marked).2
  have kept := exitingClient_keeps_detach after keepSession marked
  have named : (Clients.exitingClient after keepSession c).exitSession = c.exitSession := by
    simp [Clients.exitingClient, detaching]
  have rechecked : ∀ d : Client, Clients.detachExit d = true → d.exitSession = c.exitSession →
      Clients.detachExit (recheck acl d) = true ∧ (recheck acl d).exitSession = c.exitSession := by
    intro d detached same
    cases h : permission acl d.uid d.peerGid with
    | none =>
      have unchanged : recheck acl d = d := by simp [recheck, h, detached]
      rw [unchanged]
      exact ⟨detached, same⟩
    | some readonly =>
      have flagged : recheck acl d = setClientFlag d (bytes "read-only") readonly := by simp [recheck, h]
      rw [flagged]
      exact ⟨detached, same⟩
  have line := rechecked _ kept named
  simp [Clients.exitLine, line.1, line.2, marked]

def ReadOnlyArgv (cmd : Parse.Cmd) : Prop :=
  ∃ name ∈ ["attach-session", "copy-mode", "detach-client", "list-clients", "send-keys",
    "switch-client"], bytes name = Sessions.entryName cmd

theorem authorize_iff (client : Client) (controlInput : Bool) (cmds : List Parse.Cmd) :
    authorize client controlInput cmds = .ok () ↔
      controlInput = true ∨ clientHas client "read-only" = false ∨
        ∀ cmd ∈ cmds, ReadOnlyArgv cmd := by
  have rules : cmds.all argvReadOnly = true ↔ ∀ cmd ∈ cmds, ReadOnlyArgv cmd := by
    simp [argvReadOnly, ReadOnlyArgv, List.all_eq_true, List.any_eq_true]
  cases controlInput <;> cases read : clientHas client "read-only" <;>
    cases all : cmds.all argvReadOnly <;> simp_all [authorize]

theorem admit_exit_iff (st : State) (c : Client) (fresh : c.accessExit = none) :
    (admit st c).accessExit = none ↔ (permission st.accessList c.uid c.peerGid).isSome = true := by
  cases h : permission st.accessList c.uid c.peerGid with
  | none => simp [admit, h]
  | some mode => cases mode <;> simp [admit, h, setClientFlag, fresh]

theorem admit_readOnly {st : State} {c : Client} {mode : Bool}
    (allowed : permission st.accessList c.uid c.peerGid = some mode) :
    clientHas (admit st c) "read-only" = (mode || clientHas c "read-only") := by
  cases mode
  · simp [admit, allowed, clientHas]
  · simp only [admit, allowed, Bool.true_or, ↓reduceIte, clientHas, setClientFlag]
    split <;> simp_all

theorem admit_authorize_iff (st : State) (c : Client) (controlInput : Bool) (cmds : List Parse.Cmd)
    (fresh : c.accessExit = none) :
    ((admit st c).accessExit = none ∧ authorize (admit st c) controlInput cmds = .ok ()) ↔
      ∃ mode, permission st.accessList c.uid c.peerGid = some mode ∧
        (controlInput = true ∨ (mode = false ∧ clientHas c "read-only" = false) ∨
          ∀ cmd ∈ cmds, ReadOnlyArgv cmd) := by
  rw [admit_exit_iff st c fresh, authorize_iff]
  cases h : permission st.accessList c.uid c.peerGid with
  | none => simp
  | some mode => simp [admit_readOnly h, Bool.or_eq_false_iff]

end Tmuxspec.Server.Access
