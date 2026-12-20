import Tmuxspec.Server.Clients

namespace Tmuxspec.Server.Access

open Parse (bytes)
open Clients (Change unchanged clientHas setClientFlag)

abbrev Key := Bool × Nat
abbrev Registry := List (Key × Bool)

def user (uid : Nat) : Key := (false, uid)
def group (gid : Nat) : Key := (true, gid)

def initial (owner : Nat) : Registry :=
  if owner == 0 then [(user 0, false)] else [(user 0, false), (user owner, false)]

def initializeAcl (st : State) (owner : Nat) : State :=
  { st with serverUid := owner, accessList := initial owner }

def permission (acl : Registry) (uid : Nat) (gid : Option Nat) : Option Bool :=
  if uid == 4294967295 then none
  else (acl.lookup (user uid)).orElse (fun _ => (gid.filter (· != 4294967295)).bind
    (fun id => acl.lookup (group id)))

def denial : Bytes := bytes "access not allowed"

def admit (st : State) (c : Client) : Client :=
  match permission st.accessList c.uid c.peerGid with
  | none => { c with accessExit := some denial, returnCode := 1 }
  | some readonly =>
    let c := { c with serverOwner := c.uid == st.serverUid }
    if readonly then setClientFlag c (bytes "read-only") true else c

def recheck (acl : Registry) (c : Client) : Client :=
  match permission acl c.uid c.peerGid with
  | none => if Clients.detachExit c then c else { c with accessExit := some denial }
  | some readonly => setClientFlag c (bytes "read-only") readonly

theorem recheck_session (acl : Registry) (c : Client) : (recheck acl c).session = c.session := by
  unfold recheck
  split <;> (try split) <;> rfl

theorem recheck_last (acl : Registry) (c : Client) :
    (recheck acl c).lastSession = c.lastSession := by
  unfold recheck
  split <;> (try split) <;> rfl

theorem recheck_counted (acl : Registry) (c : Client) :
    Clients.countedSession (recheck acl c) = Clients.countedSession c := by
  have distinct : bytes "suspended" ≠ bytes "read-only" := by decide +kernel
  have flag (enabled : Bool) :
      (setClientFlag c (bytes "read-only") enabled).flags.contains (bytes "suspended") =
        c.flags.contains (bytes "suspended") := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    cases enabled <;> simp [setClientFlag, distinct]
    split <;> simp [distinct]
  unfold recheck
  split
  · split <;> rfl
  · rename_i readonly _
    simp only [Clients.countedSession, flag]
    rfl

def writeRegistry (st : State) (acl : Registry) (revisit : Bool) : Change st :=
  let f := fun c => if revisit then recheck acl c else c
  let next := { st with accessList := acl, clients := st.clients.map f }
  have session (c : Client) : (f c).session = c.session := by
    simp [f, apply_ite Client.session, recheck_session]
  have last (c : Client) : (f c).lastSession = c.lastSession := by
    simp [f, apply_ite Client.lastSession, recheck_last]
  have counted (c : Client) : Clients.countedSession (f c) = Clients.countedSession c := by
    simp [f, apply_ite Clients.countedSession, recheck_counted]
  ⟨next, fun wf => by
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨wf.sessionIds, wf.windowIds, wf.paneIds, wf.sessionOrder, wf.windowOrder,
        wf.sessionBound, wf.windowBound, wf.paneBound, wf.sessionsValid, wf.windowsValid⟩
    · refine ⟨wf.linkWindows, wf.windowLinks, ?_, wf.markedPane⟩
      intro c hc sid h
      obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hc
      exact wf.clientSessions old mem sid ((session old).symm.trans h)
    · exact ⟨wf.optionsMatch.sessions, wf.optionsMatch.windows, wf.optionsMatch.panes⟩,
    fun _ wf => ⟨by
      intro c hc sid h
      obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hc
      exact wf.lastSessions old mem sid ((last old).symm.trans h),
      by
        intro s mem
        have h := wf.counts s mem
        simpa [next, Clients.attachedCount, List.countP_map, Function.comp_def, counted] using h⟩,
    Clients.GroupsPreserved.refl st⟩

def exits (st : State) : List (Nat × Bytes) :=
  st.clients.zipIdx.filterMap fun (c, i) =>
    if c.control then c.accessExit.map (fun message => (i, bytes "%exit " ++ message)) else none

def exitRequests (st : State) : List (Nat × Nat × Bytes) :=
  st.clients.zipIdx.filterMap fun (c, i) => c.accessExit.map (i, c.returnCode, ·)

def finishExits (st : State) : Change st :=
  Clients.retainClients st (fun row => row.1.accessExit.isNone)

def erase (acl : Registry) (key : Key) : Registry :=
  acl.filter (fun row => row.1 != key)

def put (acl : Registry) (key : Key) (readonly : Bool) : Registry :=
  (key, readonly) :: erase acl key

def typeName (isGroup : Bool) : Bytes := bytes (if isGroup then "group" else "user")

def lines (g : Given) (acl : Registry) : List Bytes :=
  let ordered := acl.mergeSort fun a b =>
    if a.1.1 == b.1.1 then a.1.2 ≤ b.1.2 else !a.1.1
  ordered.filterMap fun ((isGroup, id), readonly) =>
    if !isGroup && id == 0 then none
    else
      let name := (if isGroup then g.aclGroupById id else g.aclUserById id).getD (bytes "unknown")
      let kind := bytes (if isGroup then "G" else "U")
      let mode := bytes (if readonly then "R" else "W")
      some (name ++ bytes " (" ++ kind ++ [44] ++ mode ++ [41])

inductive Edit where
  | keep
  | add (key : Key) (readonly : Bool) (recheck : Bool)
  | remove (key : Key)
deriving DecidableEq, Repr

def protectedKey (owner : Nat) (key : Key) : Bool :=
  !key.1 && (key.2 == 0 || key.2 == owner)

def choose (st : State) (cmd : Parse.Cmd) (key : Key) (name : Bytes) : Except Bytes Edit :=
  let present := (st.accessList.lookup key).isSome
  let description := typeName key.1 ++ [32] ++ name
  let has := Sessions.has cmd
  let mode := has 'r' || has 'w'
  if protectedKey st.serverUid key then .error (name ++ bytes " owns the server, can't change access")
  else if has 'a' && has 'd' then .error (bytes "-a and -d cannot be used together")
  else if has 'r' && has 'w' then .error (bytes "-r and -w cannot be used together")
  else if has 'd' then
    if present then .ok (.remove key) else .error (description ++ bytes " not found")
  else if has 'a' && present then .error (description ++ bytes " is already added")
  else if mode || has 'a' then .ok (.add key (has 'r') mode)
  else .ok .keep

def apply (st : State) (edit : Edit) : Change st :=
  match edit with
  | .keep => unchanged st
  | .add key mode revisit => writeRegistry st (put st.accessList key mode) revisit
  | .remove key => writeRegistry st (erase st.accessList key) true

def expandName (g : Given) (st : State) (inv : Invocation) (raw : Bytes) : Option Bytes :=
  let target := { inv with client := Clients.currentClient g st inv }
  let scope := Formats.defaults st (Clients.callingClient st inv) (Clients.callingClient st target)
    none none none [(bytes "command", bytes "server-access")]
  (Clients.expandIn g st scope raw (some inv)).orElse (fun _ => g.expand st target {} raw)

inductive Plan where
  | listing
  | error (message : Bytes)
  | outside (reason : String)
  | update (edit : Edit)
deriving DecidableEq, Repr

def plan (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Plan := Id.run do
    if Sessions.has cmd 'l' then return .listing
    let some operand := (Sessions.positionals cmd).head? |
      return .error (bytes "missing user or group argument")
    let some expanded := expandName g st inv operand | return .outside "format expansion"
    let name := Parse.Lex.cString expanded
    let grp := Sessions.has cmd 'g'
    let account := if grp then g.aclGroupByName name else g.aclUserByName name
    let some (id, canonical) := account |
      return .error (bytes "unknown " ++ typeName grp ++ bytes ": " ++ name)
    match choose st cmd (grp, id) canonical with
    | .ok edit => return .update edit
    | .error err => return .error err

def runAccess (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Clients.Result st :=
  match plan g st inv cmd with
  | .listing => { change := unchanged st, lines := lines g st.accessList }
  | .error err => Clients.fail st err
  | .outside reason => Clients.outside st reason
  | .update edit => Clients.success (apply st edit)

def run (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option (Clients.Result st) :=
  if Sessions.entryName cmd == bytes "server-access" then some (runAccess g st inv cmd) else none

def argvReadOnly (cmd : Parse.Cmd) : Bool :=
  ["attach-session", "copy-mode", "detach-client", "list-clients", "send-keys", "switch-client"].any
    (fun name => bytes name == Sessions.entryName cmd)

def authorize (client : Client) (controlInput : Bool) (cmds : List Parse.Cmd) : Except Bytes Unit :=
  if controlInput || !clientHas client "read-only" || cmds.all argvReadOnly then .ok ()
  else .error (bytes "client is read-only")

end Tmuxspec.Server.Access
