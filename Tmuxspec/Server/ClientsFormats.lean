import Tmuxspec.Server.ClientsState
import Tmuxspec.Server.Formats
import Tmuxspec.Server.Groups
import Tmuxspec.Server.SessionsCore

namespace Tmuxspec.Server.Clients

open Parse (bytes)
open Formats (Variable fromObject number bool text)

def clientHas (c : Client) (name : String) : Bool := c.flags.contains (bytes name)

def setClientFlag (c : Client) (name : Bytes) (enabled : Bool) : Client :=
  { c with flags := if enabled then
      if c.flags.contains name then c.flags else c.flags ++ [name]
    else c.flags.filter (· != name) }

def attachedClients (st : State) (id : Nat) : List Client :=
  st.clients.filter (·.session == some id)

def eligibleUnattached (g : Given) (st : State) (s : Session) : Bool :=
  let mode := Sessions.optionNumber g st (.session s.id) "destroy-unattached"
  let members := st.sessions.countP (fun t => t.group == s.group)
  mode == 1 || (mode == 2 && s.group.isSome && members > 1) ||
    (mode == 3 && (s.group.isNone || members > 1))

def freshAttachmentSweepsPrevious (g : Given) (before after : State) (inv : Invocation)
    (cmd : Parse.Cmd) : Bool :=
  !Sessions.has cmd 'd' &&
    (inv.client.bind (before.clients[·]?)).any fun client =>
      client.control && (client.session.bind (sessionById after)).any fun previous =>
        previous.attached == 0 && eligibleUnattached g after previous

def defaultKeyTable (g : Given) (st : State) (s : Session) : Bytes :=
  let name := (Options.options_get_string g.catalog st.options (.session s.id) (bytes "key-table")).toOption.getD []
  if name.isEmpty then bytes "root" else name

def cWhitespace (b : UInt8) : Bool := b == 32 || (9 ≤ b && b ≤ 13)

def scanNumber (input : Bytes) : Option (Int × Bytes) := do
  let input := input.dropWhile cWhitespace
  let negative := input.head? == some 45
  let digits := if negative || input.head? == some 43 then input.drop 1 else input
  let numeral := digits.takeWhile (fun b => 48 ≤ b && b ≤ 57)
  if numeral.isEmpty then none
  else
    let n := numeral.foldl (fun acc b => 10 * acc + (b.toNat - 48)) 0
    some (if negative then -(Int.ofNat n) else Int.ofNat n, digits.drop numeral.length)

def scanUInt (input : Bytes) : Option (Nat × Bytes) :=
  (scanNumber input).map (fun (n, rest) => (Int.toNat (n % 4294967296), rest))

def applyFlag (c : Client) (raw : Bytes) : Client :=
  let clear := raw.head? == some 33
  let name := if clear then raw.drop 1 else raw
  let pause := if name == bytes "pause-after" then some 0
    else if (bytes "pause-after=").isPrefixOf name then
      (scanUInt (name.drop 12)).map (fun n => n.1 * 1000 % 4294967296)
    else none
  if let some age := pause.filter (fun _ => c.control) then
    setClientFlag { c with pauseAge := age } (bytes "pause-after") (!clear)
  else if name == bytes "read-only" && clear then c
  else if name == bytes "no-output" && c.control then
    setClientFlag { c with paneStates := [] } name (!clear)
  else if ([bytes "read-only", bytes "ignore-size", bytes "no-detach-on-destroy"].contains name ||
      (c.control && [bytes "wait-exit", bytes "new-layouts"].contains name)) then
    setClientFlag c name (!clear)
  else c

def applyFlags (c : Client) (flags : Bytes) : Client :=
  (flags.splitOn 44).foldl applyFlag c

def setReadonly (c : Client) (value : Bool) : Client :=
  setClientFlag (setClientFlag c (bytes "read-only") value) (bytes "ignore-size") value

private theorem configureClient_created (c : Client) (flags : Bytes) :
    (applyFlags c flags).created = c.created := by
  have one (client : Client) (flag : Bytes) : (applyFlag client flag).created = client.created := by
    unfold applyFlag
    dsimp only
    repeat' first | rfl | split
  unfold applyFlags
  generalize flags.splitOn 44 = pieces
  induction pieces generalizing c with
  | nil => rfl
  | cons raw rest ih => rw [List.foldl_cons, ih, one]

theorem configureOptional_created (c : Client) (flags : Option Bytes) :
    (flags.elim c (applyFlags c)).created = c.created := by
  cases flags
  · rfl
  · exact configureClient_created _ _

def transferred (c : Client) (destination : Nat) (attach : Bool) : Client :=
  { c with session := some destination, focused := true
           lastSession := if attach || (c.session.isSome && c.session != some destination)
             then c.session else c.lastSession }

def newSessionClient (g : Given) (st : State) (cmd : Parse.Cmd) (s : Session) (c : Client) : Client :=
  let configured := (Sessions.flag cmd 'f').elim c (applyFlags c)
  let moved := transferred configured s.id false
  { moved with
    keyTable := defaultKeyTable g st s
    lastSession := if c.session.isSome then c.session else c.lastSession }

def attachNewSession (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid : Nat) : Change st × List String :=
  if Sessions.has cmd 'd' then (unchanged st, [])
  else match found : sessionById st sid with
  | none => (unchanged st, [])
  | some s =>
    ((inv.client.bind fun i => (st.clients[i]?).map (i, ·)).filter (·.2.control)).elim
      (unchanged st, []) fun (i, c) =>
        let moved := modifyClient st i (newSessionClient g st cmd s)
          (fun _ => Or.inr (Or.inr ⟨s, List.mem_of_find?_eq_some found, rfl⟩))
          (by
            intro old
            unfold newSessionClient
            dsimp only
            split
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl)
        let f := fun row : Session =>
          if row.id == sid then { row with activity := moved.state.clock + 1 } else row
        let touched := mapSessions moved.state f
          (by intro s; unfold f; split <;> rfl) (by intro s; unfold f; split <;> rfl)
          (by intro s; unfold f; split <;> rfl)
          (by intro s _ valid; unfold f; split <;> exact ⟨valid.linkOrder, valid.currentLink, valid.lastWindows⟩)
          (by intro s; unfold f; split <;> rfl)
          (by intro s; unfold f; split <;> rfl) (by intro s; unfold f; split <;> rfl)
        let change := moved.next (touched.next ⟨(tick touched.state).2, tick_wellFormed,
          fun _ wf => ⟨wf.lastSessions, wf.counts⟩, GroupsPreserved.refl touched.state⟩)
        (change, ["client-session-changed"] ++ if c.session.isNone then ["client-attached"] else [])

theorem attachNewSession_edits (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid : Nat) {s : Session} {i : Nat} {c : Client}
    (attached : Sessions.has cmd 'd' = false) (found : sessionById st sid = some s)
    (caller : inv.client = some i) (client : st.clients[i]? = some c) (control : c.control = true) :
    let clients := st.clients.modify i (newSessionClient g st cmd s)
    (attachNewSession g st inv cmd sid).1.state = { st with
      clients := clients, clock := st.clock + 1
      sessions := st.sessions.map fun row =>
        let counted := { row with attached := attachedCount clients row.id }
        if row.id == sid then { counted with activity := st.clock + 1 } else counted } := by
  have selected : ((inv.client.bind fun i => (st.clients[i]?).map (i, ·)).filter (·.2.control)) =
      some (i, c) := by simp [caller, client, control]
  simp only [attachNewSession, attached, Bool.false_eq_true, if_false]
  split
  · rename_i missing
    rw [found] at missing
    contradiction
  · rename_i destination actual
    have same : destination = s := Option.some.inj (actual.symm.trans found)
    subst destination
    simp only [selected, Option.elim, modifyClient, putClients, recount, Change.next, mapSessions, tick,
      List.map_map, Function.comp_def]

theorem attachNewSession_frame (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid : Nat) :
    let after := (attachNewSession g st inv cmd sid).1.state
    ∃ edit : Session → Session,
      after = { st with sessions := st.sessions.map edit, clients := after.clients, clock := after.clock } ∧
      ∀ row, edit row = { row with attached := (edit row).attached, activity := (edit row).activity } := by
  unfold attachNewSession
  dsimp only
  split
  · exact ⟨id, by simp [unchanged], fun _ => rfl⟩
  · split
    · exact ⟨id, by simp [unchanged], fun _ => rfl⟩
    · rename_i s _
      cases ((inv.client.bind fun i => (st.clients[i]?).map (i, ·)).filter (·.2.control)) with
      | none => exact ⟨id, by simp [unchanged], fun _ => rfl⟩
      | some caller =>
        obtain ⟨i, c⟩ := caller
        let edit := fun row : Session =>
          let counted := { row with attached := attachedCount (st.clients.modify i (newSessionClient g st cmd s)) row.id }
          if row.id == sid then { counted with activity := st.clock + 1 } else counted
        refine ⟨edit, ?_, ?_⟩
        · simp only [edit, Option.elim, modifyClient, putClients, recount, Change.next, mapSessions, tick,
            List.map_map, Function.comp_def]
        · intro row
          dsimp only [edit]
          split <;> rfl

private theorem mapCreated_modify (xs : List Client) (i : Nat) (f : Client → Client)
    (frame : ∀ c, (f c).created = c.created) :
    (xs.modify i f).map Client.created = xs.map Client.created := by
  induction xs generalizing i with
  | nil => simp
  | cons c xs ih =>
    cases i
    · simp [List.modify, frame]
    · simpa only [List.modify_succ_cons, List.map_cons] using
        congrArg (List.cons c.created) (ih _)

theorem attachNewSession_identity (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid : Nat) :
    let after := (attachNewSession g st inv cmd sid).1.state
    after.clients.map Client.created = st.clients.map Client.created ∧ st.clock ≤ after.clock := by
  unfold attachNewSession
  dsimp only
  split
  · exact ⟨rfl, Nat.le_refl _⟩
  · split
    · exact ⟨rfl, Nat.le_refl _⟩
    · rename_i s _
      cases ((inv.client.bind fun i => (st.clients[i]?).map (i, ·)).filter (·.2.control)) with
      | none => exact ⟨rfl, Nat.le_refl _⟩
      | some caller =>
        obtain ⟨i, c⟩ := caller
        exact ⟨mapCreated_modify st.clients i _ (fun old =>
          configureOptional_created old (Sessions.flag cmd 'f')), Nat.le_succ _⟩

def displayedFlags (c : Client) : Bytes :=
  let names := ["ignore-size", "no-detach-on-destroy", "no-output", "wait-exit", "new-layouts"]
  let parts := (if c.session.isSome then ["attached"] else []) ++
    (if c.focused then ["focused"] else []) ++
    (if c.control then ["control-mode"] else []) ++ names.filter (clientHas c) ++
    (if clientHas c "pause-after" then ["pause-after=" ++ toString (c.pauseAge / 1000)] else []) ++
    ["read-only", "suspended", "UTF-8"].filter (clientHas c)
  bytes (String.intercalate "," parts)

def namesOn (clients : List Client) : Format.Value :=
  Formats.nameList (clients.map Client.name)

def activeClientsFor (st : State) (scope : Formats.Scope) : Option (List Client) := do
  let (_, link) ← scope.link
  Formats.activeClients st link.window

def clientVariables : List (String × Variable) :=
  [ ("client_name", fun _ _ sc => fromObject sc.client fun c => .text c.name)
  , ("client_tty", fun _ _ sc => fromObject sc.client fun c => .text c.tty)
  , ("client_session", fun _ st sc => fromObject sc.client fun c =>
      text ((c.session.bind (sessionById st)).map Session.name))
  , ("client_last_session", fun _ st sc => fromObject sc.client fun c =>
      text ((c.lastSession.bind (sessionById st)).map Session.name))
  , ("client_flags", fun _ _ sc => fromObject sc.client fun c => .text (displayedFlags c))
  , ("client_readonly", fun _ _ sc => fromObject sc.client fun c => bool (clientHas c "read-only"))
  , ("client_control_mode", fun _ _ sc => fromObject sc.client fun c => bool c.control)
  , ("client_key_table", fun _ _ sc => fromObject sc.client fun c => .text c.keyTable)
  , ("client_width", fun _ _ sc => fromObject sc.client fun c => number c.width)
  , ("client_height", fun _ _ sc => Formats.controlClient sc (fun _ => .missing))
  , ("client_termname", fun _ _ sc => fromObject sc.client fun c => .text c.termName)
  , ("client_uid", fun _ _ sc => fromObject sc.client fun c => number c.uid)
  , ("client_user", fun _ _ sc => fromObject sc.client fun c => .text c.user)
  , ("client_utf8", fun _ _ sc => fromObject sc.client fun c => bool (clientHas c "UTF-8"))
  , ("client_activity", fun _ _ sc => Formats.timestamp (sc.client.map Client.activity))
  , ("client_created", fun _ _ sc => Formats.timestamp (sc.client.map Client.created))
  , ("client_prefix", fun ctx st sc => fromObject sc.client fun c =>
      let key := c.session.bind (sessionById st) |>.map fun s =>
        (Options.options_get_string ctx.catalog st.options (.session s.id) (bytes "key-table")).toOption.getD []
      bool (c.keyTable != ((key.filter (!·.isEmpty)).getD (bytes "root"))))
  , ("session_attached", fun _ _ sc => fromObject sc.session fun s => number s.attached)
  , ("session_attached_list", fun _ st sc => fromObject sc.session fun s => namesOn (attachedClients st s.id))
  , ("session_many_attached", fun _ _ sc => fromObject sc.session fun s => bool (1 < s.attached))
  , ("window_active_clients", fun _ st sc => fromObject (activeClientsFor st sc) fun cs => number cs.length)
  , ("window_active_clients_list", fun _ st sc => fromObject (activeClientsFor st sc) namesOn) ]

def environmentOf (entries : List (Bytes × Option Bytes × Bool)) : Env.Environment :=
  entries.foldl (fun env (name, value, hidden) =>
    env.insert (.ofBytes name) ⟨value.map Env.CStringBytes.ofBytes, hidden⟩) ∅

def formatContext (g : Given) (st : State) : Formats.Context :=
  { catalog := g.catalog, convert := g.convert
    environment := { sessions := st.sessions.foldl (fun env s =>
      env.insert s.id (environmentOf s.environment)) ∅ }
    newLayouts := fun c => clientHas c "new-layouts"
    utcTimestamps := g.utcTimestamps
    width := fun point => if point < UInt32.size then g.width (UInt32.ofNat point) else none }

def queueFormat (g : Given) (st : State) (inv : Invocation) (name : Bytes) : Option Bytes := do
  if name != bytes "hook" && !(bytes "hook_").isPrefixOf name then none
  else if !name.all (fun b => Parse.Args.isAlnum b || b == 95) then none
  else
    let token := bytes "#{" ++ name ++ [125]
    let value ← g.expand st inv inv.current token
    if value == token then none else some value

def expandInResult (g : Given) (st : State) (scope : Formats.Scope) (input : Bytes)
    (queue : Option Invocation := none) : Format.Result :=
  let ctx := formatContext g st
  let giv := Formats.given ctx st
  let giv := { giv with lookup := fun sc mode locals name =>
    match Formats.optionValue ctx st sc name with
    | some value => .text value
    | none =>
      match clientVariables.find? (fun row => bytes row.1 == name) with
      | some (_, evaluate) => evaluate ctx st sc
      | none =>
        match giv.lookup sc mode locals name with
        | .missing => text (queue.bind fun inv => queueFormat g st inv name)
        | value => value }
  Format.expand giv scope {} input

def expandIn (g : Given) (st : State) (scope : Formats.Scope) (input : Bytes)
    (queue : Option Invocation := none) : Option Bytes :=
  (expandInResult g st scope input queue).toOption

def expandFor (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (input : Bytes) : Option Bytes :=
  (expandIn g st (Formats.scopeOf st inv target) input (some inv)).orElse (fun _ => g.expand st inv target input)

end Tmuxspec.Server.Clients
