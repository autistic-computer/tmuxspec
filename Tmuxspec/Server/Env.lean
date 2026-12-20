import Tmuxspec.Parse.Parser
import Std.Data.TreeMap.Lemmas

namespace Tmuxspec.Server.Env

open Tmuxspec.Parse (Bytes bytes)

structure CStringBytes where
  data : Bytes
  noNul : 0 ∉ data
deriving DecidableEq, Repr

theorem noNul_cString (data : Bytes) : 0 ∉ Tmuxspec.Parse.Lex.cString data := by
  induction data with
  | nil => simp [Tmuxspec.Parse.Lex.cString]
  | cons head tail ih =>
    by_cases h : head = 0
    · simp [Tmuxspec.Parse.Lex.cString, h]
    · simp [Tmuxspec.Parse.Lex.cString, h, Ne.symm h,
        show 0 ∉ tail.takeWhile (· != 0) from ih]

def CStringBytes.ofBytes (data : Bytes) : CStringBytes :=
  ⟨Tmuxspec.Parse.Lex.cString data, noNul_cString data⟩

def cstr (text : String) : CStringBytes := CStringBytes.ofBytes (bytes text)

instance : Ord CStringBytes where
  compare := compareOn CStringBytes.data

instance : Std.TransOrd CStringBytes :=
  inferInstanceAs (Std.TransCmp (compareOn CStringBytes.data))

instance : Std.LawfulEqOrd CStringBytes where
  eq_of_compare := by
    intro a b h
    have same : a.data = b.data := Std.LawfulEqCmp.eq_of_compare (cmp := compare) h
    cases a
    cases b
    cases same
    rfl

structure EnvEntry where
  value : Option CStringBytes
  hidden : Bool := false
deriving DecidableEq, Repr

abbrev Environment := Std.TreeMap CStringBytes EnvEntry
abbrev ClientEnvironment := Std.TreeMap CStringBytes CStringBytes

structure Store where
  global : Environment := ∅
  sessions : Std.TreeMap Nat Environment := ∅

def environ_find (env : Environment) (name : CStringBytes) : Option EnvEntry :=
  env[name]?

def environ_set (env : Environment) (name value : CStringBytes)
    (hidden : Bool := false) : Environment :=
  env.insert name ⟨some value, hidden⟩

def environ_put (env : Environment) (assignment : CStringBytes)
    (hidden : Bool := false) : Environment :=
  let name := assignment.data.takeWhile (· != 61)
  match assignment.data.drop name.length with
  | [] => env
  | _ :: value => environ_set env (CStringBytes.ofBytes name) (CStringBytes.ofBytes value) hidden

def clearEntry (existing : Option EnvEntry) : EnvEntry :=
  ⟨none, existing.any (·.hidden)⟩

def environ_clear (env : Environment) (name : CStringBytes) : Environment :=
  env.alter name (some ∘ clearEntry)

def environ_unset (env : Environment) (name : CStringBytes) : Environment :=
  env.erase name

def copyEntry (dst : Environment) (entry : CStringBytes × EnvEntry) : Environment :=
  match entry.2.value with
  | some value => environ_set dst entry.1 value entry.2.hidden
  | none => environ_clear dst entry.1

def environ_copy (src dst : Environment) : Environment :=
  src.toList.foldl copyEntry dst

def updatePattern (matchName : Bytes → Bytes → Bool)
    (src : List (CStringBytes × CStringBytes)) (dst : Environment)
    (pattern : CStringBytes) : Environment :=
  match src.filter (fun entry => matchName pattern.data entry.1.data) with
  | [] => environ_clear dst pattern
  | matched => matched.foldl (fun env (name, value) => environ_set env name value) dst

def environ_update (patterns : List CStringBytes) (matchName : Bytes → Bytes → Bool)
    (src : ClientEnvironment) (dst : Environment) : Environment :=
  patterns.foldl (updatePattern matchName src.toList) dst

def processValue (name : CStringBytes) (entry : EnvEntry) : Option CStringBytes :=
  if entry.hidden || name.data.isEmpty || name.data.contains 61 then none else entry.value

def environ_push (env : Environment) : List (CStringBytes × CStringBytes) :=
  env.toList.filterMap fun (name, entry) => (processValue name entry).map (name, ·)

def toParseEnv (env : Environment) : Tmuxspec.Parse.Env :=
  ⟨env.toList.filterMap fun (name, entry) =>
    entry.value.map fun value => ⟨name.data, value.data, entry.hidden⟩⟩

def fromParseEnv (env : Tmuxspec.Parse.Env) : Environment :=
  env.vars.foldr (fun entry result =>
    environ_set result (CStringBytes.ofBytes entry.name) (CStringBytes.ofBytes entry.value)
      entry.hidden) ∅

def parseString (store : Store) (ctx : Tmuxspec.Parse.Ctx) (input : Bytes) :
    Store × Tmuxspec.Parse.Outcome :=
  let outcome := Tmuxspec.Parse.parseString ctx (toParseEnv store.global) input
  ({ store with global := environ_copy (fromParseEnv outcome.env) store.global }, outcome)

def addSession (store : Store) (session : Nat) : Store :=
  { store with sessions := store.sessions.insertIfNew session ∅ }

def formatLookup (store : Store) (session : Option Nat) (name : CStringBytes) :
    Option CStringBytes :=
  let localEntry := session.bind (fun id => store.sessions[id]?.bind (environ_find · name))
  (localEntry.or (environ_find store.global name)).bind (·.value)

structure SessionEnvArgs where
  defaultTerminal : CStringBytes
  version : CStringBytes
  socketPath : CStringBytes
  serverPid : Int
  noTerm : Bool := false
  systemd : Bool := false

def terminalValues (args : SessionEnvArgs) : List (CStringBytes × CStringBytes) :=
  if args.noTerm then [] else
    [(cstr "TERM", args.defaultTerminal), (cstr "TERM_PROGRAM", cstr "tmux"),
      (cstr "TERM_PROGRAM_VERSION", args.version), (cstr "COLORTERM", cstr "truecolor")]

def systemdClears (args : SessionEnvArgs) : List CStringBytes :=
  if args.systemd then [cstr "LISTEN_PID", cstr "LISTEN_FDS", cstr "LISTEN_FDNAMES"] else []

def tmuxValue (args : SessionEnvArgs) (session : Option Nat) : CStringBytes :=
  let sessionId := (session.map fun id => id.toUInt32.toInt32.toInt).getD (-1)
  CStringBytes.ofBytes (args.socketPath.data ++ bytes s!",{args.serverPid},{sessionId}")

def setValues (env : Environment) (values : List (CStringBytes × CStringBytes)) : Environment :=
  values.foldl (fun result (name, value) => environ_set result name value) env

def environ_for_session (store : Store) (session : Option Nat) (args : SessionEnvArgs) :
    Environment :=
  let globalEnv := environ_copy store.global ∅
  let localEnv := (session.bind (store.sessions[·]?)).getD ∅
  let env := environ_copy localEnv globalEnv
  let env := setValues env (terminalValues args)
  let env := (systemdClears args).foldl environ_clear env
  environ_set env (cstr "TMUX") (tmuxValue args session)

structure PaneEnvArgs where
  server : SessionEnvArgs
  overrides : Environment := ∅
  unattachedClientPath : Option CStringBytes := none
  defaultPath : CStringBytes
  defaultShell : CStringBytes
  fallbackShell : CStringBytes
  executableShell : Bytes → Bool
  programName : CStringBytes := cstr "tmux"
  respawnShell : Option CStringBytes := none
  actualCwd : Option CStringBytes := none

def paneShell (args : PaneEnvArgs) : CStringBytes :=
  match args.respawnShell with
  | some shell => shell
  | none =>
    let shell := args.defaultShell.data
    let basename := (shell.reverse.takeWhile (· != 47)).reverse
    let program := if args.programName.data.head? == some 45 then args.programName.data.drop 1
      else args.programName.data
    if shell.head? == some 47 && basename != program && args.executableShell shell
    then args.defaultShell else args.fallbackShell

def paneValues (pane : UInt32) (args : PaneEnvArgs) : List (CStringBytes × CStringBytes) :=
  [(cstr "TMUX_PANE", cstr s!"%{pane.toNat}")] ++
    (args.unattachedClientPath.toList.map (cstr "PATH", ·))

def ensurePath (env : Environment) (defaultPath : CStringBytes) : Environment :=
  if (environ_find env (cstr "PATH")).isNone
  then environ_set env (cstr "PATH") defaultPath else env

def paneEnvironment (store : Store) (session : Option Nat) (pane : UInt32) (args : PaneEnvArgs) :
    Environment :=
  let env := environ_for_session store session { args.server with noTerm := false }
  let env := setValues (environ_copy args.overrides env) (paneValues pane args)
  let env := ensurePath env args.defaultPath
  let env := environ_set env (cstr "SHELL") (paneShell args)
  setValues env (args.actualCwd.toList.map (cstr "PWD", ·))

def paneProcessEnvironment (store : Store) (session : Option Nat) (pane : UInt32)
    (args : PaneEnvArgs) : List (CStringBytes × CStringBytes) :=
  environ_push (paneEnvironment store session pane args)

structure Target where
  session : Option Nat := none
  text : Option CStringBytes := none

structure SetEnvArgs where
  name : CStringBytes
  value : Option CStringBytes := none
  global : Bool := false
  hidden : Bool := false
  expand : Bool := false
  unset : Bool := false
  clear : Bool := false

structure ShowEnvArgs where
  name : Option CStringBytes := none
  global : Bool := false
  hidden : Bool := false
  shell : Bool := false

structure Step where
  store : Store
  lines : List Bytes := []
  error : Option Bytes := none

def fail (store : Store) (message : Bytes) : Step :=
  { store, error := some message }

inductive Scope where
  | global
  | session (id : Nat)

def missingSession (target : Target) : Bytes :=
  match target.text with
  | some text => bytes "no such session: " ++ text.data
  | none => bytes "no current session"

def selectScope (global : Bool) (target : Target) : Except Bytes Scope :=
  if global then .ok .global
  else match target.session with
    | some id => .ok (.session id)
    | none => .error (missingSession target)

def getScope (store : Store) : Scope → Environment
  | .global => store.global
  | .session id => store.sessions[id]?.getD ∅

def writeScope (store : Store) (scope : Scope) (env : Environment) : Store :=
  match scope with
  | .global => { store with global := env }
  | .session id => { store with sessions := store.sessions.insert id env }

def setEnvironment (store : Store) (args : SetEnvArgs) (target : Target)
    (expand : Bytes → Bytes) : Step :=
  if args.name.data.isEmpty then fail store (bytes "empty variable name")
  else if args.name.data.contains 61 then fail store (bytes "variable name contains =")
  else
    let value := if args.expand then
      args.value.map (fun value => CStringBytes.ofBytes (expand value.data)) else args.value
    match selectScope args.global target with
    | .error error => fail store error
    | .ok scope =>
      let env := getScope store scope
      if args.unset then
        if value.isSome then fail store (bytes "can't specify a value with -u")
        else { store := writeScope store scope (environ_unset env args.name) }
      else if args.clear then
        if value.isSome then fail store (bytes "can't specify a value with -r")
        else { store := writeScope store scope (environ_clear env args.name) }
      else match value with
        | none => fail store (bytes "no value specified")
        | some value =>
          { store := writeScope store scope (environ_set env args.name value args.hidden) }

def shellEscape (value : CStringBytes) : Bytes :=
  value.data.flatMap fun byte => if byte == 36 || byte == 96 || byte == 34 || byte == 92
    then [92, byte] else [byte]

def renderEntry (shell : Bool) (name : CStringBytes) (entry : EnvEntry) : Bytes :=
  match shell, entry.value with
  | false, some value => name.data ++ [61] ++ value.data
  | false, none => 45 :: name.data
  | true, some value =>
    name.data ++ bytes "=\"" ++ shellEscape value ++ bytes "\"; export " ++ name.data ++ [59]
  | true, none => bytes "unset " ++ name.data ++ [59]

def visibleEntry (args : ShowEnvArgs) (name : CStringBytes) (entry : EnvEntry) :
    Option Bytes :=
  if entry.hidden == args.hidden then some (renderEntry args.shell name entry) else none

def showEnvironment (store : Store) (args : ShowEnvArgs) (target : Target) : Step :=
  if target.text.isSome && target.session.isNone then fail store (missingSession target)
  else match selectScope args.global target with
    | .error error => fail store error
    | .ok scope =>
      let env := getScope store scope
      match args.name with
      | some name =>
        match environ_find env name with
        | none => fail store (bytes "unknown variable: " ++ name.data)
        | some entry => { store, lines := (visibleEntry args name entry).toList }
      | none => { store, lines := env.toList.filterMap fun (name, entry) =>
          visibleEntry args name entry }

namespace Command

def entryName : Tmuxspec.Parse.Cmd → Bytes
  | .mk index _ _ _ _ => (Tmuxspec.Parse.table[index]?.map (·.name)).getD []

def positionals : Tmuxspec.Parse.Cmd → List CStringBytes
  | .mk _ _ _ _ args => args.filterMap fun
    | .text value => some (CStringBytes.ofBytes value)
    | .block _ => none

def flagUse (cmd : Tmuxspec.Parse.Cmd) (flag : Char) : Option Tmuxspec.Parse.FlagUse :=
  match cmd with
  | .mk _ _ _ flags _ =>
    (flags.find? (fun entry => entry.1 == Tmuxspec.Parse.Args.ascii flag)).map Prod.snd

def has (cmd : Tmuxspec.Parse.Cmd) (flag : Char) : Bool :=
  (flagUse cmd flag).any (·.count != 0)

def targetText (cmd : Tmuxspec.Parse.Cmd) : Option CStringBytes :=
  ((flagUse cmd 't').bind (·.values.getLast?)).map CStringBytes.ofBytes

end Command

def run (store : Store) (cmd : Tmuxspec.Parse.Cmd) (target : Target) (expand : Bytes → Bytes) :
    Option Step :=
  let args := Command.positionals cmd
  let has := Command.has cmd
  if Command.entryName cmd == bytes "set-environment" then
    some (setEnvironment store
      { name := args.head?.getD (cstr ""), value := args[1]?, global := has 'g',
        hidden := has 'h', expand := has 'F', unset := has 'u', clear := has 'r' }
      target expand)
  else if Command.entryName cmd == bytes "show-environment" then
    some (showEnvironment store
      { name := args.head?, global := has 'g', hidden := has 'h', shell := has 's' } target)
  else none

end Tmuxspec.Server.Env
