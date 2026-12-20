import Tmuxspec.Server.SessionsCore
import Tmuxspec.Find.Fnmatch
import Tmuxspec.Server.ClientsFormats
import Tmuxspec.Layout.Run

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

def dimension (st : State) (arg : Option Bytes) (fallback : Nat) (axis : String) : CommandM Nat :=
  match arg with
  | none => .ok fallback
  | some text =>
    if text == bytes "-" then .ok fallback
    else match Options.strtonumCause text 1 65535 with
      | .ok n => .ok n.toNat
      | .error cause => .error (failure st (some (bytes (axis ++ " ") ++ cause)))

def white (b : UInt8) : Bool := b == 32 || (9 ≤ b && b ≤ 13)

def decimalByte (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

def sizeNumber (text : Bytes) : Option (Nat × Bytes) :=
  let text := text.dropWhile white
  let sign := text.head? == some 45
  let body := if sign || text.head? == some 43 then text.drop 1 else text
  let digits := body.takeWhile decimalByte
  if digits.isEmpty then none
  else
    let wide := digits.foldl (fun n byte => min (2^64 - 1) (10 * n + byte.toNat - 48)) 0
    let n := wide % 2^32
    some (if sign then (2^32 - n) % 2^32 else n, body.drop digits.length)

def sizeOption (g : Given) (st : State) (node : Options.Node) : Option (Nat × Nat) := do
  let text ← (Options.options_get_string g.catalog st.options node (bytes "default-size")).toOption
  let (width, rest) ← sizeNumber text
  let 120 :: rest := rest | none
  let (height, _) ← sizeNumber rest
  return (width, height)

def sizeFor (g : Given) (st : State) (s : Session) : Nat × Nat :=
  let (w, h) := (sizeOption g st (.session s.id)).getD (80, 24)
  (min 10000 (max 1 w), min 10000 (max 1 h))

def sessionDimensions (g : Given) (st : State) (cmd : Parse.Cmd) (inv : Invocation := {}) :
    CommandM (Option Bytes) := do
  let x := flag cmd 'x'
  let y := flag cmd 'y'
  let (fallbackWidth, fallbackHeight) := (callerTerminalSize st inv).getD (80, 24)
  let width ← dimension st x fallbackWidth "width"
  let height ← dimension st y fallbackHeight "height"
  let (oldWidth, oldHeight) := (sizeOption g st .globalSession).getD (80, 24)
  if x.isNone && y.isNone then return none
  return some (numbered (if x.isSome then width else max 1 oldWidth) ++ bytes "x" ++
    numbered (if y.isSome then height else max 1 oldHeight))

def spawnArgv (g : Given) (st : State) (s : Session) (argv : List Bytes) : List Bytes :=
  if !argv.isEmpty then argv
  else
    let cmd := (Options.options_get_string g.catalog st.options (.session s.id)
      (bytes "default-command")).toOption.getD g.defaultCommand
    if cmd.isEmpty then [] else [cmd]

def basename (path : Bytes) : Bytes :=
  let stem := path.reverse.dropWhile (· == 47)
  if stem.isEmpty then [47] else (stem.takeWhile (· != 47)).reverse

def defaultShell (g : Given) (st : State) (s : Session) : Bytes :=
  let shell := (Options.options_get_string g.catalog st.options (.session s.id)
    (bytes "default-shell")).toOption.getD (bytes "/bin/sh")
  if shell.head? == some 47 && g.convert.shellValid shell then shell else bytes "/bin/sh"

def nameCharacter (b : UInt8) : Bool := 33 ≤ b && b ≤ 126

def parseWindowName (text : Bytes) : Bytes :=
  let text := if text.head? == some 34 then text.drop 1 else text
  let text := text.takeWhile (· != 34)
  let text := if text.take 5 == bytes "exec " then text.drop 5 else text
  let text := (text.dropWhile fun b => b == 32 || b == 45).takeWhile (· != 32)
  let name := match text with
    | [] => []
    | first :: rest => first :: (rest.reverse.dropWhile (!nameCharacter ·)).reverse
  let name := if name.head? == some 47 then basename name else name
  if (String.fromUTF8? ⟨name.toArray⟩).isSome &&
      name.all (fun b => b ≥ 32 && b != 127) then clean name else []

def firstLayout (id width height : Nat) : Layout :=
  { Layout.init width height with root := .pane id width height, next := id + 1 }

structure SpawnRequest where
  index : Option Nat := none
  name : Option Bytes := none
  argv : List Bytes := []
  empty : Bool := false
  detached : Bool := false
  overwrite : Bool := false
  cwd : Option Bytes := none
  size : Option (Nat × Nat) := none
  home : Option Bytes := none
  environment : Env.Environment := ∅
  clientPath : Option Env.CStringBytes := none
  recordManualSize : Bool := false

def environmentAssignments (env : Env.Environment) (cmd : Parse.Cmd) : Env.Environment :=
  ((flagUse cmd 'e').map (·.values) |>.getD []).foldl
    (fun env value => Env.environ_put env (Env.CStringBytes.ofBytes value)) env

def callerEnvironment (st : State) (inv : Invocation) : Option Env.ClientEnvironment :=
  let client := inv.client.bind (st.clients[·]?)
  (inv.callerEnvironment.or (client.map Client.environment)).map fun bindings =>
    Std.TreeMap.ofList (bindings.map fun (k, v) => (Env.CStringBytes.ofBytes k, Env.CStringBytes.ofBytes v))

def newSessionEnvironment (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    List (Bytes × Option Bytes × Bool) :=
  let patterns :=
    (Options.options_get g.catalog st.options .globalSession (bytes "update-environment")).toList.flatMap
      fun (_, entry) => (Options.options_array_items entry).filterMap fun (_, value) =>
        match value with
        | .string pattern => some (Env.CStringBytes.ofBytes pattern)
        | _ => none
  let base := if has cmd 'E' then ∅ else
    (callerEnvironment st inv).elim ∅ (fun source => Env.environ_update patterns Find.fnmatch source ∅)
  (environmentAssignments base cmd).toList.map fun (k, v) => (k.data, v.value.map (·.data), v.hidden)

def clientPath (st : State) (inv : Invocation) : Option Env.CStringBytes := do
  let client := inv.client.bind (st.clients[·]?)
  if client.any (·.session.isSome) then none else do
    let environment ← callerEnvironment st inv
    environment[Env.cstr "PATH"]?

def actualDirectory (g : Given) (path : Bytes) (home : Option Bytes) : Bytes :=
  if !path.isEmpty && g.directoryExists path then path
  else (home.filter (fun h => !h.isEmpty && g.directoryExists h)).getD (bytes "/")

def processEnvironment (g : Given) (st : State) (s : Session) (rq : SpawnRequest)
    (pid : Nat) (path : Bytes) : List (Bytes × Bytes) :=
  (g.spawnEnvironment.map fun (store, args) =>
    let localEnv := Std.TreeMap.ofList (s.environment.map fun (k, v, hidden) =>
      (Env.CStringBytes.ofBytes k, Env.EnvEntry.mk (v.map Env.CStringBytes.ofBytes) hidden))
    let store := { store with sessions := store.sessions.insertIfNew s.id localEnv }
    let terminal := (Options.options_get_string g.catalog st.options .server
      (bytes "default-terminal")).toOption.map Env.CStringBytes.ofBytes
    let server := { args.server with defaultTerminal := terminal.getD args.server.defaultTerminal }
    let args := { args with
      server, overrides := Env.environ_copy rq.environment args.overrides
      unattachedClientPath := rq.clientPath.or args.unattachedClientPath
      defaultShell := Env.CStringBytes.ofBytes (defaultShell g st s)
      actualCwd := some (Env.CStringBytes.ofBytes path) }
    (Env.paneProcessEnvironment store (some s.id) pid.toUInt32 args).map fun (k, v) => (k.data, v.data)).getD []

structure SpawnObservation where
  path : Bytes
  environment : List (Bytes × Bytes)

def observeSpawn (g : Given) (st : State) (s : Session) (request : SpawnRequest)
    (pid : Nat) : Option SpawnObservation :=
  if request.empty || g.panePid pid == 0 then none else
    let path := actualDirectory g (request.cwd.getD s.cwd) request.home
    some ⟨path, processEnvironment g st s request pid path⟩

def expandDirectory (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (arg : Option Bytes) : CommandM (Option Bytes) :=
  arg.mapM fun path => expand g st inv target path

def paneDirectory (st : State) (inv : Invocation) (target : Option Session)
    (path : Option Bytes) : Bytes :=
  let base := callerDirectory st inv target
  match path with
  | none | some [] => base
  | some path => if path.head? == some 47 then path else base ++ [47] ++ path

def makeWindow (g : Given) (st : State) (s : Session) (request : SpawnRequest)
    (wid pid activePoint : Nat) : Window :=
  let process := if request.empty then { id := pid } else paneWithProcess g pid
  let argv := spawnArgv g st s request.argv
  let command := (bytes " ").intercalate (argv.map Parse.escape)
  let defaultName := parseWindowName (if command.isEmpty then defaultShell g st s else command)
  let pane := { process with activePoint, startCommand := command, startPath := request.cwd.getD s.cwd }
  let (width, height) := request.size.getD (sizeFor g st s)
  let layout := { firstLayout pid width height with
    manual := if request.recordManualSize then some (width, height) else none }
  { id := wid, name := request.name.getD defaultName, layout,
    focus := Focus.init layout, panes := [pane] }

def createFailure (st : State) (cause : Bytes) (events : List String := []) : Step :=
  failure st (some (bytes "create window failed: " ++ cause)) events

def publishWindow (st : State) (s : Session) (w : Window) (pid : Nat) (named : Bool) : State :=
  let st := replaceSession (insertWindow st w) s
  let options := Options.addPane (Options.addWindow st.options w.id) pid w.id
  let st := { st with options }
  if named then putOption st (.window w.id) "automatic-rename" (.number 0) else st

def spawnWindow (g : Given) (st : State) (s : Session) (request : SpawnRequest) :
    CommandM (State × Session × Winlink × List String) := do
  let base := baseIndex g st s
  let some index := request.index.orElse (fun () => vacancy s base true)
    | throw (createFailure st (bytes "couldn't add window -" ++ numbered (base + 1)))
  let victim := linkAt s index
  if victim.isSome && !request.overwrite then
    throw (createFailure st (bytes "index " ++ numbered index ++ bytes " in use"))
  let direct := s.links.isEmpty || (victim.isSome && s.current == index)
  let (st, s, removed) := victim.elim (st, s, []) (dropLink st s)
  let (wid, st) := freshWindow st
  let st := (tick (tick st).2).2
  let (pid, st) := freshPane st
  if !request.empty && g.panePid pid == 0 then
    throw (createFailure st (bytes "fork failed: Resource temporarily unavailable")
      (removed ++ ["window-layout-changed", "window-closed"]))
  let (activePoint, st) := freshActivePoint st
  let w := makeWindow g st s request wid pid activePoint
  let link : Winlink := ⟨index, wid⟩
  let s := insertLink s link
  let s := if direct then { s with current := index } else s
  let st := publishWindow st s w pid request.name.isSome
  let (st, s, selected) := if request.detached then (st, s, []) else select st s index
  return (st, s, link, removed ++ ["pane-created"] ++ selected ++ ["window-created", "window-linked"])

def freshName (st : State) : Nat × Bytes :=
  let candidate := (List.range (st.sessions.length + 1)).find? fun offset =>
    (sessionByName st (numbered (st.nextSession + offset))).isNone
  let id := st.nextSession + candidate.getD st.sessions.length
  (id, numbered id)

def useName (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (arg : Option Bytes) (kind : String) : CommandM (Option Bytes) :=
  arg.mapM fun raw => nameArgument g st inv target raw kind

def printResult (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (target : Find.FindState)
    (step : Step) (template : String) : CommandM Step := do
  if !has cmd 'P' then return step
  match g.expand (g.recordStyles step.state) inv target ((flag cmd 'F').getD (bytes template)) with
  | some line => return { step with lines := [line] }
  | none => .error (outside step.state (g.formatFailure (g.recordStyles step.state) inv target
      ((flag cmd 'F').getD (bytes template)) "format expansion"))

def printNewSessionResult (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (step : Step) : CommandM Step :=
  if Clients.freshAttachmentSweepsPrevious g original step.state inv cmd then
    .error (outside step.state "destroy-unattached sweep on fresh attachment")
  else printResult g inv cmd target step "#{session_name}:"

def allocateSession (st : State) (id : Nat) (name : Bytes) (size : Option Bytes)
    (cwd : Bytes := bytes "/") (environment : List (Bytes × Option Bytes × Bool) := []) :
    State × Session :=
  let (time, st) := tick { st with nextSession := id + 1 }
  let session : Session := {
    id, name, links := [], current := 0
    created := time, activity := time, cwd, environment, winlinkTree := some .empty }
  let st := insertSession st session
  let st := { st with options := Options.addSession st.options id }
  let st := size.elim st (fun value => putOption st (.session id) "default-size" (.string value))
  (st, session)

def sessionDirectories (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Option Session := none) : CommandM (Bytes × Option Bytes) := do
  let arg := if has cmd 'c' then flag cmd 'c' else none
  let sessionPath ← expandDirectory g st inv {} arg
  let panePath ← expandDirectory g st inv (target.map sessionScope |>.getD {}) arg
  return (sessionPath.getD (callerDirectory st inv none),
    panePath.map (fun path => paneDirectory st inv target (some path)))

def sizeClient (st : State) (c : Client) : Bool :=
  let attached (client : Client) := client.session.isSome &&
    !client.flags.contains (bytes "suspended")
  let ignored (client : Client) := client.flags.contains (bytes "ignore-size")
  attached c && (!ignored c || !st.clients.any (fun other => attached other && !ignored other)) &&
    (!c.control || c.sizeChanged || c.windowSizeChanged)

def boundSize (size : Nat × Nat) : Nat × Nat :=
  (min 10000 (max 1 size.1), min 10000 (max 1 size.2))

def clientSize (g : Given) (st : State) (c : Client) : Nat × Nat :=
  let status := c.session.map (fun sid => optionNumber g st (.session sid) "status")
  let lines := if c.control || c.flags.contains (bytes "status-off") then 0 else (status.getD 0).toNat
  (c.width, c.height - lines)

def initialWindowRequest (st : State) (inv : Invocation) (cwd : Option Bytes)
    (name : Option Bytes := none) (argv : List Bytes := []) : SpawnRequest :=
  { name, argv, cwd, home := inv.callerHome, clientPath := clientPath st inv }

def newSessionWindowRequest (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (cwd : Option Bytes) (name : Option Bytes := none) (argv : List Bytes := []) : SpawnRequest :=
  let client := inv.client.bind (st.clients[·]?)
  let size := if has cmd 'd' || optionNumber g st .globalWindow "window-size" != 3 then none
    else (client.filter (sizeClient st)).map (boundSize ∘ clientSize g st)
  { initialWindowRequest st inv cwd name argv with
    size, recordManualSize := !has cmd 'd' && client.any (·.control) }

def discardSessionTree (st : State) (id : Nat) : State :=
  let gone := removeSession st id
  { gone with options := Options.options_free gone.options (.session id) }

def createSession (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Option Session) (name winName : Option Bytes) : CommandM Step := do
  let (sessionPath, panePath) ← sessionDirectories g original inv cmd target
  let size ← sessionDimensions g original cmd inv
  let (id, name) := match name with
    | some name => ((freshSession original).1, name)
    | none => freshName original
  let environment := newSessionEnvironment g original inv cmd
  let (st, session) := allocateSession original id name size sessionPath environment
  let request := newSessionWindowRequest g original inv cmd panePath winName (positionals cmd)
  let (st, session, link, events) ← (spawnWindow g st session request).mapError fun failed =>
    { failed with state := discardSessionTree failed.state id }
  let (change, attached) := Clients.attachNewSession g st inv cmd session.id
  let st := change.state
  let atLink := fromLink st session link
  let step := ok st (events ++ ["session-created"] ++ attached ++ ["after-new-session"])
  let step := { step with current := if has cmd 'd' then none else some atLink }
  printNewSessionResult g original inv cmd (windowScope st session link) step

def newSessionAttachTarget (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Option Session := do
  if !has cmd 'A' then none else
  let target ← (resolve g st inv (flag cmd 't') .session { canFail := true }).toOption
  if has cmd 't' && (!(positionals cmd).isEmpty || has cmd 'n') then none else
  let _ ← (useName g st inv {} (flag cmd 'n') "window").toOption
  let name ← (useName g st inv {} (flag cmd 's') "session").toOption
  name.elim (target.session.bind (sessionById st)) (sessionByName st)

def createSessionIfFresh (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (name winName : Option Bytes) : CommandM Step := do
  let existing := match name with
    | some n => sessionByName st n
    | none => target.session.bind (sessionById st)
  if has cmd 'A' && existing.isSome then throw (outside st "new-session -A attach")
  if let some n := name then
    if existing.isSome then throw (failure st (some (bytes "duplicate session: " ++ n)))
  if has cmd 't' then throw (outside st "new-session -t session group")
  let client := inv.client.bind (st.clients[·]?)
  if !has cmd 'd' && client.any (!·.control) then throw (outside st "attach terminal")
  createSession g st inv cmd (target.session.bind (sessionById st)) name winName

def newSession (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  atomicOutside original (finish (do
    let target ← resolve g original inv (flag cmd 't') .session { canFail := true }
    let argv := positionals cmd
    if has cmd 't' && (!argv.isEmpty || has cmd 'n') then
      throw (error original "command or window name given with target")
    let winName ← useName g original inv {} (flag cmd 'n') "window"
    let name ← useName g original inv {} (flag cmd 's') "session"
    createSessionIfFresh g original inv cmd target name winName))

def existingWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (idx : Option Nat) (name : Option Bytes) : CommandM (Option Winlink × Bool) := do
  if !has cmd 'S' then return (none, false)
  if let some idx := idx then return (linkAt s idx, false)
  let some name := name | return (none, false)
  let expanded ← expand g st inv (sessionScope s) name
  let matching := s.links.filter fun l =>
    (windowById st l.window).any (·.name == expanded)
  if matching.length > 1 then
    throw (failure st (some (bytes "multiple windows named " ++ name)))
  return (matching.head?, true)

def compareSize (largest : Bool) (left right : Nat × Nat) : Nat × Nat :=
  if largest then (max left.1 right.1, max left.2 right.2)
  else (min left.1 right.1, min left.2 right.2)

def combineSizes (mode : Int) (sizes : List (Nat × Nat)) : Option (Nat × Nat) :=
  sizes.head?.map fun first => sizes.drop 1 |>.foldl (compareSize (mode == 0)) first

def clientWindowSize (g : Given) (st : State) (s : Session) (inv : Invocation) : Option (Nat × Nat) :=
  let mode := optionNumber g st .globalWindow "window-size"
  let target := (withTargetClient g st inv).client.bind (st.clients[·]?)
  let eligible := st.clients.filter (fun c => c.session == some s.id && sizeClient st c)
  let explicit := target.filter (fun c => (mode == 3 && sizeClient st c) || !c.control)
  let dimensions := if mode == 2 then none
    else if mode == 3 && explicit.isSome then explicit.map (clientSize g st)
    else combineSizes mode (((explicit.toList ++ eligible).map (clientSize g st)))
  dimensions.map boundSize

def linkedWindowSize (g : Given) (st : State) (w : Window) : Option (Nat × Nat) :=
  let mode := optionNumber g st (.window w.id) "window-size"
  let aggressive := optionNumber g st (.window w.id) "aggressive-resize" != 0
  let eligible := st.clients.filter fun c => sizeClient st c &&
    (c.session.bind (sessionById st)).any fun s =>
      s.links.any (·.window == w.id)
  let candidates := eligible.filter fun c => !aggressive ||
    (c.session.bind (sessionById st)).any fun s =>
      (linkAt s s.current).any (·.window == w.id)
  let latest := eligible.foldl (fun choice c =>
    if choice.all (fun (previous : Client) => previous.activity < c.activity)
    then some c else choice) none
  let sizedClients := if mode == 3 && eligible.length > 1 then
    candidates.filter (fun c => latest.any (fun chosen => chosen.name == c.name))
    else candidates
  let sizes := sizedClients.map fun c => (c.windowSizes.lookup w.id).getD (clientSize g st c)
  let size := if mode == 2 then w.layout.manual else combineSizes mode sizes
  size.map fun size => boundSize (candidates.foldl (fun size c =>
    if c.windowSizeChanged then (c.windowSizes.lookup w.id).elim size (compareSize false size)
    else size) size)

def resizeWindowTo (w : Window) (size : Nat × Nat) (extra : Nat := 0) : Window :=
  let bounded := boundSize size
  let layout := w.layout.step (.window bounded.1 bounded.2) extra
  { w with layout := { layout with manual := w.layout.manual } }

def recalculateWindow (g : Given) (step : Step) (id : Nat) : Step :=
  match windowById step.state id with
  | none => step
  | some w =>
    match linkedWindowSize g step.state w with
    | none => step
    | some size =>
      let ctx : Formats.Context := { catalog := g.catalog, convert := g.convert, environment := {} }
      let resized := resizeWindowTo w size (ScrollbarGeometry.extra ctx step.state w)
      if resized.layout.root.sx == w.layout.root.sx &&
          resized.layout.root.sy == w.layout.root.sy then step
      else { step with
        state := replaceWindow step.state resized
        events := step.events ++ [bytes "window-layout-changed", bytes "window-resized"] }

def recalculateSizes (g : Given) (step : Step) : Step :=
  if !g.deferWindowSizes && step.status == .ok then
    (step.state.windows.map Window.id).foldl (recalculateWindow g) step
  else step

def newWindowRequest (g : Given) (original st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (idx : Option Nat) (name path : Option Bytes) : SpawnRequest :=
  let argv := positionals cmd
  { index := idx, name, argv, empty := has cmd 'E' || argv == [[]],
    detached := has cmd 'd', overwrite := has cmd 'k',
    cwd := some (paneDirectory original inv (some s) path), size := clientWindowSize g st s inv,
    home := inv.callerHome, environment := environmentAssignments ∅ cmd,
    clientPath := clientPath original inv }

def newWindow (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  atomicOutside original (finish (do
    let target ← resolve g original inv (flag cmd 't') .window { windowIndex := true }
    let argv := positionals cmd
    if has cmd 'E' && !argv.isEmpty && argv != [[]] then
      throw (error original "command cannot be given for empty pane")
    let s ← resolvedSession original target
    let name ← useName g original inv (sessionScope s) (flag cmd 'n') "window"
    let idx := targetIndex target
    let (existing, scanned) ← existingWindow g original inv cmd s idx name
    if let some link := existing then
      if has cmd 'd' then return ok original
      let (st, _, events) := select original s link.index
      return recalculateSizes g (ok st events)
    if s.group.isSome then throw (outside original "new-window session group")
    let path ← expandDirectory g original inv (sessionScope s) (flag cmd 'c')
    let anchor := if scanned then none else target.link.bind (fun l => linkAt s l.index)
    let (st, s, idx) := if has cmd 'a' || has cmd 'b' then
      match shuffle original s anchor (has cmd 'b') with
      | some (st, s, index, _) => (st, s, some index)
      | none => (original, s, idx)
      else (original, s, idx)
    let (st, s, link, events) ← spawnWindow g st s (newWindowRequest g original st inv cmd s idx name path)
    let atLink := fromLink st s link
    let step := ok st (events ++ ["after-new-window"])
    let current := if !has cmd 'd' || s.current == link.index then some atLink else none
    let step := { step with current }
    printResult g (withTargetClient g original inv) cmd atLink step "#{session_name}:#{window_index}.#{pane_index}"))

end Tmuxspec.Server.Sessions
