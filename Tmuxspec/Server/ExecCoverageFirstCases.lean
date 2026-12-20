import Tmuxspec.Server.ExecExeThm
import Tmuxspec.Server.ExecCoverageFixtureThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

def Coverage.supports : Coverage → Bool
  | .outside _ => false
  | .modelled | .partly _ => true

def isQueueCoverage (name : String) : Bool := queueOnly (bytes name)

namespace CoverageScenes

def params : Params :=
  let rows := Options.catalog.rows.filter fun row =>
    (["after-rename-session", "default-shell", "default-size", "key-table"].map bytes).contains row.name
  { catalog := { rows, renames := [] }
    keyDefaults := {}
    readBufferFile := fun _ => some (.ok (bytes "data"))
    writeBufferFile := fun _ => some (.ok ()) }

def setup (full : Full) (args : List String) : Full :=
  match dispatch params full {} (args.map bytes) with
  | .step result => result.full
  | .outside _ | .rejected _ => full

def empty : Full := initial params

def single : Full := setup empty ["new-session", "-d", "-s", "main", "-n", "first"]

def split : Full := setup single ["split-window", "-h", "-E"]

def pair : Full := setup single ["new-window", "-n", "second"]

def spread : Full := setup split ["new-window", "-n", "second"]

def sessions : Full := setup pair ["new-session", "-d", "-s", "other"]

def buffered : Full := setup single ["set-buffer", "-b", "sample", "data"]

def clients : Full := ((addClient sessions (bytes "client-40001") (some 0)).map Prod.fst).getD sessions

inductive Start where
  | empty | single | split | pair | spread | sessions | buffered | clients

def Start.full : Start → Full
  | .empty => CoverageScenes.empty
  | .single => CoverageScenes.single
  | .split => CoverageScenes.split
  | .pair => CoverageScenes.pair
  | .spread => CoverageScenes.spread
  | .sessions => CoverageScenes.sessions
  | .buffered => CoverageScenes.buffered
  | .clients => CoverageScenes.clients

structure Scene where
  name : String
  start : Start
  args : List String := []
  client : Option Nat := none

def scenes1 : List Scene := [
  ⟨"attach-session", .clients, ["-t", "other"], some 0⟩,
  ⟨"bind-key", .empty, ["-T", "sample", "x", "display-message", "-p", "yes"], none⟩,
  ⟨"break-pane", .split, ["-d", "-s", "%1"], none⟩,
  ⟨"clear-history", .single, ["-t", "%0"], none⟩,
  ⟨"clear-prompt-history", .empty, ["-T", "search"], none⟩,
  ⟨"delete-buffer", .buffered, ["-b", "sample"], none⟩,
  ⟨"detach-client", .clients, [], some 0⟩,
  ⟨"display-message", .single, ["-p", "#{session_name}"], none⟩,
  ⟨"has-session", .single, ["-t", "main"], none⟩,
  ⟨"if-shell", .clients, ["-F", "1", "display-message -p yes"], some 0⟩,
  ⟨"join-pane", .spread, ["-d", "-s", "%1", "-t", "%2"], none⟩,
  ⟨"kill-pane", .split, ["-t", "%1"], none⟩,
  ⟨"kill-server", .clients, [], some 0⟩,
  ⟨"kill-session", .sessions, ["-t", "other"], none⟩,
  ⟨"kill-window", .pair, ["-t", "main:0"], none⟩,
  ⟨"last-pane", .split, [], none⟩,
  ⟨"last-window", .pair, [], none⟩,
  ⟨"link-window", .sessions, ["-s", "main:0", "-t", "other:1"], none⟩,
  ⟨"list-buffers", .buffered, ["-F", "#{buffer_name}"], none⟩]

def scenes2 : List Scene := [
  ⟨"list-clients", .clients, ["-F", "#{client_name}"], some 0⟩,
  ⟨"list-commands", .empty, ["-F", "#{command_list_name}", "list-commands"], none⟩,
  ⟨"list-keys", .empty, ["-T", "root"], none⟩,
  ⟨"list-panes", .split, ["-F", "#{pane_id}"], none⟩,
  ⟨"list-sessions", .single, ["-F", "#{session_name}"], none⟩,
  ⟨"list-windows", .pair, ["-F", "#{window_name}"], none⟩,
  ⟨"load-buffer", .empty, ["-b", "sample", "/fixture"], none⟩,
  ⟨"lock-client", .clients, [], some 0⟩,
  ⟨"lock-server", .empty, [], none⟩,
  ⟨"lock-session", .single, [], none⟩,
  ⟨"move-pane", .spread, ["-d", "-s", "%1", "-t", "%2"], none⟩,
  ⟨"move-window", .sessions, ["-s", "main:0", "-t", "other:1"], none⟩,
  ⟨"new-pane", .single, ["-d", "-E"], none⟩,
  ⟨"new-session", .empty, ["-d", "-s", "main"], none⟩,
  ⟨"new-window", .single, ["-n", "second"], none⟩,
  ⟨"next-layout", .split, [], none⟩,
  ⟨"next-window", .pair, [], none⟩,
  ⟨"paste-buffer", .buffered, ["-b", "sample"], none⟩,
  ⟨"previous-layout", .split, [], none⟩,
  ⟨"previous-window", .pair, [], none⟩,
  ⟨"refresh-client", .clients, ["-f", "no-output"], some 0⟩]

def Scene.argv (scene : Scene) : List Bytes := (scene.name :: scene.args).map bytes

def Scene.inv (scene : Scene) : Invocation := { client := scene.client }

def Scene.parses (scene : Scene) : Bool :=
  match prepare scene.start.full scene.argv with
  | .ok cmd => Sessions.entryName cmd == bytes scene.name
  | .error _ => false

def Scene.routed (scene : Scene) : Bool :=
  match dispatch params scene.start.full scene.inv scene.argv with
  | .step _ => true
  | .outside _ | .rejected _ => false

def queueInputs : QueueInputs :=
  { build := Queue.Cases.fixtureBuilder
    files := [(bytes "/fixture", bytes "display-message -p yes")] }

def Scene.queueEffect (scene : Scene) (client : Nat) (q : QueueState) : Bool :=
  if scene.name = "wait-for" then
    scene.args.head?.any fun name =>
      (Queue.get q.queue.channels (bytes name)).any fun channel =>
        (Queue.items q.queue (some client)).head?.any fun item =>
          item.client == some client && item.phase == .waiting && channel.waiters.contains item.id
  else
    !(queueReply q (some client)).lines.isEmpty

def Scene.QueueEffect (scene : Scene) (client : Nat) (q : QueueState) : Prop :=
  if scene.name = "wait-for" then
    ∃ name channel item, scene.args.head? = some name ∧
      Queue.get q.queue.channels (bytes name) = some channel ∧
      (Queue.items q.queue (some client)).head? = some item ∧
      item.client = some client ∧ item.phase = .waiting ∧ item.id ∈ channel.waiters
  else (queueReply q (some client)).lines ≠ []

theorem Scene.queueEffect_spec {scene : Scene} {client : Nat} {q : QueueState}
    (effect : scene.queueEffect client q = true) : scene.QueueEffect client q := by
  unfold Scene.QueueEffect
  unfold Scene.queueEffect at effect
  by_cases isWait : scene.name = "wait-for"
  · rw [ite_eq_left isWait] at effect ⊢
    cases name : scene.args.head? with
    | none => simp [name] at effect
    | some nameValue =>
      cases channel : Queue.get q.queue.channels (bytes nameValue) with
      | none => simp [name, channel] at effect
      | some channelValue =>
        cases head : (Queue.items q.queue (some client)).head? with
        | none => simp [name, channel, head] at effect
        | some item =>
          simp only [name, channel, head, Option.any_some, Bool.and_eq_true, beq_iff_eq,
            List.contains_iff_mem] at effect
          exact ⟨nameValue, channelValue, item, rfl, channel, rfl, effect.1.1, effect.1.2, effect.2⟩
  · rw [ite_eq_right isWait] at effect ⊢
    intro empty
    simp [empty] at effect

def Scene.queuedStep (scene : Scene) : Bool :=
  match runArgv params queueInputs (queued scene.start.full) scene.client scene.argv with
  | .done q | .blocked q =>
    scene.client.any fun client =>
      scene.start.full.state.clients[client]?.isSome &&
        (queueReply q (some client)).status == .ok && scene.queueEffect client q
  | .outside _ | .rejected _ | .exhausted => false

theorem Scene.queuedStep_effect {scene : Scene} (checked : scene.queuedStep = true) :
    ∃ client q, scene.client = some client ∧ scene.start.full.state.clients[client]?.isSome = true ∧
      (runArgv params queueInputs (queued scene.start.full) scene.client scene.argv = .done q ∨
        runArgv params queueInputs (queued scene.start.full) scene.client scene.argv = .blocked q) ∧
      (queueReply q (some client)).status = .ok ∧ scene.queueEffect client q = true := by
  unfold Scene.queuedStep at checked
  cases caller : scene.client with
  | none =>
    simp only [caller, Option.any_none] at checked
    split at checked <;> contradiction
  | some client =>
    simp only [caller, Option.any_some] at checked
    split at checked
    · next q ran =>
      simp only [Bool.and_eq_true, beq_iff_eq] at checked
      exact ⟨client, q, rfl, checked.1.1, Or.inl ran, checked.1.2, checked.2⟩
    · next q ran =>
      simp only [Bool.and_eq_true, beq_iff_eq] at checked
      exact ⟨client, q, rfl, checked.1.1, Or.inr ran, checked.1.2, checked.2⟩
    all_goals contradiction

def Scene.witnesses (scene : Scene) : Bool :=
  scene.parses && (if isQueueCoverage scene.name then scene.queuedStep else scene.routed)

theorem setup_reachable {full : Full} (reached : Reachable params full) (args : List String) :
    Reachable params (setup full args) := by
  unfold setup
  split
  · next result ran => exact Reachable.step reached rfl ran
  all_goals exact reached

set_option maxHeartbeats 2000000 in
theorem Start.reachable (start : Start) : Reachable params start.full := by
  have e : Reachable params CoverageScenes.empty := .initial
  have s : Reachable params CoverageScenes.single :=
    setup_reachable e ["new-session", "-d", "-s", "main", "-n", "first"]
  have p : Reachable params CoverageScenes.pair := setup_reachable s ["new-window", "-n", "second"]
  have two : Reachable params CoverageScenes.sessions := setup_reachable p ["new-session", "-d", "-s", "other"]
  have splitReach : Reachable params CoverageScenes.split := setup_reachable s ["split-window", "-h", "-E"]
  cases start with
  | empty => exact e
  | single => exact s
  | split => exact splitReach
  | pair => exact p
  | spread => exact setup_reachable splitReach ["new-window", "-n", "second"]
  | sessions => exact two
  | buffered => exact setup_reachable s ["set-buffer", "-b", "sample", "data"]
  | clients =>
    change Reachable params ((addClient CoverageScenes.sessions (bytes "client-40001") (some 0)).map Prod.fst
      |>.getD CoverageScenes.sessions)
    cases ran : addClient CoverageScenes.sessions (bytes "client-40001") (some 0) with
    | none => exact two
    | some pair =>
      obtain ⟨full, index⟩ := pair
      exact Reachable.client two ran

def setupAt (p : Params) (full : Full) (args : List String) : Full :=
  match dispatch p full {} (args.map bytes) with
  | .step result => result.full
  | .outside _ | .rejected _ => full

def singleAt (p : Params) (boot : Full) : Full :=
  setupAt p boot ["new-session", "-d", "-s", "main", "-n", "first"]

def splitAt (p : Params) (boot : Full) : Full :=
  setupAt p (singleAt p boot) ["split-window", "-h", "-E"]

def pairAt (p : Params) (boot : Full) : Full :=
  setupAt p (singleAt p boot) ["new-window", "-n", "second"]

def spreadAt (p : Params) (boot : Full) : Full :=
  setupAt p (splitAt p boot) ["new-window", "-n", "second"]

def sessionsAt (p : Params) (boot : Full) : Full :=
  setupAt p (pairAt p boot) ["new-session", "-d", "-s", "other"]

def bufferedAt (p : Params) (boot : Full) : Full :=
  setupAt p (singleAt p boot) ["set-buffer", "-b", "sample", "data"]

def clientsAt (p : Params) (boot : Full) : Full :=
  ((addClient (sessionsAt p boot) (bytes "client-40001") (some 0)).map Prod.fst).getD (sessionsAt p boot)

def Start.fullAt (p : Params) (boot : Full) : Start → Full
  | .empty => boot
  | .single => singleAt p boot
  | .split => splitAt p boot
  | .pair => pairAt p boot
  | .spread => spreadAt p boot
  | .sessions => sessionsAt p boot
  | .buffered => bufferedAt p boot
  | .clients => clientsAt p boot

def Scene.witnessesAt (p : Params) (boot : Full) (scene : Scene) : Bool :=
  let full := scene.start.fullAt p boot
  (match prepare full scene.argv with
  | .ok cmd => Sessions.entryName cmd == bytes scene.name
  | .error _ => false) &&
  (if isQueueCoverage scene.name then
    match runArgv p queueInputs (queued full) scene.client scene.argv with
    | .done q | .blocked q =>
      scene.client.any fun client =>
        full.state.clients[client]?.isSome &&
          (queueReply q (some client)).status == .ok && scene.queueEffect client q
    | .outside _ | .rejected _ | .exhausted => false
  else
    match dispatch p full scene.inv scene.argv with
    | .step _ => true
    | .outside _ | .rejected _ => false)

theorem params_checked : params = coverageParams := coverageParams_rows

theorem empty_checked : empty = coverageBoot :=
  (congrArg initial params_checked).trans coverageBoot_checked

theorem single_checked : single = singleAt coverageParams coverageBoot := by
  have h : single = singleAt params (initial params) := rfl
  rw [h, params_checked, coverageBoot_checked]

theorem clients_checked : clients = clientsAt coverageParams coverageBoot := by
  have h : clients = clientsAt params (initial params) := rfl
  rw [h, params_checked, coverageBoot_checked]

theorem Start.full_eq_fullAt (start : Start) : start.full = start.fullAt params (initial params) := by
  cases start <;> rfl

theorem Scene.witnesses_checked : Scene.witnesses = Scene.witnessesAt coverageParams coverageBoot := by
  funext scene
  have h : scene.witnesses = scene.witnessesAt params (initial params) := by
    unfold Scene.witnesses Scene.parses Scene.routed Scene.queuedStep Scene.witnessesAt
    rw [Start.full_eq_fullAt]
  rw [h, params_checked, coverageBoot_checked]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem scenes1_checked : scenes1.all Scene.witnesses = true := by
  rw [Scene.witnesses_checked]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem scenes2_checked : scenes2.all Scene.witnesses = true := by
  rw [Scene.witnesses_checked]
  decide +kernel

end CoverageScenes

end Tmuxspec.Server.Exec
