import Tmuxspec.Server.ExecCoverageCases
import Tmuxspec.Server.ExecCoverageForms
import Tmuxspec.Server.ExecByteThm
import Tmuxspec.Server.BuffersThm
import Tmuxspec.Layout.JsonDecode

namespace Tmuxspec.Server.Exec

open Parse (bytes)

def exclusionReason (name form : String) : Bytes :=
  bytes (match name, form with
  | _, "unavailable scrollbar style dimensions" => ScrollbarGeometry.missingReason
  | _, "client retirement order" => "client retirement order"
  | _, "lost client's source completion in another queue" => lostSourceFailure
  | _, "client loss and pending job order" => lossJobFailure
  | _, "exit sweep and pending job order" => exitJobFailure
  | _, "unattached sweep reentry" => Groups.reentrySweepFailure
  | _, "unattached sweep closed destination" => Groups.sweptDestinationFailure
  | _, "unattached sweep closed saved next session" => Groups.savedNextFailure
  | _, "unattached sweep walk skips a session" => Clients.walkSkipFailure
  | "attach-session", "-x parent signal" => "not yet modelled"
  | "attach-session", "terminal clients" => "attach terminal"
  | "attach-session", "unsupported formats" => "format expansion"
  | "bind-key", "four-byte key spellings" => "key"
  | "break-pane", "unsupported formats" => "print format"
  | "clear-history", "-H screen hyperlinks" => "screen hyperlinks"
  | "detach-client", "-E needs a shell process" => "detach shell command"
  | "detach-client", "-P terminal parent signal" => "detach terminal parent signal"
  | "display-message", "terminal status message" => "terminal status message"
  | "display-message", "-a process and terminal format enumeration" => "display-message format enumeration"
  | "display-message", "-I stdin to an empty pane" => "display-message -I pane input"
  | "display-message", "-v hash expansion trace" => "display-message format trace"
  | "display-message", "wall-clock format" => "display-message clock format"
  | "display-message", "unavailable format observations or evaluator limits" => "display format"
  | "if-shell", "unavailable shell outcome" | "run-shell", "unavailable shell outcome" =>
    "shell outcome unavailable or ambiguous"
  | "if-shell", "unavailable format expansion" | "run-shell", "unavailable format expansion" =>
    "format expansion unavailable"
  | "run-shell", "delay outside the supported decimal range" => "timer delay outside decimal range"
  | "run-shell", "delayed -C without a command" => "run-shell -C without command"
  | "join-pane", "unsupported size formats, layout result undefined in the model, or grouped renumber collision" => "move size format"
  | "kill-pane", "unavailable pane filter observations or grouped renumber collision" => "kill-pane filter format"
  | "kill-server", "server restart and pending client work" => "not yet modelled"
  | "kill-session", "unavailable session filter observations" => "format expansion"
  | "kill-window", "unavailable window filter observations" => "format expansion"
  | "last-window", "active target without a session" => "resolved target lacks required fields"
  | "link-window", "active target without a session" => "resolved target lacks required fields"
  | "list-buffers", "unavailable listing observations" => "buffer format expansion"
  | "list-clients", "unavailable listing observations" => "format expansion"
  | "list-commands", "unavailable format observations or evaluator limits" => "format expansion"
  | "list-keys", "missing notes tables" => "missing notes table"
  | "list-keys", "-1 terminal status" => "key listing status line"
  | "list-panes", "unavailable listing observations" => "list format"
  | "list-sessions", "unavailable listing observations, including wall-clock default" => "format expansion"
  | "list-windows", "unavailable listing observations" => "format expansion"
  | "load-buffer", "unsupported path formats" => "format expansion"
  | "load-buffer", "unavailable CLI stdin" => "buffer file read"
  | "load-buffer", "-w clipboard" => "client clipboard"
  | "lock-session", "terminal lock without session" => "terminal lock without session"
  | "move-pane", "-M" => "floating pane mouse"
  | "move-pane", "unsupported size formats, layout result undefined in the model, or grouped renumber collision" => "move size format"
  | "new-pane", "unavailable caller directory" => "caller directory unavailable"
  | "new-pane", "unsupported formats or layout result undefined in the model" => "floating geometry format"
  | "new-session", "terminal attachment" => "attach terminal"
  | "new-session", "destroy-unattached sweep on fresh attachment" => "destroy-unattached sweep on fresh attachment"
  | "new-session", "unavailable caller directory" => "caller directory unavailable"
  | "new-session", "unsupported formats" => "format expansion"
  | "new-window", "unavailable caller directory" => "caller directory unavailable"
  | "new-window", "unsupported formats" => "format expansion"
  | "next-window", "active target without a session" => "resolved target lacks required fields"
  | "paste-buffer", "unavailable screen for -p" => "bracketed paste screen mode"
  | "paste-buffer", "unavailable pane input" => "pane output affects alerts or hooks"
  | "previous-window", "active target without a session" => "resolved target lacks required fields"
  | "refresh-client", "terminal clients" => "terminal redraw"
  | "refresh-client", "terminal clipboard" => "terminal clipboard"
  | "rename-session", "unavailable format observations or evaluator limits" => "format expansion"
  | "rename-window", "unavailable format observations or evaluator limits" => "format expansion"
  | "resize-pane", "-M" => "resize-pane mouse or mode"
  | "respawn-pane", "unsupported directory format" |
    "respawn-window", "unsupported directory format" => "respawn directory format"
  | "respawn-window", "zoomed or floating layout with modal pane" => "respawn window layout"
  | "next-layout", "layout selection undefined in the model"
  | "previous-layout", "layout selection undefined in the model"
  | "select-layout", "layout selection undefined in the model" => "undefined layout selection"
  | "select-layout", "saved floating JSON on a tiled window" => "floating JSON layout"
  | "select-layout", "floating JSON with a target found only by the tiled resolver" => "not yet modelled"
  | "save-buffer", "unavailable file output" => "buffer file write"
  | "save-buffer", "unsupported path formats" => "format expansion"
  | "select-pane", "unavailable format observations or evaluator limits" => "pane title format"
  | "select-window", "active target without a session" => "resolved target lacks required fields"
  | "send-keys", "-K timed or terminal client input" => "client key mouse event"
  | "send-keys", "-M" => "mouse event"
  | "send-keys", "-R screen reset" => "pane input reset"
  | "send-keys", "-X in an interactive mode" => "mode command"
  | "send-keys", "repeat formats" => "repeat count format"
  | "send-keys", "four-byte key spellings" => "key"
  | _, "interactive pane input" => "pane input mode"
  | _, "pane key encoding or screen mode" => "pane key encoding or mode"
  | "send-keys", "oversized repeated writes" => "pane key write size"
  | _, "queued pane writes" => "pane output affects alerts or hooks"
  | "server-access", "unavailable format observations or evaluator limits" => "format expansion"
  | "set-buffer", "-w clipboard" => "client clipboard"
  | "set-buffer", "buffer index exhaustion" => "buffer store fault"
  | "set-environment", "-F needs unavailable observations or exceeds evaluator limits" => "format expansion"
  | "set-hook", "unavailable format observations, evaluator limits or command values changing parser environment" => "format expansion"
  | "set-hook", "terminal/screen/mode/process/focus hooks" => "option runtime effects"
  | "set-option", "unavailable format observations or evaluator limits" => "format expansion"
  | "set-window-option", "unavailable format observations or evaluator limits" => "format expansion"
  | "set-option", "option runtime effects" | "set-window-option", "option runtime effects" =>
    "option runtime effects"
  | _, "four-byte or locale-sensitive key spellings" => "option conversion or scope"
  | "show-buffer", "missing registered client" => "show-buffer needs a client"
  | "show-buffer", "attached non-control output" => "show-buffer client output mode"
  | "show-buffer", "unavailable character widths" => "buffer store fault"
  | "show-hooks", "hook fire wall-clock time" => "option row format expansion"
  | "show-hooks", "unavailable format observations or evaluator limits" => "option row format expansion"
  | "show-messages", "-J" => "server jobs"
  | "show-messages", "without -T" => "server message log or terminals"
  | "show-messages", "non-control terminals" => "server message log or terminals"
  | "show-prompt-history", "attached non-control output" => "prompt history terminal output"
  | "show-options", "unavailable format observations or evaluator limits" => "option row format expansion"
  | "show-window-options", "unavailable format observations or evaluator limits" => "option row format expansion"
  | "source-file", "locale-dependent character classes" => "source-file glob character class locale unavailable"
  | "source-file", "unavailable relative cwd or formats" => "source-file cwd unavailable"
  | "source-file", "hook behind a command-line job" => jobHoldFailure
  | "source-file", "relative source-file in a hook with no client" => hookSourceFailure
  | "split-window", "-I" => "split-window -I"
  | "split-window", "-W outside a command queue" => "split-window -W"
  | "split-window", "unavailable caller directory" => "caller directory unavailable"
  | "split-window", "unsupported formats or layout result undefined in the model" => "split size format"
  | "swap-window", "active target without a session" => "resolved target lacks required fields"
  | "suspend-client", "live client signal" => "client suspend signal"
  | "switch-client", "terminal clients" => "switch terminal client"
  | "unbind-key", "four-byte key spellings" => "key"
  | "wait-for", "unavailable event filter observations" => "wait-for event filter expansion"
  | "wait-for", "command-line commands behind a waiting hook" => hookHoldFailure
  | "wait-for", "command-line waiter name unavailable" => cliWaiterNameFailure
  | _, _ => "")

def DirectExclusion (name form : String) : Prop :=
  ∃ params full inv argv cmd,
    Reachable params full ∧
    prepare full argv = .ok cmd ∧
    Sessions.entryName cmd = bytes name ∧
    exclusionForm params full inv cmd name form = true ∧
    dispatch params full inv argv = .outside (exclusionReason name form)

def QueuedExclusion (name form : String) : Prop :=
  ∃ params inputs q client argv cmd,
    Reachable params (noteState q) ∧
    prepare (noteState q) argv = .ok cmd ∧
    Sessions.entryName cmd = bytes name ∧
    exclusionForm params (noteState q) { client } cmd name form (some (inputs, q)) = true ∧
    runArgv params inputs q client argv = .outside (exclusionReason name form)

def EventFilterExclusion (name form : String) : Prop :=
  ∃ params inputs q q' client argv cmd event,
    Reachable params (noteState q) ∧
    prepare (noteState q) argv = .ok cmd ∧
    Sessions.entryName cmd = bytes name ∧
    exclusionForm params (noteState q') { client } cmd name form (some (inputs, q')) (some event) = true ∧
    runArgv params inputs q client argv = .blocked q' ∧
    runExternalEvents params inputs q' [event] = .outside (exclusionReason name form)

def ExclusionWitness (name form : String) : Prop :=
  DirectExclusion name form ∨ QueuedExclusion name form ∨ EventFilterExclusion name form

def RejectionWitness (name form : String) (check : InvariantCheck) : Prop :=
  ∃ params full inv argv cmd,
    Reachable params full ∧
    prepare full argv = .ok cmd ∧
    Sessions.entryName cmd = bytes name ∧
    exclusionForm params full inv cmd name form = true ∧
    dispatch params full inv argv = .rejected check

namespace ExclusionFixtures

def exclRows : Array Options.Row := #[
    { name := bytes "buffer-limit", type := .number,
      server := true, session := false, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 1, maximum := 2147483647, choices := [],
      defaultStr := none, defaultNum := 50,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "extended-keys", type := .choice,
      server := true, session := false, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [bytes "off", bytes "on", bytes "always"],
      defaultStr := none, defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "base-index", type := .number,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 2147483647, choices := [],
      defaultStr := none, defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "default-shell", type := .string,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes "/bin/sh"), defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "default-size", type := .string,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes "80x24"), defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := some (bytes "[0-9]*x[0-9]*"), unit := none },
    { name := bytes "key-table", type := .string,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes "root"), defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "lock-command", type := .string,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes "lock -np"), defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "renumber-windows", type := .flag,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := none, defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "automatic-rename", type := .flag,
      server := false, session := false, window := true, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := none, defaultNum := 1,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "monitor-activity", type := .flag,
      server := false, session := false, window := true, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := none, defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "pane-border-lines", type := .choice,
      server := false, session := false, window := true, pane := true,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [bytes "single", bytes "double", bytes "heavy", bytes "simple", bytes "number", bytes "spaces", bytes "none"],
      defaultStr := none, defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "synchronize-panes", type := .flag,
      server := false, session := false, window := true, pane := true,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := none, defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "window-size", type := .choice,
      server := false, session := false, window := true, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [bytes "largest", bytes "smallest", bytes "manual", bytes "latest"],
      defaultStr := none, defaultNum := 3,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "after-rename-session", type := .command,
      server := false, session := true, window := false, pane := false,
      isArray := true, isHook := true, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := some [], defaultNum := 0,
      defaultArr := none, separator := some [],
      pattern := none, unit := none },
    { name := bytes "pane-focus-in", type := .command,
      server := false, session := false, window := true, pane := true,
      isArray := true, isHook := true, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := some [], defaultNum := 0,
      defaultArr := none, separator := some [],
      pattern := none, unit := none }
  ]

def exclParams : Params :=
  { catalog := { rows := exclRows ++ Options.catalog.rows.filter (fun row =>
                    row.name == bytes "destroy-unattached" || row.name == bytes "detach-on-destroy"),
                    renames := [] }
    keyDefaults := {}
    readBufferFile := fun _ => some (.ok (bytes "data"))
    writeBufferFile := fun _ => some (.ok ()) }

def badResizeRows : Array Options.Row := #[
    { name := bytes "default-shell", type := .string,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes "/bin/sh"), defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "default-size", type := .string,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes "80x24"), defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := some (bytes "[0-9]*x[0-9]*"), unit := none },
    { name := bytes "lock-command", type := .string,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes "lock -np"), defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
    { name := bytes "window-size", type := .choice,
      server := false, session := false, window := true, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [bytes "largest", bytes "smallest", bytes "manual", bytes "latest"],
      defaultStr := none, defaultNum := 4,
      defaultArr := none, separator := none,
      pattern := none, unit := none }
  ]

def badResizeParams : Params :=
  { exclParams with catalog := { rows := badResizeRows, renames := [] } }

def noBufIOParams : Params :=
  { exclParams with
    readBufferFile := fun _ => none
    writeBufferFile := fun _ => none }

def failForkParams : Params :=
  { exclParams with
    panePid := fun id => if id == 1 then 0 else id + 1 }

def stepWith (params : Params) (full : Full) (args : List String) : Full :=
  match dispatch params full {} (args.map bytes) with
  | .step result => result.full
  | .outside _ | .rejected _ => full

def stepBytesWith (params : Params) (full : Full) (argv : List Bytes) : Full :=
  match dispatch params full {} argv with
  | .step result => result.full
  | .outside _ | .rejected _ => full

def addClientWith (full : Full) (name : String) (session : Option Nat)
    (utf8 : Bool := true) (peer : Peer := {}) : Full :=
  ((addClient full (bytes name) session utf8 peer).map Prod.fst).getD full

theorem stepWith_reachable {params : Params} {full : Full}
    (reached : Reachable params full) (args : List String) :
    Reachable params (stepWith params full args) := by
  unfold stepWith
  split
  · next result ran => exact Reachable.step reached rfl ran
  all_goals exact reached

theorem stepBytesWith_reachable {params : Params} {full : Full}
    (reached : Reachable params full) (argv : List Bytes) :
    Reachable params (stepBytesWith params full argv) := by
  unfold stepBytesWith
  split
  · next result ran => exact Reachable.step reached rfl ran
  all_goals exact reached

theorem addClientWith_reachable {params : Params} {full : Full}
    (reached : Reachable params full) (name : String) (session : Option Nat)
    (utf8 : Bool := true) (peer : Peer := {}) :
    Reachable params (addClientWith full name session utf8 peer) := by
  unfold addClientWith
  cases ran : addClient full (bytes name) session utf8 peer with
  | none => exact reached
  | some pair => exact Reachable.client reached ran

def qStep (params : Params) (inputs : QueueInputs) (q : QueueState) (client : Option Nat)
    (args : List String) : QueueState :=
  match runArgv params inputs q client (args.map bytes) with
  | .done next | .blocked next => next
  | .outside _ | .rejected _ | .exhausted => q

def qAddClient (q : QueueState) (name : String) (session : Option Nat)
    (utf8 : Bool := true) (peer : Peer := {}) : QueueState :=
  match addClient (noteState q) (bytes name) session utf8 peer with
  | some (next, _) => { q with state := next.state, keys := next.keys }
  | none => q

theorem qStep_reachable {params : Params} {inputs : QueueInputs} {q : QueueState}
    {client : Option Nat} {args : List String}
    (reached : Reachable params (noteState q))
    (valid : client.all (fun i => q.state.clients[i]?.isSome) = true) :
    Reachable params (noteState (qStep params inputs q client args)) := by
  unfold qStep
  cases ran : runArgv params inputs q client (args.map bytes) with
  | done next => exact Reachable.argv reached valid (Or.inl ran)
  | blocked next => exact Reachable.argv reached valid (Or.inr ran)
  | outside _ | rejected _ => exact reached
  | exhausted => exact reached

theorem qAddClient_reachable {params : Params} {q : QueueState}
    (reached : Reachable params (noteState q))
    (name : String) (session : Option Nat) (utf8 : Bool := true) (peer : Peer := {}) :
    Reachable params (noteState (qAddClient q name session utf8 peer)) := by
  unfold qAddClient
  cases ran : addClient (noteState q) (bytes name) session utf8 peer with
  | none => exact reached
  | some pair => exact Reachable.queueClient reached ran

def exclEmpty : Full := initial exclParams

def exclSingle : Full := stepWith exclParams exclEmpty ["new-session", "-d", "-s", "main", "-n", "first"]

def exclSplit : Full := stepWith exclParams exclSingle ["split-window", "-h", "-E"]

def exclPair : Full := stepWith exclParams exclSingle ["new-window", "-n", "second"]

def exclSpread : Full := stepWith exclParams exclSplit ["new-window", "-n", "second"]

def exclSessions : Full := stepWith exclParams exclPair ["new-session", "-d", "-s", "other"]

def exclTwoSingle : Full := stepWith exclParams exclSingle ["new-session", "-d", "-s", "other"]

def exclClients : Full := addClientWith exclSessions "client-40001" (some 0)

def exclClientOnOther : Full := addClientWith exclTwoSingle "client-40001" (some 1)

def exclTermClient : Full := addClientWith exclSessions "term-1" (some 0) true { control := false }

def exclTermLockSess : Full := addClientWith exclClients "term-none" none true { control := false }

def exclBuffered : Full := stepWith exclParams exclSingle ["set-buffer", "-b", "sample", "data"]

def exclWideBuffered : Full :=
  stepBytesWith exclParams exclSingle [bytes "set-buffer", bytes "-b", bytes "wide", [0xe2, 0x80, 0x94]]

def exclBufferedTerm : Full := addClientWith exclBuffered "term-1" (some 0) true { control := false }

def exclWideNonUtf8 : Full := addClientWith exclWideBuffered "ctrl-ascii" (some 0) false { control := true }

def exclBoundKeyTerm : Full :=
  let bound := stepWith exclParams exclSingle ["bind-key", "-T", "root", "x", "display-message", "-p", "yes"]
  addClientWith bound "term-1" (some 0) true { control := false }

def exclHooked : Full := stepWith exclParams exclEmpty ["set-hook", "-g", "after-rename-session", "display-message -p hi"]

def exclModeParams : Params := { exclParams with paneHasMode := fun _ => true }

def exclModePane : Full :=
  stepWith exclModeParams (initial exclModeParams) ["new-session", "-d", "-s", "main", "-n", "first"]

def exclExtKeys : Full := stepWith exclParams exclSingle ["set-option", "-s", "extended-keys", "on"]

def exclBadTileBase : Full :=
  let b0 := stepWith exclParams exclEmpty ["new-session", "-d", "-s", "main", "-x", "20", "-y", "5"]
  let b1 := stepWith exclParams b0 ["split-window", "-fvd", "-l", "1", "-E"]
  let b2 := stepWith exclParams b1 ["split-window", "-hd", "-t", "%0", "-E"]
  let b3 := stepWith exclParams b2 ["split-window", "-vd", "-t", "%0", "-E"]
  let b4 := stepWith exclParams b3 ["split-window", "-fhd", "-t", "%0", "-E"]
  stepWith exclParams b4 ["new-window", "-n", "second"]

def exclBadTileTree : Floating.Tree :=
  .node .lr ⟨0, 0, 20, 5⟩
    [.node .tb ⟨0, 0, 10, 5⟩
       [.node .lr ⟨0, 0, 10, 2⟩
          [.node .tb ⟨0, 0, 5, 2⟩
             [.pane 0 ⟨0, 0, 5, 1⟩ false,
              .pane 6 ⟨4, 2, 10, 1⟩ true,
              .pane 3 ⟨0, 2, 5, 0⟩ false],
           .pane 2 ⟨6, 0, 4, 2⟩ false],
        .pane 1 ⟨0, 3, 10, 2⟩ false],
     .pane 4 ⟨11, 0, 9, 5⟩ false]

def exclBadTileCmd : Parse.Cmd :=
  (prepare exclBadTileBase (["new-pane", "-t", "@0", "-E"].map bytes)).toOption.getD default

def exclBadTileStep : Step :=
  let g := givenForCommand exclParams exclBadTileBase {} exclBadTileCmd
  let given := Panes.floatingTargetGiven g exclBadTileBase.state exclBadTileCmd
  let t : Find.FindState := (Panes.zoomTarget given exclBadTileBase.state {} exclBadTileCmd 't' .pane).map Prod.fst |>.getD {}
  let w : Window := (windowById exclBadTileBase.state 0).getD default
  let l := Panes.floatLayoutOf given exclBadTileBase.state w
  Panes.finishFloating exclBadTileBase.state "new-pane"
    (Panes.spawnMixed given exclBadTileBase.state {} exclBadTileCmd t w 0 false l exclBadTileTree (4, 2))

def exclBadTileFloat : Full :=
  match validate (settle exclParams exclBadTileBase {} exclBadTileCmd (runJson exclBadTileBase exclBadTileStep)) with
  | .step r => r.full
  | .outside _ | .rejected _ => exclBadTileBase

def exclBadSavedZoom : Full :=
  stepWith exclParams exclBadTileFloat ["resize-pane", "-Z", "-t", "@0"]

def exclAliased : Full :=
  let s1 := stepWith exclParams exclSingle ["link-window", "-s", "main:0", "-t", "main:2"]
  let s2 := stepWith exclParams s1 ["new-window", "-t", "main:5"]
  let s3 := stepWith exclParams s2 ["select-window", "-t", "main:2"]
  stepWith exclParams s3 ["select-window", "-t", "main:5"]

def exclBadResize : Full :=
  let s1 := stepWith badResizeParams (initial badResizeParams) ["new-session", "-d", "-s", "main"]
  let s2 := stepWith badResizeParams s1 ["new-session", "-d", "-s", "other"]
  addClientWith s2 "client-40001" (some 0)

def exclNoBufIO : Full := stepWith noBufIOParams (initial noBufIOParams) ["set-buffer", "-b", "sample", "data"]

def exclFailFork : Full := stepWith failForkParams (initial failForkParams) ["new-session", "-d", "-s", "main"]

def baseQInputs : QueueInputs :=
  { build := Queue.Cases.fixtureBuilder }

def emptyCwdQInputs : QueueInputs :=
  { build := Queue.Cases.fixtureBuilder
    callers := [(none, { directory := some [] })] }

def reqDirQInputs : QueueInputs :=
  { build := Queue.Cases.fixtureBuilder
    requireCallerDirectory := true }

def globNonAsciiQInputs : QueueInputs :=
  { build := Queue.Cases.fixtureBuilder
    files := [([47, 0xc3, 0xa9], bytes "")] }

def qEmpty : QueueState := queued exclEmpty

def qSingle : QueueState :=
  qStep exclParams baseQInputs qEmpty none ["new-session", "-d", "-s", "main", "-n", "first"]

def qEmptyCwd : QueueState :=
  qStep exclParams emptyCwdQInputs qEmpty none ["new-session", "-d", "-s", "main"]

def qClientOnlyMain : QueueState :=
  qAddClient qSingle "client-40001" (some 0)

def qPending : QueueState :=
  qStep exclParams baseQInputs qClientOnlyMain (some 0) ["wait-for", "ready"]

def qMonitor : QueueState :=
  let s1 := qStep exclParams baseQInputs qSingle none ["set-buffer", "-b", "sample", "data"]
  qStep exclParams baseQInputs s1 none ["set-window-option", "monitor-activity", "on"]

theorem exclEmpty_reach : Reachable exclParams exclEmpty := .initial
theorem exclSingle_reach : Reachable exclParams exclSingle := stepWith_reachable exclEmpty_reach _
theorem exclSplit_reach : Reachable exclParams exclSplit := stepWith_reachable exclSingle_reach _
theorem exclPair_reach : Reachable exclParams exclPair := stepWith_reachable exclSingle_reach _
theorem exclSpread_reach : Reachable exclParams exclSpread := stepWith_reachable exclSplit_reach _
theorem exclSessions_reach : Reachable exclParams exclSessions := stepWith_reachable exclPair_reach _
theorem exclTwoSingle_reach : Reachable exclParams exclTwoSingle := stepWith_reachable exclSingle_reach _
theorem exclClients_reach : Reachable exclParams exclClients := addClientWith_reachable exclSessions_reach _ _
theorem exclClientOnOther_reach : Reachable exclParams exclClientOnOther := addClientWith_reachable exclTwoSingle_reach _ _
theorem exclTermClient_reach : Reachable exclParams exclTermClient := addClientWith_reachable exclSessions_reach _ _ _ _
theorem exclTermLockSess_reach : Reachable exclParams exclTermLockSess := addClientWith_reachable exclClients_reach _ _ _ _
theorem exclBuffered_reach : Reachable exclParams exclBuffered := stepWith_reachable exclSingle_reach _
theorem exclWideBuffered_reach : Reachable exclParams exclWideBuffered := stepBytesWith_reachable exclSingle_reach _
theorem exclBufferedTerm_reach : Reachable exclParams exclBufferedTerm := addClientWith_reachable exclBuffered_reach _ _ _ _
theorem exclWideNonUtf8_reach : Reachable exclParams exclWideNonUtf8 := addClientWith_reachable exclWideBuffered_reach _ _ _ _
theorem exclBoundKeyTerm_reach : Reachable exclParams exclBoundKeyTerm :=
  addClientWith_reachable (stepWith_reachable exclSingle_reach _) _ _ _ _
theorem exclHooked_reach : Reachable exclParams exclHooked := stepWith_reachable exclEmpty_reach _
theorem exclModePane_reach : Reachable exclModeParams exclModePane := stepWith_reachable .initial _
theorem exclExtKeys_reach : Reachable exclParams exclExtKeys := stepWith_reachable exclSingle_reach _

theorem exclBadTileBase_reach : Reachable exclParams exclBadTileBase :=
  stepWith_reachable
    (stepWith_reachable
      (stepWith_reachable
        (stepWith_reachable
          (stepWith_reachable
            (stepWith_reachable exclEmpty_reach _) _) _) _) _) _

def cellEq : Cell → Cell → Bool
  | .pane i1 x1 y1, .pane i2 x2 y2 => i1 == i2 && x1 == x2 && y1 == y2
  | .node d1 x1 y1 cs1, .node d2 x2 y2 cs2 =>
    d1 == d2 && x1 == x2 && y1 == y2 && cellListEq cs1 cs2
  | _, _ => false
where
  cellListEq : List Cell → List Cell → Bool
    | [], [] => true
    | c1 :: r1, c2 :: r2 => cellEq c1 c2 && cellListEq r1 r2
    | _, _ => false

theorem cellEq_eq : ∀ a b : Cell, cellEq a b = true → a = b := by
  intro a
  refine Cell.induct (P := fun a => ∀ b, cellEq a b = true → a = b) ?_ ?_ a
  · intro i1 x1 y1 b h
    cases b with
    | pane i2 x2 y2 =>
      simp only [cellEq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      rfl
    | node _ _ _ _ => cases h
  · intro d1 x1 y1 cs1 ih b h
    cases b with
    | pane _ _ _ => cases h
    | node d2 x2 y2 cs2 =>
      simp only [cellEq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hList⟩
      have hCs : cs1 = cs2 := by
        induction cs1 generalizing cs2 with
        | nil =>
          cases cs2 with
          | nil => rfl
          | cons _ _ => cases hList
        | cons c1 r1 ihr =>
          cases cs2 with
          | nil => cases hList
          | cons c2 r2 =>
            simp only [cellEq.cellListEq, Bool.and_eq_true] at hList
            have hHead := ih c1 (List.mem_cons_self ..) c2 hList.1
            have hTail := ihr (fun c hc => ih c (List.mem_cons_of_mem _ hc)) r2 hList.2
            rw [hHead, hTail]
      rw [hCs]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem exclBadTileInsert_eq :
    let g := givenForCommand exclParams exclBadTileBase {} exclBadTileCmd
    let given := Panes.floatingTargetGiven g exclBadTileBase.state exclBadTileCmd
    let w : Window := (windowById exclBadTileBase.state 0).getD default
    let l := Panes.floatLayoutOf given exclBadTileBase.state w
    l.root.insertAfter 0 (.pane exclBadTileBase.state.nextPane ⟨4, 2, 10, 1⟩ true) = some exclBadTileTree := by
  dsimp only
  unfold Floating.Tree.insertAfter
  have hCell : ((windowById exclBadTileBase.state 0).getD default).layout.root =
      .node .lr 20 5
        [.node .tb 10 5
           [.node .lr 10 2
              [.node .tb 5 2 [.pane 0 5 1, .pane 3 5 0], .pane 2 4 2],
            .pane 1 10 2],
         .pane 4 9 5] :=
    cellEq_eq _ _ (by decide +kernel)
  have hFloatNone : ((windowById exclBadTileBase.state 0).getD default).floating = none := by decide +kernel
  have hNext : exclBadTileBase.state.nextPane = 6 := by decide +kernel
  have hRoot : (Panes.floatLayoutOf
      (Panes.floatingTargetGiven (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
        exclBadTileBase.state exclBadTileCmd)
      exclBadTileBase.state ((windowById exclBadTileBase.state 0).getD default)).root =
      .node .lr ⟨0, 0, 20, 5⟩
        [.node .tb ⟨0, 0, 10, 5⟩
           [.node .lr ⟨0, 0, 10, 2⟩
              [.node .tb ⟨0, 0, 5, 2⟩
                 [.pane 0 ⟨0, 0, 5, 1⟩ false,
                  .pane 3 ⟨0, 2, 5, 0⟩ false],
               .pane 2 ⟨6, 0, 4, 2⟩ false],
            .pane 1 ⟨0, 3, 10, 2⟩ false],
         .pane 4 ⟨11, 0, 9, 5⟩ false] := by
    unfold Panes.floatLayoutOf
    rw [hFloatNone, hCell]
    rfl
  rw [hRoot, hNext]
  dsimp only
  simp only [Floating.Tree.insertAfterChild, beq_self_eq_true, ite_true, Option.map_some]
  rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem exclBadTileFloatCreate_eq :
    let g := givenForCommand exclParams exclBadTileBase {} exclBadTileCmd
    let given := Panes.floatingTargetGiven g exclBadTileBase.state exclBadTileCmd
    let t : Find.FindState := (Panes.zoomTarget given exclBadTileBase.state {} exclBadTileCmd 't' .pane).map Prod.fst |>.getD {}
    let w : Window := (windowById exclBadTileBase.state 0).getD default
    let l := Panes.floatLayoutOf given exclBadTileBase.state w
    Panes.floatCreate given exclBadTileBase.state {} exclBadTileCmd t w 0 false =
      Panes.spawnMixed given exclBadTileBase.state {} exclBadTileCmd t w 0 false l exclBadTileTree (4, 2) := by
  dsimp only
  unfold Panes.floatCreate
  have hCheck :
      Panes.has exclBadTileCmd 'O' = false ∧
      Panes.has exclBadTileCmd 'M' = false ∧
      Panes.has exclBadTileCmd 'I' = false ∧
      Panes.has exclBadTileCmd 'W' = false ∧
      Panes.flag exclBadTileCmd 'c' = none ∧
      Panes.has exclBadTileCmd 'E' = true ∧
      Panes.positionals exclBadTileCmd = [] ∧
      Panes.flag exclBadTileCmd 'B' = none ∧
      ((windowById exclBadTileBase.state 0).getD default).zoom.isSome = false ∧
      ((windowById exclBadTileBase.state 0).getD default).floating = none ∧
      (let g := givenForCommand exclParams exclBadTileBase {} exclBadTileCmd
       let given := Panes.floatingTargetGiven g exclBadTileBase.state exclBadTileCmd
       let t := (Panes.zoomTarget given exclBadTileBase.state {} exclBadTileCmd 't' .pane).map Prod.fst |>.getD {}
       let w := (windowById exclBadTileBase.state 0).getD default
       let l := Panes.floatLayoutOf given exclBadTileBase.state w
       let pad : Int := if Panes.number given exclBadTileBase.state (.window w.id) "pane-border-lines" == 6 then 0 else 1
       Panes.newFloatRect given exclBadTileBase.state {} t exclBadTileCmd l (Panes.floatCascadeStart w l) pad =
         some (.ok ⟨4, 2, 10, 1⟩, (4, 2))) := by decide +kernel
  obtain ⟨hO, hM, hI, hW, hC, hE, hPos, hB, hZ, hFl, hRect⟩ := hCheck
  have hSpawn (given : Given) (t : Find.FindState) :
      (Panes.splitSpawnRequest given exclBadTileBase.state {} exclBadTileCmd t).isNone = false := by
    simp [Panes.splitSpawnRequest, Sessions.expandDirectory, hC, bind, pure, Except.pure, Except.toOption]
  have hUnz : (Panes.mixedUnzoom ((windowById exclBadTileBase.state 0).getD default)
      (Panes.floatLayoutOf
        (Panes.floatingTargetGiven (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
          exclBadTileBase.state exclBadTileCmd)
        exclBadTileBase.state ((windowById exclBadTileBase.state 0).getD default))).floating.getD
      (Panes.floatLayoutOf
        (Panes.floatingTargetGiven (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
          exclBadTileBase.state exclBadTileCmd)
        exclBadTileBase.state ((windowById exclBadTileBase.state 0).getD default)) =
      Panes.floatLayoutOf
        (Panes.floatingTargetGiven (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
          exclBadTileBase.state exclBadTileCmd)
        exclBadTileBase.state ((windowById exclBadTileBase.state 0).getD default) := by
    simp only [Panes.mixedUnzoom, hZ, Bool.not_false, ite_true, hFl, Option.getD_none]
  simp only [Id.run, Pure.pure, hUnz, hO, hM, hI, hW, hC, hE, hPos, hB, hRect, hSpawn,
    Bool.false_and, Bool.and_false, Bool.or_false, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, List.isEmpty_nil, Option.any_none, exclBadTileInsert_eq]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem exclBadTileBase_dispatch :
    dispatch exclParams exclBadTileBase {} (["new-pane", "-t", "@0", "-E"].map bytes) =
      validate (settle exclParams exclBadTileBase {} exclBadTileCmd (runJson exclBadTileBase exclBadTileStep)) := by
  have hPrep : prepare exclBadTileBase (["new-pane", "-t", "@0", "-E"].map bytes) = .ok exclBadTileCmd := by
    have hIsOk : (prepare exclBadTileBase (["new-pane", "-t", "@0", "-E"].map bytes)).isOk = true := by decide +kernel
    cases h : prepare exclBadTileBase (["new-pane", "-t", "@0", "-E"].map bytes) with
    | error _ => rw [h] at hIsOk; cases hIsOk
    | ok c =>
      unfold exclBadTileCmd
      rw [h]
      rfl
  have hConst :
      isReadOnly exclBadTileCmd = false ∧
      coverageFor (Sessions.entryName exclBadTileCmd) =
        some (.partly ["unavailable caller directory", "unsupported formats or layout result undefined in the model"]) ∧
      isOptions (Sessions.entryName exclBadTileCmd) = false ∧
      isEnvironment (Sessions.entryName exclBadTileCmd) = false ∧
      isBuffer (Sessions.entryName exclBadTileCmd) = false ∧
      isClientCommand (Sessions.entryName exclBadTileCmd) = false ∧
      isKeys (Sessions.entryName exclBadTileCmd) = false ∧
      isFamilyReadOnly exclBadTileCmd = false ∧
      familyRestriction {} exclBadTileCmd = none ∧
      (Sessions.entryName exclBadTileCmd == bytes "new-pane") = true ∧
      floatingUnsafeReason (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
        exclBadTileBase.state {} exclBadTileCmd = none ∧
      Panes.textOf (Panes.entryName exclBadTileCmd) = "new-pane" ∧
      Panes.has exclBadTileCmd 'L' = false := by decide +kernel
  obtain ⟨_, hCov, hOpt, hEnv, hBuf, hCli, hKey, hFamRO, hFamRes, hNP, hUnsafe, hTxt, hNoL⟩ := hConst
  have hResTw :
      let g := givenForCommand exclParams exclBadTileBase {} exclBadTileCmd
      let given := Panes.floatingTargetGiven g exclBadTileBase.state exclBadTileCmd
      let t := (Panes.zoomTarget given exclBadTileBase.state {} exclBadTileCmd 't' .pane).map Prod.fst |>.getD {}
      let w := (windowById exclBadTileBase.state 0).getD default
      resolveTarget given exclBadTileBase.state {} (Panes.flag exclBadTileCmd 't') .pane {} = .found t ∧
      Panes.targetWindow exclBadTileBase.state t = some w ∧
      t.pane = some 0 := by
    have hS : (Panes.zoomTarget (Panes.floatingTargetGiven (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
        exclBadTileBase.state exclBadTileCmd) exclBadTileBase.state {} exclBadTileCmd 't' .pane).isSome = true := by
      decide +kernel
    have hId : ((Panes.zoomTarget (Panes.floatingTargetGiven (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
        exclBadTileBase.state exclBadTileCmd) exclBadTileBase.state {} exclBadTileCmd 't' .pane).map (fun p => p.2.id)) = some 0 := by
      decide +kernel
    have hPane : ((Panes.zoomTarget (Panes.floatingTargetGiven (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
        exclBadTileBase.state exclBadTileCmd) exclBadTileBase.state {} exclBadTileCmd 't' .pane).map Prod.fst |>.getD {}).pane = some 0 := by
      decide +kernel
    have hW0 : windowById exclBadTileBase.state 0 = some ((windowById exclBadTileBase.state 0).getD default) := by
      have h : (windowById exclBadTileBase.state 0).isSome = true := by decide +kernel
      cases hw : windowById exclBadTileBase.state 0 with
      | none => rw [hw] at h; cases h
      | some _ => rfl
    cases hz : Panes.zoomTarget (Panes.floatingTargetGiven (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
        exclBadTileBase.state exclBadTileCmd) exclBadTileBase.state {} exclBadTileCmd 't' .pane with
    | none => rw [hz] at hS; cases hS
    | some p =>
      rcases p with ⟨t0, w0⟩
      simp only [hz, Option.map_some, Option.some.injEq] at hId
      have hT0 : ((Panes.zoomTarget (Panes.floatingTargetGiven (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
          exclBadTileBase.state exclBadTileCmd) exclBadTileBase.state {} exclBadTileCmd 't' .pane).map Prod.fst |>.getD {}) = t0 := by
        rw [hz]; rfl
      have hUnf := hz
      unfold Panes.zoomTarget at hUnf
      cases hRes : resolveTarget (Panes.floatingTargetGiven (givenForCommand exclParams exclBadTileBase {} exclBadTileCmd)
          exclBadTileBase.state exclBadTileCmd) exclBadTileBase.state {} (Panes.flag exclBadTileCmd 't') .pane {} with
      | failed _ _ _ => rw [hRes] at hUnf; cases hUnf
      | fatal => rw [hRes] at hUnf; cases hUnf
      | found t1 =>
        rw [hRes] at hUnf
        dsimp only at hUnf
        cases hTw : Panes.targetWindow exclBadTileBase.state t1 with
        | none => rw [hTw] at hUnf; cases hUnf
        | some w1 =>
          rw [hTw] at hUnf
          simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hUnf
          rcases hUnf with ⟨rfl, rfl⟩
          have hEqW : windowById exclBadTileBase.state w1.id = some w1 := Panes.targetWindow_lookup hTw
          rw [hId, hW0] at hEqW
          injection hEqW with hW
          refine ⟨by rw [hT0]; exact hRes, by rw [hT0, hW]; exact hTw, hPane⟩
  obtain ⟨hRes, hTw, hPane⟩ := hResTw
  have hWindow : windowDispositionCommand (Sessions.entryName exclBadTileCmd) = false := by
    decide +kernel
  have hDisposition : windowDispositionStep exclParams exclBadTileBase {} exclBadTileCmd = none := by
    simp [windowDispositionStep, windowDispositionTarget, hWindow]
  have hNotNew : (Sessions.entryName exclBadTileCmd == bytes "new-session") = false := by
    decide +kernel
  have hNotMaintenance : Maintenance.handled (Sessions.entryName exclBadTileCmd) = false := by
    decide +kernel
  have hNotDisplay : (Sessions.entryName exclBadTileCmd == bytes "display-message") = false := by
    decide +kernel
  have hSettles : settles exclBadTileCmd = true := by decide +kernel
  unfold dispatch dispatchCandidate execute executeCommand checkedPaneStep floatingStep
    Panes.runFloatingUnchecked Panes.floatTransition Panes.withWindow Panes.withTarget exclBadTileStep
  dsimp only
  rw [hPrep]
  dsimp only
  simp only [routesToClients, hSettles, hCov, hNotMaintenance, hNotDisplay, hOpt, hEnv, hBuf, hCli, hKey, hDisposition, hFamRO, hFamRes, hNP, hUnsafe, hTxt,
    hNoL, hNotNew, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
    Bool.or_false, Bool.true_or, beq_self_eq_true,
    Option.isSome_none, Option.map_some, Option.orElse, Bind.bind, Option.bind, Pure.pure]
  rw [hRes]
  dsimp only
  rw [hTw]
  dsimp only
  rw [hPane]
  dsimp only
  rw [exclBadTileFloatCreate_eq]

theorem exclBadTileFloat_reach : Reachable exclParams exclBadTileFloat := by
  unfold exclBadTileFloat
  cases hOut : validate (settle exclParams exclBadTileBase {} exclBadTileCmd (runJson exclBadTileBase exclBadTileStep)) with
  | outside _ | rejected _ => exact exclBadTileBase_reach
  | step r =>
    exact Reachable.step exclBadTileBase_reach rfl (exclBadTileBase_dispatch.trans hOut)

theorem exclBadSavedZoom_reach : Reachable exclParams exclBadSavedZoom :=
  stepWith_reachable exclBadTileFloat_reach _

theorem exclAliased_reach : Reachable exclParams exclAliased :=
  stepWith_reachable (stepWith_reachable (stepWith_reachable (stepWith_reachable exclSingle_reach _) _) _) _

theorem exclBadResize_reach : Reachable badResizeParams exclBadResize :=
  addClientWith_reachable (stepWith_reachable (stepWith_reachable .initial _) _) _ _

theorem exclNoBufIO_reach : Reachable noBufIOParams exclNoBufIO :=
  stepWith_reachable .initial _

theorem exclFailFork_reach : Reachable failForkParams exclFailFork :=
  stepWith_reachable .initial _

theorem qEmpty_reach : Reachable exclParams (noteState qEmpty) := Reachable.boot

theorem qSingle_reach : Reachable exclParams (noteState qSingle) :=
  qStep_reachable qEmpty_reach rfl

theorem qEmptyCwd_reach : Reachable exclParams (noteState qEmptyCwd) :=
  qStep_reachable qEmpty_reach rfl

theorem qClientOnlyMain_reach : Reachable exclParams (noteState qClientOnlyMain) :=
  qAddClient_reachable qSingle_reach _ _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem qPending_reach : Reachable exclParams (noteState qPending) :=
  qStep_reachable qClientOnlyMain_reach (by decide +kernel)

theorem qMonitor_reach : Reachable exclParams (noteState qMonitor) :=
  qStep_reachable (qStep_reachable qSingle_reach rfl) rfl

def checkDirect (params : Params) (full : Full) (inv : Invocation) (argv : List Bytes)
    (name form : String) : Bool :=
  (match prepare full argv with
  | .ok cmd => Sessions.entryName cmd == bytes name && exclusionForm params full inv cmd name form
  | .error _ => false) &&
  (match dispatch params full inv argv with
  | .outside actual => actual == exclusionReason name form
  | .rejected _ | .step _ => false)

theorem direct_of_check {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    {name form : String}
    (reached : Reachable params full)
    (checked : checkDirect params full inv argv name form = true) :
    ExclusionWitness name form := by
  unfold checkDirect at checked
  rw [Bool.and_eq_true] at checked
  obtain ⟨hPrep, hOut⟩ := checked
  cases hp : prepare full argv with
  | error _ => rw [hp] at hPrep; cases hPrep
  | ok cmd =>
    rw [hp] at hPrep
    rw [Bool.and_eq_true] at hPrep
    obtain ⟨hName, hForm⟩ := hPrep
    cases hd : dispatch params full inv argv with
    | step _ | rejected _ => rw [hd] at hOut; cases hOut
    | outside actual =>
      rw [hd] at hOut
      have hReason : actual = exclusionReason name form := beq_iff_eq.mp hOut
      exact Or.inl ⟨params, full, inv, argv, cmd, reached, hp, beq_iff_eq.mp hName, hForm, hReason ▸ hd⟩

def checkRejection (params : Params) (full : Full) (inv : Invocation) (argv : List Bytes)
    (name form : String) (check : InvariantCheck) : Bool :=
  (match prepare full argv with
  | .ok cmd => Sessions.entryName cmd == bytes name && exclusionForm params full inv cmd name form
  | .error _ => false) &&
  (match dispatch params full inv argv with
  | .rejected actual => actual == check
  | .outside _ | .step _ => false)

theorem rejection_of_check {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    {name form : String} {check : InvariantCheck}
    (reached : Reachable params full) (checked : checkRejection params full inv argv name form check = true) :
    RejectionWitness name form check := by
  unfold checkRejection at checked
  rw [Bool.and_eq_true] at checked
  obtain ⟨hPrep, hOut⟩ := checked
  cases hp : prepare full argv with
  | error _ => rw [hp] at hPrep; cases hPrep
  | ok cmd =>
    rw [hp] at hPrep
    rw [Bool.and_eq_true] at hPrep
    obtain ⟨hName, hForm⟩ := hPrep
    cases hd : dispatch params full inv argv with
    | step _ | outside _ => rw [hd] at hOut; cases hOut
    | rejected actual =>
      rw [hd] at hOut
      have exactCheck : actual = check := beq_iff_eq.mp hOut
      exact ⟨params, full, inv, argv, cmd, reached, hp, beq_iff_eq.mp hName, hForm, exactCheck ▸ hd⟩

def retirementParams : Params :=
  let closed : Options.Row :=
    { name := bytes "client-closed", type := .string, server := false, session := true,
      window := false, pane := false, isArray := false, isHook := true, isStyle := false,
      isColour := false, minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes "display-message -p retired"), defaultNum := 0,
      defaultArr := none, separator := some [], pattern := none, unit := none }
  { exclParams with catalog := { exclParams.catalog with rows := exclParams.catalog.rows.push closed } }

def qRetiringPair : QueueState :=
  let start := queued (initial retirementParams)
  let main := qStep retirementParams baseQInputs start none ["new-session", "-d", "-s", "main"]
  let other := qStep retirementParams baseQInputs main none ["new-session", "-d", "-s", "other"]
  let first := qAddClient other "client-40001" (some 0)
  qAddClient first "client-40002" (some 0)

theorem qRetiringPair_reach : Reachable retirementParams (noteState qRetiringPair) :=
  qAddClient_reachable (qAddClient_reachable
    (qStep_reachable (qStep_reachable Reachable.boot rfl) rfl) _ _) _ _

def checkQueued (params : Params) (inputs : QueueInputs) (q : QueueState) (client : Option Nat)
    (argv : List Bytes) (name form : String) : Bool :=
  (match prepare (noteState q) argv with
  | .ok cmd => Sessions.entryName cmd == bytes name &&
      exclusionForm params (noteState q) { client } cmd name form (some (inputs, q))
  | .error _ => false) &&
  (match runArgv params inputs q client argv with
  | .outside actual => actual == exclusionReason name form
  | _ => false)

theorem queued_of_check {params : Params} {inputs : QueueInputs} {q : QueueState}
    {client : Option Nat} {argv : List Bytes} {name form : String}
    (reached : Reachable params (noteState q))
    (checked : checkQueued params inputs q client argv name form = true) :
    ExclusionWitness name form := by
  unfold checkQueued at checked
  rw [Bool.and_eq_true] at checked
  obtain ⟨hPrep, hOut⟩ := checked
  cases hp : prepare (noteState q) argv with
  | error _ => rw [hp] at hPrep; cases hPrep
  | ok cmd =>
    rw [hp] at hPrep
    rw [Bool.and_eq_true] at hPrep
    obtain ⟨hName, hForm⟩ := hPrep
    cases hr : runArgv params inputs q client argv with
    | outside actual =>
      rw [hr] at hOut
      have hReason : actual = exclusionReason name form := beq_iff_eq.mp hOut
      exact Or.inr (Or.inl ⟨params, inputs, q, client, argv, cmd, reached, hp, beq_iff_eq.mp hName, hForm, hReason ▸ hr⟩)
    | done _ | blocked _ | rejected _ | exhausted => rw [hr] at hOut; cases hOut

def checkEventFilter (params : Params) (inputs : QueueInputs) (q : QueueState) (client : Option Nat)
    (argv : List Bytes) (event : Hooks.Payload) (name form : String) : Bool :=
  match prepare (noteState q) argv, runArgv params inputs q client argv with
  | .ok cmd, .blocked q' =>
    Sessions.entryName cmd == bytes name &&
      exclusionForm params (noteState q') { client } cmd name form (some (inputs, q')) (some event) &&
      (match runExternalEvents params inputs q' [event] with
      | .outside actual => actual == exclusionReason name form
      | _ => false)
  | _, _ => false

theorem eventFilter_of_check {params : Params} {inputs : QueueInputs} {q : QueueState}
    {client : Option Nat} {argv : List Bytes} {event : Hooks.Payload} {name form : String}
    (reached : Reachable params (noteState q))
    (checked : checkEventFilter params inputs q client argv event name form = true) :
    ExclusionWitness name form := by
  unfold checkEventFilter at checked
  cases hp : prepare (noteState q) argv with
  | error _ => rw [hp] at checked; cases checked
  | ok cmd =>
    cases hr : runArgv params inputs q client argv with
    | blocked q' =>
      rw [hp, hr] at checked
      simp only [Bool.and_eq_true] at checked
      obtain ⟨⟨hName, hForm⟩, hOut⟩ := checked
      cases he : runExternalEvents params inputs q' [event] with
      | outside actual =>
        rw [he] at hOut
        have hReason : actual = exclusionReason name form := beq_iff_eq.mp hOut
        exact Or.inr (Or.inr ⟨params, inputs, q, q', client, argv, cmd, event, reached, hp,
          beq_iff_eq.mp hName, hForm, hr, hReason ▸ he⟩)
      | done _ | blocked _ | rejected _ | exhausted => rw [he] at hOut; cases hOut
    | done _ | outside _ | rejected _ | exhausted => rw [hp, hr] at checked; cases checked

theorem parse_bytes_eq_json (s : String) : bytes s = LayoutJson.bytes s := by
  unfold Parse.bytes LayoutJson.bytes
  rfl

theorem bytes_append (a b : String) : bytes (a ++ b) = bytes a ++ bytes b := by
  rw [parse_bytes_eq_json, parse_bytes_eq_json, parse_bytes_eq_json]
  rw [← String.ofList_toList (s := a), ← String.ofList_toList (s := b)]
  rw [← String.ofList_append, LayoutJson.bytes_ofList, LayoutJson.bytes_ofList,
    LayoutJson.bytes_ofList, LayoutJson.charsBytes_append]

def manualBufName (i : Nat) : Bytes := bytes ("buffer" ++ toString i)

theorem digitsBytes_bounds (n : Nat) :
    ∀ b ∈ LayoutJson.digitsBytes n, 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hLt : n < 10
    · rw [LayoutJson.digitsBytes_small hLt]
      intro b hb
      rcases List.mem_singleton.mp hb with rfl
      rw [LayoutJson.digitByte_toNat hLt]
      omega
    · have hGe : 10 ≤ n := Nat.le_of_not_lt hLt
      rw [LayoutJson.digitsBytes_large hGe]
      intro b hb
      rcases List.mem_append.mp hb with h1 | h2
      · exact ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) b h1
      · rcases List.mem_singleton.mp h2 with rfl
        have hMod : n % 10 < 10 := Nat.mod_lt n (by decide)
        rw [LayoutJson.digitByte_toNat hMod]
        omega

theorem toString_nat_bytes (n : Nat) :
    ∀ b ∈ bytes (toString n), 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  have hEq : bytes (toString n) = LayoutJson.digitsBytes n := by
    rw [parse_bytes_eq_json]
    change LayoutJson.bytes n.repr = LayoutJson.digitsBytes n
    rw [Nat.repr_eq_ofList_toDigits, LayoutJson.bytes_ofList]
    rfl
  rw [hEq]
  exact digitsBytes_bounds n

theorem manualBufName_bytes (i : Nat) :
    ∀ b ∈ manualBufName i, 0x20 ≤ b ∧ b ≤ 0x7e ∧ b ≠ 0 ∧ b ≠ 59 ∧ b ≠ 92 := by
  unfold manualBufName
  rw [bytes_append]
  intro b hb
  rcases List.mem_append.mp hb with h1 | h2
  · have hP : (bytes "buffer").all (fun x => 0x20 ≤ x && x ≤ 0x7e && x != 0 && x != 59 && x != 92) = true := by
      decide +kernel
    have hB := List.all_eq_true.mp hP b h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hB
    exact ⟨hB.1.1.1.1, hB.1.1.1.2, hB.1.1.2, hB.1.2, hB.2⟩
  · have hD := toString_nat_bytes i b h2
    have h32 : (0x20 : UInt8).toNat = 32 := rfl
    have h126 : (0x7e : UInt8).toNat = 126 := rfl
    have hLo : (0x20 : UInt8) ≤ b := UInt8.le_iff_toNat_le.mpr (by omega)
    have hHi : b ≤ (0x7e : UInt8) := UInt8.le_iff_toNat_le.mpr (by omega)
    have h0 : b ≠ 0 := fun e => by subst e; exact absurd hD.1 (by decide)
    have h59 : b ≠ 59 := fun e => by subst e; exact absurd hD.2 (by decide)
    have h92 : b ≠ 92 := fun e => by subst e; exact absurd hD.2 (by decide)
    exact ⟨hLo, hHi, h0, h59, h92⟩

theorem manualBufName_nonempty (i : Nat) : manualBufName i ≠ [] := by
  unfold manualBufName
  rw [bytes_append]
  have hP : (bytes "buffer").length = 6 := by decide +kernel
  intro h
  have hLen := congrArg List.length h
  rw [List.length_append, hP] at hLen
  simp only [List.length_nil] at hLen
  omega

theorem cString_of_no_zero (bs : Bytes) (h : ∀ b ∈ bs, b ≠ 0) :
    Parse.Lex.cString bs = bs := by
  unfold Parse.Lex.cString
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b ≠ 0 := h b (List.mem_cons_self ..)
    have hne : (b != 0) = true := bne_iff_ne.mpr hb
    simp [List.takeWhile, hne, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem escapeName_of_no_bs (bs : Bytes) (h : ∀ b ∈ bs, b ≠ 92) :
    Buffers.escapeName bs = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b ≠ 92 := h b (List.mem_cons_self ..)
    have hne : (b == 92) = false := beq_eq_false_iff_ne.mpr hb
    simp [Buffers.escapeName, hne, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem validName_of_graphic (bs : Bytes) (h : ∀ b ∈ bs, 0x20 ≤ b ∧ b ≤ 0x7e) :
    Buffers.validName bs = true := by
  match bs with
  | [] => rfl
  | [a] =>
    have ha := h a (by simp)
    simp [Buffers.validName, Buffers.graphic, ha.1, ha.2]
  | [a, b] =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    simp [Buffers.validName, Buffers.graphic, ha.1, ha.2, hb.1, hb.2]
  | [a, b, c] =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    simp [Buffers.validName, Buffers.graphic, ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  | a :: b :: c :: d :: rest =>
    have ha := h a (by simp)
    have haNat : a.toNat ≤ 126 := UInt8.le_iff_toNat_le.mp ha.2
    have hG : Buffers.graphic a = true := by simp [Buffers.graphic, ha.1, ha.2]
    have hF4 : Parse.utf8Four a b c d = false := by
      unfold Parse.utf8Four
      have hGe : ¬ (0xf0 : UInt8) ≤ a := fun g => by
        have h1 : 240 ≤ a.toNat := UInt8.le_iff_toNat_le.mp g
        omega
      simp [hGe]
    have hF3 : Parse.utf8Three a b c = false := by
      unfold Parse.utf8Three
      have hGe : ¬ (0xe0 : UInt8) ≤ a := fun g => by
        have h1 : 224 ≤ a.toNat := UInt8.le_iff_toNat_le.mp g
        omega
      simp [hGe]
    have hF2 : Parse.utf8Two a b = false := by
      unfold Parse.utf8Two
      have hGe : ¬ (0xc2 : UInt8) ≤ a := fun g => by
        have h1 : 194 ≤ a.toNat := UInt8.le_iff_toNat_le.mp g
        omega
      simp [hGe]
    have hTail := validName_of_graphic (b :: c :: d :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [Buffers.validName, hF4, hF3, hF2, hG, hTail]

theorem argumentEnd_aux (bs : Bytes) (x : UInt8) (xs : List UInt8) (hx : x ≠ 59) :
    (match x :: xs with
    | 59 :: 92 :: r => (false, some ((59 :: r).reverse))
    | [59] => (true, none)
    | 59 :: r => (true, some r.reverse)
    | _ => (false, some bs)) = (false, some bs) := by
  split
  · next _ h => cases h; exact (hx rfl).elim
  · next h => cases h; exact (hx rfl).elim
  · next _ h => cases h; exact (hx rfl).elim
  · rfl

theorem argumentEnd_of_safe (bs : Bytes) (h0 : ∀ b ∈ bs, b ≠ 0) (h59 : ∀ b ∈ bs, b ≠ 59) :
    Parse.Build.argumentEnd bs = (false, some bs) := by
  unfold Parse.Build.argumentEnd
  dsimp only
  rw [cString_of_no_zero bs h0]
  cases hr : bs.reverse with
  | nil => rfl
  | cons last rest =>
    have hMem : last ∈ bs := List.mem_reverse.mp (hr ▸ List.mem_cons_self ..)
    exact argumentEnd_aux bs last rest (h59 last hMem)

def setBufIdx : Nat := (Parse.table.toList.map (·.name)).idxOf (bytes "set-buffer")

def setBufNamedCmd (name : Bytes) : Parse.Cmd :=
  .mk setBufIdx 0 0 [(98, ⟨1, false, [name]⟩)] [.text (bytes "x")]

def setBufAutoCmd : Parse.Cmd :=
  .mk setBufIdx 0 0 [] [.text (bytes "x")]

theorem setBufEntry_check :
    Parse.lookup Parse.table (bytes "set-buffer") = .ok setBufIdx ∧
    coverageFor (bytes "set-buffer") = some (.partly ["-w clipboard", "buffer index exhaustion"]) := by
  decide +kernel

theorem exclEmpty_aliases : (parserContext exclEmpty).aliases = [] := by decide +kernel

theorem aliasFor_empty (ctx : Parse.Ctx) (name : Bytes) (h : ctx.aliases = []) :
    Parse.Build.aliasFor ctx name = none := by
  unfold Parse.Build.aliasFor
  rw [h]
  rfl

theorem setBuf_table_entry :
    Parse.table[setBufIdx]? = some
      { name := bytes "set-buffer", alias := some (bytes "setb"), template := bytes "ab:t:n:w",
        lower := 0, upper := some 1, usage := bytes "[-aw] [-b buffer-name] [-n new-buffer-name] [-t target-client] [data]",
        policy := none } := by
  have hEq : (match Parse.table[setBufIdx]? with
    | some e => e.name == bytes "set-buffer" && e.alias == some (bytes "setb") &&
        e.template == bytes "ab:t:n:w" && e.lower == 0 && e.upper == some 1 &&
        e.usage == bytes "[-aw] [-b buffer-name] [-n new-buffer-name] [-t target-client] [data]" &&
        e.policy.isNone
    | none => false) = true := by decide +kernel
  cases hT : Parse.table[setBufIdx]? with
  | none => rw [hT] at hEq; cases hEq
  | some e =>
    rw [hT] at hEq
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hEq
    cases e
    simp only at hEq
    rcases hEq with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl

theorem parsePositionals_setBuf_named (name : Bytes) :
    match Parse.table[setBufIdx]? with
    | some entry =>
      Parse.Args.parsePositionals entry [.text (bytes "-b"), .text name, .text (bytes "x")] =
        .ok ([(98, ⟨1, false, [name]⟩)], [.text (bytes "x")])
    | none => False := by
  rw [setBuf_table_entry]
  dsimp only
  have hBytesB : bytes "-b" = [45, 98] := by decide +kernel
  have hFlagWordB : Parse.Args.isFlagWord (.text [45, 98]) = true := by decide +kernel
  have hClus : Parse.Args.scanCluster (bytes "ab:t:n:w") [] [98] =
      .ok ([], some (98, .required)) := by decide +kernel
  have hFlagWordX : Parse.Args.isFlagWord (.text (bytes "x")) = false := by decide +kernel
  have hDash : ([98] == [Parse.Args.ascii '-']) = false := by decide +kernel
  unfold Parse.Args.parsePositionals
  have hScan : Parse.Args.scanFlags (bytes "ab:t:n:w") [] none
      [.text (bytes "-b"), .text name, .text (bytes "x")] =
      .ok ([(98, ⟨1, false, [name]⟩)], [.text (bytes "x")]) := by
    rw [Parse.Args.scanFlags, hBytesB]
    simp only [hFlagWordB, ite_true, hDash, Bool.false_eq_true, ite_false,
      hClus, Bind.bind, Except.bind]
    rw [Parse.Args.scanFlags]
    simp only [reduceCtorEq, false_and, ite_false, Parse.Args.insertFlag, Option.toList_some]
    rw [Parse.Args.scanFlags]
    simp only [hFlagWordX, Bool.false_eq_true, ite_false]
  rw [hScan]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Parse.Args.finishFlags,
    List.map, List.reverse_cons, List.reverse_nil, List.nil_append,
    Parse.Args.checkPositionals, Parse.Args.checkTypes, Parse.Args.checkValue, List.length]
  rfl

theorem prepare_setBuf_named {full : Full} (hState : full.state = exclEmpty.state)
    (name : Bytes) (h0 : ∀ b ∈ name, b ≠ 0) (h59 : ∀ b ∈ name, b ≠ 59) :
    prepare full [bytes "set-buffer", bytes "-b", name, bytes "x"] = .ok (setBufNamedCmd name) := by
  unfold prepare
  have hAlias : Parse.Build.aliasFor (parserContext full) (bytes "set-buffer") = none :=
    aliasFor_empty (parserContext full) (bytes "set-buffer") (by rw [parserContext, hState]; exact exclEmpty_aliases)
  have hSplit : Parse.splitArguments 0 [bytes "set-buffer", bytes "-b", name, bytes "x"] =
      [(0, [.text (bytes "set-buffer"), .text (bytes "-b"), .text name, .text (bytes "x")])] := by
    have hE1 : Parse.Build.argumentEnd (bytes "set-buffer") = (false, some (bytes "set-buffer")) := by decide +kernel
    have hE2 : Parse.Build.argumentEnd (bytes "-b") = (false, some (bytes "-b")) := by decide +kernel
    have hE3 : Parse.Build.argumentEnd name = (false, some name) := argumentEnd_of_safe name h0 h59
    have hE4 : Parse.Build.argumentEnd (bytes "x") = (false, some (bytes "x")) := by decide +kernel
    simp [Parse.splitArguments, Parse.Build.split, hE1, hE2, hE3, hE4]
  have hParse : Parse.parseCmd Parse.table 0 0
      [.text (bytes "set-buffer"), .text (bytes "-b"), .text name, .text (bytes "x")] =
      .ok (setBufNamedCmd name) := by
    unfold Parse.parseCmd
    dsimp only
    rw [setBufEntry_check.1]
    simp only [Bind.bind, Except.bind]
    have hPos := parsePositionals_setBuf_named name
    rw [setBuf_table_entry] at hPos ⊢
    simp only [hPos, setBufNamedCmd]
  have hCov := setBufEntry_check.2
  have hLookup := setBufEntry_check.1
  rw [hSplit]
  simp only [hAlias, Option.isNone_none, ite_true, hLookup, setBuf_table_entry, hCov,
    Bind.bind, Except.bind, Pure.pure, Except.pure, List.mapM, List.mapM.loop, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, hParse]

theorem prepare_setBuf_auto {full : Full} (hState : full.state = exclEmpty.state) :
    prepare full [bytes "set-buffer", bytes "x"] = .ok setBufAutoCmd := by
  unfold prepare
  have hAlias : Parse.Build.aliasFor (parserContext full) (bytes "set-buffer") = none :=
    aliasFor_empty (parserContext full) (bytes "set-buffer") (by rw [parserContext, hState]; exact exclEmpty_aliases)
  have hSplit : Parse.splitArguments 0 [bytes "set-buffer", bytes "x"] =
      [(0, [.text (bytes "set-buffer"), .text (bytes "x")])] := by
    have hE1 : Parse.Build.argumentEnd (bytes "set-buffer") = (false, some (bytes "set-buffer")) := by decide +kernel
    have hE2 : Parse.Build.argumentEnd (bytes "x") = (false, some (bytes "x")) := by decide +kernel
    simp [Parse.splitArguments, Parse.Build.split, hE1, hE2]
  have hParse : Parse.parseCmd Parse.table 0 0 [.text (bytes "set-buffer"), .text (bytes "x")] =
      .ok setBufAutoCmd := by
    unfold Parse.parseCmd
    dsimp only
    rw [setBufEntry_check.1]
    simp only [Bind.bind, Except.bind]
    rw [setBuf_table_entry]
    dsimp only
    have hFlagWordX : Parse.Args.isFlagWord (.text (bytes "x")) = false := by decide +kernel
    unfold Parse.Args.parsePositionals
    have hScan : Parse.Args.scanFlags (bytes "ab:t:n:w") [] none [.text (bytes "x")] =
        .ok ([], [.text (bytes "x")]) := by
      rw [Parse.Args.scanFlags]
      simp only [hFlagWordX, Bool.false_eq_true, ite_false]
    rw [hScan]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Parse.Args.finishFlags,
      List.map, Parse.Args.checkPositionals, Parse.Args.checkTypes, Parse.Args.checkValue, List.length, setBufAutoCmd]
    rfl
  have hCov := setBufEntry_check.2
  have hLookup := setBufEntry_check.1
  rw [hSplit]
  simp only [hAlias, Option.isNone_none, ite_true, hLookup, setBuf_table_entry, hCov,
    Bind.bind, Except.bind, Pure.pure, Except.pure, List.mapM, List.mapM.loop, List.reverse_cons,
    List.reverse_nil, List.nil_append, hParse]

theorem prune_all_named (quota : Nat) (bs : List Buffers.Buffer)
    (h : ∀ b ∈ bs, b.isAutomatic = false) :
    Buffers.prune quota bs = (bs, []) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b.isAutomatic = false := h b (List.mem_cons_self ..)
    have hRest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [Buffers.prune, hb, hRest]

theorem probeName_none_of_all (names : List Bytes) (fuel : Nat) (idx : UInt32)
    (h : ∀ i < UInt32.size, manualBufName i ∈ names) :
    Buffers.probeName names (bytes "buffer") fuel idx = none := by
  induction fuel generalizing idx with
  | zero => rfl
  | succ f ih =>
    unfold Buffers.probeName
    have hMem : bytes "buffer" ++ bytes (toString idx.toNat) ∈ names := by
      have hEq : bytes "buffer" ++ bytes (toString idx.toNat) = manualBufName idx.toNat := by
        unfold manualBufName
        rw [bytes_append]
      rw [hEq]
      exact h idx.toNat idx.toBitVec.isLt
    simp only [hMem, ite_true]
    exact ih (idx + 1)

theorem setBuf_dispatch_constants :
    isOptions (bytes "set-buffer") = false ∧
    isEnvironment (bytes "set-buffer") = false ∧
    isBuffer (bytes "set-buffer") = true ∧
    isBufferReadOnly (bytes "set-buffer") = false ∧
    (bytes "set-buffer" == bytes "set-buffer") = true ∧
    (bytes "set-buffer" == bytes "load-buffer") = false ∧
    (bytes "set-buffer" == bytes "paste-buffer") = false ∧
    (bytes "set-buffer" == bytes "list-buffers") = false ∧
    (bytes "set-buffer" == bytes "show-buffer") = false ∧
    (bytes "set-buffer" == bytes "save-buffer") = false ∧
    (bytes "x").isEmpty = false ∧
    Parse.Lex.cString (bytes "buffer") = bytes "buffer" ∧
    (["has-session", "list-sessions", "list-windows", "list-panes", "display-message"].map bytes).contains (bytes "set-buffer") = false ∧
    (bytes "set-buffer" == bytes "select-pane") = false ∧
    isOptionShow (bytes "set-buffer") = false ∧
    isClientReadOnly (bytes "set-buffer") = false ∧
    isKeyReadOnly (bytes "set-buffer") = false ∧
    (bytes "set-buffer" == bytes "show-environment") = false := by
  decide +kernel

theorem isReadOnly_setBufNamed (name : Bytes) : isReadOnly (setBufNamedCmd name) = false := by
  have hName : Sessions.entryName (setBufNamedCmd name) = bytes "set-buffer" := by
    unfold Sessions.entryName setBufNamedCmd
    have hT : (Parse.table[setBufIdx]?.map Parse.Entry.name).getD [] = bytes "set-buffer" := by decide +kernel
    exact hT
  have hC := setBuf_dispatch_constants
  have hFam : isFamilyReadOnly (setBufNamedCmd name) = false := by
    unfold isFamilyReadOnly
    dsimp only
    rw [hName, hC.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rfl
  unfold isReadOnly
  rw [hFam, hName, hC.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  rfl

theorem reachable_manual_buffers (n : Nat) (hn : n ≤ UInt32.size) :
    ∃ full : Full,
      Reachable exclParams full ∧
      full.state = exclEmpty.state ∧
      full.environment = exclEmpty.environment ∧
      full.keys = exclEmpty.keys ∧
      full.buffers.nextOrder = UInt32.ofNat n ∧
      (∀ b ∈ full.buffers.records, b.isAutomatic = false ∧ b.order.toNat < n) ∧
      (∀ i < n, manualBufName i ∈ full.buffers.records.map Buffers.Buffer.name) := by
  induction n with
  | zero =>
    refine ⟨exclEmpty, exclEmpty_reach, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro b hb; cases hb
    · intro i hi; omega
  | succ k ih =>
    have hkLt : k < UInt32.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn
    obtain ⟨full, hReach, hSt, hEnv, hKeys, hOrd, hRecs, hNames⟩ := ih (Nat.le_of_lt hkLt)
    let name := manualBufName k
    have hB := manualBufName_bytes k
    have h0 : ∀ b ∈ name, b ≠ 0 := fun b hb => (hB b hb).2.2.1
    have h59 : ∀ b ∈ name, b ≠ 59 := fun b hb => (hB b hb).2.2.2.1
    have h92 : ∀ b ∈ name, b ≠ 92 := fun b hb => (hB b hb).2.2.2.2
    have hGr : ∀ b ∈ name, 0x20 ≤ b ∧ b ≤ 0x7e := fun b hb => ⟨(hB b hb).1, (hB b hb).2.1⟩
    have hPrep := prepare_setBuf_named hSt name h0 h59
    have hEntryName : Sessions.entryName (setBufNamedCmd name) = bytes "set-buffer" := by
      unfold Sessions.entryName setBufNamedCmd
      have hT : (Parse.table[setBufIdx]?.map Parse.Entry.name).getD [] = bytes "set-buffer" := by decide +kernel
      exact hT
    have hBufEntry : Buffers.entryName (setBufNamedCmd name) = bytes "set-buffer" := hEntryName
    have hOrdNat : full.buffers.nextOrder.toNat = k := by
      rw [hOrd]
      simpa [UInt32.toNat_ofNat] using Nat.mod_eq_of_lt hkLt
    have hNoCol : ((Buffers.eraseName full.buffers name).records.any (fun other => other.order == full.buffers.nextOrder)) = false := by
      apply List.any_eq_false.mpr
      intro other hMem hEqB
      have hOrig : other ∈ full.buffers.records := (List.mem_filter.mp hMem).1
      have hLt : other.order.toNat < k := (hRecs other hOrig).2
      have hEq : other.order = full.buffers.nextOrder := beq_iff_eq.mp hEqB
      have hNat := congrArg UInt32.toNat hEq
      omega
    have hClean : Buffers.cleanName name = .ok name := by
      simp [Buffers.cleanName, validName_of_graphic name hGr, escapeName_of_no_bs name h92]
    have hCstr : Parse.Lex.cString name = name := cString_of_no_zero name h0
    have hNeEmpty : name.isEmpty = false := by
      cases hN : name with
      | nil => exact (manualBufName_nonempty k hN).elim
      | cons _ _ => rfl
    have hFlagB : Buffers.flagValue (setBufNamedCmd name) 'b' = some name := by
      simp [Buffers.flagValue, Buffers.flagUse, setBufNamedCmd, hCstr]
    have hFlagN : Buffers.flagValue (setBufNamedCmd name) 'n' = none := by
      simp [Buffers.flagValue, Buffers.flagUse, setBufNamedCmd]
    have hHasW : Buffers.has (setBufNamedCmd name) 'w' = false := by
      simp [Buffers.has, Buffers.flagUse, setBufNamedCmd]
    have hHasA : Buffers.has (setBufNamedCmd name) 'a' = false := by
      simp [Buffers.has, Buffers.flagUse, setBufNamedCmd]
    have hArg : Buffers.argument (setBufNamedCmd name) = some (bytes "x") := by
      simp [Buffers.argument, setBufNamedCmd, show Parse.Lex.cString (bytes "x") = bytes "x" by decide +kernel]
    have hSessW : Sessions.has (setBufNamedCmd name) 'w' = false := hHasW
    let nextBuf : Buffers.Store :=
      { (Buffers.eraseName full.buffers name) with
        records := ⟨name, bytes "x", .named, full.state.clock, full.buffers.nextOrder⟩ ::
          (Buffers.eraseName full.buffers name).records
        nextOrder := full.buffers.nextOrder + 1 }
    have hRunBuf : ∃ result,
        dispatch exclParams full {} [bytes "set-buffer", bytes "-b", name, bytes "x"] = .step result ∧
        result.full.state = full.state ∧
        result.full.environment = full.environment ∧
        result.full.keys = full.keys ∧
        result.full.buffers = nextBuf := by
      have hWf : Server.WellFormed full.state := hSt ▸ (reachable_wellFormed exclEmpty_reach).server
      have hC := setBuf_dispatch_constants
      have hCov := setBufEntry_check.2
      have hPrepBuf : prepareBuffer exclParams full {} (setBufNamedCmd name) =
          .ok (bufferTarget exclParams full {},
            { limit := bufferLimit exclParams full, now := full.state.clock,
              allowStdio := true, expand := fun vars fmt => (bufferFormat exclParams full {} vars fmt).getD [] }) := by
        unfold prepareBuffer bufferContext
        simp only [hEntryName, hSessW, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1,
          hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1,
          Bool.or_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false,
          Option.bind_none, Option.all_none, Bind.bind, Except.bind, Pure.pure, Except.pure]
      have hExecCmd : executeCommand exclParams full {} (setBufNamedCmd name) true =
          runBuffer exclParams full {} (setBufNamedCmd name) := by
        unfold executeCommand
        dsimp only
        rw [hEntryName, hCov, hC.1, hC.2.1, hC.2.2.1,
          show Maintenance.handled (bytes "set-buffer") = false from by decide +kernel,
          show (bytes "set-buffer" == bytes "display-message") = false from by decide +kernel]
        rfl
      have hBufStep : ∃ r, runBuffer exclParams full {} (setBufNamedCmd name) = .step r ∧
          r.full = { full with buffers := nextBuf } := by
        unfold runBuffer
        rw [hPrepBuf]
        dsimp only
        have hCstrX : Parse.Lex.cString (bytes "x") = bytes "x" := by decide +kernel
        unfold Buffers.run Buffers.set_buffer Buffers.writeBuffer Buffers.paste_set Buffers.setNamed Buffers.insertBuffer Buffers.finish
        simp only [hBufEntry, hFlagB, hFlagN, hHasW, hHasA, hArg, hCstr, hCstrX, hNeEmpty, hClean, hNoCol,
          hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1, Option.map_none, Option.getD_none,
          List.nil_append, Bool.false_eq_true, ite_false, ite_true, Option.map_some, Bind.bind,
          Except.bind, Pure.pure, Except.pure, hEntryName, complete, Option.isSome_none, List.isEmpty_nil]
        exact ⟨_, rfl, rfl⟩
      obtain ⟨r, hRStep, hRFull⟩ := hBufStep
      have still : settles (setBufNamedCmd name) = false := by simp [settles, hEntryName, isBuffer]
      simp only [dispatch, dispatchCandidate, hPrep, execute_of_not_settles still, hExecCmd, hRStep]
      have hDec : @decide (Server.WellFormed r.full.state) (Sessions.decideState r.full.state) = true :=
        @decide_eq_true _ (Sessions.decideState r.full.state) (by rw [hRFull]; exact hWf)
      simp only [validate, hDec, ite_true]
      exact ⟨r, rfl, by rw [hRFull], by rw [hRFull], by rw [hRFull], by rw [hRFull]⟩
    obtain ⟨result, hStep, hRSt, hREnv, hRKeys, hRBuf⟩ := hRunBuf
    refine ⟨result.full, Reachable.step hReach rfl hStep, hRSt.trans hSt, hREnv.trans hEnv, hRKeys.trans hKeys, ?_, ?_, ?_⟩
    · rw [hRBuf]
      dsimp only [nextBuf]
      rw [hOrd]
      exact (UInt32.ofNat_add k 1).symm
    · intro b hb
      rw [hRBuf] at hb
      dsimp only [nextBuf] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨rfl, by rw [hOrdNat]; exact Nat.lt_succ_self k⟩
      · have hOrig : b ∈ full.buffers.records := (List.mem_filter.mp hb).1
        have hOld := hRecs b hOrig
        exact ⟨hOld.1, Nat.lt_succ_of_lt hOld.2⟩
    · intro i hi
      rw [hRBuf]
      dsimp only [nextBuf, List.map]
      by_cases hEq : manualBufName i = name
      · exact hEq ▸ List.mem_cons_self ..
      · apply List.mem_cons_of_mem
        have hLt : i < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact h
          · exact (hEq rfl).elim
        obtain ⟨b, hbMem, hbName⟩ := List.mem_map.mp (hNames i hLt)
        refine List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hbMem, ?_⟩, hbName⟩
        exact bne_iff_ne.mpr (hbName.symm ▸ hEq)

theorem excl_set_buffer_exhaustion :
    ExclusionWitness "set-buffer" "buffer index exhaustion" := by
  obtain ⟨full, hReach, hSt, _, _, _, hRecs, hNames⟩ := reachable_manual_buffers UInt32.size (Nat.le_refl _)
  have hPrep := prepare_setBuf_auto hSt
  have hEntryName : Sessions.entryName setBufAutoCmd = bytes "set-buffer" := by decide +kernel
  have hBufEntry : Buffers.entryName setBufAutoCmd = bytes "set-buffer" := hEntryName
  have hAutoFlags : Buffers.flagValue setBufAutoCmd 'b' = none ∧
      Buffers.flagValue setBufAutoCmd 'n' = none ∧
      Buffers.has setBufAutoCmd 'w' = false ∧
      Buffers.has setBufAutoCmd 'a' = false ∧
      Buffers.argument setBufAutoCmd = some (bytes "x") ∧
      Sessions.has setBufAutoCmd 'w' = false := by decide +kernel
  have hWalkPerm := Buffers.paste_walk_perm full.buffers
  have hWalkNamed : ∀ b ∈ Buffers.paste_walk full.buffers, b.isAutomatic = false := by
    intro b hb
    exact (hRecs b (hWalkPerm.subset hb)).1
  have hWalkNames : ∀ i < UInt32.size, manualBufName i ∈ (Buffers.paste_walk full.buffers).map Buffers.Buffer.name := by
    intro i hi
    obtain ⟨b, hbMem, hbName⟩ := List.mem_map.mp (hNames i hi)
    exact List.mem_map.mpr ⟨b, hWalkPerm.symm.subset hbMem, hbName⟩
  have hPrune := prune_all_named ((bufferLimit exclParams full).value - 1) (Buffers.paste_walk full.buffers) hWalkNamed
  have hProbe := probeName_none_of_all ((Buffers.paste_walk full.buffers).map Buffers.Buffer.name)
    (min ((Buffers.paste_walk full.buffers).length + 1) UInt32.size) full.buffers.nextIndex hWalkNames
  have hDisp : dispatch exclParams full {} [bytes "set-buffer", bytes "x"] =
      .outside (exclusionReason "set-buffer" "buffer index exhaustion") := by
    have hC := setBuf_dispatch_constants
    have hCov := setBufEntry_check.2
    have hPrepBuf : prepareBuffer exclParams full {} setBufAutoCmd =
        .ok (bufferTarget exclParams full {},
          { limit := bufferLimit exclParams full, now := full.state.clock,
            allowStdio := true, expand := fun vars fmt => (bufferFormat exclParams full {} vars fmt).getD [] }) := by
      unfold prepareBuffer bufferContext
      simp only [hEntryName, hAutoFlags.2.2.2.2.2, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1,
        hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1,
        Bool.or_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false,
        Option.bind_none, Option.all_none, Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hExecCmd : executeCommand exclParams full {} setBufAutoCmd true =
        runBuffer exclParams full {} setBufAutoCmd := by
      unfold executeCommand
      dsimp only
      rw [hEntryName, hCov, hC.1, hC.2.1, hC.2.2.1,
        show Maintenance.handled (bytes "set-buffer") = false from by decide +kernel,
        show (bytes "set-buffer" == bytes "display-message") = false from by decide +kernel]
      rfl
    have hBufOut : runBuffer exclParams full {} setBufAutoCmd = beyond "buffer store fault" := by
      unfold runBuffer
      rw [hPrepBuf]
      dsimp only
      have hCstrX : Parse.Lex.cString (bytes "x") = bytes "x" := by decide +kernel
      unfold Buffers.run Buffers.set_buffer Buffers.writeBuffer Buffers.paste_set Buffers.paste_add Buffers.finish
      simp only [hBufEntry, hAutoFlags.1, hAutoFlags.2.1, hAutoFlags.2.2.1, hAutoFlags.2.2.2.1,
        hAutoFlags.2.2.2.2.1, hCstrX, List.nil_append,
        hC.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.1,
        hPrune, hProbe, Option.map_none, Option.getD_none,
        Bool.false_eq_true, ite_false, ite_true]
      rfl
    have still : settles setBufAutoCmd = false := by simp [settles, hEntryName, isBuffer]
    simp only [dispatch, dispatchCandidate, hPrep, execute_of_not_settles still, hExecCmd, hBufOut]
    unfold beyond
    exact congrArg Outcome.outside (by decide +kernel)
  have hForm : exclusionForm exclParams full {} setBufAutoCmd "set-buffer" "buffer index exhaustion" = true := by
    change ((Sessions.flag setBufAutoCmd 'b').isNone && (Sessions.flag setBufAutoCmd 'n').isNone &&
      (Sessions.positionals setBufAutoCmd).head?.any (!·.isEmpty) &&
      (Buffers.probeName ((Buffers.prune ((bufferLimit exclParams full).value - 1)
        (Buffers.paste_walk full.buffers)).1.map Buffers.Buffer.name) (bytes "buffer")
        (min ((Buffers.prune ((bufferLimit exclParams full).value - 1)
          (Buffers.paste_walk full.buffers)).1.length + 1) UInt32.size) full.buffers.nextIndex).isNone) = true
    rw [hPrune, hProbe]
    decide +kernel
  exact Or.inl ⟨exclParams, full, {}, [bytes "set-buffer", bytes "x"], setBufAutoCmd, hReach, hPrep,
    hEntryName, hForm, hDisp⟩

end ExclusionFixtures

end Tmuxspec.Server.Exec
