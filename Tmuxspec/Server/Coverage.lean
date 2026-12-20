import Tmuxspec.Parse.Table

namespace Tmuxspec.Server.Exec

inductive OutsideReason where
  | pane | person | shell | clock | interactive | pending
deriving DecidableEq, Repr

def OutsideReason.text : OutsideReason → String
  | .pane => "needs a pane's process or screen"
  | .person => "needs a person at a client"
  | .shell => "needs the shell"
  | .clock => "needs the clock"
  | .interactive => "interactive mode"
  | .pending => "not yet modelled"

inductive Coverage where
  | modelled
  | partly (forms : List String)
  | outside (reason : OutsideReason)
deriving DecidableEq, Repr

def coverage : List (String × Coverage) := [
  ("attach-session", .partly ["-x parent signal", "terminal clients", "unsupported formats",
    "unattached sweep walk skips a session"]),
  ("bind-key", .partly ["four-byte key spellings"]),
  ("break-pane", .partly ["unsupported formats", "client retirement order", "lost client's source completion in another queue", "unattached sweep reentry", "unattached sweep closed destination",
    "unattached sweep walk skips a session"]),
  ("capture-pane", .outside .pane),
  ("choose-buffer", .outside .interactive),
  ("choose-client", .outside .interactive),
  ("choose-tree", .outside .interactive),
  ("clear-history", .partly ["-H screen hyperlinks"]),
  ("clear-prompt-history", .modelled),
  ("clock-mode", .outside .clock),
  ("command-prompt", .outside .person),
  ("confirm-before", .outside .person),
  ("copy-mode", .outside .interactive),
  ("customize-mode", .outside .interactive),
  ("delete-buffer", .modelled),
  ("detach-client", .partly ["-E needs a shell process", "-P terminal parent signal", "client retirement order",
    "lost client's source completion in another queue", "unattached sweep walk skips a session"]),
  ("display-menu", .outside .interactive),
  ("display-message", .partly ["terminal status message",
    "-a process and terminal format enumeration", "-I stdin to an empty pane", "-v hash expansion trace",
    "wall-clock format", "unavailable format observations or evaluator limits"]),
  ("display-popup", .outside .interactive),
  ("display-panes", .outside .interactive),
  ("find-window", .outside .interactive),
  ("has-session", .modelled),
  ("if-shell", .partly ["unavailable shell outcome", "unavailable format expansion", "client loss and pending job order", "exit sweep and pending job order"]),
  ("join-pane", .partly ["unsupported size formats, layout result undefined in the model, or grouped renumber collision", "unavailable scrollbar style dimensions", "client retirement order", "lost client's source completion in another queue", "unattached sweep reentry", "unattached sweep closed destination", "unattached sweep closed saved next session",
    "unattached sweep walk skips a session"]),
  ("kill-pane", .partly ["unavailable pane filter observations or grouped renumber collision", "client retirement order", "lost client's source completion in another queue", "unattached sweep reentry", "unattached sweep closed saved next session",
    "unattached sweep walk skips a session"]),
  ("kill-server", .partly ["server restart and pending client work"]),
  ("kill-session", .partly ["unavailable session filter observations", "client retirement order",
    "lost client's source completion in another queue"]),
  ("kill-window", .partly ["unavailable window filter observations", "client retirement order", "lost client's source completion in another queue", "unattached sweep reentry", "unattached sweep closed saved next session",
    "unattached sweep walk skips a session"]),
  ("last-pane", .modelled),
  ("last-window", .partly ["active target without a session"]),
  ("link-window", .partly ["active target without a session"]),
  ("list-buffers", .partly ["unavailable listing observations"]),
  ("list-clients", .partly ["unavailable listing observations"]),
  ("list-commands", .partly ["unavailable format observations or evaluator limits"]),
  ("list-keys", .partly ["missing notes tables", "-1 terminal status"]),
  ("list-panes", .partly ["unavailable listing observations"]),
  ("list-sessions", .partly ["unavailable listing observations, including wall-clock default"]),
  ("list-windows", .partly ["unavailable listing observations"]),
  ("load-buffer", .partly ["unsupported path formats", "unavailable CLI stdin", "-w clipboard"]),
  ("lock-client", .modelled),
  ("lock-server", .modelled),
  ("lock-session", .partly ["terminal lock without session"]),
  ("move-pane", .partly ["-M", "unsupported size formats, layout result undefined in the model, or grouped renumber collision", "unavailable scrollbar style dimensions", "client retirement order", "lost client's source completion in another queue", "unattached sweep reentry", "unattached sweep closed destination", "unattached sweep closed saved next session",
    "unattached sweep walk skips a session"]),
  ("move-window", .partly ["client retirement order", "lost client's source completion in another queue", "unattached sweep reentry",
    "unattached sweep walk skips a session"]),
  ("new-pane", .partly ["unavailable caller directory", "unsupported formats or layout result undefined in the model"]),
  ("new-session", .partly ["terminal attachment", "destroy-unattached sweep on fresh attachment",
    "unavailable caller directory", "unsupported formats", "unattached sweep walk skips a session"]),
  ("new-window", .partly ["unavailable caller directory", "unsupported formats"]),
  ("next-layout", .partly ["layout selection undefined in the model", "unavailable scrollbar style dimensions"]),
  ("next-window", .partly ["active target without a session"]),
  ("paste-buffer", .partly ["unavailable screen for -p", "unavailable pane input"]),
  ("pipe-pane", .outside .shell),
  ("previous-layout", .partly ["layout selection undefined in the model", "unavailable scrollbar style dimensions"]),
  ("previous-window", .partly ["active target without a session"]),
  ("refresh-client", .partly ["terminal clients", "terminal clipboard"]),
  ("rename-session", .partly ["unavailable format observations or evaluator limits"]),
  ("rename-window", .partly ["unavailable format observations or evaluator limits"]),
  ("resize-pane", .partly ["-M", "unavailable scrollbar style dimensions"]),
  ("resize-window", .partly ["unavailable scrollbar style dimensions"]),
  ("respawn-pane", .partly ["unsupported directory format"]),
  ("respawn-window", .partly ["unsupported directory format", "zoomed or floating layout with modal pane"]),
  ("rotate-window", .modelled),
  ("run-shell", .partly ["unavailable shell outcome", "unavailable format expansion",
    "delay outside the supported decimal range", "delayed -C without a command", "client loss and pending job order", "exit sweep and pending job order"]),
  ("save-buffer", .partly ["unavailable file output", "unsupported path formats"]),
  ("select-layout", .partly ["layout selection undefined in the model", "saved floating JSON on a tiled window",
    "floating JSON with a target found only by the tiled resolver", "unavailable scrollbar style dimensions"]),
  ("select-pane", .partly ["unavailable format observations or evaluator limits"]),
  ("select-window", .partly ["active target without a session"]),
  ("send-keys", .partly ["-K timed or terminal client input", "-M", "-R screen reset", "-X in an interactive mode", "repeat formats", "four-byte key spellings", "interactive pane input", "pane key encoding or screen mode", "oversized repeated writes", "queued pane writes"]),
  ("send-prefix", .partly ["interactive pane input", "pane key encoding or screen mode", "queued pane writes"]),
  ("server-access", .partly ["unavailable format observations or evaluator limits",
    "lost client's source completion in another queue", "client retirement order"]),
  ("set-buffer", .partly ["-w clipboard", "buffer index exhaustion"]),
  ("set-environment", .partly ["-F needs unavailable observations or exceeds evaluator limits"]),
  ("set-hook", .partly ["unavailable format observations, evaluator limits or command values changing parser environment", "terminal/screen/mode/process/focus hooks"]),
  ("set-option", .partly ["unavailable format observations or evaluator limits", "option runtime effects",
    "four-byte or locale-sensitive key spellings"]),
  ("set-window-option", .partly ["unavailable format observations or evaluator limits", "option runtime effects",
    "four-byte or locale-sensitive key spellings"]),
  ("show-buffer", .partly ["missing registered client", "attached non-control output", "unavailable character widths"]),
  ("show-environment", .modelled),
  ("show-hooks", .partly ["hook fire wall-clock time", "unavailable format observations or evaluator limits"]),
  ("show-messages", .partly ["-J", "without -T", "non-control terminals"]),
  ("show-options", .partly ["unavailable format observations or evaluator limits"]),
  ("show-prompt-history", .partly ["attached non-control output"]),
  ("show-window-options", .partly ["unavailable format observations or evaluator limits"]),
  ("source-file", .partly ["locale-dependent character classes", "unavailable relative cwd or formats",
    "hook behind a command-line job", "relative source-file in a hook with no client",
    "client loss and pending job order", "exit sweep and pending job order"]),
  ("split-window", .partly ["-I", "-W outside a command queue", "unavailable caller directory", "unsupported formats or layout result undefined in the model", "unavailable scrollbar style dimensions"]),
  ("start-server", .modelled),
  ("suspend-client", .partly ["live client signal"]),
  ("swap-pane", .modelled),
  ("swap-window", .partly ["active target without a session"]),
  ("switch-client", .partly ["terminal clients", "unattached sweep walk skips a session"]),
  ("switch-mode", .outside .interactive),
  ("unbind-key", .partly ["four-byte key spellings"]),
  ("unlink-window", .partly ["client retirement order", "lost client's source completion in another queue", "unattached sweep reentry",
    "unattached sweep walk skips a session"]),
  ("wait-for", .partly ["unavailable event filter observations",
    "command-line commands behind a waiting hook",
    "command-line waiter name unavailable"])]

theorem coverage_class_totals :
    (coverage.filter fun row => row.2 == .modelled).length = 10 ∧
    (coverage.filter fun row => match row.2 with | .partly _ => true | _ => false).length = 67 ∧
    (coverage.filter fun row => match row.2 with | .outside _ => true | _ => false).length = 15 := by
  decide

def coverageFor (name : Parse.Bytes) : Option Coverage :=
  (coverage.find? (fun row => Parse.bytes row.1 == name)).map Prod.snd

end Tmuxspec.Server.Exec
