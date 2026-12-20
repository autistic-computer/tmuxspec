import Tmuxspec.Server.Clients
import Tmuxspec.Server.Groups
import Tmuxspec.Server.PaneHistory

namespace Tmuxspec.Server.Maintenance

open Parse (bytes)
open Sessions (entryName flag has numbered positionals)

def clearHistory (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  Panes.withWindow g st inv cmd .pane fun t w =>
    match t.pane >>= paneIn w with
    | none => Panes.silentError st
    | some p =>
      if has cmd 'H' then Panes.outside st "screen hyperlinks"
      else Panes.success (PaneHistory.clear g.catalog st w p)
        (Sessions.automaticHook g st inv t "after-clear-history")

def liveProcess (p : Pane) : Bool := p.pid != 0 && !p.dead

def respawnRequest (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (p : Pane) : Option Sessions.SpawnRequest := do
  let cwd ← match flag cmd 'c' with
    | none => some p.startPath
    | some arg => (g.expand st inv { session := some s.id } arg).map fun path =>
      Sessions.paneDirectory st inv (some s) (some path)
  return {
    cwd := some cwd
    argv := positionals cmd
    empty := has cmd 'E'
    home := inv.callerHome
    environment := Sessions.environmentAssignments ∅ cmd
    clientPath := Sessions.clientPath st inv }

def respawned (g : Given) (s : Session) (st : State) (request : Sessions.SpawnRequest) (p : Pane) : Pane :=
  let pid := if (Sessions.observeSpawn g st s request p.id).isSome then g.panePid p.id else 0
  { p with
    pid
    tty := if request.empty then [] else if pid == 0 then p.tty else g.paneTty p.id
    dead := false
    startPath := request.cwd.getD p.startPath
    startCommand := if request.argv.isEmpty then p.startCommand else
      (bytes " ").intercalate (request.argv.map Parse.escape) }

def respawnResult (state : State) (window : Bool) (cmd : Parse.Cmd) (p : Pane) : Step :=
  if p.pid == 0 && !has cmd 'E' then
    let noun := if window then "window" else "pane"
    Panes.message state (bytes ("respawn " ++ noun ++ " failed: fork failed: Resource temporarily unavailable"))
  else Panes.success state ["pane-created"]

def respawnPane (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  Panes.withWindow g st inv cmd .pane fun t w => Id.run do
    let some p := t.pane >>= paneIn w | return Panes.silentError st
    let some s := t.session >>= sessionById st | return Panes.silentError st
    let some l := t.link >>= fun r => linkAt s r.index | return Panes.silentError st
    if !has cmd 'k' && liveProcess p then
      let base := (Panes.number g st (.window w.id) "pane-base-index").toNat
      let index := (base + (w.panes.map Pane.id).idxOf p.id) % (2^32)
      return Panes.message st
        (bytes "respawn pane failed: pane " ++ s.name ++ bytes ":" ++ numbered l.index ++
          bytes "." ++ numbered index ++ bytes " still active")
    let some request := respawnRequest g st inv cmd s p
      | return Panes.outside st "respawn directory format"
    let restart := respawned g s st request
    let next := restart p
    return respawnResult (replaceWindow st (Panes.modifyPane w p.id restart)) false cmd next

def singlePaneWindow (w : Window) (p : Pane) : Window :=
  let size := Formats.floatingWindowSize w
  { w with
    layout := { w.layout with
      root := .pane p.id size.1 size.2
      paneOrder := some [p.id] }
    focus := { active := p.id, last := [] }
    panes := [p]
    zoom := none
    floating := none
    tiledZOrder := none
    tiledOrderValid := by simp }

def retirePaneRecords (st : State) (w : Window) (p : Pane) : State :=
  let ids := w.panes.map Pane.id
  let keep := fun id => id == p.id || !ids.contains id
  { st with
    marked := st.marked.filter (fun m => keep m.pane)
    displacedMark := st.displacedMark.filter (fun m => keep m.pane)
    paneHistory := st.paneHistory.filter (fun x => keep x.1)
    scrollbarStyles := st.scrollbarStyles.filter (fun x => keep x.1)
    floatOverZoom := st.floatOverZoom.filter keep }

def keepPane (st : State) (w : Window) (p : Pane) : State :=
  let (point, st) := freshActivePoint st
  let next := replaceWindow (retirePaneRecords st w p) (singlePaneWindow w { p with activePoint := point })
  { next with options := { next.options with
    panes := next.options.panes.filter (fun x => x.window != w.id || x.id == p.id) } }

def respawnWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  Panes.withWindow g st inv cmd .window fun t w => Id.run do
    let some s := t.session >>= sessionById st | return Panes.silentError st
    let some l := t.link >>= fun r => linkAt s r.index | return Panes.silentError st
    if !has cmd 'k' && w.panes.any liveProcess then
      return Panes.message st
        (bytes "respawn window failed: window " ++ s.name ++ bytes ":" ++ numbered l.index ++ bytes " still active")
    if w.zoom.isSome || w.floating.any (·.modal.isSome) then
      return Panes.outside st "respawn window layout"
    let some p := w.panes.head? | return Panes.silentError st
    let some request := respawnRequest g st inv cmd s p
      | return Panes.outside st "respawn directory format"
    let next := respawned g s st request p
    let kept := keepPane st w next
    let result := respawnResult kept true cmd next
    if result.status != .ok then return result
    let (selected, events) := Groups.selectSlot kept s l.index
    let (synced, links) := Groups.syncFrom selected s.id
    return { result with state := synced, events := result.events ++ (events ++ links).map (bytes ∘ Groups.Event.name) }

def promptLines (kind : String) (history : List Bytes) : List Bytes :=
  [bytes ("History for " ++ kind ++ ":"), []] ++
    (history.zipIdx 1).map (fun (line, index) => numbered index ++ bytes ": " ++ Parse.Lex.cString line) ++ [[]]

def promptHistory (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) (clear : Bool) : Step :=
  let kind := (flag cmd 'T').map Parse.Lex.cString
  if kind.any (fun k => k != bytes "command" && k != bytes "search") then
    Panes.message st (bytes "invalid type: " ++ kind.getD [])
  else
    let command := kind.all (· == bytes "command")
    let search := kind.all (· == bytes "search")
    let hook := if clear then "after-clear-prompt-history" else "after-show-prompt-history"
    let events := Sessions.automaticHook g st inv {} hook
    if clear then
      Panes.success { st with promptHistory := {
        command := if command then [] else st.promptHistory.command
        search := if search then [] else st.promptHistory.search } } events
    else if (Clients.callingClient st inv).any (fun c => !c.control && c.session.isSome) then
      Panes.outside st "prompt history terminal output"
    else { Panes.success st events with lines :=
      (if command then promptLines "command" st.promptHistory.command else []) ++
      (if search then promptLines "search" st.promptHistory.search else []) }

def suspendClient (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  match Clients.lookupClient g st inv (flag cmd 't') with
  | .error err => Panes.message st err
  | .ok (_, c) =>
    if c.session.isNone || c.accessExit.isSome ||
        ["dead", "suspended", "exit"].any (Clients.clientHas c) then Panes.success st
    else Panes.outside st "client suspend signal"

def handled (name : Bytes) : Bool :=
  ["clear-history", "respawn-pane", "respawn-window", "clear-prompt-history",
    "show-prompt-history", "suspend-client"].any (fun n => bytes n == name)

def perform (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  let inv := Sessions.withLiveTarget st inv
  if (Clients.callingClient st inv).any (fun c => Clients.clientHas c "read-only") then
    Panes.message st (bytes "client is read-only")
  else match Panes.textOf (entryName cmd) with
  | "clear-history" => clearHistory g st inv cmd
  | "respawn-pane" => respawnPane g st inv cmd
  | "respawn-window" => respawnWindow g st inv cmd
  | "clear-prompt-history" => promptHistory g st inv cmd true
  | "show-prompt-history" => promptHistory g st inv cmd false
  | "suspend-client" => suspendClient g st inv cmd
  | _ => Panes.outside st "command implementation"

def run (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  let result := perform g st inv cmd
  if result.status == .error then { result with events := result.events ++ [bytes "command-error"] }
  else result

end Tmuxspec.Server.Maintenance
