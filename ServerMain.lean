import Tmuxspec.Server.ExecExe
import Tmuxspec.Format.WidthTable

namespace ServerMain

open Tmuxspec.Server
open Tmuxspec.Server.Exec
open Tmuxspec.Parse (bytes)

def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

def hex (value : Bytes) : String :=
  if value.isEmpty then "-"
  else String.ofList (value.flatMap fun byte =>
    [hexDigit (byte.toNat / 16), hexDigit (byte.toNat % 16)])

def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def hexPairs : List Char → List UInt8 → Option Bytes
  | [], acc => some acc.reverse
  | high :: low :: rest, acc => do
    let byte := (← hexValue high) * 16 + (← hexValue low)
    hexPairs rest (byte.toUInt8 :: acc)
  | _, _ => none

def decode (value : String) : Option Bytes :=
  if value == "-" then some [] else hexPairs value.toList []

def text (value : Bytes) : String :=
  (String.fromUTF8? (ByteArray.mk value.toArray)).getD ("hex " ++ hex value)

def terminalEffect : Locks.TerminalEffect → String
  | .stop => "stop"
  | .smcup => "smcup"
  | .clear => "clear"
  | .e3 => "e3"
  | .lock payload => "lock " ++ hex payload
  | .start => "start"
  | .redraw => "redraw"

def render (outcome : Outcome) (notices : List (Nat × Bytes) := []) : String :=
  match outcome with
  | .outside reason => "outside " ++ text reason
  | .rejected check => "rejected " ++ rejectionTag check
  | .step result =>
    let k := result.lines.length
    let header := match result.status with
      | .ok => s!"ok {k}"
      | .error => s!"error {k} {hex (result.error.getD [])}"
    let sent := result.sent.map fun (id, data) => s!"sent {id} {hex data}"
    let notes := notices.map fun (id, line) => s!"note {id} {hex line}"
    let terminal := result.terminal.map fun (id, effect) => s!"terminal {id} {terminalEffect effect}"
    let exits := result.accessExits.map fun (id, code, reason) => s!"exit {id} {code} {hex reason}"
    let raw := if result.rawStdout then ["stdout-raw"] else []
    String.intercalate "\n" ([header] ++ result.lines.map hex ++ sent ++ terminal ++ exits ++ notes ++ raw ++ ["."])

def coverageLines : List String :=
  coverage.zipWith (fun (name, row) (entry : Tmuxspec.Parse.Entry) =>
    let alias := (entry.alias.map text).getD "-"
    match row with
    | .modelled => s!"{name} {alias} modelled"
    | .partly forms => s!"{name} {alias} partly {String.intercalate ", " forms}"
    | .outside reason => s!"{name} {alias} outside {reason.text}") Tmuxspec.Parse.table.toList

def environmentLines (env : Env.Environment) : List String :=
  env.toList.map fun (key, entry) =>
    let value := entry.value.map (fun value => reprStr (text value.data)) |>.getD "removed"
    let hidden := if entry.hidden then " (hidden)" else ""
    s!"  {text key.data} = {value}{hidden}"

def dump (full : Full) : String :=
  let sessionEnv := full.environment.sessions.toList.flatMap fun (id, env) =>
    s!"environment ${id}" :: environmentLines env
  let buffers := full.buffers.records.map fun row =>
    s!"  {reprStr (text row.name)} {reprStr row.kind} order {row.order} created {row.created} hex {hex row.data}"
  String.intercalate "\n" ([reprStr full.state, "global environment"] ++
    environmentLines full.environment.global ++ sessionEnv ++
    [s!"buffers, next index {full.buffers.nextIndex}, next order {full.buffers.nextOrder}"] ++
    buffers ++ ["."])

def index (value : String) : Option (Option Nat) :=
  if value == "-" then some none else value.toNat?.map some

def path (value : String) : Option (Option Bytes) :=
  if value == "-" then some none else (decode value).map some

def request : List String → Option Request
  | "reset" :: shell :: editor :: environment => do
    let editor ← if editor == "none" then some none else (decode editor).map some
    return .reset (← decode shell) editor 0 (← environment.mapM decode)
  | ["reset-owner", shell, editor, owner] => do
    let editor ← if editor == "none" then some none else (decode editor).map some
    return .reset (← decode shell) editor (← owner.toNat?)
  | ["client", name, session] => do return .client (← decode name) (← index session)
  | ["client-bytes", name, session] => do return .client (← decode name) (← index session) false
  | ["accept", name, session, uid, gid, kind] => do
    let control ← if kind == "control" then some true else if kind == "terminal" then some false else none
    return .client (← decode name) (← index session) true
      { uid := some (← uid.toNat?), gid := ← index gid, control }
  | ["account", kind, id, name] => do
    let group ← if kind == "group" then some true else if kind == "user" then some false else none
    return .account group (← id.toNat?) (← decode name)
  | ["lock-activity", session, now] => do return .lockEvent (.activity (← session.toNat?) (← now.toNat?))
  | ["lock-expire", session, now] => do return .lockEvent (.expire (← session.toNat?) (← now.toNat?))
  | ["unlock", client, now, kind, length] => do
    let live ← if kind == "live" then some true else if kind == "dead" then some false else none
    return .lockEvent (.unlock (← client.toNat?) (← now.toNat?) live (← length.toNat?))
  | ["alert-activity", pane] => do return .alert (.activity (← pane.toNat?))
  | ["alert-bell", pane] => do return .alert (.bell (← pane.toNat?))
  | ["alert-tick", seconds] => do return .alert (.tick (← seconds.toNat?))
  | ["disconnect", client] => do return .disconnect (← client.toNat?)
  | ["event", name] => do return .submitEvents [{ name := ← decode name }]
  | ["caller", client, directory, home] => do return .caller (← index client) (← path directory) (← path home)
  | "caller-env" :: client :: assignments => do return .callerEnv (← index client) (← assignments.mapM decode)
  | "run" :: client :: arguments => do return .run (← index client) (← arguments.mapM decode)
  | ["text", client, input] => do return .text (← index client) (← decode input)
  | ["file", path, contents] => do return .file (← decode path) (← decode contents)
  | "shell" :: command :: status :: output => do
    return .shell (← decode command) (← status.toNat?) (← output.mapM decode)
  | ["notes", "on"] => some (.notes true)
  | ["notes", "off"] => some (.notes false)
  | ["state"] => some .state
  | ["coverage"] => some .coverage
  | _ => none

def renderReply : Reply → String
  | .ok => "ok"
  | .client id => s!"ok {id}"
  | .command result notices => render (.step result) notices
  | .outside reason => render (.outside reason)
  | .rejected check => render (.rejected check)
  | .state full => dump full
  | .coverage => String.intercalate "\n" coverageLines
  | .bad => "bad"

partial def loop (stdin stdout : IO.FS.Stream) (exe : Exe) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let fields := line.splitOn " " |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let (exe, reply) := executableStep exe ((request fields).getD .bad)
  stdout.putStrLn (renderReply reply)
  stdout.flush
  loop stdin stdout exe

end ServerMain

def main : IO Unit := do
  ServerMain.loop (← IO.getStdin) (← IO.getStdout)
    (Tmuxspec.Server.Exec.boot { formatWidths := Tmuxspec.Format.referenceWidths })
