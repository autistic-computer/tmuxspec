import Tmuxspec.Server.Events
import Tmuxspec.Server.ExecQueue
import Tmuxspec.Server.SessionsExamples

namespace Tmuxspec.Server.Events

open Parse (bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def fixtureGiven : Given := Sessions.standIn

def origin : Invocation := { client := some 0 }

def parseWords (args : List String) : Option Parse.Cmd :=
  match Sessions.flatArgv (args.map bytes) with
  | .ok [cmd] => some cmd
  | _ => none

def sceneStep (st : State) (args : List String) (inv : Invocation := origin)
    (g : Given := fixtureGiven) : Option Step := do
  let cmd ← parseWords args
  runCommand g st inv cmd

def setup (st : State) (args : List String) (inv : Invocation := origin) : State :=
  match sceneStep st args inv with
  | some step => if step.status == .ok then step.state else st
  | none => st

def addClient (st : State) (name : String) (sid : Option Nat) : State :=
  let st := { st with clients := st.clients ++ [{ name := bytes name, session := sid }] }
  (sid.bind (sessionById st)).elim st fun s =>
    replaceSession st { s with attached := s.attached + 1 }

def fixtureB : State :=
  let st := initial fixtureGiven workedStartup
  let st := setup st ["new-session", "-d", "-s", "main", "-x", "80", "-y", "24"] {}
  addClient (Sessions.putOption st .globalWindow "automatic-rename" (.number 0))
    "client-40001" (some 0)

def fixtureW (st : State) : State :=
  setup st ["new-window", "-d", "-E", "-t", "main:1", "-n", "spare"]

def fixtureH : State := setup fixtureB ["split-window", "-h", "-E", "-t", "%0"]

def fixtureO : State :=
  setup fixtureB ["new-session", "-d", "-s", "other", "-x", "80", "-y", "24", "-n", "peer", "exec cat"]

def fixtureD : State := addClient fixtureO "client-40002" (some 1)

def fixtureU (st : State) : State := addClient st "client-40002" none

def sample (st : State) (args : List String) (inv : Invocation := origin)
    (control : Control := {}) (g : Given := fixtureGiven) : Option (List (Nat × Bytes)) := do
  let cmd ← parseWords args
  let step ← runCommand g st inv cmd
  let (_, lines) ← transcript g st inv cmd step 11 { control with number := 26 }
  return lines.map fun (idx, lines) => (idx, wire lines)

def expected (issuer : Nat) (flags close : String) (inside after : List String)
    (other : List String := []) (clients : List Nat := [0]) : Option (List (Nat × Bytes)) :=
  some (clients.map fun idx =>
    let lines := if idx == issuer then ["%begin 11 27 " ++ flags] ++ inside ++
      [close ++ " 11 27 " ++ flags] ++ after else other
    (idx, wire (lines.map bytes)))

def forkGiven : Given := { fixtureGiven with panePid := fun _ => 0 }

example : sample fixtureB ["new-session", "-d", "-s", "other", "-x", "80", "-y", "24", "-n", "peer", "-P", "-F", "#{session_id}", "exec cat"] =
    expected 0 "1" "%end" ["$1"]
      ["%unlinked-window-add @1", "%sessions-changed"] := by decide +kernel

example : sample fixtureB ["new-session", "-d", "-s", "main"] =
    expected 0 "1" "%error" ["duplicate session: main"]
      [] := by decide +kernel

example : sample fixtureO ["kill-session", "-t", "other"] =
    expected 0 "1" "%end" []
      ["%sessions-changed", "%unlinked-window-close @1"] := by decide +kernel

example : sample fixtureB ["kill-session", "-C", "-t", "main"] =
    expected 0 "1" "%end" []
      [] := by decide +kernel

example : sample fixtureB ["rename-session", "-t", "main", "work"] =
    expected 0 "1" "%end" []
      ["%session-renamed $0 work"] := by decide +kernel

example : sample fixtureB ["rename-session", "-t", "main", "main"] =
    expected 0 "1" "%end" []
      [] := by decide +kernel

example : sample fixtureB ["new-window", "-E", "-t", "main:1", "-n", "spare", "-P", "-F", "#{window_id}"] =
    expected 0 "1" "%end" ["@1"]
      ["%session-window-changed $0 @1", "%window-add @1"] := by decide +kernel

example : sample fixtureB ["new-window", "-d", "-E", "-t", "main:1", "-n", "spare"] =
    expected 0 "1" "%end" []
      ["%window-add @1"] := by decide +kernel

example : sample fixtureB ["new-window", "-kd", "-E", "-t", "main:0", "-n", "replacement"] =
    expected 0 "1" "%end" []
      ["%window-close @0", "%window-add @1"] := by decide +kernel

example : sample (fixtureW fixtureB) ["new-window", "-S", "-t", "main:1"] =
    expected 0 "1" "%end" []
      ["%session-window-changed $0 @1"] := by decide +kernel

example : sample (fixtureW fixtureB) ["kill-window", "-t", "main:1"] =
    expected 0 "1" "%end" []
      ["%window-close @1"] := by decide +kernel

example : sample (setup (fixtureW fixtureB) ["select-window", "-t", "main:1"]) ["kill-window", "-t", "main:1"] =
    expected 0 "1" "%end" []
      ["%session-window-changed $0 @0", "%window-close @1"] := by decide +kernel

example : sample fixtureB ["unlink-window", "-t", "main:0"] =
    expected 0 "1" "%error" ["window only linked to one session"]
      [] := by decide +kernel

example : sample (fixtureW fixtureB) ["unlink-window", "-k", "-t", "main:1"] =
    expected 0 "1" "%end" []
      ["%window-close @1"] := by decide +kernel

example : sample (setup fixtureD ["link-window", "-d", "-s", "main:0", "-t", "other:1"]) ["unlink-window", "-t", "other:1"] =
    expected 0 "1" "%end" []
      ["%window-close @0"] ["%window-close @0"] [0, 1] := by decide +kernel

example : sample fixtureD ["link-window", "-d", "-s", "other:0", "-t", "main:1"] =
    expected 0 "1" "%end" []
      ["%window-add @1"] ["%window-add @1"] [0, 1] := by decide +kernel

example : sample fixtureD ["link-window", "-d", "-s", "main:0", "-t", "other:1"] =
    expected 0 "1" "%end" []
      ["%window-add @0"] ["%window-add @0"] [0, 1] := by decide +kernel

example : sample (fixtureW fixtureB) ["move-window", "-d", "-s", "main:1", "-t", "main:3"] =
    expected 0 "1" "%end" []
      ["%window-add @1", "%window-close @1"] := by decide +kernel

example : sample (setup fixtureB ["new-window", "-d", "-E", "-t", "main:4", "-n", "gap"]) ["move-window", "-r", "-t", "main"] =
    expected 0 "1" "%end" []
      [] := by decide +kernel

example : sample (fixtureW fixtureB) ["swap-window", "-s", "main:0", "-t", "main:1"] =
    expected 0 "1" "%end" []
      [] := by decide +kernel

example : sample (fixtureW fixtureB) ["swap-window", "-d", "-s", "main:0", "-t", "main:1"] =
    expected 0 "1" "%end" []
      ["%session-window-changed $0 @0"] := by decide +kernel

example : sample fixtureD ["rename-window", "-t", "other:0", "renamed"] =
    expected 0 "1" "%end" []
      ["%unlinked-window-renamed @1 renamed"] ["%window-renamed @1 renamed"] [0, 1] := by decide +kernel

example : sample (fixtureW fixtureB) ["rename-window", "-t", "main:1", "spare"] =
    expected 0 "1" "%end" []
      ["%window-renamed @1 spare"] := by decide +kernel

example : sample (fixtureW fixtureB) ["select-window", "-t", "main:1"] =
    expected 0 "1" "%end" []
      ["%session-window-changed $0 @1"] := by decide +kernel

example : sample fixtureB ["select-window", "-t", "main:0"] =
    expected 0 "1" "%end" []
      [] := by decide +kernel

example : sample (fixtureW fixtureB) ["next-window", "-t", "main"] =
    expected 0 "1" "%end" []
      ["%session-window-changed $0 @1"] := by decide +kernel

example : sample (fixtureW fixtureB) ["previous-window", "-t", "main"] =
    expected 0 "1" "%end" []
      ["%session-window-changed $0 @1"] := by decide +kernel

example : sample (setup (fixtureW fixtureB) ["select-window", "-t", "main:1"]) ["last-window", "-t", "main"] =
    expected 0 "1" "%end" []
      ["%session-window-changed $0 @0"] := by decide +kernel

example : sample fixtureB ["next-window", "-t", "main"] =
    expected 0 "1" "%error" ["no next window"]
      [] := by decide +kernel

example : sample fixtureB ["split-window", "-h", "-E", "-t", "%0", "-P", "-F", "#{pane_id}"] =
    expected 0 "1" "%end" ["%1"]
      ["%window-pane-changed @0 %1", "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"] := by decide +kernel

example : sample fixtureB ["split-window", "-hd", "-E", "-t", "%0"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"] := by decide +kernel

example : sample fixtureH ["kill-pane", "-a", "-t", "%0"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *", "%window-pane-changed @0 %0"] := by decide +kernel

example : sample fixtureH ["kill-pane", "-t", "%0"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 b25e,80x24,0,0,1 b25e,80x24,0,0,1 *"] := by decide +kernel

example : sample (fixtureW fixtureB) ["kill-pane", "-t", "%1"] =
    expected 0 "1" "%end" []
      ["%window-close @1"] := by decide +kernel

example : sample fixtureH ["select-pane", "-t", "%0"] =
    expected 0 "1" "%end" []
      ["%window-pane-changed @0 %0"] := by decide +kernel

example : sample fixtureH ["select-pane", "-t", "%0", "-T", "title"] =
    expected 0 "1" "%end" []
      [] := by decide +kernel

example : sample fixtureH ["select-pane", "-t", "%0", "-m"] =
    expected 0 "1" "%end" []
      [] := by decide +kernel

example : sample (setup fixtureH ["select-pane", "-m", "-t", "%0"]) ["select-pane", "-M", "-t", "%0"] =
    expected 0 "1" "%end" []
      [] := by decide +kernel

example : sample fixtureH ["last-pane", "-t", "main:0"] =
    expected 0 "1" "%end" []
      ["%window-pane-changed @0 %0"] := by decide +kernel

example : sample fixtureH ["swap-pane", "-s", "%1", "-t", "%0"] =
    expected 0 "1" "%end" []
      ["%window-pane-changed @0 %0", "%layout-change @0 0209,80x24,0,0{40x24,0,0,1,39x24,41,0,0} 0209,80x24,0,0{40x24,0,0,1,39x24,41,0,0} *"] := by decide +kernel

example : sample fixtureH ["rotate-window", "-t", "main:0"] =
    expected 0 "1" "%end" []
      ["%window-pane-changed @0 %0"] := by decide +kernel

example : sample fixtureH ["break-pane", "-d", "-s", "%1", "-t", "main:1", "-n", "moved"] =
    expected 0 "1" "%end" []
      ["%window-pane-changed @0 %0", "%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *", "%window-add @1"] := by decide +kernel

example : sample fixtureB ["break-pane", "-d", "-s", "%0", "-t", "main:1"] =
    expected 0 "1" "%end" []
      ["%window-add @0", "%session-window-changed $0 @0", "%window-close @0"] := by decide +kernel

example : sample (fixtureW fixtureB) ["join-pane", "-dh", "-s", "%1", "-t", "%0"] =
    expected 0 "1" "%end" []
      ["%window-close @1", "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"] := by decide +kernel

example : sample (fixtureW fixtureH) ["move-pane", "-dh", "-s", "%1", "-t", "%2"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *", "%window-pane-changed @0 %0", "%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *", "%layout-change @1 820d,80x24,0,0{40x24,0,0,2,39x24,41,0,1} 820d,80x24,0,0{40x24,0,0,2,39x24,41,0,1} "] := by decide +kernel

example : sample fixtureH ["resize-pane", "-t", "%0", "-x", "30"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 7d15,80x24,0,0{30x24,0,0,0,49x24,31,0,1} 7d15,80x24,0,0{30x24,0,0,0,49x24,31,0,1} *", "%layout-change @0 7d15,80x24,0,0{30x24,0,0,0,49x24,31,0,1} 7d15,80x24,0,0{30x24,0,0,0,49x24,31,0,1} *"] := by decide +kernel

example : sample fixtureH ["resize-pane", "-t", "%0", "-x", "30", "-R", "nope"] =
    expected 0 "1" "%error" ["adjustment invalid"]
      ["%layout-change @0 7d15,80x24,0,0{30x24,0,0,0,49x24,31,0,1} 7d15,80x24,0,0{30x24,0,0,0,49x24,31,0,1} *"] := by decide +kernel

example : sample fixtureB ["resize-window", "-t", "main:0", "-x", "90", "-y", "30"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 a49d,90x30,0,0,0 a49d,90x30,0,0,0 *"] := by decide +kernel

example : sample fixtureB ["resize-window", "-t", "main:0", "-x", "80", "-y", "24"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *"] := by decide +kernel

example : sample fixtureH ["select-layout", "-t", "main:0", "even-horizontal"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *", "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"] := by decide +kernel

example : sample fixtureH ["next-layout", "-t", "main:0"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *", "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"] := by decide +kernel

example : sample (setup fixtureH ["select-layout", "-t", "main:0", "even-vertical"]) ["previous-layout", "-t", "main:0"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *", "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"] := by decide +kernel

example : sample fixtureB ["select-layout", "-E", "-t", "main:0"] =
    expected 0 "1" "%end" []
      ["%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *"] := by decide +kernel

example : sample (fixtureU fixtureB) ["rename-session", "-t", "main", "work"] =
    expected 0 "1" "%end" []
      ["%session-renamed $0 work"] ["%session-renamed $0 work"] [0, 1] := by decide +kernel

example : sample (fixtureU fixtureB) ["new-window", "-d", "-E", "-t", "main:1", "-n", "spare"] =
    expected 0 "1" "%end" []
      ["%window-add @1"] [] [0, 1] := by decide +kernel

example : sample (fixtureU fixtureB) ["new-session", "-d", "-s", "other", "-x", "80", "-y", "24", "-n", "peer", "exec cat"] =
    expected 0 "1" "%end" []
      ["%unlinked-window-add @1", "%sessions-changed"] ["%sessions-changed"] [0, 1] := by decide +kernel

example : sample (fixtureU fixtureB) ["split-window", "-h", "-E", "-t", "%0"] =
    expected 0 "1" "%end" []
      ["%window-pane-changed @0 %1", "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"] ["%window-pane-changed @0 %1"] [0, 1] := by decide +kernel

example : sample (fixtureU (fixtureW fixtureB)) ["select-window", "-t", "main:1"] =
    expected 0 "1" "%end" []
      ["%session-window-changed $0 @1"] ["%session-window-changed $0 @1"] [0, 1] := by decide +kernel

example : sample (fixtureU fixtureB) ["rename-session", "-t", "main", "work"] { client := some 1 } { fromControlInput := false, startup := true } =
    expected 1 "0" "%end" []
      ["%session-renamed $0 work", "%exit"] ["%session-renamed $0 work"] [0, 1] := by decide +kernel

example : sample fixtureB ["select-layout", "-E", "-t", "main:0"] origin { newLayouts := [0] } =
    expected 0 "1" "%end" []
      ["%layout-change @0 {\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}} {\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}} *"] := by decide +kernel

example : sample fixtureB ["new-window", "-d", "-t", "main:1"] origin {} forkGiven =
    expected 0 "1" "%error" ["create window failed: fork failed: Resource temporarily unavailable"]
      [] := by decide +kernel

def spareOther (st : State) : State :=
  setup st ["new-window", "-d", "-t", "other:", "cat", "-"]

example : sample (spareOther fixtureO) ["kill-session", "-t", "other"] =
    expected 0 "1" "%end" []
      ["%sessions-changed", "%unlinked-window-close @1", "%unlinked-window-close @2"] :=
  by decide +kernel

example :
    sample (setup (spareOther (spareOther fixtureO))
      ["link-window", "-d", "-s", "main:0", "-t", "other:3"]) ["kill-session", "-t", "other"] =
    expected 0 "1" "%end" [] ["%sessions-changed", "%unlinked-window-close @2",
      "%unlinked-window-close @3", "%window-close @0", "%unlinked-window-close @1"] :=
  by decide +kernel

def capture (st : State) (args : List String) (catalog : Options.Catalog := fixtureGiven.catalog) :
    Option (List (Nat × Bytes)) := do
  let cmd ← parseWords args
  let params : Exec.Params := { catalog }
  let full : Exec.Full := { state := st }
  let outcome := if args.head? == some "kill-session" then Exec.runClients params full origin cmd
    else (Exec.jsonLayout params full origin cmd).elim (Exec.beyond "layout") (Exec.runJson full)
  let .step result := outcome | none
  let guard : Guard := ⟨0, 27, true⟩
  let lines := framed guard (Exec.asStep result) []
  return lines.map (0, ·) ++ Exec.noteLines params full { number := 27 } origin cmd result

def fixtureDetachCatalog : Options.Catalog :=
  let catalog := fixtureGiven.catalog
  let row : Options.Row :=
    { (default : Options.Row) with
      name := bytes "detach-on-destroy"
      session := true
      type := .choice
      defaultNum := 1 }
  { catalog with rows := catalog.rows.push row }

example :
    capture (Sessions.putOption fixtureD (.session 1) "detach-on-destroy" (.number 1))
      ["kill-session", "-t", "other"] fixtureDetachCatalog =
    some [(0, bytes "%begin 0 27 1"), (0, bytes "%end 0 27 1"),
      (0, bytes "%sessions-changed"), (0, bytes "%unlinked-window-close @1"),
      (0, bytes "%client-detached client-40002"), (1, bytes "%exit")] :=
  by decide +kernel

def currentJsonLayout : String :=
  "{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}"

example :
    capture { fixtureB with clients := fixtureB.clients.map fun c =>
      { c with flags := bytes "new-layouts" :: c.flags } }
      ["select-layout", currentJsonLayout] =
    some [(0, bytes "%begin 0 27 1"), (0, bytes "%end 0 27 1"),
      (0, bytes ("%layout-change @0 " ++ currentJsonLayout ++ " " ++ currentJsonLayout ++ " *"))] :=
  by decide +kernel

end Tmuxspec.Server.Events
