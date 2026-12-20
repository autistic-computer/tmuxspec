import Tmuxspec.Server.HooksCases
import Tmuxspec.Server.QueueInvariant

namespace Tmuxspec.Server.Queue.RoundCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def fixture : QState :=
  { HookCases.fixture with state := { HookCases.fixture.state with
    clients := HookCases.fixture.state.clients ++
      [{ (Cases.client "B" (some 0)) with control := true }] } }

def runFor (q : QState) (id : Nat) (text : String) : Result :=
  let queue := { q.queue with output := [], replies := [], notices := [] }
  runText HookCases.params { q with queue } (some id) (bytes text)

def waiting (text : String) : QState :=
  match runFor fixture 1 text with
  | .blocked q => q
  | _ => fixture

def released (waitingText signal : String) : List Bytes :=
  HookCases.lines (runFor (waiting waitingText) 0 signal)

example : HookCases.lines (runFor fixture 0 "wait-for -El not-an-event") =
    [bytes "invalid event: not-an-event"] := by decide +kernel

example : HookCases.lines (runFor fixture 0 "wait-for -Ew no-one @release") =
    [bytes "waiter no-one not found"] := by decide +kernel

example : released "wait-for -ELS @release; display -p RELEASED" "wait-for -S @release" =
    [] := by decide +kernel

example : released "wait-for -ELS @release; display -p RELEASED" "wait-for -El @release" =
    [bytes "B"] := by decide +kernel

example : released "wait-for -EvF '0' @release; display -p RELEASED" "set-hook -E @release" =
    [bytes "client=A", bytes "event=@release", bytes "pane=%0", bytes "session=$0", bytes "window=@0",
      bytes "window_index=0"] := by decide +kernel

example : released "wait-for -EvF '#{==:#{event},@release}' @release; display -p RELEASED"
    "set-hook -E @release" =
    [bytes "client=A", bytes "event=@release", bytes "pane=%0", bytes "session=$0", bytes "window=@0",
      bytes "window_index=0", bytes "RELEASED"] := by decide +kernel

example : released "wait-for -E @release; display -p RELEASED" "wait-for -Ew B @release" =
    [bytes "RELEASED"] := by decide +kernel

example : released "wait-for -Ev after-rename-session; display -p AFTER" "rename-session renamed" =
    [bytes "argument_0=renamed", bytes "arguments=renamed", bytes "event=after-rename-session",
      bytes "AFTER"] := by decide +kernel

example : released "wait-for -E @release; display -p RELEASED"
    "set-hook -g @outer 'set-hook -E @release'; set-hook -E @outer" =
    [bytes "RELEASED"] := by decide +kernel

example : released "wait-for -EF '#{==:#{command},wait-for}' @release; display -p COMMAND"
    "set-hook -E @release" = [bytes "COMMAND"] := by decide +kernel

example : released "wait-for -EF '#{session_name}' @release; display -p SESSION"
    "set-hook -E @release" = [] := by decide +kernel

def lockFixture : QState :=
  match runFor fixture 1 "wait-for -L mutex; wait-for -L mutex" with
  | .blocked q => q
  | _ => fixture

example : (get (clientLost lockFixture.queue 1).channels (bytes "mutex")).map Channel.locked =
    some true := by decide +kernel

example : HookCases.lines (runFor { lockFixture with queue := clientLost lockFixture.queue 1 } 0
    "wait-for -l mutex; wait-for -U mutex; wait-for -U mutex") =
    [bytes "channel mutex not locked"] := by decide +kernel

def tree : SourceTree :=
  { files :=
    [("/cfg[dir]/b.conf", "display -p 'b:#{current_file}'\n"),
     ("/cfg[dir]/a.conf", "display -p 'a:#{current_file}'\n"),
     ("/cfg[dir]/.hidden.conf", "display -p hidden\n"),
     ("/cfg[dir]/sub/c.conf", "display -p 'c:#{current_file}'\n"),
     ("/cfg[dir]/nested", "source-file sub/*.conf\n"),
     ("/cfg[dir]/broken", "definitely-unknown-tmux-command\n")].map
      (fun (name, contents) => (bytes name, .ok (bytes contents))) }

def sourced (text : String) : List Bytes :=
  let p := { HookCases.params with sourceTree := some tree, cwd := fun _ _ => some (bytes "/cfg[dir]") }
  HookCases.lines (runText p fixture (some 0) (bytes text))

example : sourced "source-file ./nested" =
    [bytes "c:/cfg[dir]/sub/c.conf"] := by decide +kernel

example : sourced "source-file .*.conf" = [bytes "hidden"] := by decide +kernel

example : sourced "source-file -q missing*" = [] := by decide +kernel

example : sourced "source-file missing*" = [bytes "No such file or directory: missing*"] := by decide +kernel

example : sourced "source-file -Fn '#{session_name}*'" =
    [bytes "No such file or directory: main*"] := by decide +kernel

example : sourced "source-file -nv a*.conf" = [] := by decide +kernel

example : sourced "source-file sub/" = [bytes "Is a directory: /cfg[dir]/sub/"] := by decide +kernel

example : sourced "source-file a.conf/" = [bytes "a:/cfg[dir]/a.conf"] := by decide +kernel

example : sourced "source-file a*.conf/" =
    [bytes "No such file or directory: a*.conf/"] := by decide +kernel

example : sourced "source-file sub//c*.conf" = [bytes "c:/cfg[dir]/sub//c.conf"] := by decide +kernel

example : sourced "source-file '[.]*.conf'" =
    [bytes "No such file or directory: [.]*.conf"] := by decide +kernel

example : sourced "source-file ''" = [bytes "Is a directory: /cfg[dir]/"] := by decide +kernel

end Tmuxspec.Server.Queue.RoundCases
