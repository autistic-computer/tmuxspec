import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer
import Tmuxspec.Server.ExecExe
import Tmuxspec.Server.SizesCases

namespace Tmuxspec.Server.Sizes.Replay

open Lean (Json toJson)

def script : String := r###"
import json
import os
import pathlib
import select
import subprocess
import sys
import tempfile
import time
import uuid

class Connection:
    def __init__(self, process):
        self.process = process
        self.buffer = b""
    def read(self, before_guard=False):
        lines = []
        current = None
        end = time.monotonic() + 8
        while time.monotonic() < end:
            if b"\n" not in self.buffer:
                if not select.select([self.process.stdout], [], [], 0.25)[0]:
                    continue
                block = os.read(self.process.stdout.fileno(), 65536)
                if not block:
                    raise RuntimeError(("closed", lines, self.process.stderr.read()))
                self.buffer += block
                continue
            raw, self.buffer = self.buffer.split(b"\n", 1)
            line = raw.decode().rstrip("\r")
            if current is None:
                if line.startswith("%begin "):
                    current = line[7:]
                elif before_guard:
                    lines.append(line)
                continue
            if line in ("%end " + current, "%error " + current):
                return ("ok" if line.startswith("%end ") else "error", lines)
            lines.append(line)
        raise RuntimeError(("timeout", lines))
    def send(self, command, before_guard=False):
        self.process.stdin.write((command + "\n").encode())
        self.process.stdin.flush()
        return self.read(before_guard)
    def close(self):
        try:
            self.process.stdin.close()
        except Exception:
            pass
        if self.process.poll() is None:
            self.process.terminate()
        try:
            self.process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait(timeout=5)

class Server:
    def __enter__(self):
        self.temp = tempfile.TemporaryDirectory()
        self.home = pathlib.Path(self.temp.name, "home")
        self.home.mkdir()
        self.tmp = pathlib.Path(self.temp.name, "tmp")
        self.tmp.mkdir()
        self.args = ["tmux", "-L", "sizes-" + uuid.uuid4().hex, "-f", "/dev/null"]
        self.env = dict(os.environ, HOME=str(self.home), TMUX_TMPDIR=str(self.tmp), TERM="xterm-256color")
        self.env.pop("TMUX", None)
        self.env.pop("TMUX_PANE", None)
        self.conns = []
        return self
    def __exit__(self, *args):
        subprocess.run(self.args + ["kill-server"], env=self.env, stdin=subprocess.DEVNULL, capture_output=True)
        for c in self.conns:
            c.close()
        self.temp.cleanup()
    def cli(self, *args):
        p = subprocess.run(self.args + list(args), env=self.env, stdin=subprocess.DEVNULL,
                           capture_output=True, text=True, timeout=5)
        return ("ok" if p.returncode == 0 else "error", (p.stdout if p.returncode == 0 else p.stderr).splitlines())
    def control(self, session, flags=None):
        args = self.args + ["-C", "attach", "-t", session]
        if flags is not None:
            args += ["-f", flags]
        p = subprocess.Popen(args, env=self.env,
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0)
        c = Connection(p)
        self.conns.append(c)
        assert c.read()[0] == "ok"
        return c

def fmt(server, target, spec):
    st, lines = server.cli("display-message", "-p", "-t", target, spec)
    assert st == "ok" and len(lines) == 1, (target, spec, st, lines)
    return lines[0]

def win_size(server, target):
    raw = fmt(server, target, "#{window_width} #{window_height}")
    w, h = raw.split()
    return [int(w), int(h)]

def win_manual(server, target):
    raw = fmt(server, target, "#{window_width} #{window_height} #{window_manual_width} #{window_manual_height}")
    parts = raw.split()
    return [int(parts[0]), int(parts[1]), int(parts[2]), int(parts[3])]

def expect(label, actual, expected):
    assert actual == expected, (label, "actual:", actual, "expected:", expected)

def await_no_clients(server, target):
    deadline = time.monotonic() + 30
    while True:
        attached = fmt(server, target, "#{session_attached}")
        if attached == "0":
            return
        if time.monotonic() >= deadline:
            raise RuntimeError(("attached clients after control client exit", attached, "expected", "0"))
        time.sleep(0.04)

model = json.loads(sys.argv[1])
checks = 0

with Server() as s:
    assert s.cli("new-session", "-d", "-s", "s0", "-x", "80", "-y", "24", "cat")[0] == "ok"
    assert s.cli("split-window", "-h", "-t", "s0:0", "cat")[0] == "ok"
    assert s.cli("split-window", "-h", "-t", "s0:0", "cat")[0] == "ok"
    assert s.cli("resize-window", "-t", "s0:0", "-x", "90", "-y", "28")[0] == "ok"
    c1 = s.control("s0")
    assert c1.send("refresh-client -C 120x40")[0] == "ok"
    expect("manual_reachable_uncapped", win_manual(s, "s0:0"), model["manual_reachable_uncapped"])
    checks += 1

    assert s.cli("resize-window", "-t", "s0:0", "-x", "100", "-y", "30")[0] == "ok"
    assert c1.send("refresh-client -C @0:60x20")[0] == "ok"
    expect("manual_client_cap", win_manual(s, "s0:0"), model["manual_client_cap"])
    checks += 1

    assert c1.send("refresh-client -C @0:")[0] == "ok"
    expect("manual_client_cap_cleared", win_manual(s, "s0:0"), [100, 30, 100, 30])
    checks += 1

    assert s.cli("resize-window", "-t", "s0:0", "-x", "2", "-y", "1")[0] == "ok"
    expect("manual_below_min", win_manual(s, "s0:0"), model["manual_below_min"])
    checks += 1

    assert s.cli("resize-window", "-t", "s0:0", "-x", "10", "-y", "10")[0] == "ok"
    assert s.cli("set-window-option", "-t", "s0:0", "pane-border-status", "top")[0] == "ok"
    assert s.cli("resize-window", "-t", "s0:0", "-x", "2", "-y", "1")[0] == "ok"
    expect("manual_below_min_border", win_manual(s, "s0:0"), model["manual_below_min_border"])
    checks += 1

    assert s.cli("set-window-option", "-t", "s0:0", "pane-border-status", "off")[0] == "ok"
    assert s.cli("resize-window", "-t", "s0:0", "-x", "10000", "-y", "10000")[0] == "ok"
    assert s.cli("resize-window", "-t", "s0:0", "-R", "50")[0] == "ok"
    expect("manual_cap10000", win_manual(s, "s0:0"), model["manual_cap10000"])
    checks += 1

with Server() as s:
    assert s.cli("new-session", "-d", "-s", "s0", "-x", "80", "-y", "24", "cat")[0] == "ok"
    c1 = s.control("s0")
    c2 = s.control("s0")
    assert c1.send("refresh-client -C 120x20")[0] == "ok"
    assert c2.send("refresh-client -C 80x40")[0] == "ok"
    assert s.cli("set-window-option", "-t", "s0:0", "window-size", "largest")[0] == "ok"
    expect("largest_max", win_size(s, "s0:0"), model["largest_max"])
    checks += 1

    assert s.cli("set-window-option", "-t", "s0:0", "window-size", "smallest")[0] == "ok"
    expect("smallest_min", win_size(s, "s0:0"), model["smallest_min"])
    checks += 1

    assert s.cli("set-window-option", "-t", "s0:0", "window-size", "largest")[0] == "ok"
    assert c2.send("refresh-client -C @0:50x15")[0] == "ok"
    expect("largest_client_cap", win_size(s, "s0:0"), model["largest_client_cap"])
    checks += 1

with Server() as s:
    assert s.cli("new-session", "-d", "-s", "s0", "-x", "80", "-y", "24", "cat")[0] == "ok"
    assert s.cli("new-window", "-d", "-t", "s0", "cat")[0] == "ok"
    assert s.cli("new-session", "-d", "-s", "s1", "-x", "80", "-y", "24", "cat")[0] == "ok"
    assert s.cli("link-window", "-s", "s0:0", "-t", "s1:1")[0] == "ok"
    assert s.cli("select-window", "-t", "s1:1")[0] == "ok"
    assert s.cli("set-window-option", "-t", "s0:0", "window-size", "latest")[0] == "ok"
    assert s.cli("set-window-option", "-t", "s0:0", "aggressive-resize", "on")[0] == "ok"
    c2 = s.control("s1")
    assert c2.send("refresh-client -C 75x25")[0] == "ok"
    c1 = s.control("s0")
    assert c1.send("refresh-client -C 110x35")[0] == "ok"
    expect("latest_normal", win_size(s, "s0:0"), model["latest_normal"])
    checks += 1

    assert c1.send("select-window -t s0:1")[0] == "ok"
    assert c2.send("refresh-client -C 70x22")[0] == "ok"
    expect("latest_aggressive_absent_stays", win_size(s, "s0:0"), model["latest_normal"])
    checks += 1

    assert c2.send("refresh-client -C @0:60x20")[0] == "ok"
    expect("latest_aggressive_absent_with_cap", win_size(s, "s0:0"), model["latest_aggressive_absent_with_cap"])
    checks += 1

    assert c1.send("select-window -t s0:0")[0] == "ok"
    assert c1.send("refresh-client -C 110x35")[0] == "ok"
    expect("latest_capped_by_other", win_size(s, "s0:0"), model["latest_capped_by_other"])
    checks += 1

with Server() as s:
    assert s.cli("new-session", "-d", "-s", "s0", "-x", "90", "-y", "25", "cat")[0] == "ok"
    assert s.cli("set-window-option", "-t", "s0:0", "window-size", "largest")[0] == "ok"
    expect("no_clients_largest_unchanged", win_size(s, "s0:0"), [90, 25])
    checks += 1

    assert s.cli("resize-window", "-t", "s0:0", "-x", "50", "-y", "15")[0] == "ok"
    assert s.cli("set-window-option", "-t", "s0:0", "window-size", "largest")[0] == "ok"
    c1 = s.control("s0")
    assert c1.send("refresh-client -C 100x30")[0] == "ok"
    expect("attached_largest", win_size(s, "s0:0"), [100, 30])
    c1.close()
    await_no_clients(s, "s0:0")
    assert s.cli("set-window-option", "-t", "s0:0", "window-size", "manual")[0] == "ok"
    expect("no_clients_manual_resizes", win_size(s, "s0:0"), model["no_clients_manual"])
    checks += 1

with Server() as s:
    assert s.cli("new-session", "-d", "-s", "s0", "-x", "80", "-y", "24", "cat")[0] == "ok"
    assert s.cli("split-window", "-h", "-t", "s0:0", "cat")[0] == "ok"
    assert s.cli("resize-pane", "-Z", "-t", "s0:0")[0] == "ok"
    assert s.cli("resize-window", "-t", "s0:0", "-x", "100", "-y", "30")[0] == "ok"
    z1 = fmt(s, "s0:0", "#{window_width}x#{window_height}:#{window_zoomed_flag}:#{window_layout}")
    assert s.cli("resize-window", "-t", "s0:0", "-x", "100", "-y", "30")[0] == "ok"
    z2 = fmt(s, "s0:0", "#{window_width}x#{window_height}:#{window_zoomed_flag}:#{window_layout}")
    expect("idempotent_zoomed", z2 == z1, model["idempotent_zoomed"])
    checks += 1

    assert s.cli("new-session", "-d", "-s", "s1", "-x", "80", "-y", "24", "cat")[0] == "ok"
    assert s.cli("new-pane", "-t", "s1:0", "-x", "20", "-y", "10", "-X", "50", "-Y", "10", "cat")[0] == "ok"
    assert s.cli("resize-window", "-t", "s1:0", "-x", "40", "-y", "12")[0] == "ok"
    f1 = fmt(s, "s1:0", "#{window_width}x#{window_height}:#{window_layout}")
    assert s.cli("resize-window", "-t", "s1:0", "-x", "40", "-y", "12")[0] == "ok"
    f2 = fmt(s, "s1:0", "#{window_width}x#{window_height}:#{window_layout}")
    expect("idempotent_floating", f2 == f1, model["idempotent_floating"])
    checks += 1

with Server() as s:
    assert s.cli("new-session", "-ds", "s0", "-x", "80", "-y", "24", "cat")[0] == "ok"
    assert s.cli("new-session", "-ds", "s1", "cat")[0] == "ok"
    assert s.cli("link-window", "-ds", "s0:0", "-t", "s1:1")[0] == "ok"
    assert s.cli("set-window-option", "-t", "s0:0", "aggressive-resize", "on")[0] == "ok"
    assert s.cli("set-window-option", "-t", "s0:0", "window-size", "manual")[0] == "ok"
    c1 = s.control("s0")
    c2 = s.control("s1")
    assert c1.send("refresh-client -C 120x30")[0] == "ok"
    assert c2.send("refresh-client -C 100x40")[0] == "ok"
    assert c1.send("resize-window -t s0:0 -A -x 60 -R 5")[0] == "ok"
    expect("resize_largest_linked", win_manual(s, "s0:0"), model["resize_largest_linked"])
    checks += 1

with Server() as s:
    assert s.cli("new-session", "-ds", "s0", "-x", "90", "-y", "28", "cat")[0] == "ok"
    assert s.cli("resize-window", "-t", "s0:0", "-x", "80", "-y", "24")[0] == "ok"
    c1 = s.control("s0")
    assert c1.send("resize-window -A -t s0:0")[0] == "ok"
    expect("resize_session_default", win_manual(s, "s0:0"), model["resize_session_default"])
    checks += 1

with Server() as s:
    assert s.cli("new-session", "-ds", "s0", "cat")[0] == "ok"
    c1, c2 = s.control("s0"), s.control("s0")
    assert c1.send("refresh-client -C 120x40")[0] == "ok"
    assert c2.send("refresh-client -C @0:60x20")[0] == "ok"
    assert c1.send("resize-window -A -t s0:0")[0] == "ok"
    expect("resize_stored_cap", win_manual(s, "s0:0"), model["resize_stored_cap"])
    checks += 1

with Server() as s:
    assert s.cli("new-session", "-ds", "s0", "cat")[0] == "ok"
    assert s.cli("split-window", "-ht", "s0:0", "cat")[0] == "ok"
    assert s.cli("set-window-option", "-t", "s0:0", "window-size", "manual")[0] == "ok"
    c1 = s.control("s0")
    assert c1.send("refresh-client -C 2x20")[0] == "ok"
    assert c1.send("resize-window -A -t s0:0")[0] == "ok"
    expect("resize_layout_minimum", win_manual(s, "s0:0"), model["resize_layout_minimum"])
    checks += 1

with Server() as s:
    assert s.cli("new-session", "-ds", "s0", "cat")[0] == "ok"
    assert s.cli("new-session", "-ds", "s1", "cat")[0] == "ok"
    assert s.cli("set-window-option", "-t", "s0:0", "window-size", "manual")[0] == "ok"
    c1 = s.control("s0", "no-output,ignore-size")
    c2 = s.control("s1")
    assert c1.send("refresh-client -C 120x40")[0] == "ok"
    assert c1.send("resize-window -A -t s0:0")[0] == "ok"
    expect("resize_ignore_size_fallback", win_manual(s, "s0:0"), model["resize_ignore_size_fallback"])
    checks += 1

with Server() as s:
    assert s.cli("new-session", "-ds", "s0", "cat", "-")[0] == "ok"
    c0, c1 = s.control("s0", "no-output"), s.control("s0", "no-output")
    assert c0.send("refresh-client -C 80x32")[0] == "ok"
    assert c1.send("refresh-client -C 110x22")[0] == "ok"
    for flag, width, height in (("-a", 80, 22), ("-A", 110, 32), ("-aA", 110, 32)):
        assert s.cli("resize-window", flag, "-t", "s0:0", "-x", "60", "-R", "5")[0] == "ok"
        expected = [width, height, width, height]
        expect("resize_client_size_tmux " + flag, win_manual(s, "s0:0"), expected)
        expect("resize_client_size_model " + flag, model["resize_client_sizes"][flag], expected)
        checks += 1

with Server() as s:
    assert s.cli("new-session", "-ds", "s2", "cat", "-")[0] == "ok"
    assert s.cli("new-session", "-ds", "s0", "cat", "-")[0] == "ok"
    assert s.cli("set-option", "-g", "automatic-rename", "off")[0] == "ok"
    c0 = s.control("s2", "no-output,no-detach-on-destroy")
    c1 = s.control("s0", "no-output")
    assert c1.send("refresh-client -C 110x32")[0] == "ok"
    assert s.cli("resize-window", "-at", "s0:0")[0] == "ok"
    assert s.cli("split-window", "-hZt", "s0:0", "cat", "-")[0] == "ok"
    assert c0.send("refresh-client -C @1:70x22")[0] == "ok"
    assert c0.send("kill-session -t s2")[0] == "ok"
    plain = "7f08,110x32,0,0{55x32,0,0,1,54x32,56,0,2}"
    zoomed = "%layout-change @1 cc61,70x22,0,0{35x22,0,0,1,34x22,36,0,2} aa1f,70x22,0,0,2 *Z"
    expected = [f"%layout-change @1 {plain} {plain} *", zoomed, zoomed,
                "%session-changed $1 s0", "%sessions-changed", "%unlinked-window-close @0"]
    expect("kill_session_resize_tmux", c0.send("has-session -t s0", before_guard=True), ("ok", expected))
    expect("kill_session_resize_model", model["kill_session_resize_notes"], expected)
    checks += 1

print("sizes replay: " + str(checks) + " tmux checks matched the Lean model")
"###

def pairJson (p : Nat × Nat) : Json :=
  Json.arr #[toJson p.1, toJson p.2]

def manualJson (st : State) (ids : List Nat) (wid : Nat) : Json :=
  match Cases.resizedSize st ids wid with
  | some (sx, sy, some (mx, my)) => Json.arr #[toJson sx, toJson sy, toJson mx, toJson my]
  | _ => Json.null

def resizeCommandJson (st : State) (args : List String) : Json :=
  match Cases.resizeWindowCommand st args with
  | some (sx, sy, some (mx, my)) => Json.arr #[toJson sx, toJson sy, toJson mx, toJson my]
  | _ => Json.null

def sizeJson (st : State) (ids : List Nat) (wid : Nat) : Json :=
  match Cases.resizedSize st ids wid with
  | some (sx, sy, _) => pairJson (sx, sy)
  | _ => Json.null

def sizeForJson (st : State) (w : Window) : Json :=
  match sizeFor Cases.given st w with
  | .ok (some p) => pairJson p
  | _ => Json.null

def killSessionResizeNotes : Option (List String) := do
  let text := fun id line => Exec.Request.text (some id) (Parse.bytes line)
  let cli := fun (argv : List String) => Exec.Request.run none (argv.map Parse.bytes)
  let start : Exec.Exe := { Exec.boot {} with inputs := { notes := true } }
  let requests := [cli ["set-option", "-g", "automatic-rename", "off"],
    cli ["new-session", "-ds", "s2", "cat", "-"], cli ["new-session", "-ds", "s0", "cat", "-"],
    .client (Parse.bytes "c0") none, text 0 "attach-session -t s2 -f no-output,no-detach-on-destroy",
    .client (Parse.bytes "c1") none, text 1 "attach-session -t s0 -f no-output",
    text 1 "refresh-client -C 110x32", cli ["resize-window", "-at", "s0:0"],
    cli ["split-window", "-hZt", "s0:0", "cat", "-"], text 0 "refresh-client -C @1:70x22"]
  let model ← requests.foldlM (fun model request =>
    match Exec.step model request with
    | (next, .client _) => some next
    | (next, .command result _) => if result.status == .ok then some next else none
    | _ => none) start
  let (_, .command result notices) := Exec.step model (text 0 "kill-session -t s2") | none
  if result.status != .ok then none else
  return ((notices.filterMap fun (id, line) => if id == 0 then some (Panes.textOf line) else none).drop 2)

def input : Json :=
  let stManualReach := Cases.withWinOpt
    (Cases.mkState [Cases.baseWindow (some (90, 28))] [Cases.mkSession 0 [⟨0, 0⟩] 0 1]
      [Cases.mkClient "c1" 0 120 40 10])
    0 "window-size" 2
  let stManualCap := Cases.withWinOpt
    (Cases.mkState [Cases.baseWindow (some (100, 30))] [Cases.mkSession 0 [⟨0, 0⟩] 0 1]
      [Cases.mkClient "c1" 0 120 40 10 true true [(0, (60, 20))]])
    0 "window-size" 2
  let stManualMin := Cases.withWinOpt
    (Cases.mkState [Cases.baseWindow (some (2, 1))] [Cases.mkSession 0 [⟨0, 0⟩] 0 1]
      [Cases.mkClient "c1" 0 120 40 10])
    0 "window-size" 2
  let stManualBorder := Cases.withWinOpt
    (Cases.withWinOpt
      (Cases.mkState [Cases.baseWindow10 (some (2, 1))] [Cases.mkSession 0 [⟨0, 0⟩] 0 1]
        [Cases.mkClient "c1" 0 120 40 10])
      0 "window-size" 2)
    0 "pane-border-status" 1
  let stManual10k := Cases.withWinOpt
    (Cases.mkState [Cases.baseWindow (some (10050, 10000))] [Cases.mkSession 0 [⟨0, 0⟩] 0 1]
      [Cases.mkClient "c1" 0 120 40 10])
    0 "window-size" 2
  let c120 := Cases.mkClient "c1" 0 120 20 10
  let c80 := Cases.mkClient "c2" 0 80 40 20
  let c80Cap := Cases.mkClient "c2" 0 80 40 20 true true [(0, (50, 15))]
  let stLargest := Cases.withWinOpt
    (Cases.mkState [Cases.baseWindow none] [Cases.mkSession 0 [⟨0, 0⟩] 0 2] [c120, c80])
    0 "window-size" 0
  let stSmallest := Cases.withWinOpt
    (Cases.mkState [Cases.baseWindow none] [Cases.mkSession 0 [⟨0, 0⟩] 0 2] [c120, c80])
    0 "window-size" 1
  let stLargestCap := Cases.withWinOpt
    (Cases.mkState [Cases.baseWindow none] [Cases.mkSession 0 [⟨0, 0⟩] 0 2] [c120, c80Cap])
    0 "window-size" 0
  let s0On0 := Cases.mkSession 0 [⟨0, 0⟩, ⟨1, 1⟩] 0 1
  let s0On1 := Cases.mkSession 0 [⟨0, 0⟩, ⟨1, 1⟩] 1 1
  let s1On0 := Cases.mkSession 1 [⟨0, 0⟩] 0 1
  let stLatestNormal := Cases.withWinOpt
    (Cases.mkState [Cases.baseWindow none, Cases.otherWindow] [s0On0, s1On0]
      [Cases.mkClient "c1" 0 110 35 20, Cases.mkClient "c2" 1 75 25 10])
    0 "window-size" 3
  let stLatestAbsentCap := Cases.withWinOpt
    (Cases.withWinOpt
      (Cases.mkState [Cases.baseWindow none, Cases.otherWindow] [s0On1, s1On0]
        [Cases.mkClient "c1" 0 110 35 20, Cases.mkClient "c2" 1 70 22 10 true true [(0, (60, 20))]])
      0 "window-size" 3)
    0 "aggressive-resize" 1
  let stLatestCapped := Cases.withWinOpt
    (Cases.mkState [Cases.baseWindow none, Cases.otherWindow] [s0On0, s1On0]
      [Cases.mkClient "c1" 0 110 35 20, Cases.mkClient "c2" 1 75 25 10 true true [(0, (60, 20))]])
    0 "window-size" 3
  let stNoClientsManual := Cases.withWinOpt
    (Cases.mkState [Cases.baseWindow (some (50, 15))] [Cases.mkSession 0 [⟨0, 0⟩] 0 0] [])
    0 "window-size" 2
  let zoomRoot : Tmuxspec.Cell := .node .lr 80 24 [.pane 0 40 24, .pane 1 39 24]
  let wZoom0 := Cases.mkWindow 0 zoomRoot [0, 1] (some (100, 30))
  let stZoom0 := Cases.withWinOpt
    (Cases.mkState [wZoom0] [Cases.mkSession 0 [⟨0, 0⟩] 0 1] []) 0 "window-size" 2
  let stZoom := { stZoom0 with windows := [Panes.zoom Cases.given stZoom0 wZoom0] }
  let flRoot : Tmuxspec.Cell := .node .tb 80 26 [.pane 0 80 24, .pane 1 80 1]
  let ftree : Floating.Tree := .node .tb ⟨0, 0, 80, 24⟩
    [.pane 0 ⟨0, 0, 80, 24⟩ false, .pane 1 ⟨50, 10, 20, 10⟩ true]
  let fl : Floating.Layout :=
    ({ root := ftree, width := 80, height := 24, zOrder := [1, 0], actual := [] } : Floating.Layout).fix
  let wFl := { Cases.mkWindow 0 flRoot [0, 1] (some (40, 12)) with floating := some fl }
  let stFl := Cases.withWinOpt
    (Cases.mkState [wFl] [Cases.mkSession 0 [⟨0, 0⟩] 0 1] []) 0 "window-size" 2
  let single := Cases.mkWindow 0 (.pane 0 80 24) [0] (some (80, 24))
  let singleSession := Cases.mkSession 0 [⟨0, 0⟩] 0 1
  let clientSizes := Cases.mkState [single] [{ singleSession with attached := 2 }]
    [Cases.mkClient "c0" 0 80 32 10, Cases.mkClient "c1" 0 110 22 20]
  let unsized := Cases.mkClient "c2" 1 80 24 20 false
  let linked := Cases.withWinOpt
    (Cases.mkState [single, Cases.otherWindow]
      [singleSession, Cases.mkSession 1 [⟨0, 1⟩, ⟨1, 0⟩] 0 1]
      [Cases.mkClient "c1" 0 120 30 10, Cases.mkClient "c2" 1 100 40 20])
    0 "aggressive-resize" 1
  let fallback := Sessions.putOption
    (Cases.mkState [single] [singleSession] [{ unsized with session := some 0 }])
    (.session 0) "default-size" (.string (Parse.bytes "90x28"))
  let storedCap := Cases.mkState [single] [{ singleSession with attached := 2 }]
    [Cases.mkClient "c1" 0 120 40 10, Cases.mkClient "c2" 0 80 24 20 false true [(0, (60, 20))]]
  let split := Cases.mkWindow 0 zoomRoot [0, 1] (some (80, 24))
  let layoutMinimum := Cases.mkState [split] [singleSession] [Cases.mkClient "c1" 0 2 20 10]
  let ignoreSize := Cases.mkState [single, Cases.otherWindow]
    [singleSession, Cases.mkSession 1 [⟨0, 1⟩] 0 1]
    [{ Cases.mkClient "c1" 0 120 40 10 with flags := [Parse.bytes "ignore-size"] }, unsized]
  Json.mkObj [
    ("manual_reachable_uncapped", manualJson stManualReach [0] 0),
    ("manual_client_cap", manualJson stManualCap [0] 0),
    ("manual_below_min", manualJson stManualMin [0] 0),
    ("manual_below_min_border", manualJson stManualBorder [0] 0),
    ("manual_cap10000", manualJson stManual10k [0] 0),
    ("largest_max", sizeJson stLargest [0] 0),
    ("smallest_min", sizeJson stSmallest [0] 0),
    ("largest_client_cap", sizeJson stLargestCap [0] 0),
    ("latest_normal", sizeForJson stLatestNormal (Cases.baseWindow none)),
    ("latest_aggressive_absent_with_cap", sizeForJson stLatestAbsentCap (Cases.baseWindow none)),
    ("latest_capped_by_other", sizeForJson stLatestCapped (Cases.baseWindow none)),
    ("no_clients_manual", sizeJson stNoClientsManual [0] 0),
    ("idempotent_zoomed", toJson (Cases.resizeTwiceSame stZoom [0] == some true)),
    ("idempotent_floating", toJson (Cases.resizeTwiceSame stFl [0] == some true)),
    ("resize_largest_linked", resizeCommandJson linked ["-A", "-x", "60", "-R", "5"]),
    ("resize_session_default", resizeCommandJson fallback ["-A"]),
    ("resize_stored_cap", resizeCommandJson storedCap ["-A"]),
    ("resize_layout_minimum", resizeCommandJson layoutMinimum ["-A"]),
    ("resize_ignore_size_fallback", resizeCommandJson ignoreSize ["-A"]),
    ("resize_client_sizes", Json.mkObj ((["-a", "-A", "-aA"] : List String).map fun flag =>
      (flag, resizeCommandJson clientSizes [flag, "-x", "60", "-R", "5"]))),
    ("kill_session_resize_notes", toJson killSessionResizeNotes)
  ]

def main : IO Unit := do
  let result ← IO.Process.output {
    cmd := "python3"
    args := #["-c", script, input.compress] }
  if result.exitCode != 0 then throw (IO.userError (result.stdout ++ result.stderr))
  IO.print result.stdout

end Tmuxspec.Server.Sizes.Replay
