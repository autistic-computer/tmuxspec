import Tmuxspec.Find.Target

namespace Tmuxspec.Find

open Resolution

theorem resolve_not_fatal (wf : WellFormed srv) :
    resolve g srv ctx target type flags ≠ .fatal :=
  neverFatal g srv ctx target type flags wf

private def stamp (sec : Int) : Stamp := ⟨sec, 0⟩

private def session (id : Nat) (name : String) (attached : Nat) (sec : Int)
    (links : List (Nat × Nat)) (current : Nat) (lastWindows : List Nat) : Session :=
  ⟨id, ascii name, stamp sec, attached, links.map (fun (i, w) => ⟨i, w⟩),
    some current, lastWindows⟩

private def pane (id : Nat) (x : Int) : Pane :=
  let rectangle : Rect := ⟨x, 0, 4, 6⟩
  ⟨id, ascii ("/dev/pts/" ++ toString (100 + id)), id != 3, 0,
    rectangle, rectangle, true, false, false⟩

private def window (id : Nat) (name : String) (panes : List Nat)
    (active : Nat) (lastPanes : List Nat) (base : Nat) : Window :=
  ⟨id, ascii name, 5 * panes.length - 1, 6,
    panes.zipIdx.map (fun (p, i) => pane p (Int.ofNat (5 * i))),
    some active, lastPanes, panes, none, base, .off⟩

private def client (name tty : String) (sid : Option Nat) (sec : Int)
    (tmuxPane : Option Bytes := none) : Client :=
  ⟨ascii name, ascii tty, sid, stamp sec, tmuxPane⟩

private def refs (sid link wid pid : Option Nat) (index : Int) : FindState :=
  ⟨sid, link.map (fun i => ⟨sid.getD 0, i⟩), wid, pid, index⟩

private def state (sid link wid pid : Nat) (index : Int) : FindState :=
  refs (some sid) (some link) (some wid) (some pid) index

def derivedFixture : Server where
  sessions := [
    session 10 "alpha" 2 90 [(1, 10), (3, 20), (7, 30), (9, 40), (11, 41), (13, 50),
      (17, 61), (19, 62)] 1 [7, 3],
    session 20 "alphabet" 0 90 [(2, 20), (6, 21), (10, 20)] 10 [],
    session 30 "beta" 2 80 [(0, 70)] 0 []]
  windows := [
    window 10 "shell" [1, 2, 3] 2 [3] 1,
    window 20 "shell-log" [4, 5, 6] 5 [4] 4,
    window 21 "docs" [13] 13 [] 0,
    window 30 "g*lob" [7, 8] 7 [] 0,
    window 40 "dup" [9] 9 [] 0,
    window 41 "dup" [10] 10 [] 0,
    window 50 "8" [11] 11 [] 0,
    window 61 "+0" [16] 16 [] 0,
    window 62 "glob" [17] 17 [] 0,
    window 70 "main" [14, 15] 14 [15] 0]
  clients := [
    client "ca" "/dev/pts/10" (some 10) 100,
    client "beta-client" "/dev/pts/11" (some 30) 110,
    client "aa" "/dev/pts/12" (some 10) 100,
    client "dup" "/dev/pts/13" (some 30) 110,
    client "U" "/dev/pts/104" none 0 (some (ascii "%14")),
    client "V" "/dev/pts/103" none 0 (some (ascii "%14"))]
  marked := state 20 6 21 13 (-1)

private def ca : Context := { client := some 0 }
private def queue : Context := { client := some 1, current := state 10 3 20 6 30 }
private def unbound : Context := { client := some 4 }
private def closedPty : Context := { client := some 5 }

private def literalQueries : Given :=
  ⟨(· == ·), fun _ _ => none, fun _ _ _ => none⟩

private def query (target : Option String) (type : FindType) (flags : Flags := {})
    (ctx : Context := ca) (srv : Server := derivedFixture) : Outcome :=
  resolve literalQueries srv ctx (target.map ascii) type flags

private def ok (sid link wid pid : Nat) (index : Int) : Outcome :=
  .found (state sid link wid pid index)

private def err (message : String) (state : FindState := {}) (reported : Bool := true) :
    Outcome :=
  .failed (ascii message) reported state

example : query none .session = ok 10 1 10 2 (-1) := by decide +kernel
example : query "" .pane {} queue = ok 10 3 20 6 30 := by decide +kernel
example : query ":" .session {} {} = ok 10 1 10 2 1 := by decide +kernel
example : query ":." .pane { preferUnattached := true } {} = ok 20 10 20 5 10 := by decide +kernel
example : query "." .window { windowIndex := true } unbound = ok 10 1 10 2 (-1) := by decide +kernel
example : query none .pane {} unbound = ok 10 1 10 2 3 := by decide +kernel
example : query none .pane {} closedPty = ok 30 0 70 14 0 := by decide +kernel
example : query none .pane { defaultMarked := true } queue = ok 20 6 21 13 (-1) := by decide +kernel
example : query "." .pane { defaultMarked := true } = ok 20 6 21 13 (-1) := by decide +kernel
example : query "0." .pane { defaultMarked := true } =
    err "can't find window: 0" ⟨none, none, some 20, none, -1⟩ := by decide +kernel
example : query ".0" .pane { defaultMarked := true } = ok 20 6 21 13 (-1) := by decide +kernel
example : query "{current}" .session {} queue =
    .found ⟨none, some ⟨30, 0⟩, some 70, some 14, -1⟩ := by decide +kernel
example : query "@" .window = .found ⟨none, some ⟨10, 1⟩, some 10, some 2, -1⟩ := by decide +kernel
example : query "{active}" .pane { quiet := true } unbound =
    err "no current client" := by decide +kernel
example : query "@" .pane { canFail := true } unbound = err "no current client" := by decide +kernel
example : query "~" .window { windowIndex := true } = ok 20 6 21 13 (-1) := by decide +kernel
example : query "{marked}" .pane {} ca { derivedFixture with marked := {} } =
    err "no marked target" := by decide +kernel
example : query "=" .pane = err "no mouse target" := by decide +kernel
example : query "{mouse}" .window { quiet := true } = err "no mouse target" {} false := by decide +kernel
example : query "$10" .session {} {} ⟨[], [], [], {}⟩ = err "no current target" := by decide +kernel
example : query "alpha" .session = ok 10 1 10 2 (-1) := by decide +kernel
example : query "alph" .session = err "can't find session: alph" := by decide +kernel
example : query "=alpha:" .window = ok 10 1 10 2 (-1) := by decide +kernel
example : query "=alph:" .session = err "can't find session: alph" := by decide +kernel
example : query "==alpha:" .session = err "can't find session: =alpha" := by decide +kernel
example : query "=$20:" .pane = ok 20 10 20 5 (-1) := by decide +kernel
example : query "$+010" .pane = ok 10 1 10 2 (-1) := by decide +kernel
example : query "=pts/11:" .session = ok 30 0 70 14 (-1) := by decide +kernel
example : query "{last}" .session = err "can't find session: {last}" := by decide +kernel
example : query "@20" .window {} queue = ok 10 3 20 5 3 := by decide +kernel
example : query "@20" .session { preferUnattached := true } = ok 20 10 20 5 10 := by decide +kernel
example : query ":20" .window =
    err "can't find window: 20" (refs (some 10) none (some 10) none (-1)) := by decide +kernel
example : query "=@20" .window = ok 10 3 20 5 3 := by decide +kernel
example : query "=@20" .pane =
    err "can't find pane: =@20" ⟨none, none, some 10, none, -1⟩ := by decide +kernel
example : query "alphabet:@20" .window = ok 20 10 20 5 10 := by decide +kernel
example : query "alphabet:shell-log" .window =
    err "can't find window: shell-log" (refs (some 20) (some 2) (some 20) none (-1)) := by decide +kernel
example : query "beta:@20" .window =
    err "can't find window: @20" (refs (some 30) (some 0) (some 20) none (-1)) := by decide +kernel
example : query "dup" .window = ok 30 0 70 14 0 := by decide +kernel
example : query ":dup" .window =
    err "can't find window: dup" (refs (some 10) (some 9) (some 10) none (-1)) := by decide +kernel
example : query "alpha:dup" .window { canFail := true } =
    err "can't find window: dup" (refs (some 10) (some 9) (some 10) none (-1)) false := by decide +kernel
example : query "shell" .window = ok 10 1 10 2 1 := by decide +kernel
example : query "shel" .window =
    err "can't find window: shel" ⟨none, some ⟨10, 1⟩, some 10, none, -1⟩ := by decide +kernel
example : query "=shell-l" .window =
    err "can't find window: shell-l" ⟨none, none, some 10, none, -1⟩ := by decide +kernel
example : query "g*lob" .window = ok 10 7 30 7 7 := by decide +kernel
example : query "g*" .window = ok 10 7 30 7 7 := by decide +kernel
example : query "{start}" .window = ok 10 1 10 2 1 := by decide +kernel
example : query "{last}" .window = ok 10 7 30 7 7 := by decide +kernel
example : query ":{end}" .window = ok 10 19 62 17 19 := by decide +kernel
example : query "$" .window = err "can't find session: $" := by decide +kernel
example : query ":{last}." .window = ok 10 7 30 7 7 := by decide +kernel
example : query "beta:{last}" .window =
    err "can't find window: !" (refs (some 30) none (some 70) none (-1)) := by decide +kernel
example : query "alpha:={last}" .window =
    err "can't find window: !" (refs (some 10) none (some 10) none (-1)) := by decide +kernel
example : query "+2" .window = ok 10 7 30 7 7 := by decide +kernel
example : query "-2" .window = ok 10 17 61 16 17 := by decide +kernel
example : query "+" .window {} queue = ok 10 3 20 5 3 := by decide +kernel
example : query "+9" .window = ok 10 3 20 5 3 := by decide +kernel
example : query "++2" .window = ok 10 7 30 7 7 := by decide +kernel
example : query "+0" .window =
    err "can't find window: +0" ⟨none, some ⟨10, 1⟩, some 10, none, -1⟩ := by decide +kernel
example : query "=+0" .window = ok 10 17 61 16 17 := by decide +kernel
example : query "8" .window = ok 10 13 50 11 13 := by decide +kernel
example : query "=8" .window { windowIndex := true } =
    .found (refs (some 10) none (some 10) none 8) := by decide +kernel
example : query "3" .window { windowIndex := true } = ok 10 3 20 5 3 := by decide +kernel
example : query "+2" .window { windowIndex := true } = ok 10 1 10 2 3 := by decide +kernel
example : query "-2" .window { windowIndex := true } =
    err "can't find window: -2" ⟨none, some ⟨10, 1⟩, some 10, none, -1⟩ := by decide +kernel
example : query "+2147483647" .window { windowIndex := true } =
    err "can't find window: +2147483647" ⟨none, some ⟨10, 1⟩, some 10, none, -1⟩ := by decide +kernel
example : query "beta" .window { windowIndex := true } = ok 30 0 70 14 (-1) := by decide +kernel
example : query "invented:2.1" .window { windowIndex := true } =
    err "can't specify pane here" := by decide +kernel
example : query "%3" .window { windowIndex := true } = err "can't specify pane here" := by decide +kernel
example : query "=bet" .window = ok 30 0 70 14 0 := by decide +kernel
example : query "=bet:" .window = err "can't find session: bet" := by decide +kernel
example : query "alpha.ignored:3" .pane = err "can't find session: alpha.ignored" := by decide +kernel
example : query "alpha:7..2" .pane =
    err "can't find pane: .2" (refs (some 10) (some 7) (some 30) none 7) := by decide +kernel
example : query "alpha:3.4" .pane = ok 10 3 20 4 3 := by decide +kernel
example : query "alpha:.4" .pane =
    err "can't find pane: 4" (refs (some 10) (some 1) (some 10) none 1) := by decide +kernel
example : query "alpha:.%4" .pane = ok 10 3 20 4 3 := by decide +kernel
example : query "beta:.%4" .pane =
    err "can't find pane: %4" (refs (some 30) none (some 20) (some 4) (-1)) := by decide +kernel
example : query "alpha:1.%4" .pane = err "can't find pane: %4" (state 10 1 10 4 1) := by decide +kernel
example : query "alpha:3.%1" .pane { canFail := true } =
    err "can't find pane: %1" (state 10 3 20 1 3) false := by decide +kernel
example : query "%4" .session { preferUnattached := true } = ok 20 10 20 4 10 := by decide +kernel
example : query "3" .pane = ok 10 1 10 3 (-1) := by decide +kernel
example : query "3." .pane = ok 10 3 20 5 3 := by decide +kernel
example : query "8" .pane = ok 10 13 50 11 13 := by decide +kernel
example : query ".8" .pane =
    err "can't find pane: 8" (refs (some 10) (some 1) (some 10) none (-1)) := by decide +kernel
example : query "beta.1" .pane = ok 30 0 70 15 0 := by decide +kernel
example : query ":beta.1" .pane =
    err "can't find window: beta" (refs (some 10) none (some 10) none (-1)) := by decide +kernel
example : query "{last}" .pane = ok 10 1 10 3 (-1) := by decide +kernel
example : query ".{last}" .window = ok 10 1 10 3 (-1) := by decide +kernel
example : query "7.{last}" .pane =
    err "can't find pane: !" (refs (some 10) (some 7) (some 30) none 7) := by decide +kernel
example : query "7.=2" .pane =
    err "can't find pane: =2" (refs (some 10) (some 7) (some 30) none 7) := by decide +kernel
example : query ".{start}" .pane =
    err "can't find pane: {start}" (refs (some 10) (some 1) (some 10) none (-1)) := by decide +kernel
example : query "^" .pane = ok 10 1 10 2 1 := by decide +kernel
example : query ".+2" .pane = ok 10 1 10 1 (-1) := by decide +kernel
example : query ".-2" .pane = ok 10 1 10 3 (-1) := by decide +kernel
example : query ".+0" .pane =
    err "can't find pane: +0" (refs (some 10) (some 1) (some 10) none (-1)) := by decide +kernel
example : query "+" .pane {} queue = ok 10 3 20 6 30 := by decide +kernel
example : query ".4" .pane {} queue = ok 10 3 20 4 30 := by decide +kernel
example : query ".8" .pane { quiet := true } =
    err "can't find pane: 8" (refs (some 10) (some 1) (some 10) none (-1)) false := by decide +kernel

example : findClient derivedFixture queue none = some 1 := by decide +kernel
example : findClient derivedFixture {} none = some 0 := by decide +kernel
example : findClient derivedFixture unbound none = some 0 := by decide +kernel
example : findClient derivedFixture closedPty none = some 1 := by decide +kernel
example : findClient derivedFixture ca (some (ascii "pts/11:")) = some 1 := by decide +kernel
example : findClient derivedFixture ca (some (ascii "pts/11::")) = none := by decide +kernel
example : findClient derivedFixture ca (some []) = none := by decide +kernel

example : query none .pane {} ca
    { derivedFixture with windows := derivedFixture.windows.map fun w =>
      if w.id == 10 then { w with active := none } else w } = .fatal := by decide +kernel

end Tmuxspec.Find
