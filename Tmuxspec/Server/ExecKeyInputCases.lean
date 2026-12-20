import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.AuxLemma
import Tmuxspec.Server.ExecKeysCases
import Tmuxspec.Server.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.KeysCases

open Parse (bytes)

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private def rows := Options.catalog.rows

private def keyFixtureOption (row : Options.Row) : Bool :=
  (["default-shell", "default-size", "key-table", "prefix", "prefix2",
    "backspace", "extended-keys", "synchronize-panes"].map bytes).contains row.name

private def keyFixtureOptionRows : Array Options.Row := #[rows[0]!, rows[14]!, rows[58]!, rows[59]!, rows[66]!, rows[74]!, rows[75]!, rows[162]!]

private theorem keyFixtureOptionRows_checked :
    Options.catalog.rows.filter keyFixtureOption = keyFixtureOptionRows :=
  catalog_filter_indices rows keyFixtureOption [0, 14, 58, 59, 66, 74, 75, 162] (by decide +kernel)

private def checkedKeyParams : Params :=
  { catalog := { rows := keyFixtureOptionRows, renames := [] }, keyDefaults := {} }

private theorem keyParams_checked : params = checkedKeyParams :=
  congrArg (fun rows => ({ catalog := { rows, renames := [] }, keyDefaults := {} } : Params))
    keyFixtureOptionRows_checked

private def createKeySession (settings : Params) : Full :=
  let before := initial settings
  match dispatch settings before {} (["new-session", "-ds", "main", "cat", "-"].map bytes) with
  | .step result => result.full
  | .outside _ | .rejected _ => before

private def checkedKeySession : Full := createKeySession checkedKeyParams

private theorem keySession_checked : mainSession = checkedKeySession := by
  change createKeySession params = createKeySession checkedKeyParams
  exact congrArg createKeySession keyParams_checked

open Lean Meta Elab Tactic in
local elab "kernel_refl" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let some (type, _, rhs) := target.eq? | throwError "expected a closed equality"
    let proof := mkApp2 (mkConst ``Eq.refl target.getAppFn.constLevels!) type rhs
    let checked ← withOptions (Elab.async.set · false) <| mkAuxLemma [] target proof
    goal.assign (mkConst checked)
  replaceMainGoal []

private def inputSessionState : State :=
  let main : Session := {
    id := 0, name := bytes "main", links := [⟨0, 0⟩], current := 0,
    created := 1, activity := 1, cwd := bytes "/",
    winlinkTree := some (.node false .empty 0 .empty),
    linkBirths := [(0, .inr 0)], nextLinkBirth := 1 }
  let w : Window := {
    id := 0, name := bytes "cat",
    layout := {
      root := .pane 0 80 24, next := 1, manual := none,
      presetOptions := {
        mainWidth := some (.cells 80), mainHeight := some (.cells 24),
        otherWidth := some (.cells 0), otherHeight := some (.cells 0) } },
    focus := ⟨0, []⟩,
    panes := [{ id := 0, startCommand := bytes "cat -", startPath := bytes "/", pid := 1 }] }
  { sessions := [main]
    windows := [w]
    clients := []
    marked := none
    nextSession := 1
    nextWindow := 1
    nextPane := 1
    nextActivePoint := 1
    clock := 3
    scrollbarStyles := [(0, (1, 0))]
    options := {
      server := ⟨[
        ⟨bytes "backspace", .scalar (.number 127)⟩,
        ⟨bytes "extended-keys", .scalar (.number 0)⟩]⟩,
      globalSession := ⟨[
        ⟨bytes "default-shell", .scalar (.string (bytes "/bin/sh"))⟩,
        ⟨bytes "default-size", .scalar (.string (bytes "80x24"))⟩,
        ⟨bytes "key-table", .scalar (.string (bytes "root"))⟩,
        ⟨bytes "prefix", .scalar (.number (Int.ofNat Keys.prefixKey.toNat))⟩,
        ⟨bytes "prefix2", .scalar (.number (Int.ofNat Keys.noneKey.toNat))⟩]⟩,
      globalWindow := ⟨[⟨bytes "synchronize-panes", .scalar (.number 0)⟩]⟩,
      sessions := [(0, ⟨[]⟩)], windows := [(0, ⟨[]⟩)], panes := [⟨0, 0, ⟨[]⟩⟩] } }

private def inputSession : Full :=
  { state := inputSessionState, environment := { sessions := Std.TreeMap.ofList [(0, ∅)] } }

private theorem keySession_input : checkedKeySession = inputSession := by
  kernel_refl

example : writes (command mainSession ["send-keys", "-t", "%0", "plain text"]) =
    some [(0, bytes "plain text")] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command mainSession ["send-keys", "Enter"]) = some [(0, [13])] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command mainSession ["send-keys", "-l", "-t", "%0", "Enter"]) =
    some [(0, bytes "Enter")] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command mainSession ["send-keys", "F1"]) = some [(0, [27, 79, 80])] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command mainSession ["send-keys", "C-a"]) = some [(0, [1])] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command mainSession ["send-prefix"]) = some [(0, [2])] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command (next mainSession ["set-option", "prefix2", "C-z"])
    ["send-prefix", "-2", "-t", "%0"]) = some [(0, [26])] := by
  unfold next command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command mainSession ["send-keys", "-N", "#{window_panes}", "xy"]) =
    some [(0, bytes "xy")] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command mainSession ["send-keys", "-H", "1b", "41"]) =
    some [(0, [27, 65])] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command mainSession ["send-keys"]) = some [] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

theorem keyPaneWrites_empty (params : Params) (full : Full) (target : Find.FindState)
    (output : Keys.Output) (reset : output.resetInput = false)
    (empty : output.paneBatch.items = []) :
    keyPaneWrites params full target output = .ok [] := by
  simp [keyPaneWrites, reset, empty, pure, Except.pure]

theorem keyPaneWrites_literal (params : Params) (full : Full) (target : Find.FindState)
    (window : Window) (pane : Pane) (text : Bytes)
    (found : target.pane.bind (paneById full.state) = some (window, pane))
    (dead : pane.dead = false) (live : pane.pid ≠ 0) (input : pane.inputOff = false)
    (peers : keySyncPanes params full window pane = []) :
    keyPaneWrites params full target { paneBatch := { items := [.text text] } } =
      .ok (if text.isEmpty then [] else [(pane.id, text)]) := by
  simp [keyPaneWrites, found, dead, live, input, peers, keyInputBytes,
    bind, Except.bind, pure, Except.pure]
  split <;> rfl

theorem runKeys_send_emits (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (target : Find.FindState) (reply : Keys.Reply) (output : Keys.Output)
    (sent : List (Nat × Bytes))
    (name : Sessions.entryName cmd = bytes "send-keys" ∨ Sessions.entryName cmd = bytes "send-prefix")
    (prepared : prepareKeys params full inv cmd = .ok target)
    (responded : Keys.run (keyStoreFor full inv) (keyContext params full inv cmd target) cmd = some reply)
    (produced : reply.result = .ok output) (noStatus : output.status = [])
    (encoded : keyPaneWrites params full target output = .ok sent) :
    runKeys params full inv cmd = complete full output.lines none [] sent := by
  have send : Keys.isSend (Sessions.entryName cmd) = true := by
    rcases name with h | h <;> rw [h] <;> decide +kernel
  have noBind : ((Sessions.entryName cmd) == bytes "bind-key") = false := by
    rcases name with h | h <;> rw [h] <;> decide +kernel
  have noUnbind : ((Sessions.entryName cmd) == bytes "unbind-key") = false := by
    rcases name with h | h <;> rw [h] <;> decide +kernel
  have frame : finishKeys params full cmd reply = full := by
    simp [finishKeys, noBind, noUnbind]
  simp [runKeys, prepared, responded, produced, noStatus, send, encoded, frame]

example : writes (command mainSession ["send-keys", "-K", "-c", "absent", "a"]) = some [] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command mainSession ["send-keys", "-c", "absent", "M-é"]) =
    some [(0, 27 :: bytes "é")] := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command (next mainSession ["set-option", "-s", "backspace", "0x7f"])
    ["send-keys", "BSpace"]) = some [(0, [127])] := by
  unfold next command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : observe (command mainSession ["send-keys", "-X", "cancel"]) =
    some (.error, [], some (bytes "not in a mode")) := by
  unfold command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

example : writes (command (next mainSession ["set-option", "prefix", "0xe9"]) ["send-prefix"]) =
    some [(0, bytes "é")] := by
  unfold next command
  rewrite [keySession_checked, keySession_input, keyParams_checked]
  decide +kernel

private def syncedInputSession : Full :=
  let st := Sessions.putOption inputSession.state (.window 0) "synchronize-panes" (.number 1)
  let window := st.windows.head!
  let next := { window with
    layout := { window.layout with root := .node .lr 80 24 [.pane 0 40 24, .pane 1 39 24], next := 2 }
    panes := window.panes ++ [{ id := 1, pid := 2 }]
    tiledZOrder := none
    tiledOrderValid := by simp }
  { inputSession with state := { st with
      windows := [next], options := Options.addPane st.options 1 0, nextPane := 2 } }

example :
    keyPaneWrites checkedKeyParams syncedInputSession { pane := some 0 }
      { paneBatch := { items := [.key 0x63adb8e4], repetitions := 2 } } =
    .ok [(0, bytes "中中"), (1, bytes "中中")] := by kernel_refl

end Tmuxspec.Server.Exec.KeysCases
