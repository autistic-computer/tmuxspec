import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.AuxLemma
import Tmuxspec.Server.PaneNotesFixture

namespace Tmuxspec.Server.Exec.PaneNotesCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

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

private abbrev ReplyView := Option (StepStatus × List Bytes × Option Bytes)
private abbrev NoteView := ReplyView × List (Nat × Bytes)

private def observedNotes : Reply → NoteView
  | .command result notes => (some (result.status, result.lines, result.error), notes.drop 2)
  | _ => (none, [])

private theorem observedNotes_fields (reply : Reply) :
    observedNotes reply = (notesView reply, asyncNotes reply) := by
  cases reply <;> rfl

private def twoNoteViews (exe : Exe) (first second : List String) (client : Option Nat) :
    NoteView × NoteView :=
  match notesRun exe first client with
  | (next, reply) => (observedNotes reply, observedNotes (notesRun next second client).2)

private theorem twoNoteViews_fields (exe : Exe) (first second : List String) (client : Option Nat)
    {beforeStatus afterStatus : ReplyView} {beforeNotes afterNotes : List (Nat × Bytes)}
    (checked : twoNoteViews exe first second client = ((beforeStatus, beforeNotes), (afterStatus, afterNotes))) :
    let (next, before) := notesRun exe first client
    let after := (notesRun next second client).2
    notesView before = beforeStatus ∧ asyncNotes before = beforeNotes ∧
      notesView after = afterStatus ∧ asyncNotes after = afterNotes := by
  cases ran : notesRun exe first client with
  | mk next before =>
    simp only [twoNoteViews, ran, observedNotes_fields] at checked
    have firstFields := congrArg Prod.fst checked
    have secondFields := congrArg Prod.snd checked
    exact ⟨congrArg Prod.fst firstFields, congrArg Prod.snd firstFields,
      congrArg Prod.fst secondFields, congrArg Prod.snd secondFields⟩

theorem case_select_pane_zoomed_mixed_cycle_and_Z :
    let exe := notesAttach (notesCmds notesStart [
      notesSession,
      ["split-window", "-h", "-t", "%0", "cat", "-"],
      ["new-pane", "-d", "-t", "%0", "cat", "-"],
      ["resize-pane", "-Z", "-t", "%1"]
    ])
    let (exe1, replyU) := notesRun exe ["select-pane", "-U", "-t", "%1"] (some 0)
    let replyZ := (notesRun exe1 ["select-pane", "-Z", "-t", "%0"] (some 0)).2
    notesView replyU = some (.ok, [], none) ∧
      asyncNotes replyU = [
        (0, bytes "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"),
        (0, bytes "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} b25e,80x24,0,0,1 *Z")
      ] ∧
      notesView replyZ = some (.ok, [], none) ∧
      asyncNotes replyZ = [
        (0, bytes "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"),
        (0, bytes "%window-pane-changed @0 %0"),
        (0, bytes "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} b25d,80x24,0,0,0 *Z")
      ] := by
  apply twoNoteViews_fields
  simp only [notesStart, notesParams_checked]
  kernel_refl

theorem case_previous_layout_zoomed_mixed_unzoom_first :
    let exe := notesAttach (notesCmds notesStart [
      notesSession,
      ["split-window", "-h", "-t", "%0", "cat", "-"],
      ["new-pane", "-d", "-t", "%0", "cat", "-"],
      ["resize-pane", "-Z", "-t", "%1"]
    ])
    let reply := (notesRun exe ["previous-layout", "-t", "s0:0"] (some 0)).2
    notesView reply = some (.ok, [], none) ∧
      asyncNotes reply = [
        (0, bytes "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"),
        (0, bytes "%layout-change @0 9295,80x24,0,0[80x11,0,0,0,80x12,0,12,1] 9295,80x24,0,0[80x11,0,0,0,80x12,0,12,1] *"),
        (0, bytes "%layout-change @0 9295,80x24,0,0[80x11,0,0,0,80x12,0,12,1] 9295,80x24,0,0[80x11,0,0,0,80x12,0,12,1] *")
      ] := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

theorem case_kill_overzoom_float_rezooms_active :
    let exe := notesAttach (notesCmds notesStart [
      notesSession,
      ["split-window", "-h", "-t", "%0", "cat", "-"],
      ["resize-pane", "-Z", "-t", "%1"],
      ["new-pane", "-A", "-t", "%1", "cat", "-"]
    ])
    let reply := (notesRun exe ["kill-pane", "-t", "%2"] (some 0)).2
    notesView reply = some (.ok, [], none) ∧
      asyncNotes reply = [
        (0, bytes "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"),
        (0, bytes "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"),
        (0, bytes "%window-pane-changed @0 %1"),
        (0, bytes "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} b25e,80x24,0,0,1 *Z")
      ] := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

end Tmuxspec.Server.Exec.PaneNotesCases
