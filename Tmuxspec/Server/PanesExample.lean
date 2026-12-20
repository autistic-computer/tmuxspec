import Tmuxspec.Server.Panes
import Tmuxspec.Server.Formats
import Tmuxspec.Options.Table
import Tmuxspec.Server.BaseExample
import Tmuxspec.Layout.Json

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

def fixtureExpand (st : State) (_ : Invocation) (target : Find.FindState) (format : Bytes) : Option Bytes :=
  let id := target.pane.getD 0
  let wd := target.window.bind (windowById st)
  if format == bytes "#{pane_id}" then some (bytes ("%" ++ toString id))
  else if format == bytes "#{pane_active}" then
    some (if wd.any (fun w => w.focus.active == id) then bytes "1" else bytes "0")
  else if format == bytes "#{size_value}" then some (bytes "30%")
  else if format == bytes printableTarget then do
    let sd ← target.session >>= sessionById st
    let link ← target.link
    let w ← wd
    return sd.name ++ bytes (":" ++ toString link.index ++ "." ++ toString (w.layout.paneIds.idxOf id))
  else some format

def fixtureGiven : Given := { workedGiven with expand := fixtureExpand }

def fixtureState : State := Id.run do
  let st := initial fixtureGiven workedStartup
  let (wid, st) := freshWindow st
  let (pid, st) := freshPane st
  let (sid, st) := freshSession st
  let (created, st) := tick st
  let (point, st) := freshActivePoint st
  let layout := Layout.init 81 25
  let w : Window := {
    id := wid
    name := bytes "test"
    layout
    focus := Focus.init layout
    panes := [{ paneWithProcess fixtureGiven pid with activePoint := point }] }
  let st := insertWindow st w
  let st := insertSession st { workedSession sid "s" 0 wid created with attached := 1 }
  let options := Options.addPane (Options.addWindow (Options.addSession st.options sid) wid) pid wid
  return { st with options, clients := [{ name := bytes "control", session := some sid }] }

def fixtureInv : Invocation := { client := some 0 }

theorem plainBuildArgs (ops : Parse.BuildOps) (ctx : Parse.Ctx) (noAlias : Bool)
    (cursor : Parse.Build.Cursor) (argv : List Bytes) :
    Parse.Build.arguments ops ctx noAlias cursor (argv.map Parse.RawArg.text) =
      .ok (argv.map Parse.Value.text, cursor) := by
  induction argv with
  | nil => rw [List.map_nil, Parse.Build.arguments]; rfl
  | cons word argv ih =>
    rw [List.map_cons, Parse.Build.arguments, ih]
    rfl

theorem splitPlainArguments (line : Nat) (argv : List Bytes) (rev : List Parse.RawArg)
    (ends : ∀ b ∈ argv, Parse.Build.argumentEnd b = (false, some b)) :
    Parse.Build.split line rev argv =
      if (rev.reverse ++ argv.map Parse.RawArg.text).isEmpty then []
      else [(line, rev.reverse ++ argv.map Parse.RawArg.text)] := by
  induction argv generalizing rev with
  | nil => simp [Parse.Build.split]
  | cons word rest ih =>
    rw [Parse.Build.split, ends word (by simp)]
    simp only [Bool.false_eq_true, ite_false]
    rw [ih _ (fun b hb => ends b (by simp [hb]))]
    simp [List.reverse_cons, List.append_assoc]

theorem plainArgv (word : String) (argv : List String)
    (ends : ∀ b ∈ (word :: argv).map bytes,
      Parse.Build.argumentEnd b = (false, some b)) :
    (Parse.parseArguments {} Parse.Env.empty ((word :: argv).map bytes)).result =
      match Parse.parseCmd Parse.table 0 0 (((word :: argv).map bytes).map Parse.Value.text) with
      | .ok cmd => .ok [Parse.Build.setGroup 0 cmd]
      | .error cause => .error (Parse.Build.atLine {} 0 cause) := by
  unfold Parse.parseArguments Parse.build
  simp only [Parse.argumentsCtx] at *
  have split : Parse.splitArguments 0 ((word :: argv).map bytes) =
      [(0, ((word :: argv).map bytes).map Parse.RawArg.text)] := by
    unfold Parse.splitArguments
    rw [splitPlainArguments _ _ _ ends]
    rfl
  rw [split, Parse.Build.commands]
  unfold Parse.Build.command
  simp only [Parse.Build.aliasFor, List.find?_nil, Option.map_none, List.map_cons]
  rw [← List.map_cons, plainBuildArgs]
  cases h : Parse.parseCmd Parse.table 0 0
      (Parse.Value.text (bytes word) :: argv.map (Parse.Value.text ∘ bytes)) <;>
    simp [Parse.buildOps, Parse.Build.allocate, Parse.Build.commands, h, Parse.Build.Result.toOutcome,
      Bind.bind, Except.bind, Except.map] <;> rfl

def parsedArgv (argv : List String) : Except Parse.ParseError (List Command) :=
  (Parse.parseArguments {} Parse.Env.empty (argv.map bytes)).result

def directArgv : List String → Except Parse.ParseError (List Command)
  | [] => .ok []
  | word :: rest =>
    match Parse.parseCmd Parse.table 0 0 ((word :: rest).map (Parse.Value.text ∘ bytes)) with
    | .ok cmd => .ok [Parse.Build.setGroup 0 cmd]
    | .error cause => .error (Parse.Build.atLine {} 0 cause)

theorem parsedArgv_eq_direct (argv : List String)
    (ends : ∀ b ∈ argv.map bytes, Parse.Build.argumentEnd b = (false, some b)) :
    parsedArgv argv = directArgv argv := by
  cases argv with
  | nil =>
    unfold parsedArgv directArgv Parse.parseArguments Parse.build
    simp [Parse.argumentsCtx, Parse.splitArguments, Parse.Build.split, Parse.Build.commands] <;> rfl
  | cons word rest => simpa [parsedArgv, directArgv] using plainArgv word rest ends

def stepWith (parse : List String → Except Parse.ParseError (List Command)) (st : State)
    (inv : Invocation) (argv : List String) : Option Step := do
  let cmds ← (parse argv).toOption
  let cmd ← cmds.head?
  runPlain fixtureGiven st inv cmd

def argvStep := stepWith parsedArgv

def sequenceWith (parse : List String → Except Parse.ParseError (List Command))
    (seq : List (List String)) (st : State) (inv : Invocation) : Step :=
  match seq with
  | [] => success st
  | args :: rest =>
    match stepWith parse st inv args with
    | none => outside st "fixture parse or dispatch"
    | some step =>
      if step.status != .ok || rest.isEmpty then step else
        let next := sequenceWith parse rest step.state { inv with current := step.current.getD inv.current }
        { next with lines := step.lines ++ next.lines, events := step.events ++ next.events }

def sequence (seq : List (List String)) (st : State := fixtureState)
    (inv : Invocation := fixtureInv) : Step :=
  sequenceWith parsedArgv seq st inv

theorem sequence_eq_direct (seq : List (List String)) (st : State) (inv : Invocation)
    (ends : ∀ argv ∈ seq, ∀ b ∈ argv.map bytes, Parse.Build.argumentEnd b = (false, some b)) :
    sequence seq st inv = sequenceWith directArgv seq st inv := by
  unfold sequence
  induction seq generalizing st inv with
  | nil => rfl
  | cons argv rest ih =>
    have h := parsedArgv_eq_direct argv (ends argv (by simp))
    have remaining := fun argv (mem : argv ∈ rest) => ends argv (List.mem_cons_of_mem _ mem)
    simp only [sequenceWith, stepWith, h]
    split
    · rfl
    · rw [ih _ _ remaining]

def layoutJSON (seq : List (List String)) : Option String := do
  let step := sequence seq
  if step.status != .ok then none else
    let w ← windowById step.state 0
    Tmuxspec.printV2 w.layout w.focus 0

def horizontalDetached : List (List String) := [["split-window", "-hd"]]
def horizontal : List (List String) := [["split-window", "-h"]]
def verticalDetached : List (List String) := [["split-window", "-vd"]]
def vertical : List (List String) := [["split-window", "-v"]]
def nested : List (List String) := horizontalDetached ++ [["split-window", "-d", "-t", "%0"]]
def picked : List (List String) := nested ++ [["select-pane", "-t", "%1"], ["select-pane", "-t", "%2"]]

def three : List (List String) := horizontalDetached ++ [["split-window", "-hd", "-t", "%1"]]

def threeWithFocus (f : Focus) : State :=
  let st := (sequence three).state
  let w := (windowById st 0).getD default
  replaceWindow st { w with focus := f }

macro "checkPaneSequence" : tactic =>
  `(tactic|
    (simp (disch := decide +kernel) only [layoutJSON, horizontalDetached, horizontal, verticalDetached,
      vertical, nested, picked, three, threeWithFocus, List.cons_append, List.nil_append,
      sequence_eq_direct, plainArgv] <;> decide +kernel))

theorem layoutRow01 : layoutJSON ([]) =
    some "{\"V\":2,\"L\":{\"t\":\"p\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}" := by
  checkPaneSequence

theorem layoutRow02 : layoutJSON (horizontalDetached) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"i\":1,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow03 : layoutJSON (horizontal) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow04 : layoutJSON (verticalDetached) =
    some "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":81,\"h\":12,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":81,\"h\":12,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow05 : layoutJSON (vertical) =
    some "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":81,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":81,\"h\":12,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow06 : layoutJSON ([["split-window", "-hb", "-l", "20"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":20,\"h\":25,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":60,\"h\":25,\"x\":21,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%0\"}]}}" := by
  checkPaneSequence

theorem layoutRow07 : layoutJSON ([["split-window", "-vbd", "-l", "8"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":81,\"h\":8,\"x\":0,\"y\":0,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":81,\"h\":16,\"x\":0,\"y\":9,\"a\":true,\"i\":1,\"I\":\"%0\"}]}}" := by
  checkPaneSequence

theorem layoutRow08 : layoutJSON (verticalDetached ++ [["select-pane", "-t", "%1"], ["select-pane", "-t", "%0"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":81,\"h\":12,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":81,\"h\":12,\"x\":0,\"y\":13,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow09 : layoutJSON (nested) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"i\":2,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow10 : layoutJSON (horizontalDetached ++ [["split-window", "-t", "%0"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"i\":2,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow11 : layoutJSON (horizontalDetached ++ [["split-window", "-vbd", "-t", "%1", "-l", "8"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":8,\"x\":41,\"y\":0,\"i\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":16,\"x\":41,\"y\":9,\"i\":2,\"I\":\"%1\"}]}]}}" := by
  checkPaneSequence

theorem layoutRow12 : layoutJSON (verticalDetached ++ [["split-window", "-hd", "-t", "%1"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":81,\"h\":12,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"h\",\"w\":81,\"h\":12,\"x\":0,\"y\":13,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":41,\"y\":13,\"i\":2,\"I\":\"%2\"}]}]}}" := by
  checkPaneSequence

theorem layoutRow13 : layoutJSON (nested ++ [["select-pane", "-t", "%1"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"a\":true,\"i\":2,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow14 : layoutJSON (picked) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow15 : layoutJSON (picked ++ [["select-pane", "-t", "%0"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"l\":0,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"l\":1,\"i\":2,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow16 : layoutJSON (picked ++ [["swap-pane", "-s", "%0", "-t", "%1"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"l\":0,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"l\":1,\"i\":2,\"I\":\"%0\"}]}}" := by
  checkPaneSequence

theorem layoutRow17 : layoutJSON (picked ++ [["swap-pane", "-d", "-s", "%0", "-t", "%2"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%0\"}]},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"l\":1,\"i\":2,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow18 : layoutJSON (picked ++ [["swap-pane", "-d", "-s", "%2", "-t", "%0"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"l\":0,\"i\":1,\"I\":\"%0\"}]},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"l\":1,\"i\":2,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow19 : layoutJSON (picked ++ [["rotate-window", "-D"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%0\"}]},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%2\"}]}}" := by
  checkPaneSequence

theorem layoutRow20 : layoutJSON (picked ++ [["rotate-window", "-U"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"v\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%1\"}]},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"l\":1,\"i\":2,\"I\":\"%0\"}]}}" := by
  checkPaneSequence

theorem layoutRow21 : layoutJSON (picked ++ [["select-pane", "-t", "%0"], ["kill-pane", "-t", "%0"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow22 : layoutJSON (picked ++ [["kill-pane", "-t", "%1"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":81,\"h\":12,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":81,\"h\":12,\"x\":0,\"y\":13,\"a\":true,\"i\":1,\"I\":\"%2\"}]}}" := by
  checkPaneSequence

theorem layoutRow23 : layoutJSON (nested ++ [["kill-pane", "-t", "%0"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%2\"},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"i\":1,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow25 : layoutJSON (horizontalDetached ++ [["resize-pane", "-t", "%0", "-x", "30"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":30,\"h\":25,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":50,\"h\":25,\"x\":31,\"y\":0,\"i\":1,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow26 : layoutJSON (horizontalDetached ++ [["resize-window", "-x", "85", "-y", "27"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":85,\"h\":27,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":42,\"h\":27,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":42,\"h\":27,\"x\":43,\"y\":0,\"i\":1,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow27 : layoutJSON (picked ++ [["select-layout", "even-vertical"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":81,\"h\":8,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":81,\"h\":8,\"x\":0,\"y\":9,\"a\":true,\"i\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":81,\"h\":7,\"x\":0,\"y\":18,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow28 : layoutJSON (picked ++ [["next-layout"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":27,\"h\":25,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":26,\"h\":25,\"x\":28,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%2\"},{\"t\":\"p\",\"w\":26,\"h\":25,\"x\":55,\"y\":0,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow29 : layoutJSON (picked ++ [["previous-layout"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"h\",\"w\":81,\"h\":12,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":12,\"x\":41,\"y\":0,\"a\":true,\"i\":1,\"I\":\"%2\"}]},{\"t\":\"p\",\"w\":81,\"h\":12,\"x\":0,\"y\":13,\"l\":0,\"i\":2,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow30 : layoutJSON ([["split-window", "-hb", "-l", "20"], ["select-layout", "-E"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":25,\"x\":41,\"y\":0,\"l\":0,\"i\":1,\"I\":\"%0\"}]}}" := by
  checkPaneSequence

theorem layoutRow31 : layoutJSON (horizontal ++ [["select-layout", "b845,81x25,0,0[81x7,0,0,0,81x7,0,8,1,81x9,0,16,99]"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":81,\"h\":7,\"x\":0,\"y\":0,\"l\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":81,\"h\":17,\"x\":0,\"y\":8,\"a\":true,\"i\":1,\"I\":\"%1\"}]}}" := by
  checkPaneSequence

theorem layoutRow38 : layoutJSON (horizontalDetached ++ [["split-window", "-fbv", "-l", "5"]]) =
    some "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":81,\"h\":5,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%2\"},{\"t\":\"h\",\"w\":81,\"h\":19,\"x\":0,\"y\":6,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":19,\"x\":0,\"y\":6,\"l\":0,\"i\":1,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":19,\"x\":41,\"y\":6,\"i\":2,\"I\":\"%1\"}]}]}}" := by
  checkPaneSequence

def orderOf (s : Step) (wid : Nat := 0) : List Nat :=
  (windowById s.state wid).map (·.panes.map Pane.id) |>.getD []

def focusOf (s : Step) (wid : Nat := 0) : Option Focus :=
  (windowById s.state wid).map Window.focus

def paneOf (s : Step) (id : Nat) : Option Pane :=
  (paneById s.state id).map Prod.snd

theorem paneRow01 :
    let r := sequence [["split-window", "-d"], ["display-message", "-p", "done"]]
    orderOf r = [0, 1] ∧ focusOf r = some ⟨0, []⟩ ∧ r.lines = [bytes "done"] := by
  checkPaneSequence

theorem paneRow02 :
    (sequence (three ++ [["split-window", "-bd", "-t", "%1"], ["list-panes", "-F", "#{pane_id}"]])).lines =
      ["%0", "%3", "%1", "%2"].map bytes := by
  checkPaneSequence

theorem paneRow03 :
    orderOf (sequence (three ++ [["split-window", "-bfd", "-t", "%1"]])) = [3, 0, 1, 2] := by
  checkPaneSequence

theorem paneRow04 :
    orderOf (sequence (three ++ [["split-window", "-fd", "-t", "%1"]])) = [0, 1, 2, 3] := by
  checkPaneSequence

theorem paneRow05 :
    let r := sequence [["split-window", "-hv", "-l", "40%", "-p", "5"]]
    (windowById r.state 0).map (fun w => w.layout.root.dump 0 0) =
      some "81x25,0,0{48x25,0,0,0,32x25,49,0,1}" := by
  checkPaneSequence

theorem paneRow08 :
    let r := sequence [["split-window", "-B", "bogus"], ["display-message", "-p", "skipped"]]
    r.error = some (bytes "pane-border-lines unknown value: bogus") ∧ r.lines = [] ∧
      r.state.nextPane = 1 := by
  checkPaneSequence

theorem paneRow12 :
    let r := sequence [["split-window", "-S", "invalid-style"]]
    (Options.options_get_string fixtureGiven.catalog r.state.options (.pane 1)
      (bytes "pane-active-border-style")).toOption = some (bytes "invalid-style") := by
  checkPaneSequence

theorem paneRow13 :
    let r := sequence [["split-window", "-E"], ["display-message", "-p", "#{pane_id}"]]
    r.lines = [bytes "%1"] ∧ (paneOf r 1).map (·.pid) = some 0 := by
  checkPaneSequence

theorem paneRow14 :
    let r := sequence [["split-window", "-dE"], ["display-message", "-p", "#{pane_id}"]]
    r.lines = [bytes "%0"] ∧ (paneOf r 1).map (·.pid) = some 0 := by
  checkPaneSequence

theorem paneRow18 :
    let st := threeWithFocus ⟨1, [2, 0]⟩
    let r := sequence [["kill-pane", "-t", "%1"]] st
    orderOf r = [0, 2] ∧ focusOf r = some ⟨2, [0]⟩ ∧ r.state.nextActivePoint = st.nextActivePoint := by
  checkPaneSequence

theorem paneRow19 :
    focusOf (sequence [["kill-pane", "-t", "%1"]] (threeWithFocus ⟨1, []⟩)) =
      some ⟨0, []⟩ := by checkPaneSequence

theorem paneRow20 :
    focusOf (sequence [["kill-pane", "-t", "%0"]] (threeWithFocus ⟨0, []⟩)) =
      some ⟨1, []⟩ := by checkPaneSequence

theorem paneRow22 :
    let r := sequence [["kill-pane", "-a", "-t", "%2"]] (threeWithFocus ⟨0, [1, 2]⟩)
    orderOf r = [2] ∧ focusOf r = some ⟨2, []⟩ := by checkPaneSequence

theorem paneRow23 :
    let r := sequence [["kill-pane", "-a", "-t", "%2", "-f", "#{pane_active}"]]
      (threeWithFocus ⟨0, [1, 2]⟩)
    orderOf r = [2] ∧ focusOf r = some ⟨2, []⟩ := by checkPaneSequence

theorem paneRow27 :
    let r := sequence [["kill-pane"]] fixtureState
    r.state.windows.length = 0 ∧ r.state.sessions.length = 0 ∧ !r.events.contains (bytes "pane-died") := by
  checkPaneSequence

theorem paneRow31 :
    let r := sequence (horizontalDetached ++ [["select-pane", "-d", "-t", "%1"], ["last-pane", "-de"]])
    (paneOf r 1).map (·.inputOff) = some false ∧ focusOf r = some ⟨0, []⟩ := by checkPaneSequence

theorem paneRow32 :
    let r := sequence (three ++ [["last-pane"], ["display-message", "-p", "skipped"]])
    r.error = some (bytes "no last pane") ∧ r.lines = [] := by checkPaneSequence

theorem paneRow41 :
    let r := sequence (horizontalDetached ++ [["swap-pane", "-d", "-s", "%0", "-t", "%1"]])
    orderOf r = [1, 0] ∧ focusOf r = some ⟨0, [1]⟩ ∧ r.state.nextActivePoint = 3 := by
  checkPaneSequence

theorem paneRow42 :
    let r := sequence (horizontal ++ [["swap-pane", "-d", "-s", "%0", "-t", "%1"]])
    orderOf r = [1, 0] ∧ focusOf r = some ⟨0, [1]⟩ ∧ r.state.nextActivePoint = 3 := by
  checkPaneSequence

theorem paneRow47 :
    let r := sequence [["rotate-window", "-U"]] (threeWithFocus ⟨1, []⟩)
    orderOf r = [1, 2, 0] ∧ focusOf r = some ⟨2, [1]⟩ ∧ (r.current >>= (·.pane)) = some 2 := by
  checkPaneSequence

theorem paneRow49 :
    let r := sequence [["break-pane", "-s", "%0", "-t", "s:4", "-n", "moved", "-P"]]
    orderOf r = [0] ∧ (windowById r.state 0).map (·.name) = some (bytes "moved") ∧
      (sessionById r.state 0).map (·.links) = some [⟨4, 0⟩] ∧
      r.lines = [bytes "s:4.0"] ∧ r.current = none := by checkPaneSequence

theorem paneRow50 :
    (sequence [["break-pane", "-s", "%0", "-t", "s:0"]]).error = some (bytes "same index: 0") := by
  checkPaneSequence

theorem paneRow51 :
    let st := fixtureState
    let s := { workedSession 0 "s" 0 0 0 with group := some (bytes "g") }
    let peer := { workedSession 1 "other" 0 0 0 with group := some (bytes "g") }
    let st := insertSession (replaceSession st s) peer
    let r := sequence [["break-pane", "-s", "s:0.0", "-t", "other:4"]] st
    r.error = some (bytes "sessions are grouped") := by checkPaneSequence

theorem paneRow53 :
    let st := threeWithFocus ⟨1, []⟩
    let r := sequence [["break-pane", "-d", "-s", "%1", "-t", "s:4"]] st
    orderOf r = [0, 2] ∧ orderOf r 1 = [1] ∧ focusOf r = some ⟨0, []⟩ ∧
      focusOf r 1 = some ⟨1, []⟩ ∧ r.current = none ∧
      (paneOf r 1).map (·.activePoint) = (paneOf (success st) 1).map (·.activePoint) := by
  checkPaneSequence

theorem paneRow55 :
    orderOf (sequence (three ++ [["join-pane", "-df", "-s", "%0", "-t", "%1"]])) =
      [1, 0, 2] := by checkPaneSequence

theorem paneRow59 :
    (errorValue (Parse.parseArguments {} Parse.Env.empty
      (["move-pane", "-p", "20", "-s", "%0", "-t", "%1"].map bytes)).result |>.map
        (·.message)) = some (bytes "command move-pane: unknown flag -p") := by checkPaneSequence

theorem paneRow70 :
    let r := sequence [["display-message", "-p", "before"], ["kill-pane", "-f", "1"],
      ["display-message", "-p", "after"]]
    r.lines = [bytes "before"] ∧ r.error = some (bytes "-f only valid with -a") := by checkPaneSequence

theorem paneRow77 :
    let inv := { fixtureInv with current := ⟨some 0, some ⟨0, 0⟩, some 0, some 0, -1⟩ }
    let r := sequence [["swap-pane", "-s", "%0", "-t", "%1"], ["display-message", "-p", "#{pane_id}"]]
      (sequence horizontalDetached).state inv
    r.lines = [bytes "%0"] := by checkPaneSequence

theorem paneRow78 :
    let inv := { fixtureInv with current := ⟨some 0, some ⟨0, 0⟩, some 0, some 0, -1⟩ }
    let r := sequence [["kill-pane", "-t", "%0"], ["display-message", "-p", "#{pane_id}"]]
      (sequence horizontalDetached).state inv
    r.lines = [bytes "%1"] := by checkPaneSequence

theorem paneRow109 :
    let r := sequence (three ++ [["select-pane", "-l"], ["display-message", "-p", "skipped"]])
    r.events.getLast? = some (bytes "command-error") ∧ r.lines = [] := by checkPaneSequence

theorem paneRow112 :
    let r := sequence [["split-window", "-l", "#{size_value}"]]
    r.error = some (bytes "invalid tiled geometry invalid") ∧ r.state.nextPane = 1 := by
  checkPaneSequence

def harnessPaneGiven : Given :=
  let ctx : Formats.Context := { catalog := Options.catalog, convert := fixtureGiven.convert, environment := {} }
  { fixtureGiven with catalog := ctx.catalog, expand := fun st inv target text =>
    Formats.expandForWith ctx st inv target inv.formatLocals text }

def harnessPaneStep (st : State) (cmds : List (List String)) (inv : Invocation := {}) :
    Option Step := do
  cmds.foldlM (fun (before : Step) argv => do
    if before.status != .ok then none else
    let [cmd] ← (directArgv argv).toOption | none
    let call := { inv with current := before.current.getD inv.current }
    (Sessions.run harnessPaneGiven before.state call cmd).orElse fun _ =>
      run harnessPaneGiven before.state call cmd) (success st)

def harnessPaneSequence (cmds : List (List String)) (inv : Invocation := {}) :
    Option (Status × List Bytes) := do
  let last ← harnessPaneStep fixtureState cmds inv
  return (last.status, last.lines)

example : harnessPaneSequence
    [["new-window", "-d", "-t", "s:2", "-n", "w2", "cat", "-"],
     ["break-pane", "-d", "-s", "s:0.%0", "-t", "s"],
     ["list-sessions", "-F", "#{active_window_index}:#{session_stack}"]] =
    some (.ok, [bytes "2:2"]) := by
  decide +kernel

example : harnessPaneSequence
    [["new-window", "-d", "-t", "s:1", "-n", "w1", "cat", "-"],
     ["new-window", "-d", "-t", "s:2", "-n", "w2", "cat", "-"],
     ["kill-pane", "-t", "%0"],
     ["list-sessions", "-F", "#{active_window_index}:#{session_stack}"]] =
    some (.ok, [bytes "2:2"]) := by
  decide +kernel

example : harnessPaneSequence
    [["display-message", "-p", "-t", "%999", "#{session_id}|#{window_id}|#{pane_id}"]] fixtureInv =
    some (.ok, [bytes "||"]) := by
  decide +kernel

example : harnessPaneSequence
    [["split-window", "-d", "-h", "-t", "s:0", "cat", "-"],
     ["list-panes", "-t", "s:0", "-F", "#{pane_index}:#{line}|#{W:[#{line}:#{loop_index}]}"]] =
    some (.ok, [bytes "0:2|[:0]", bytes "1:2|[:0]"]) := by
  decide +kernel

def paneAuditState : State :=
  match windowById fixtureState 0 with
  | none => fixtureState
  | some w => replaceWindow fixtureState { w with layout := Layout.init 80 24 }

def auditPaneOutput (cmds : List (List String)) (st : State := paneAuditState) (inv : Invocation := {}) :
    Option (Status × List Bytes × Option Bytes) :=
  (harnessPaneStep st cmds inv).map fun r =>
    (if r.error.isSome then .error else r.status, r.lines, r.error)

def bottomBorderAuditState := setNumber paneAuditState (.window 0) "pane-border-status" 2

def paneHeightListing : List String := ["list-panes", "-F", "#{pane_height}"]

example : auditPaneOutput [["split-window", "-EP", "-F", "#{pane_start_path}"]]
    paneAuditState { callerDirectory := some (bytes "/tmp") } =
    some (.ok, [bytes "/tmp"], none) := by decide +kernel

example : auditPaneOutput
    [["split-window", "-E"], ["select-layout"], ["select-pane", "-t", "%0"],
     ["select-layout", "-o"], ["display-message", "-p", "#{pane_id}"]] =
    some (.ok, [bytes "%1"], none) := by decide +kernel

example : auditPaneOutput [["split-window", "-E"], ["break-pane", "-P", "-F", "#{window_name}"]]
    (setString paneAuditState (.session 0) "default-command" (bytes "exec sleep 60")) =
    some (.ok, [bytes "sleep"], none) := by decide +kernel

example : auditPaneOutput [["split-window", "-E"], ["select-layout", "-E"], paneHeightListing]
    bottomBorderAuditState = some (.ok, [bytes "11", bytes "11"], none) := by decide +kernel

example : auditPaneOutput
    [["split-window", "-E"], ["select-layout", "even-horizontal"], ["next-layout"], paneHeightListing]
    bottomBorderAuditState = some (.ok, [bytes "11", bytes "11"], none) := by decide +kernel

example : auditPaneOutput
    [["split-window", "-E"], ["select-layout", "main-horizontal"], ["previous-layout"], paneHeightListing]
    bottomBorderAuditState = some (.ok, [bytes "11", bytes "11"], none) := by decide +kernel

example : auditPaneOutput [["resize-window", "-y", "1"], ["display-message", "-p", "#{window_height}"]]
    bottomBorderAuditState = some (.ok, [bytes "2"], none) := by decide +kernel

example : auditPaneOutput
    [["split-window", "-E"], ["resize-pane", "-t", "%0", "-y", "0"],
     ["display-message", "-p", "-t", "%1", "#{pane_top}"]]
    (setNumber paneAuditState (.window 0) "pane-border-status" 1) =
    some (.ok, [bytes "3"], none) := by decide +kernel

example : auditPaneOutput
    [["split-window", "-hE"], ["resize-window", "-x", "1"], ["kill-pane"],
     ["display-message", "-p", "#{window_width}"]] =
    some (.ok, [bytes "3"], none) := by decide +kernel

example : auditPaneOutput
    [["new-window", "-Ed", "-t", ":1"], ["new-window", "-Ed", "-t", ":3"],
     ["link-window", "-s", ":0", "-t", ":2"], ["select-window", "-t", ":0"],
     ["kill-pane", "-t", ":0"], ["display-message", "-p", "#{window_index}"]] =
    some (.ok, [bytes "1"], none) := by decide +kernel

example : auditPaneOutput [["display-message", "-p", "-t", "@", "hello"]] =
    some (.error, [bytes "hello"], some (bytes "no current client")) := by decide +kernel

example : auditPaneOutput [["list-panes", "-F", "#{n:line}"]] =
    some (.ok, [bytes "1"], none) := by decide +kernel

end Tmuxspec.Server.Panes
