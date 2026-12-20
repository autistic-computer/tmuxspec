import Tmuxspec.Layout.JsonApply
import Tmuxspec.Layout.JsonThm

namespace Tmuxspec.LayoutV2

open LayoutJson

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option Elab.async false

def layoutReplyError (input : Bytes) : Option Bytes :=
  let l := Layout.init 80 24
  match selectLayoutStringBytes l (Focus.init l) input with
  | .rejected cause => some (layoutErrorBytes input cause ++ [10])
  | _ => none

example : (let l := Layout.init 80 24
    let raw := bytes "{\"V\":2,\"" ++ [128] ++ bytes "\":1,\"" ++ [129] ++
      bytes r#"":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0}}"#
    (match selectLayoutStringBytes l (Focus.init l) raw with
      | .done after f false => some (LayoutV1.print after.root, printV2 after f 0)
      | _ => none) == some ("b25d,80x24,0,0,0",
        some r#"{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}"#)) = true := by decide

example : (layoutReplyError [123, 255, 125] ==
    some (bytes "tokenization error: " ++ [255, 125] ++ bytes ": " ++ [123, 255, 125, 10])) = true := by decide

example : (let lead := bytes r#"{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0},"k":12345"#
    layoutReplyError (lead ++ [255, 125]) ==
      some (bytes "invalid number: 12345" ++ [255, 125] ++ bytes ": " ++ lead ++ [255, 125, 10])) = true :=
    by decide

def refusedCommand (l : Layout) (f : Focus) (c : Cmd) : Option (String × String × Option String) :=
  match l.execRetained c with
  | .noop => do
    let error ← l.protocolError c .noop
    let after := l.stepRetained c .noop
    return (error, LayoutV1.print after.root.tiledPart, printV2 after f 0)
  | _ => none

def maximumResizeWindow : Layout := {
  root := .node .lr 10000 10 [.pane 0 4000 10, .pane 1 5999 10]
  next := 2
  manual := none
}

def maximumResizeCommand : Cmd := .resizeTo 0 .lr (.percent 110)

example : (let l := maximumResizeWindow
    match l.execRetained maximumResizeCommand with
    | .noop => l.protocolError maximumResizeCommand .noop
    | _ => none) = some "width too large" := by decide +kernel

example : let after := maximumResizeWindow.stepRetained maximumResizeCommand .noop
    LayoutV1.printChars after.root.tiledPart = fixtureChars "5d11,10000x10,0,0{4000x10,0,0,0,5999x10,4001,0,1}" :=
    by decide +kernel

example : let after := maximumResizeWindow.stepRetained maximumResizeCommand .noop
    printChars after (Focus.init maximumResizeWindow) 0 =
      some (fixtureChars r#"{"V":2,"L":{"t":"h","w":10000,"h":10,"x":0,"y":0,"c":[{"t":"p","w":4000,"h":10,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":5999,"h":10,"x":4001,"y":0,"i":1,"I":"%1"}]}}"#) :=
    by decide +kernel

example : (let l : Layout := {
      root := .node .tb 80 24 [.pane 0 80 7, .pane 1 80 16, .node .lr 0 0 []]
      next := 2
      manual := none
    }
    refusedCommand l (Focus.init l) (.splitFull .lr false none) ==
      some ("no space for a new pane", "3706,80x24,0,0[80x7,0,0,0,80x16,0,8,1]", none)) = true :=
    by decide

def focusFixtureLayout (panes : List String) : String :=
  r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":["# ++
    String.intercalate "," panes ++ "]}}"

def focusFixturePane (x width index : Nat) (marks : String := "") : String :=
  "{\"t\":\"p\",\"w\":" ++ toString width ++ ",\"h\":25,\"x\":" ++ toString x ++
    ",\"y\":0,\"i\":" ++ toString index ++ marks ++ "}"

def focusFixturePair (first second : String) (firstIndex : Nat := 0) (secondIndex : Nat := 1) : String :=
  focusFixtureLayout [focusFixturePane 0 40 firstIndex first, focusFixturePane 41 40 secondIndex second]

def selectFixtureFocus (detached : Bool) (input : String) : Except Bytes (Layout × Focus) :=
  let (l, f) := Focus.run 81 25 [.command (.split 0 .lr false none) detached]
  match selectLayoutStringBytes l f (bytes input) with
  | .done l' f' _ => .ok (l'.refitRetained, f')
  | .rejected cause => .error (layoutErrorBytes (bytes input) cause ++ [10])
  | _ => .error []

def observeFixtureFocus (detached : Bool) (input : String) :
    Bytes × Option (Nat × Option Nat × List (Nat × PaneMark)) :=
  match selectFixtureFocus detached input with
  | .ok (l, f) => ([], some (f.active, f.last.head?, l.root.paneIds.map (fun id => (id, paneMark f id))))
  | .error error => (error, none)

example : observeFixtureFocus false (focusFixturePair "" "") =
    ([], some (1, none, [(0, .unmarked), (1, .active)])) := by decide +kernel

example : observeFixtureFocus true (focusFixturePair ",\"l\":8" ",\"a\":true") =
    ([], some (1, some 0, [(0, .last 0), (1, .active)])) := by decide +kernel

example : observeFixtureFocus true (focusFixturePair ",\"a\":true" ",\"l\":9" 20 7) =
    ([], some (1, some 0, [(1, .active), (0, .last 0)])) := by decide +kernel

def activeOnLastFixture : String := focusFixturePair ",\"l\":0" ",\"l\":2"

example : observeFixtureFocus true activeOnLastFixture =
    ([], some (0, some 0, [(0, .active), (1, .last 1)])) := by decide +kernel

example : (selectFixtureFocus true activeOnLastFixture).toOption.map Prod.snd =
    some ⟨0, [0, 1]⟩ := by decide +kernel

example : observeFixtureFocus true (focusFixturePair ",\"l\":9" ",\"l\":2") =
    ([], some (0, some 1, [(0, .active), (1, .last 0)])) := by decide +kernel

example : observeFixtureFocus false (focusFixturePair ",\"a\":false,\"l\":\"ignored\"" "") =
    ([], some (1, none, [(0, .unmarked), (1, .active)])) := by decide +kernel

example : observeFixtureFocus true
      (focusFixturePair ",\"l\":75" ",\"a\":true,\"l\":\"ignored\"") =
    ([], some (1, some 0, [(0, .last 0), (1, .active)])) := by decide +kernel

example : let wire := focusFixturePair ",\"a\":true" ",\"a\":true"
    observeFixtureFocus true wire =
      (bytes "more than one active pane: " ++ bytes wire ++ [10], none) := by decide +kernel

example : observeFixtureFocus true (focusFixtureLayout [
      focusFixturePane 0 26 0 ",\"l\":9",
      focusFixturePane 27 26 1 ",\"l\":2",
      focusFixturePane 54 27 2 ",\"a\":true"]) =
    ([], some (0, some 1, [(0, .active), (1, .last 0)])) := by decide +kernel

example : let wire := focusFixturePair ",\"l\":1" ",\"l\":1"
    observeFixtureFocus true wire =
      (bytes "duplicate last pane index: " ++ bytes wire ++ [10], none) := by decide +kernel

def manualOwnSelection (width : Nat) : Option (Nat × Nat × Nat × Bool) := do
  let (l, f) := Focus.run 81 25 [.command (.split 0 .lr false none) true,
    .command (.window width 20) true]
  let wire ← printV2 l f 0
  match selectLayoutStringBytes l f (bytes wire) with
  | .done after focus empty =>
    let fitted := after.refitRetained
    let printed ← printWindowV2 fitted focus 0 empty
    return (fitted.root.sx, fitted.root.sy, focus.active, printed == wire)
  | _ => none

example : manualOwnSelection 60 = some (60, 20, 0, true) := by decide +kernel

example : manualOwnSelection 1 = some (3, 20, 0, true) := by decide +kernel

theorem readers_correct_top_cell :
    let root := Cell.node .lr 70 15 [.pane 0 5 4, .pane 1 4 4]
    let parsed := ParsedCell.node .lr ⟨0, 0, 70, 15⟩
      [.pane ⟨0, 0, 5, 4⟩ ⟨0, none, none, none⟩,
       .pane ⟨6, 0, 4, 4⟩ ⟨1, none, none, none⟩]
    let corrected := Cell.node .lr 10 4 [.pane 0 5 4, .pane 1 4 4]
    LayoutV1.layoutCheck root = false ∧ LayoutV1.validate root = some corrected ∧
      prepareSelection 2 parsed 0 = .ok corrected := by
  exact ⟨rfl, rfl, rfl⟩

end Tmuxspec.LayoutV2
