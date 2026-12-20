import Tmuxspec.Layout.JsonRegression

namespace Tmuxspec.LayoutV2

open LayoutJson LayoutV1

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def readFailure (input : String) : Bytes :=
  match read (bytes input) with
  | .error e => e.message
  | .ok _ => []

def valueFailure (input : String) : Bytes :=
  match readValue (bytes input) with
  | .error e => e.message
  | .ok _ => []

def fixtureLayout (actions : List Focus.Action) : Layout × Focus :=
  Focus.run 81 25 actions

def selectPrint (state : Layout × Focus) (input : String) (base : Nat := 0) :
    Option (String × Focus) := do
  let (l, f) ← (selectLayoutV2 state.1 state.2 input).toOption
  return (← printV2 l f base, f)

def classicPrint (state : Layout × Focus) (input : String) : Option String :=
  match selectLayoutString state.1 state.2 input with
  | .done l f empty => printWindowV2 l f 0 empty
  | _ => none

def outsideJson (state : Layout × Focus) (input : String) : Bool :=
  match selectLayoutV2 state.1 state.2 input with
  | .error .outside => true
  | _ => false

def jsonPane (fields : String) : String :=
  "{\"V\":2,\"L\":{\"t\":\"p\",\"w\":81,\"h\":25,\"x\":0,\"y\":0," ++ fields ++ "}}"

def twoPanes (axis : String) (left right : String) : String :=
  "{\"V\":2,\"L\":{\"t\":\"" ++ axis ++ "\",\"w\":81,\"h\":25,\"x\":0,\"y\":0,\"c\":[" ++
    left ++ "," ++ right ++ "]}}"

def rejectedJson (state : Layout × Focus) (input : String) : Bytes :=
  match selectLayoutV2 state.1 state.2 input with
  | .error (.rejected cause) => cause.message
  | _ => []

example : valueFailure "" = bytes "empty input" := by decide
example : valueFailure " " = bytes "expected object:  " := by decide
example : valueFailure "[]" = bytes "expected object: []" := by decide
example : readFailure "{?" = bytes "tokenization error: ?" := by decide
example : readFailure "{\"a\":123" = bytes "tokenization error: 123" := by decide
example : readFailure "{\"a\": \"bad\\q\"}" = bytes "tokenization error: bad\\q\"}" := by decide
example : readFailure "{\"a\":\"\\u123g\"}" = bytes "tokenization error: \\u123g\"}" := by decide
example : readFailure "{\"a\":\"\n\"}" = bytes "tokenization error: \n\"}" := by decide
example : readFailure "{}[]{}[{}]" = bytes "unexpected trailing data: []{}[{}]" := by decide
example : readFailure "{}[]{}[{}] " = bytes "unexpected trailing data: []{}[{}]..." := by decide
example : readFailure "{" = bytes "invalid key: {" := by decide
example : readFailure "{ " = bytes "invalid key:  " := by decide
example : readFailure "{\"\":1}" = bytes "invalid key: \"\":1}" := by decide
example : readFailure "{\"x\":1,\"x\"[]}" = bytes "duplicate key: []}" := by decide
example : readFailure "{\"x\"{}}" = bytes "missing colon: {}}" := by decide
example : readFailure "{\"x\":}" = bytes "unexpected value when parsing object: }" := by decide
example : readFailure "{\"x\":1,}" = bytes "invalid object: ,}" := by decide
example : readFailure "{\"x\":{} \"y\":1}" = bytes "invalid object: \"y\":1}" := by decide
example : readFailure "{\"x\":[[]]}" = bytes "invalid array member: []]}" := by decide
example : readFailure "{\"x\":[1]}" = bytes "tokenization error: 1]}" := by decide
example : readFailure "{\"x\":[{},]}" = bytes "invalid array: ,]}" := by decide
example : readFailure "{\"x\":[{}{}]}" = bytes "invalid array: {}]}" := by decide
example : readFailure "{\"x\":\"\"}" = bytes "invalid string: \"\"}" := by decide
example : readFailure "{\"x\":01}" = bytes "invalid number: 01}" := by decide
example : readFailure "{\"x\":-00}" = bytes "invalid number: -00}" := by decide
example : readFailure "{\"x\":1e2}" = bytes "invalid number: 1e2}" := by decide
example : readFailure "{\"x\":9223372036854775808}" = bytes "invalid number: 92233720..." := by decide
example : readFailure "{\"x\":-9223372036854775809}" = bytes "invalid number: -9223372..." := by decide
example : readFailure "{\"x\":null}" = bytes "invalid boolean: null}" := by decide
example : readFailure "{\"x\":+2}" = bytes "invalid boolean: +2}" := by decide
example : readFailure "{,}\"bad\\q\"" = bytes "tokenization error: bad\\q\"" := by decide
example : readFailure ("{\"V\":2" ++ String.singleton (Char.ofNat 11) ++ "}") =
    bytes ("tokenization error: " ++ String.singleton (Char.ofNat 11) ++ "}") := by decide
example : readFailure "{}" = bytes "key \"V\" not found" := by decide
example : readFailure "{\"V\":true}" = bytes "key \"V\" expected a number" := by decide
example : readFailure "{\"V\":2,\"L\":[]}" = bytes "key \"L\" expected an object" := by decide
example : readFailure "{\"V\":3,\"L\":{}}" = bytes "key \"t\" not found" := by decide
example : readFailure "{\"V\":2,\"L\":{\"t\":2}}" = bytes "key \"t\" expected a string" := by decide
example : readFailure "{\"V\":2,\"L\":{\"\\u0074\":\"p\"}}" = bytes "key \"t\" not found" := by decide
example : readFailure "{\"V\":2,\"L\":{\"t\":\"q\"}}" = bytes "unknown cell type \"q\"" := by decide
example : readFailure "{\"V\":2,\"L\":{\"t\":\"p\",\"w\":0}}" = bytes "invalid width 0" := by decide
example : readFailure "{\"V\":2,\"L\":{\"t\":\"p\",\"w\":1,\"h\":10001}}" =
    bytes "invalid height 10001" := by decide
example : readFailure "{\"V\":2,\"L\":{\"t\":\"p\",\"w\":1,\"h\":1,\"x\":-10001}}" =
    bytes "invalid x-offset -10001" := by decide
example : readFailure "{\"V\":2,\"L\":{\"t\":\"p\",\"w\":1,\"h\":1,\"x\":0,\"y\":10001}}" =
    bytes "invalid y-offset 10001" := by decide
example : readFailure (jsonPane "\"c\":true") = bytes "panes cannot have children" := by decide
example : readFailure (jsonPane "\"i\":2147483648") = bytes "invalid index 2147483648" := by decide
example : readFailure (jsonPane "\"i\":0,\"a\":0") = bytes "key \"a\" expected a boolean" := by decide
example : readFailure (jsonPane "\"i\":0,\"l\":-1") = bytes "invalid last -1" := by decide
example : readFailure (jsonPane "\"i\":0,\"z\":2147483647") =
    bytes "invalid floating zindex 2147483647" := by decide
example : readFailure "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":1,\"h\":1,\"x\":0,\"y\":0,\"c\":true}}" =
    bytes "key \"c\" expected an array" := by decide
example : readFailure "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":1,\"h\":1,\"x\":0,\"y\":0,\"c\":[]}}" =
    bytes "nodes must have more than one child" := by decide
example : readFailure "{\"V\":3,\"L\":{\"t\":\"p\",\"w\":1,\"h\":1,\"x\":0,\"y\":0,\"i\":0}}" =
    bytes "version mismatch" := by decide

def testPane (w h : Nat) (fields : String) : String :=
  "{\"t\":\"p\",\"w\":" ++ toString w ++ ",\"h\":" ++ toString h ++
    ",\"x\":-3,\"y\":9," ++ fields ++ "}"

def testPair (left right : String) : String :=
  twoPanes "h" (testPane 40 25 left) (testPane 40 25 right)

example : readFailure (testPair "\"i\":0,\"a\":true" "\"i\":0,\"a\":true") =
    bytes "more than one active pane" := by decide +kernel
example : readFailure (testPair "\"i\":0,\"z\":2" "\"i\":0,\"z\":2") =
    bytes "duplicate pane index" := by decide +kernel
example : readFailure (testPair "\"i\":0,\"z\":2,\"l\":7" "\"i\":1,\"z\":2,\"l\":7") =
    bytes "duplicate pane z-index" := by decide +kernel
example : readFailure (testPair "\"i\":0,\"l\":7" "\"i\":1,\"l\":7") =
    bytes "duplicate last pane index" := by decide +kernel

def depthInput (n : Nat) : String :=
  String.intercalate "" (List.replicate n "{\"x\":") ++ "{}" ++ String.ofList (List.replicate n '}')

example : readFailure (depthInput 199) = bytes "key \"V\" not found" := by decide +kernel
example : readFailure (depthInput 200) = bytes "parse depth exceeded: {}}}}}}}..." := by decide +kernel

example : (match readValue (123 :: 63 :: 65 :: 65 :: 65 :: 65 :: 65 :: 65 :: 195 :: 169 :: []) with
    | .error e => e.message
    | .ok _ => []) = bytes "tokenization error: ?AAAAAA" ++ [195] ++ bytes "..." := by decide +kernel

example : rejectedJson (fixtureLayout fixture02) (jsonPane "\"i\":0") =
    bytes "have 2 panes but need 1" := by decide +kernel

example : rejectedJson (fixtureLayout fixture02)
    (twoPanes "h" (testPane 40 24 "\"i\":0") (testPane 40 25 "\"i\":1")) =
    bytes "size mismatch after applying layout" := by decide +kernel

example : rejectedJson (⟨{ Layout.init 81 25 with paneOrder := some [] }, ⟨0, []⟩⟩)
    (jsonPane "\"i\":0") = bytes "window @0 has no panes" := by decide +kernel

example : let state := fixtureLayout fixture09
    let input := r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":12,"x":0,"y":13,"i":1,"I":"%2"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"a":true,"i":2,"I":"%1"}]}}"#
    (do
      let (selected, focus) ← (selectLayoutV2 state.1 state.2 input).toOption
      let after := selected.step (.kill 1)
      printV2 after (focus.step selected (.kill 1) true after) 0) =
      some r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":12,"x":0,"y":0,"i":0,"I":"%0"},{"t":"p","w":81,"h":12,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]}}"# := by decide +kernel

example : classicPrint (fixtureLayout fixture03)
    "b845,81x25,0,0[81x7,0,0,0,81x7,0,8,1,81x9,0,16,99]" =
    some r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":7,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":81,"h":17,"x":0,"y":8,"a":true,"i":1,"I":"%1"}]}}"# := by decide +kernel

example : selectPrint (fixtureLayout fixture02)
    (testPair "\"i\":30,\"a\":true,\"I\":999" "\"i\":7,\"l\":9,\"I\":false") =
    some (r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":1,"I":"%1"},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":0,"i":0,"I":"%0"}]}}"#, ⟨1, [0]⟩) := by decide +kernel

example : selectPrint (fixtureLayout fixture03)
    (testPair "\"i\":0,\"a\":false,\"l\":9" "\"i\":1") =
    some (r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":25,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}"#, ⟨1, []⟩) := by decide +kernel

example : outsideJson (fixtureLayout fixture02)
    r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":25,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":20,"h":6,"x":-2,"y":3,"a":true,"i":1,"z":20,"I":"%1"}]}}"# = true := by decide +kernel

example : outsideJson (fixtureLayout fixture14)
    r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":25,"x":0,"y":0,"l":2,"i":0,"I":"%0"},{"t":"p","w":20,"h":6,"x":3,"y":4,"a":true,"i":2,"z":11,"I":"%1"},{"t":"p","w":30,"h":8,"x":7,"y":9,"l":9,"i":1,"z":7,"I":"%2"}]}}"# = true := by decide +kernel

example : outsideJson (fixtureLayout fixture01)
    r#"{"V":2,"L":{"t":"p","w":20,"h":6,"x":-2,"y":3,"a":true,"i":0,"z":5,"I":"%0"}}"# = true := by decide +kernel

example : classicPrint (fixtureLayout fixture02)
    "b34b,81x25,0,0[81x12,0,0,0,81x12,0,13{81x12,0,13,1}]" =
    some r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":12,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"h","w":81,"h":12,"x":0,"y":13,"c":[{"t":"p","w":81,"h":12,"x":0,"y":13,"i":1,"I":"%1"}]}]}}"# := by decide +kernel

example : readFailure r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":12,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"h","w":81,"h":12,"x":0,"y":13,"c":[{"t":"p","w":81,"h":12,"x":0,"y":13,"i":1,"I":"%1"}]}]}}"# =
    bytes "nodes must have more than one child" := by decide +kernel

example : selectPrint (fixtureLayout fixture02)
    (testPair "\"i\":0,\"l\":0" "\"i\":1,\"l\":2") =
    some (r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":1,"i":1,"I":"%1"}]}}"#, ⟨0, [0, 1]⟩) := by decide +kernel

example : selectPrint (fixtureLayout fixture02)
    r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":7,"x":0,"y":0,"i":4},{"t":"p","w":81,"h":7,"x":0,"y":8,"i":19,"l":3},{"t":"p","w":81,"h":9,"x":0,"y":16,"i":0,"a":true}]}}"# =
    some (r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":7,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":81,"h":17,"x":0,"y":8,"l":0,"i":1,"I":"%1"}]}}"#, ⟨0, [1]⟩) := by decide +kernel

example : selectPrint (fixtureLayout fixture02) r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":5,"I":"%0"},{"t":"p","w":40,"h":25,"x":41,"y":0,"i":6,"I":"%1"}]}}"# 5 =
    some (r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":5,"I":"%0"},{"t":"p","w":40,"h":25,"x":41,"y":0,"i":6,"I":"%1"}]}}"#, ⟨0, []⟩) := by decide +kernel

example : rejectedJson (fixtureLayout fixture03) r#"{"V":2,"L":{"t":"p","w":81,"h":25,"x":0,"y":0,"a":true,"i":1,"I":"%1"}}"# =
    bytes "have 2 panes but need 1" := by decide +kernel

example : let state := Focus.run 80 24 fixture02
    let input := "1561,80x24,0,0[80x7,0,0,0,80x7,0,8,1,80x8,0,16{80x8,0,16,99}]"
    (match selectLayoutString state.1 state.2 input with
      | .done l f empty => (LayoutV1.print l.root, printWindowV2 l f 0 empty)
      | _ => ("", none)) = ("3706,80x24,0,0[80x7,0,0,0,80x16,0,8,1]", none) := by decide +kernel

example : readFailure "{\"x\"junk\"" = bytes "missing colon: junk\"" := by decide

example : (match read (bytes (testPair "\"i\":30,\"a\":true" "\"i\":7,\"l\":9")) with
    | .ok (.node d r [.pane left a, .pane right b]) => some (d, r, left, a, right, b)
    | _ => none) = some (.lr, ⟨0, 0, 81, 25⟩,
      ⟨-3, 9, 40, 25⟩, ⟨30, some true, none, none⟩,
      ⟨-3, 9, 40, 25⟩, ⟨7, none, some 9, none⟩) := by decide +kernel

example : let l := Layout.init 10001 1
    WF l.root ∧ (do
      let printed ← printV2 l (Focus.init l) 0
      return readFailure printed) = some (bytes "invalid width 10001") := by decide

example : let state := fixtureLayout fixture02
    let unsound : Focus := ⟨0, [0, 1]⟩
    (do
      let printed ← printV2 state.1 unsound 0
      let (l, f) ← (selectLayoutV2 state.1 unsound printed).toOption
      let again ← printV2 l f 0
      return (f, printed == again)) = some (⟨0, [1]⟩, false) := by decide +kernel

example : let state := fixtureLayout (fixture14 ++ [.command (.swap 0 1) false])
    (do
      let printed ← printV2 state.1 state.2 5
      let (l, f) ← (selectLayoutV2 state.1 state.2 printed).toOption
      let again ← printV2 l f 5
      return (l.root.paneIds == state.1.root.paneIds, f == state.2, printed == again)) =
    some (true, true, true) := by decide +kernel

example : let l := Layout.init 9223372036854775808 1
    (do
      let printed ← printV2 l (Focus.init l) 0
      return valueFailure printed) = some (bytes "invalid number: 92233720...") := by decide

end Tmuxspec.LayoutV2
