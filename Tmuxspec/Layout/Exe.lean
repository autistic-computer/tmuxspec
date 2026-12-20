import Tmuxspec.Layout.JsonApply

namespace Tmuxspec.Layout.Exe

private def parseDir : String → Option Dir
  | "h" => some .lr
  | "v" => some .tb
  | _ => none

private def parseSize (s : String) : Option Size :=
  if s.startsWith "c" then (s.drop 1).toNat?.map Size.cells
  else if s.startsWith "p" then (s.drop 1).toNat?.map Size.percent
  else none

private def parseOptSize (s : String) : Option (Option Size) :=
  if s == "-" then some none else (parseSize s).map some

private def parseCmd (ws : List String) : Option Cmd :=
  match ws with
  | ["split", id, d, side, size] => do
    some (.split (← id.toNat?) (← parseDir d) (side == "b") (← parseOptSize size))
  | ["splitfull", d, side, size] => do
    some (.splitFull (← parseDir d) (side == "b") (← parseOptSize size))
  | ["resize", id, d, n] => do
    some (.resize (← id.toNat?) (← parseDir d) (← n.toInt?))
  | ["resizeto", id, d, size] => do
    some (.resizeTo (← id.toNat?) (← parseDir d) (← parseSize size))
  | ["kill", id] => do some (.kill (← id.toNat?))
  | ["window", sx, sy] => do some (.window (← sx.toNat?) (← sy.toNat?))
  | ["swap", source, target] => do some (.swap (← source.toNat?) (← target.toNat?))
  | ["rotate", "U"] => some (.rotate .up)
  | ["rotate", "D"] => some (.rotate .down)
  | ["preset", name] => (Preset.lookup name).map Cmd.preset
  | ["spread", id] => id.toNat?.map Cmd.spread
  | _ => none

private def parseCells (parse : List String → Option (Cell × List String)) :
    Nat → List String → Option (List Cell × List String)
  | 0, rest => some ([], rest)
  | n + 1, ws => do
    let (c, rest) ← parse ws
    let (cs, rest) ← parseCells parse n rest
    some (c :: cs, rest)

private def parseCell : Nat → List String → Option (Cell × List String)
  | _ + 1, "p" :: id :: sx :: sy :: rest => do
    some (.pane (← id.toNat?) (← sx.toNat?) (← sy.toNat?), rest)
  | fuel + 1, "n" :: d :: sx :: sy :: count :: rest => do
    let (cs, rest) ← parseCells (parseCell fuel) (← count.toNat?) rest
    some (.node (← parseDir d) (← sx.toNat?) (← sy.toNat?) cs, rest)
  | _, _ => none

private def render (status : String) (l : Layout) : String :=
  let l := l.tiledPart
  let panes := l.root.panes 0 0
  let cells := l.paneIds.zipIdx.filterMap fun (id, i) =>
    (panes.find? (·.1 == id)).map fun p =>
      s!"{i}:{p.1}:{signedOffset32 p.2.x}:{signedOffset32 p.2.y}:{p.2.w}:{p.2.h}"
  let tiled := if l.root.wfb then "tiled" else "broken"
  s!"{status} {tiled} {LayoutV1.print l.root} {" ".intercalate cells}"

private def hexBytes (s : String) : String :=
  String.ofList (s.toUTF8.data.toList.flatMap fun b =>
    [(Nat.digitChar (b.toNat / 16)).toLower, (Nat.digitChar (b.toNat % 16)).toLower])

structure State where
  layout : Layout
  focus : Focus
  detached : Bool := true

def initial : State :=
  let layout := Layout.init 80 24
  { layout, focus := Focus.init layout }

inductive Request where
  | ignore
  | noop
  | detached (enabled : Bool)
  | select (id : Nat)
  | focus (value : Focus)
  | json (base : Nat)
  | reset (layout : Layout)
  | next (id : Nat)
  | presetOptions (options : Preset.Options)
  | selectLayout (input : LayoutJson.Bytes)
  | command (cmd : Cmd)

inductive Reply where
  | silent
  | output (data : ByteArray)
  | bad (message : String)

def decode (lastPreset : Option Preset) (raw : ByteArray) : Except String Request :=
  let line := String.fromUTF8Lossy raw
  let trimmed := line.trimAscii
  let words := trimmed.toString.splitOn " " |>.filter (· ≠ "")
  let words := match words with
    | ["next-layout"] => ["preset", (Preset.next lastPreset).name]
    | ["previous-layout"] => ["preset", (Preset.previous lastPreset).name]
    | ["select-layout"] => lastPreset.toList.flatMap (fun (preset : Preset) => ["preset", preset.name])
    | words => words
  match words with
  | [] => .ok (if trimmed.isEmpty then .ignore else .noop)
  | ["detached", "on"] => .ok (.detached true)
  | ["detached", "off"] => .ok (.detached false)
  | ["select", id] =>
    match id.toNat? with
    | some id => .ok (.select id)
    | none => .error s!"bad select: {line}"
  | "focus" :: active :: last =>
    match active.toNat?, last.mapM String.toNat? with
    | some active, some last => .ok (.focus ⟨active, last⟩)
    | _, _ => .error s!"bad focus: {line}"
  | ["json", base] =>
    match base.toNat? with
    | some base => .ok (.json base)
    | none => .error s!"bad json: {line}"
  | ["init", sx, sy] =>
    match sx.toNat?, sy.toNat? with
    | some sx, some sy => .ok (.reset (Layout.init sx sy))
    | _, _ => .error s!"bad init: {line}"
  | ["next", n] =>
    match n.toNat? with
    | some n => .ok (.next n)
    | none => .error s!"bad next: {line}"
  | ["preset-options", mainWidth, mainHeight, otherWidth, otherHeight, maxColumns] =>
    match maxColumns.toNat? with
    | some maxColumns =>
      .ok (.presetOptions {
        mainWidth := parseSize mainWidth
        mainHeight := parseSize mainHeight
        otherWidth := parseSize otherWidth
        otherHeight := parseSize otherHeight
        maxColumns })
    | none => .error s!"bad preset options: {line}"
  | "load" :: next :: msx :: msy :: tokens =>
    let manual := match msx.toNat?, msy.toNat? with
      | some sx, some sy => some (sx, sy)
      | _, _ => none
    match next.toNat?, parseCell tokens.length tokens with
    | some next, some (root, []) => .ok (.reset { root, next, manual })
    | some next, some (root, "order" :: ids) =>
      match ids.mapM String.toNat? with
      | some order => .ok (.reset { root, next, manual, paneOrder := some order })
      | none => .error s!"bad pane order: {line}"
    | _, _ => .error s!"bad load: {line}"
  | _ =>
    let command := raw.data.toList
    let lead := LayoutJson.bytes "select-layout "
    if command.take lead.length == lead then
      .ok (.selectLayout (command.drop lead.length))
    else
      match parseCmd words with
      | some cmd => .ok (.command cmd)
      | none => .error s!"bad command: {line}"

private def emit (status : String) (state : State)
    (error : LayoutJson.Bytes := []) : State × Reply :=
  let text := (render status state.layout).toUTF8
  let suffix := if error.isEmpty then ByteArray.empty else "\t".toUTF8 ++ ⟨error.toArray⟩
  (state, .output (text ++ suffix ++ "\n".toUTF8))

def execute (state : State) : Request → State × Reply
  | .ignore => (state, .silent)
  | .noop => emit "noop" state
  | .detached detached => emit "ok" { state with detached }
  | .select id =>
    if state.layout.paneIds.contains id then
      emit "ok" { state with focus := state.focus.select id }
    else emit "noop" state
  | .focus focus => emit "ok" { state with focus }
  | .json base =>
    let json := ((printV2 state.layout state.focus base).map hexBytes).getD "none"
    (state, .output (s!"json {json}\n").toUTF8)
  | .reset layout => emit "ok" { state with layout, focus := Focus.init layout }
  | .next next => emit "ok" { state with layout := { state.layout with next } }
  | .presetOptions presetOptions => emit "ok" { state with layout := { state.layout with presetOptions } }
  | .selectLayout input =>
    let layout := state.layout
    match selectLayoutStringBytes layout state.focus input with
    | .done after focus _ => emit "ok" { state with layout := after.refitRetained, focus }
    | .refused => emit "noop" { state with layout := layout.refitRetained }
    | .rejected cause => emit "noop" state (layoutErrorBytes input cause)
    | .outside => emit "outside" state
    | .undefined => emit "undefined" { state with layout := layout.refitRetained }
  | .command cmd =>
    let layout := state.layout
    let outcome := layout.execRetained cmd
    let status := match outcome with
      | .done _ => "ok"
      | .noop => "noop"
      | .undefined => "undefined"
    let after := layout.stepRetained cmd outcome
    let error := (layout.protocolError cmd outcome).toList.flatMap LayoutJson.bytes
    emit status { state with layout := after, focus := state.focus.step layout cmd state.detached after } error

def step (state : State) (raw : ByteArray) : State × Reply :=
  match decode state.layout.lastPreset raw with
  | .ok request => execute state request
  | .error message => (state, .bad message)

theorem step_bad_request (state : State) (raw : ByteArray) (message : String)
    (bad : decode state.layout.lastPreset raw = .error message) :
    step state raw = (state, .bad message) := by
  simp only [step, bad]

end Tmuxspec.Layout.Exe
