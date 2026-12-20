import Tmuxspec.Server.SessionsGroups
import Tmuxspec.Server.BaseExample
import Tmuxspec.Parse.Parser

namespace Tmuxspec.Server.Groups.Replay

open Parse (bytes)
open Sessions

def sessionFormat := "#{session_name}:#{session_group}:#{session_group_size}:#{session_windows}:#{window_index}"
def windowFormat := "#{session_name}:#{window_index}:#{window_id}:#{window_active}"
def windowStateFormat := "#{session_name}:#{window_index}:#{window_stack_index}:#{window_raw_flags}:#{window_linked_sessions}"
def windowDetailsFormat := "#{session_name}:#{window_index}:#{window_name}:#{window_width}:#{window_height}"
def groupFormat := "#{session_name}:#{session_grouped}:#{session_group}:#{session_group_size}:#{session_group_list}:#{session_group_attached}:#{session_group_many_attached}:#{session_group_attached_list}"

def observations : List (List String) :=
  [["list-sessions", "-F", sessionFormat], ["list-windows", "-a", "-F", windowFormat],
   ["list-sessions", "-F", groupFormat], ["list-windows", "-a", "-F", windowStateFormat]]

def boolText (value : Bool) : Bytes :=
  if value then [49] else [48]

def linkFlags (st : State) (s : Session) (l : Winlink) : Bytes :=
  let flags := (s.linkAlerts.lookup l.index).getD 0
  let bit (mask : Nat) (byte : UInt8) := if flags &&& mask != 0 then [byte] else []
  bit 2 35 ++ bit 1 33 ++ bit 4 126 ++
    (if s.current == l.index then [42] else []) ++
    (if s.lastWindows.head? == some l.index then [45] else []) ++
    (if st.marked.any (fun m => m.session == s.id && m.index == l.index) then [77] else [])

def expand (st : State) (_ : Invocation) (target : Find.FindState) (text : Bytes) : Option Bytes :=
  let s := target.session.bind (sessionById st)
  let l := s.bind fun s => linkAt s ((target.link.map (·.index)).getD s.current)
  let w := l.bind (fun l => windowById st l.window)
  let group := s.bind Session.group
  let members := group.map (Groups.members st)
  let attached := members.map (·.foldl (fun n s => n + s.attached) 0)
  let render (values : List (Option Bytes)) := ([58] : Bytes).intercalate (values.map (·.getD []))
  let session := s.map Session.name
  let index := l.map (numbered ∘ Winlink.index)
  let size := members.map (numbered ∘ List.length)
  let grouped := s.map (boolText ∘ Option.isSome ∘ Session.group)
  if text == bytes sessionFormat then
    some (render [session, group, size, s.map (numbered ∘ List.length ∘ Session.links), index])
  else if text == bytes windowFormat then
    some (render [session, index, w.map (fun w => 64 :: numbered w.id),
      l.map (fun l => boolText (s.any (·.current == l.index)))])
  else if text == bytes groupFormat then
    some (render [session, grouped, group, size, group.map (Groups.memberNames st),
      attached.map numbered, attached.map (fun n => boolText (1 < n)), group.map (Groups.attachedNames st)])
  else if text == bytes windowStateFormat then
    some (render [session, index,
      s.bind (fun s => l.map fun l => numbered ((s.lastWindows.idxOf? l.index).map (· + 1) |>.getD 0)),
      s.bind (fun s => l.map (linkFlags st s)), w.map (numbered ∘ Groups.windowLinkedSessions st ∘ Window.id)])
  else if text == bytes windowDetailsFormat then
    some (render [session, index, w.map Window.name, w.map (fun w => numbered w.layout.root.sx),
      w.map (fun w => numbered w.layout.root.sy)])
  else if text == bytes "#{session_grouped}" then
    some (grouped.getD [])
  else some text

def catalog : Options.Catalog := ⟨#[
  { name := bytes "base-index", type := .number,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 2147483647, choices := [],
      defaultStr := none, defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
  { name := bytes "default-size", type := .string,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes "80x24"), defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := some (bytes "[0-9]*x[0-9]*"), unit := none },
  { name := bytes "renumber-windows", type := .flag,
      server := false, session := true, window := false, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [],
      defaultStr := none, defaultNum := 0,
      defaultArr := none, separator := none,
      pattern := none, unit := none },
  { name := bytes "window-size", type := .choice,
      server := false, session := false, window := true, pane := false,
      isArray := false, isHook := false, isStyle := false, isColour := false,
      minimum := 0, maximum := 0, choices := [bytes "largest", bytes "smallest", bytes "manual", bytes "latest"],
      defaultStr := none, defaultNum := 3,
      defaultArr := none, separator := none,
      pattern := none, unit := none }], []⟩

def given : Given := { workedGiven with catalog, expand }

def initial : State := Server.initial given workedStartup

def executeUsing (run : Given → State → Invocation → Parse.Cmd → Option Step)
    (st : State) (args : List String) : Step :=
  match args with
  | ["set-option", "-g", "base-index", base] =>
    ok (putOption st .globalSession "base-index" (.number (((sizeNumber (bytes base)).map Prod.fst).getD 0)))
  | ["set-option", "-t", name, option, value] =>
    match sessionByName st (bytes name) with
    | none => error st "fixture session missing"
    | some s =>
      ok (putOption st (.session s.id) option (.number (if value == "on" then 1 else ((sizeNumber (bytes value)).map Prod.fst).getD 0)))
  | _ =>
    match Parse.parseCmd Parse.table 0 0 (args.map (Parse.Value.text ∘ bytes)) with
    | .ok cmd =>
      let step := (run given st {} cmd).getD (outside st "unsupported test command")
      commandBoundary st cmd step
    | .error msg => failure st (some msg)

def execute : State → List String → Step := executeUsing rawWithGroups

structure Reply where
  status : Status
  lines : List Bytes
  error : Option Bytes
deriving DecidableEq, Repr

def reply (step : Step) : Reply := ⟨step.status, step.lines, step.error⟩

structure Case where
  number : Nat
  setup : List (List String)
  argv : List String
  command : Reply
  outputs : List Reply
  events : List String

def result (n : Nat) (lines : List String) (errors : List String) : Reply :=
  ⟨if n == 0 then .ok else .error, lines.map bytes, errors.head?.map bytes⟩

def Case.check (scene : Case) : Bool :=
  let st := scene.setup.foldl (fun st argv => (execute st argv).state) initial
  let step := execute st scene.argv
  decide (reply step = scene.command ∧
    observations.map (reply ∘ execute step.state) = scene.outputs ∧
    step.events = scene.events.map bytes)

end Tmuxspec.Server.Groups.Replay
