import Tmuxspec.Format.Regex
import Tmuxspec.Format.Arithmetic
import Tmuxspec.Format.Strftime

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

inductive Switch where
  | time | prettyTime | relativeTime | timeDifference
  | quoteShell | quoteSingle | quoteStyle | quoteArgument
  | negate | doubleNegate | literal | character | animate | colour | foreground | background
  | capability | feature | clientEnvironment | windowName | sessionName | paneSearch | repeatValue
  | sessions | windows | panes | clients | options | environment
  | basename | dirname | expand | expandTime | byteLength | displayWidth
deriving DecidableEq

structure Settings where
  switches : List Switch := []
  compareOp : Option Modifier := none
  booleanOp : Option Bool := none
  expression : Option Modifier := none
  substitutions : List Modifier := []
  limit : Int := 0
  marker : Bytes := []
  padding : Int := 0
  cycleStep : Nat := 1
  sort : SortCriteria := {}
  loopFlags : Bytes := []
  customTime : Option Bytes := none
deriving Inhabited

def Settings.has (settings : Settings) (flag : Switch) : Bool := settings.switches.contains flag

def Settings.withSwitch (settings : Settings) (flag : Switch) : Settings :=
  { settings with switches := flag :: settings.switches }

def Settings.withFlags (settings : Settings) (flags : List Switch) : Settings :=
  { settings with switches := flags ++ settings.switches }

def loopSort (loop : UInt8) (flags : Bytes) : SortCriteria :=
  let fallback := if loop == 83 then Order.index else .natural
  let order :=
    if loop == 80 then
      if flags.contains 105 then .index else if flags.contains 122 then .zIndex else .creation
    else if flags.contains 105 then fallback
    else if flags.contains 110 then .name
    else if flags.contains 116 then .activity
    else fallback
  ⟨order, flags.contains 114⟩

def stripTimeFormat : Int → Bytes → Bytes
  | _, [] => []
  | depth, [35] => if depth == 0 then [] else [35]
  | depth, 35 :: next :: rest =>
    let depth := if next == 123 then depth + 1 else depth
    let output := stripTimeFormat depth (next :: rest)
    if depth == 0 && hashEscape next then output else 35 :: output
  | depth, first :: rest =>
    first :: stripTimeFormat (if first == 125 then depth - 1 else depth) rest

def collectTime (set : Settings) (args : List Bytes) : Settings :=
  let set := set.withSwitch .time
  let flags := args.headD []
  if flags.contains 112 then set.withSwitch .prettyTime
  else if flags.contains 114 then set.withSwitch .relativeTime
  else if flags.contains 100 then set.withSwitch .timeDifference
  else if flags.contains 102 && args.length ≥ 2 then { set with customTime := some (stripTimeFormat 0 (cString (args[1]?.getD []))) }
  else set

def collectQuote (set : Settings) (args : List Bytes) : Settings :=
  match args with
  | [] => set.withSwitch .quoteShell
  | flags :: _ =>
    if flags.contains 115 then set.withSwitch .quoteSingle
    else if flags.contains 101 || flags.contains 104 then set.withSwitch .quoteStyle
    else if flags.contains 97 then set.withSwitch .quoteArgument
    else set

def collect (set : Settings) (modifier : Modifier) : Settings :=
  let args := modifier.args
  let flags := args.headD []
  match modifier.name with
  | [109] | [60] | [62] | [61, 61] | [33, 61] | [60, 61] | [62, 61] =>
    { set with compareOp := some modifier }
  | [124, 124] => { set with booleanOp := some false }
  | [38, 38] => { set with booleanOp := some true }
  | [33, 33] => set.withSwitch .doubleNegate
  | [101] =>
    if args.isEmpty || args.length > 3 then set else { set with expression := some modifier }
  | [115] =>
    if args.length ≥ 2 then { set with substitutions := modifier :: set.substitutions } else set
  | [61] =>
    if args.isEmpty then set
    else { set with limit := (number flags (-10000) 10000).getD 0
                    marker := args[1]?.getD set.marker }
  | [112] =>
    if args.isEmpty then set else { set with padding := (number flags (-10000) 10000).getD 0 }
  | [65] =>
    let set := set.withSwitch .animate
    if args.isEmpty then set else { set with cycleStep := ((number flags 1 100).getD 1).toNat }
  | [99] =>
    let selected := (if flags.contains 102 then [Switch.foreground] else []) ++ (if flags.contains 98 then [.background] else [])
    set.withFlags (.colour :: selected)
  | [73] =>
    set.withFlags ((if flags.contains 99 then [Switch.capability] else []) ++
      (if flags.contains 102 then [.feature] else []) ++ (if flags.contains 101 then [.clientEnvironment] else []))
  | [116] => collectTime set args
  | [113] => collectQuote set args
  | [78] =>
    if args.isEmpty || flags.contains 119 then set.withSwitch .windowName
    else if flags.contains 115 then set.withSwitch .sessionName
    else set
  | [83] => { set.withSwitch .sessions with sort := loopSort 83 flags }
  | [87] => { set.withSwitch .windows with sort := loopSort 87 flags }
  | [80] => { set.withSwitch .panes with sort := loopSort 80 flags }
  | [76] => { set.withSwitch .clients with sort := loopSort 76 flags }
  | [79] | [86] =>
    let set := set.withSwitch (if modifier.name == [79] then .options else .environment)
    if args.length == 1 then { set with loopFlags := flags } else set
  | [33] => set.withSwitch .negate
  | [67] => set.withSwitch .paneSearch
  | [69] => set.withSwitch .expand
  | [82] => set.withSwitch .repeatValue
  | [84] => set.withSwitch .expandTime
  | [97] => set.withSwitch .character
  | [98] => set.withSwitch .basename
  | [100] => set.withSwitch .dirname
  | [108] => set.withSwitch .literal
  | [110] => set.withSwitch .byteLength
  | [119] => set.withSwitch .displayWidth
  | _ => set

def valueText : Value → Bytes
  | .missing | .outside _ => []
  | .text value => cString value
  | .time seconds => if seconds == 0 then [] else decimal seconds

def timeValue : Value → Option Int
  | .missing | .outside _ => none
  | .text value => (number (cString value) 0 9223372036854775807).filter (· != 0)
  | .time seconds => if seconds == 0 then none else some seconds

def timeDifferenceFits (value : Int) : Bool :=
  -9223372036854775808 ≤ value && value ≤ 9223372036854775807

def lookupTime (now : Int) (set : Settings) (value : Value) (timezone : Option TimeZone) :
    Except Reason (Option Bytes) := do
  let some seconds := timeValue value | return none
  let age := signedTimeDifference now seconds
  if set.has .relativeTime then
    if seconds > now then return none
    return some (relativeTime age)
  if set.has .timeDifference then return some (decimal age)
  let some zone := timezone | throw .strftime
  let localSeconds := seconds + zone.offset
  if set.has .prettyTime then
    return some (prettyTime (now + zone.offset) localSeconds)
  match set.customTime with
  | some format =>
    if !calendarValid (calendar localSeconds) then return none
    let (output, complete) := strftime zone seconds 511 format
    if complete then return some output else throw .unspecifiedTimeRender
  | none => return ctime localSeconds

def Given.timestampZone (sources : Given σ) (set : Settings) (value : Value) : Option TimeZone :=
  sources.zone.orElse fun _ =>
    match value with
    | .text _ => if sources.utcTimestamps && !set.has .prettyTime then some .utc else none
    | .missing | .outside _ | .time _ => none

def lookupValue (sources : Given σ) (scope : σ) (locals : Locals) (set : Settings) (name : Bytes) :
    Except Reason (Option Bytes) :=
  let time := set.has .time
  let value := sources.lookup scope (if time then .withoutEnvironment else .ordinary) locals name
  match value with
  | .outside reason => .error reason
  | _ =>
    if time then lookupTime sources.now set value (sources.timestampZone set value)
    else if value == .missing || value == .time 0 then .ok none
    else
      let text := valueText value
      let text := if set.has .basename then basename text else text
      let text := if set.has .dirname then dirname text else text
      let text := if set.has .quoteShell then quoteShell text else text
      let text := if set.has .quoteSingle then quoteSingle text else text
      let text := if set.has .quoteStyle then quoteStyle text else text
      let text := if set.has .quoteArgument then Tmuxspec.Parse.escape text else text
      .ok (some text)

def rescanFlags (set : Settings) (flags : Flags) : Option Flags :=
  if set.has .expand then some flags
  else if set.has .expandTime then some { flags with time := true }
  else none

def postprocess (eval : Flags → Bytes → Result) (flags : Flags) (set : Settings)
    (base : Bytes) (widths : Widths := fun _ => none)
    (characters : Tmuxspec.Find.CharacterTable := fun _ => none) : Result := do
  let value ← match rescanFlags set flags with
    | none => pure base
    | some next => eval next base
  let value ← set.substitutions.reverse.foldlM (fun value modifier => do
    let pattern ← eval flags (modifier.args.headD [])
    let withText ← eval flags (modifier.args[1]?.getD [])
    Regex.substitute characters ((modifier.args[2]?.getD []).contains 105) pattern withText value) value
  let value ← trim set.limit set.marker value widths
  let value ← pad set.padding value widths
  let value := if set.has .byteLength then decimal (Int.ofNat value.length) else value
  if set.has .displayWidth then return decimal (Int.ofNat (← displayWidth value 0 widths))
  return value

end Tmuxspec.Format
