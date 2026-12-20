import Tmuxspec.Format.Scalar

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

def leapYear (year : Int) : Bool :=
  year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

def yearLength (year : Int) : Int := if leapYear year then 366 else 365

def yearDay (date : Calendar) : Int :=
  let prior := #[0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
  Int.ofNat (prior[date.month - 1]?.getD 0 + date.day - 1) +
    if date.month > 2 && leapYear date.year then 1 else 0

def calendarYear (year : Int) : Int := (year + 2147483648) % 4294967296 - 2147483648

def isoDays (ordinal weekday : Int) : Int := ordinal - (ordinal - weekday + 4) % 7 + 3

def isoWeek (date : Calendar) : Int × Int :=
  let year := calendarYear date.year
  let ordinal := yearDay date
  let weekday := Int.ofNat date.weekday
  let days := isoDays ordinal weekday
  if days < 0 then
    let year := calendarYear (year - 1)
    (year, isoDays (ordinal + yearLength year) weekday / 7 + 1)
  else
    let next := isoDays (ordinal - yearLength year) weekday
    if next ≥ 0 then (calendarYear (year + 1), next / 7 + 1)
    else (year, days / 7 + 1)

structure TimeSpec where
  padding : UInt8 := 0
  upper : Bool := false
  swapCase : Bool := false
  width : Nat := 0
  modifier : UInt8 := 0
deriving Inhabited

def timeFlag (b : UInt8) : Bool := [95, 45, 48, 94, 35].contains b

def timeDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

def timeSpec (input : Bytes) : TimeSpec × Nat :=
  let flags := input.takeWhile timeFlag
  let spec := flags.foldl (fun (spec : TimeSpec) flag =>
    if flag == 94 then { spec with upper := true }
    else if flag == 35 then { spec with swapCase := true }
    else { spec with padding := flag }) {}
  let tail := input.drop flags.length
  let digits := tail.takeWhile timeDigit
  let width := digits.foldl (fun v b => min 2147483647 (v * 10 + b.toNat - 48)) 0
  let consumed := flags.length + digits.length
  let code := tail[digits.length]?.getD 0
  if code == 69 || code == 79 then
    ({ spec with width, modifier := code }, consumed + 1)
  else ({ spec with width }, consumed)

def asciiUpper (b : UInt8) : UInt8 :=
  if 97 ≤ b && b ≤ 122 then b - 32 else b

structure TimeChunk where
  text : Bytes
  width : Nat := 0
  fill : UInt8 := 32
  leading : Bytes := []

def timeText (spec : TimeSpec) (text : Bytes) (lower upper : Bool := false) : TimeChunk :=
  let text := if lower then text.map Tmuxspec.Options.Colour.asciiLower
    else if spec.upper || upper then text.map asciiUpper else text
  ⟨text, spec.width, if spec.padding == 48 then 48 else 32, []⟩

def timeNumber (spec : TimeSpec) (digits : Nat) (value : Int) (space : Bool := false) :
    List TimeChunk :=
  let text := decimal value
  let width := max digits spec.width
  if spec.padding == 45 then [timeText spec text]
  else if spec.padding == 95 || (space && spec.padding != 48) then
    let padding := width - text.length
    [⟨[], padding, 32, []⟩, timeText { spec with width := spec.width - padding } text]
  else
    let sign := if value < 0 && text.length < width then [45] else []
    [⟨text.drop sign.length, width - sign.length, 48, sign⟩]

def timeFullMonth (d : Calendar) : Bytes :=
  bytes (#["January", "February", "March", "April", "May", "June", "July", "August",
    "September", "October", "November", "December"][d.month - 1]?.getD "")

def timeFullWeekday (d : Calendar) : Bytes :=
  bytes (#["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday",
    "Saturday"][d.weekday]?.getD "")

def timeConversion (zone : TimeZone) (epoch : Int) (d : Calendar) (spec : TimeSpec)
    (raw : Bytes) (code : UInt8) : List TimeChunk :=
  let txt := fun text => [timeText spec text]
  let invalid := txt raw
  let noModifier := fun text => if spec.modifier == 0 then txt text else invalid
  let noAlt := fun text => if spec.modifier != 79 then txt text else invalid
  let noEra := fun digits value => if spec.modifier != 69 then timeNumber spec digits value else invalid
  let words := fun text => [timeText spec text false spec.swapCase]
  let two := decimalPad 2 48
  let time := two d.hour ++ [58] ++ two d.minute
  let clock := time ++ [58] ++ two d.second
  let date := two d.month ++ [47] ++ two d.day ++ [47] ++ two (d.year % 100)
  let hour12 := (d.hour + 11) % 12 + 1
  let ampm := if d.hour < 12 then bytes "AM" else bytes "PM"
  let year := calendarYear d.year
  let shortDay := decimalPad 2 32 d.day
  let week := isoWeek d
  match code with
  | 37 => txt [37]
  | 97 => if spec.modifier == 0 then words d.weekdayName else invalid
  | 65 => if spec.modifier == 0 then words (timeFullWeekday d) else invalid
  | 98 | 104 => if spec.modifier != 69 then words d.monthName else invalid
  | 66 => if spec.modifier != 69 then words (timeFullMonth d) else invalid
  | 99 => noAlt (List.intercalate [32] [d.weekdayName, d.monthName, shortDay, clock, decimal year])
  | 67 => timeNumber spec 1 (year / 100)
  | 120 => noAlt date
  | 68 => noModifier date
  | 100 => noEra 2 d.day
  | 101 => if spec.modifier == 69 then invalid else timeNumber spec 2 d.day true
  | 70 => noModifier (decimal year ++ [45] ++ two d.month ++ [45] ++ two d.day)
  | 72 => noEra 2 d.hour
  | 73 => noEra 2 hour12
  | 107 => if spec.modifier == 69 then invalid else timeNumber spec 2 d.hour true
  | 108 => if spec.modifier == 69 then invalid else timeNumber spec 2 hour12 true
  | 106 => noEra 3 (yearDay d + 1)
  | 77 => noEra 2 d.minute
  | 109 => noEra 2 d.month
  | 110 => txt [10]
  | 80 | 112 => [timeText spec ampm (code == 80 || spec.swapCase)]
  | 82 => txt time
  | 114 => txt (two hour12 ++ clock.drop 2 ++ [32] ++ ampm)
  | 83 => noEra 2 d.second
  | 115 => txt (decimal epoch)
  | 88 => noAlt clock
  | 84 => txt clock
  | 116 => txt [9]
  | 117 => timeNumber spec 1 ((Int.ofNat d.weekday + 6) % 7 + 1)
  | 85 => noEra 2 ((yearDay d - Int.ofNat d.weekday + 7) / 7)
  | 86 => noEra 2 week.2
  | 103 => noEra 2 (week.1 % 100)
  | 71 => noEra 1 week.1
  | 87 => noEra 2 ((yearDay d - (Int.ofNat d.weekday + 6) % 7 + 7) / 7)
  | 119 => noEra 1 d.weekday
  | 89 => if spec.modifier == 79 then invalid else timeNumber spec 1 year
  | 121 => timeNumber spec 2 (d.year % 100)
  | 90 => [timeText spec (cString zone.abbreviation) spec.swapCase]
  | 122 =>
    let minutes := Int.ofNat (zone.offset.natAbs / 60)
    timeText spec [if zone.offset < 0 then 45 else 43] ::
      timeNumber spec 4 ((minutes / 60) * 100 + minutes % 60)
  | _ => invalid

def strftimeChunks (zone : TimeZone) (epoch : Int) (d : Calendar) (input : Bytes) : List TimeChunk :=
  match input with
  | [] => []
  | 37 :: rest =>
    let parsed := timeSpec rest
    let raw := 37 :: rest.take (parsed.2 + 1)
    timeConversion zone epoch d parsed.1 raw (rest[parsed.2]?.getD 0) ++
      strftimeChunks zone epoch d (rest.drop (parsed.2 + 1))
  | b :: rest => ⟨[b], 0, 32, []⟩ :: strftimeChunks zone epoch d rest
termination_by input.length
decreasing_by all_goals simp <;> omega

def TimeChunk.length (chunk : TimeChunk) : Nat :=
  chunk.leading.length + max chunk.width chunk.text.length

def TimeChunk.render (chunk : TimeChunk) : Bytes :=
  chunk.leading ++ List.replicate (chunk.width - chunk.text.length) chunk.fill ++ chunk.text

def renderTime (budget : Nat) : List TimeChunk → Bytes × Bool
  | [] => ([], true)
  | chunk :: rest =>
    if chunk.length > budget then ([], false)
    else
      let (output, complete) := renderTime (budget - chunk.length) rest
      (chunk.render ++ output, complete)

def strftime (zone : TimeZone) (epoch : Int) (budget : Nat) (input : Bytes) : Bytes × Bool :=
  let localTime := calendar (epoch + zone.offset)
  renderTime budget (strftimeChunks zone epoch localTime (cString input))

def needsTime : Bytes → Bool
  | [] => false
  | 37 :: rest =>
    let consumed := (timeSpec rest).2
    (bytes "aAbBhcCxdDeFHIkljMmPpRrSsXTuUVgGWwYyZz").contains (rest[consumed]?.getD 0) ||
      needsTime (rest.drop (consumed + 1))
  | _ :: rest => needsTime rest
termination_by input => input.length
decreasing_by all_goals simp <;> omega

def timePassWithoutClock (input : Bytes) : Result :=
  if needsTime (cString input) then .error .strftime
  else
    let (output, complete) := strftime .utc 0 8191 input
    .ok (if complete then output else [])

def timePass (sources : Given σ) (flags : Flags) (input : Bytes) : Result := do
  if !flags.time || !input.contains 37 then return input
  let some zone := sources.zone | timePassWithoutClock input
  if !calendarValid (calendar (sources.now + zone.offset)) then return []
  let (output, complete) := strftime zone sources.now 8191 input
  return if complete then output else []

end Tmuxspec.Format
