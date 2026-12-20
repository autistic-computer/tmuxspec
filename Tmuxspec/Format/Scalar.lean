import Tmuxspec.Format.Display
import Tmuxspec.Options.Colour
import Tmuxspec.Options.ColourNames
import Tmuxspec.Parse.Print

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)
open Tmuxspec.Options (strtonum colourFromString colourNames colourToString)
open Tmuxspec.Options.Colour (hasFlag rgbFlag indexedFlag themeFlag)

def decimal (value : Int) : Bytes := bytes (toString value)

def number (input : Bytes) (low high : Int) : Option Int := (strtonum input low high).toOption

def truth (value : Bytes) : Bool := !value.isEmpty && value != [48]

def boolean (value : Bool) : Bytes := if value then [49] else [48]

def cString (input : Bytes) : Bytes := input.takeWhile (· != 0)

def basename (input : Bytes) : Bytes :=
  if input.isEmpty then [46]
  else
    let reversed := input.reverse.dropWhile (· == 47)
    if reversed.isEmpty then [47] else (reversed.takeWhile (· != 47)).reverse

def dirname (input : Bytes) : Bytes :=
  let reversed := input.reverse.dropWhile (· == 47)
  let containing := reversed.dropWhile (· != 47)
  if containing.isEmpty then
    if input == [47, 47] then input
    else if input.isEmpty || !reversed.isEmpty then [46] else [47]
  else
    let result := containing.dropWhile (· == 47)
    if containing == [47, 47] then containing
    else if result.isEmpty then [47] else result.reverse

def quoteShell (input : Bytes) : Bytes :=
  input.flatMap fun byte =>
    if (bytes "|&;<>(){}`$\\\"'*?[# =%\n\t").contains byte then [92, byte] else [byte]

def quoteSingle (input : Bytes) : Bytes :=
  [39] ++ input.flatMap (fun byte => if byte == 39 then [39, 92, 39, 39] else [byte]) ++ [39]

def quoteStyle (input : Bytes) : Bytes :=
  input.flatMap fun byte => if byte == 35 then [35, 35] else [byte]

def signedTimeDifference (now seconds : Int) : Int :=
  (now - seconds + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

def relativeTime (age : Int) : Bytes :=
  let days := age.tdiv 86400 % 4294967296
  let hours := (age.tmod 86400).tdiv 3600 % 4294967296
  let minutes := (age.tmod 3600).tdiv 60 % 4294967296
  let seconds := age.tmod 60 % 4294967296
  let unit := fun (n : Int) (suffix : UInt8) => if n == 0 then [] else decimal n ++ [suffix]
  if days != 0 then unit days 100 ++ unit hours 104
  else if hours != 0 then unit hours 104 ++ unit minutes 109
  else if minutes != 0 then unit minutes 109 ++ unit seconds 115
  else decimal seconds ++ [115]

structure Calendar where
  year : Int
  month : Nat
  day : Nat
  weekday : Nat
  hour : Int
  minute : Int
  second : Int

def calendar (time : Int) : Calendar :=
  let days := time / 86400
  let epoch := days + 719468
  let era := epoch / 146097
  let dayOfEra := epoch % 146097
  let yearOfEra := (dayOfEra - dayOfEra / 1460 + dayOfEra / 36524 - dayOfEra / 146096) / 365
  let dayOfYear := dayOfEra - (365 * yearOfEra + yearOfEra / 4 - yearOfEra / 100)
  let marchMonth := (5 * dayOfYear + 2) / 153
  let month := if marchMonth < 10 then marchMonth + 3 else marchMonth - 9
  { year := yearOfEra + era * 400 + if month ≤ 2 then 1 else 0
    month := month.toNat, day := (dayOfYear - (153 * marchMonth + 2) / 5 + 1).toNat
    weekday := ((days + 4) % 7).toNat, hour := time % 86400 / 3600
    minute := time % 3600 / 60, second := time % 60 }

def Calendar.monthName (time : Calendar) : Bytes :=
  let names := #["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
  bytes (names[time.month - 1]?.getD "")

def Calendar.weekdayName (time : Calendar) : Bytes :=
  bytes (#["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"][time.weekday]?.getD "")

def decimalPad (amount : Nat) (fill : UInt8) (value : Int) : Bytes :=
  let digits := decimal value
  List.replicate (amount - digits.length) fill ++ digits

def calendarValid (time : Calendar) : Bool :=
  -2147483648 ≤ time.year - 1900 && time.year - 1900 ≤ 2147483647

def prettyTime (now seconds : Int) : Bytes :=
  let current := calendar (max now seconds)
  let time := calendar seconds
  let age := signedTimeDifference (max now seconds) seconds
  let two := decimalPad 2 48
  if !calendarValid current || !calendarValid time then []
  else if age < 86400 then two time.hour ++ [58] ++ two time.minute
  else if (time.year == current.year && time.month == current.month) || age < 28 * 86400 then
    time.weekdayName ++ two time.day
  else if (time.year == current.year && time.month < current.month) ||
      (time.year == current.year - 1 && time.month > current.month) then
    two time.day ++ time.monthName
  else time.monthName ++ two (time.year % 100)

def ctime (seconds : Int) : Option Bytes :=
  let time := calendar seconds
  if !calendarValid time || time.year < -999 || time.year > 9999 then none
  else
    let two := decimalPad 2 48
    some (time.weekdayName ++ [32] ++ time.monthName ++ [32] ++ decimalPad 2 32 time.day ++
      [32] ++ two time.hour ++ [58] ++ two time.minute ++ [58] ++ two time.second ++
      [32] ++ decimal time.year)

def paletteRgb (index : Nat) : Nat :=
  if index < 16 then
    #[0x000000, 0x800000, 0x008000, 0x808000, 0x000080, 0x800080, 0x008080, 0xc0c0c0,
      0x808080, 0xff0000, 0x00ff00, 0xffff00, 0x0000ff, 0xff00ff, 0x00ffff, 0xffffff][index]?.getD 0
  else if index < 232 then
    let level := fun x => if x == 0 then 0 else 55 + 40 * x
    let cube := index - 16
    level (cube / 36) * 65536 + level (cube / 6 % 6) * 256 + level (cube % 6)
  else (8 + 10 * (index - 232)) * 0x010101

def forceRgb (value : Int) : Bytes :=
  let rgb :=
    if hasFlag value rgbFlag then some value
    else if hasFlag value indexedFlag then some (rgbFlag + Int.ofNat (paletteRgb (value % 256).toNat))
    else if 0 ≤ value && value ≤ 7 then some (rgbFlag + Int.ofNat (paletteRgb value.toNat))
    else if 90 ≤ value && value ≤ 97 then some (rgbFlag + Int.ofNat (paletteRgb (value - 82).toNat))
    else none
  (rgb.map fun value => (colourToString value).tail).getD []

def toSgr (theme : Nat → Option Int) (background : Bool) (input : Bytes) : Bytes := Id.run do
  if input.map Tmuxspec.Options.Colour.asciiLower == bytes "none" then return [27, 91, 48, 109]
  let some value := colourFromString colourNames input | return []
  let themeIndex := (value % 256).toNat
  let value := if hasFlag value themeFlag then
      (theme themeIndex).getD (#[0, 7, 7, 0, 2, 3, 1, 4, 6, 5][themeIndex]?.getD 8)
    else value
  let offset : Int := if background then 40 else 30
  let params :=
    if value == 8 || value == 9 then [offset + 9]
    else if hasFlag value rgbFlag then
      [offset + 8, 2, value / 65536 % 256, value / 256 % 256, value % 256]
    else if hasFlag value indexedFlag then [offset + 8, 5, value % 256]
    else if 0 ≤ value && value ≤ 7 then [offset + value]
    else if 90 ≤ value && value ≤ 97 then [offset + value - 30]
    else []
  return if params.isEmpty then [] else [27, 91] ++ List.intercalate [59] (params.map decimal) ++ [109]

end Tmuxspec.Format
