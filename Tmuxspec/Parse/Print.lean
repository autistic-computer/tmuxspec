import Tmuxspec.Parse.Args

namespace Tmuxspec.Parse

inductive Quote where
  | bare
  | single
  | double
deriving DecidableEq

def quoteStyle (value : Bytes) : Quote :=
  if value.any (bytes " #';${}%").contains then .double
  else if value.contains (Args.ascii '"') then .single
  else .bare

private def continuation (byte : UInt8) : Bool :=
  0x80 ≤ byte && byte ≤ 0xbf

def utf8Two (a b : UInt8) : Bool :=
  0xc2 ≤ a && a ≤ 0xdf && continuation b

def utf8Three (a b c : UInt8) : Bool :=
  0xe0 ≤ a && a ≤ 0xef && continuation b && continuation c &&
    (a != 0xe0 || 0xa0 ≤ b) && (a != 0xed || b < 0xa0)

variable [locale : Utf8Locale]

def utf8Four (a b c d : UInt8) : Bool :=
  0xf0 ≤ a && a ≤ 0xf4 && continuation b && continuation c && continuation d &&
    (a != 0xf0 || 0x90 ≤ b) && (match locale with | .glibc => true | .darwin => a != 0xf4 || b < 0x90)

def visByte (quote : Quote) (byte : UInt8) (next : Option UInt8) : Bytes :=
  if quote == .double && byte == Args.ascii '$' &&
      next.any (fun b => Args.isAlpha b || b == Args.ascii '_' || b == Args.ascii '{') then
    [Args.ascii '\\', byte]
  else if Args.ascii ' ' ≤ byte && byte ≤ Args.ascii '~' then
    if byte == Args.ascii '\\' || (quote == .double && byte == Args.ascii '"') then
      [Args.ascii '\\', byte]
    else [byte]
  else
    match byte.toNat with
    | 7 => bytes "\\a"
    | 8 => bytes "\\b"
    | 9 => bytes "\\t"
    | 10 => bytes "\\n"
    | 11 => bytes "\\v"
    | 12 => bytes "\\f"
    | 13 => bytes "\\r"
    | n =>
      let octal := fun digit => Args.ascii '0' + digit.toUInt8
      [Args.ascii '\\', octal (n / 64), octal (n / 8 % 8), octal (n % 8)]

def vis (quote : Quote) : Bytes → Bytes
  | [] => []
  | a :: rest =>
    let fallback := fun () => visByte quote a rest.head? ++ vis quote rest
    match rest with
    | [] => visByte quote a none
    | b :: tail =>
      if utf8Two a b then a :: b :: vis quote tail
      else
        match tail with
        | [] => fallback ()
        | c :: tail =>
          if utf8Three a b c then a :: b :: c :: vis quote tail
          else
            match tail with
            | [] => fallback ()
            | d :: tail =>
              if utf8Four a b c d then a :: b :: c :: d :: vis quote tail
              else fallback ()

def escape (value : Bytes) : Bytes :=
  match value with
  | [] => bytes "''"
  | first :: rest =>
    let quote := quoteStyle value
    if rest.isEmpty && first != Args.ascii ' ' &&
        (quote != .bare || first == Args.ascii '~') then
      [Args.ascii '\\', first]
    else
      let escaped := vis quote value
      let tildeEscaped := if escaped.head? == some (Args.ascii '~') then
          Args.ascii '\\' :: escaped
        else escaped
      match quote with
      | .single => Args.ascii '\'' :: escaped ++ [Args.ascii '\'']
      | .double => Args.ascii '"' :: tildeEscaped ++ [Args.ascii '"']
      | .bare => tildeEscaped

def printFlags (flags : Args.Flags) : List Bytes :=
  let bare := flags.filter (fun (_, use) => !use.missingFirst && use.values.isEmpty)
  let cluster := if bare.isEmpty then [] else
    [[Args.ascii '-'] ++ bare.flatMap (fun (key, use) => List.replicate use.count key)]
  let (words, lastOmitted) := flags.foldl (fun (words, lastOmitted) (key, use) =>
    let flag := [Args.ascii '-', key]
    if use.missingFirst then (flag :: words, true)
    else if use.values.isEmpty then (words, lastOmitted)
    else (use.values.foldl (fun words value => escape value :: flag :: words) words, false))
    ([], false)
  cluster ++ words.reverse ++ if lastOmitted then [bytes "--"] else []

def commandGroup : Cmd → Nat
  | .mk _ _ group _ _ => group

mutual
def printCmd (table : Array Entry) : Cmd → Bytes
  | .mk index _ _ flags args =>
    match table[index]? with
    | none => []
    | some entry =>
      let words := printFlags flags ++ printPositionals table args
      if words.isEmpty then entry.name
      else entry.name ++ bytes " " ++ (bytes " ").intercalate words

def printList (table : Array Entry) : List Cmd → Bytes
  | [] => []
  | command :: rest =>
    let separator := match rest.head? with
      | none => []
      | some next =>
        if commandGroup command = commandGroup next then bytes " ; " else bytes " ;; "
    printCmd table command ++ separator ++ printList table rest

def printPositionals (table : Array Entry) : List Value → List Bytes
  | [] => []
  | value :: rest => printValue table value :: printPositionals table rest

def printValue (table : Array Entry) : Value → Bytes
  | .text value => escape value
  | .block commands => bytes "{ " ++ printList table commands ++ bytes " }"
end

def toValues (table : Array Entry) : Cmd → List Value
  | .mk index _ _ _ args =>
    match table[index]? with
    | none => []
    | some entry =>
      .text entry.name :: args.map fun
        | .text value => .text value
        | .block commands => .text (printList table commands)

example :
    let raw : Bytes := [0xf4, 0x90, 0x80, 0x80]
    @escape .glibc raw = raw ∧ @escape .darwin raw = bytes "\\364\\220\\200\\200" := by
  decide +kernel

end Tmuxspec.Parse
