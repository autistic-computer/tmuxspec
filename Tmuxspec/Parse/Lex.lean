import Tmuxspec.Parse.Types

namespace Tmuxspec.Parse

structure LexCursor where
  unread : Bytes
  currentLine : Nat
  past : Bytes := []
  escapes : Nat := 0
  firstError : Option Bytes := none
deriving DecidableEq, Repr

structure LexState extends LexCursor where
  eol : Bool := false
  eof : Bool := false
  condition : Bool := false
deriving DecidableEq, Repr

def LexState.start (input : Bytes) (firstLine : Nat) : LexState :=
  { unread := input, currentLine := firstLine }

def LexState.line (s : LexState) : Nat := s.currentLine

def LexState.diagnostic (s : LexState) : Option Bytes := s.firstError

def LexCursor.weight (s : LexCursor) : Nat := s.unread.length + s.escapes

def LexState.weight (s : LexState) : Nat := s.toLexCursor.weight

variable [Utf8Locale]

namespace Lex

def space (b : UInt8) : Bool := b == 32 || b == 9

def wordEnd (b : UInt8) : Bool := space b || b == 10 || b == 59 || b == 125

def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

abbrev letter (b : UInt8) : Bool := Utf8Locale.letter b

def isVar (b : UInt8) (first : Bool) : Bool :=
  letter b || b == 95 || (!first && digit b)

def unget (b : Option UInt8) (s : LexCursor) : LexCursor :=
  match b, s.past with
  | some _, raw :: past => { s with unread := raw :: s.unread, past }
  | _, _ => s

def rawRun (s : LexCursor) (input : Bytes) : Option UInt8 × LexCursor :=
  match input with
  | [] =>
    if s.escapes = 0 then (none, { s with unread := [] })
    else (some 92, { s with unread := [], escapes := s.escapes - 1 })
  | b :: tail =>
    if b = 255 then
      (if s.escapes = 0 then none else some 92,
        { s with unread := tail, past := b :: s.past, escapes := s.escapes - 1 })
    else if b = 92 then
      rawRun { s with past := b :: s.past, escapes := s.escapes + 1 } tail
    else if b = 10 && s.escapes % 2 = 1 then
      rawRun { s with past := b :: s.past, escapes := s.escapes - 1, currentLine := s.currentLine + 1 } tail
    else if s.escapes = 0 then
      (some b, { s with unread := tail, past := b :: s.past })
    else
      (some 92, { s with unread := input, escapes := s.escapes - 1 })

def read (s : LexCursor) : Option UInt8 × LexCursor :=
  if s.escapes = 0 then rawRun s s.unread
  else (some 92, { s with escapes := s.escapes - 1 })

def takeUntil (stop : UInt8 → Bool) : Nat → LexCursor → Option UInt8 × LexCursor
  | 0, s => (none, s)
  | fuel + 1, s =>
    match read s with
    | (none, next) => (none, next)
    | (some b, next) =>
      if stop b then (some b, next) else takeUntil stop fuel next

abbrev Expansion := Option Bytes × LexCursor

def fail (s : LexCursor) (message : String) : Expansion :=
  (none, { s with firstError := s.firstError.or (some (bytes message)) })

inductive NameScan where
  | stop
  | close
  | invalid
  | add
deriving DecidableEq

def scanName (classify : UInt8 → NameScan) (invalid : Option String) (tooLong : String) :
    Nat → Nat → Bytes → LexCursor → Option Bytes × LexCursor
  | 0, _, _, s => (none, s)
  | fuel + 1, left, rev, s =>
    let (ch, next) := read s
    match ch.map classify |>.getD .invalid with
    | .stop => (some rev.reverse, unget ch next)
    | .close => (some rev.reverse, next)
    | .invalid =>
      match invalid with
      | none => (some rev.reverse, next)
      | some message => fail next message
    | .add =>
      match ch, left with
      | some b, left + 1 => scanName classify invalid tooLong fuel left (b :: rev) next
      | _, _ => fail next tooLong

def scanPercent : Nat → Bytes → LexCursor → Bytes × LexCursor
  | 0, rev, s => (rev.reverse, s)
  | fuel + 1, rev, s =>
    match read s with
    | (none, next) => (rev.reverse, next)
    | (some b, next) =>
      if space b || b == 10 || b == 0 then (rev.reverse, unget (some b) next)
      else scanPercent fuel (b :: rev) next

def percentToken (word : Bytes) : Token × Bool :=
  if word.all (fun b => b == 37 || digit b) then (.word word, false)
  else
    let token :=
      if word == bytes "%hidden" then Token.hidden
      else if word == bytes "%if" then .ifStart
      else if word == bytes "%else" then .otherwise
      else if word == bytes "%elif" then .elif
      else if word == bytes "%endif" then .endif
      else .error
    (token, true)

def scanFormat : Nat → Nat → Bytes → LexCursor → Expansion
  | 0, _, _, s => (none, s)
  | fuel + 1, depth, rev, s =>
    match read s with
    | (none, next) | (some 10, next) => (none, next)
    | (some 35, next) =>
      match read next with
      | (none, after) | (some 10, after) => (none, after)
      | (some b, after) =>
        scanFormat fuel (if b = 123 then depth + 1 else depth) (b :: 35 :: rev) after
    | (some 125, next) =>
      if depth = 1 then (some (125 :: rev).reverse, next)
      else scanFormat fuel (depth - 1) (125 :: rev) next
    | (some b, next) => scanFormat fuel depth (b :: rev) next

def hex (b : UInt8) : Option Nat :=
  if digit b then some (b.toNat - 48)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
  else none

private def utf8Bytes (lead code : Nat) : Nat → Bytes → Bytes
  | 0, tail => UInt8.ofNat (lead + code) :: tail
  | count + 1, tail =>
    utf8Bytes lead (code / 64) count (UInt8.ofNat (0x80 + code % 64) :: tail)

private def wideBytes (code : Nat) : Bytes :=
  if code < 0x80 then [UInt8.ofNat code]
  else if code < 0x800 then utf8Bytes 0xc0 code 1 []
  else if code < 0x10000 then utf8Bytes 0xe0 code 2 []
  else if code < 0x200000 then utf8Bytes 0xf0 code 3 []
  else if code < 0x4000000 then utf8Bytes 0xf8 code 4 []
  else utf8Bytes 0xfc code 5 []

def unicode (message : String) : Nat → Nat → LexCursor → Expansion
  | 0, code, s =>
    if code ≤ Utf8Locale.maxCodePoint ∧ (code < 0xd800 ∨ 0xdfff < code) then (some (wideBytes code), s)
    else fail s message
  | digits + 1, code, s =>
    match read s with
    | (none, next) | (some 10, next) => (none, next)
    | (some b, next) =>
      match hex b with
      | none => fail next message
      | some d => unicode message digits (16 * code + d) next

def octal : Nat → Nat → LexCursor → Expansion
  | 0, value, s => (some [UInt8.ofNat value], s)
  | digits + 1, value, s =>
    match read s with
    | (some b, next) =>
      if 48 ≤ b && b ≤ 55 then octal digits (8 * value + (b.toNat - 48)) next
      else fail next "invalid octal escape"
    | (none, next) => fail next "invalid octal escape"

def escape (s : LexCursor) : Expansion :=
  match read s with
  | (none, next) => (none, next)
  | (some b, next) =>
    if 48 ≤ b && b ≤ 51 then octal 2 (b.toNat - 48) next
    else if 52 ≤ b && b ≤ 55 then fail next "invalid octal escape"
    else
      match b with
      | 117 => unicode "invalid \\u argument" 4 0 next
      | 85 => unicode "invalid \\U argument" 8 0 next
      | _ =>
        let decoded := match b with
          | 97 => 7 | 98 => 8 | 101 => 27 | 102 => 12 | 115 => 32
          | 118 => 11 | 114 => 13 | 110 => 10 | 116 => 9 | _ => b
        (some [decoded], next)

def lookup (env : Env) (result : Expansion) : Expansion :=
  (result.1.map fun name => cString ((env.get name).getD []), result.2)

def expandVar (env : Env) (s : LexCursor) : Expansion :=
  match read s with
  | (none, next) => (none, next)
  | (some b, next) =>
    let tooLong := "environment variable is too long"
    if b = 123 then
      let classify c :=
        if c = 125 then NameScan.close else if isVar c false then .add else .invalid
      lookup env (scanName classify (some "invalid environment variable") tooLong
        (next.weight + 1) 1022 [] next)
    else if isVar b true then
      let classify c := if isVar c false then NameScan.add else .stop
      lookup env (scanName classify none tooLong (next.weight + 1) 1021 [b] next)
    else (some [36], unget (some b) next)

def home (ctx : Ctx) (env : Env) (name : Bytes) : Option Bytes :=
  if name.isEmpty then
    match (env.get (bytes "HOME")).map cString with
    | some (b :: bs) => some (b :: bs)
    | _ => ctx.home.map cString
  else
    ((ctx.userHomes.find? fun entry => cString entry.1 == name).map Prod.snd).map cString

def tilde (ctx : Ctx) (env : Env) (s : LexCursor) : Expansion :=
  let classify b :=
    if space b || b == 0 || b == 10 || b == 47 || b == 34 || b == 39 then
      NameScan.stop
    else .add
  let (name, next) := scanName classify none "user name is too long" (s.weight + 1) 1022 [] s
  (name.bind (home ctx env), next)

inductive Quote where
  | bare
  | single
  | double
deriving DecidableEq

def quote (q : Quote) (b : UInt8) : Option Quote :=
  match q with
  | .bare => if b = 39 then some .single else if b = 34 then some .double else none
  | .single => if b = 39 then some .bare else none
  | .double => if b = 34 then some .bare else none

def protectedHash (b : UInt8) : Bool :=
  b == 44 || b == 35 || b == 123 || b == 125 || b == 58 || b == 0

def quotedLine (s : LexCursor) : Option UInt8 × LexCursor :=
  let s := { s with currentLine := s.currentLine + 1 }
  let first := takeUntil (fun b => !space b) (s.weight + 1) s
  if first.1 = some 35 then
    match read first.2 with
    | (some b, after) =>
      if protectedHash b then
        (some 35, unget (some b) after)
      else takeUntil (· == 10) (after.weight + 1) after
    | (none, after) => takeUntil (· == 10) (after.weight + 1) after
  else first

def scanWord (ctx : Ctx) (env : Env) :
    Nat → Option UInt8 → Quote → Option Quote → Bytes → LexCursor → Expansion
  | 0, _, _, _, _, s => (none, s)
  | fuel + 1, ch, q, last, rev, s =>
    let step (q : Quote) (last : Option Quote) (rev : Bytes) (s : LexCursor) :=
      let (b, next) := read s
      scanWord ctx env fuel b q last rev next
    let append (out : Expansion) :=
      match out with
      | (none, next) => (none, next)
      | (some bs, next) => step q (some q) (bs.reverse ++ rev) next
    match ch with
    | none => (some rev.reverse, s)
    | some b =>
      if q = .bare && wordEnd b then (some rev.reverse, unget ch s)
      else if q = .bare && b = 13 then
        match read s with
        | (some 10, next) => (some rev.reverse, unget (some 10) next)
        | (c, next) => step q (some q) (13 :: rev) (unget c next)
      else if b = 10 then
        let (c, next) := quotedLine s
        scanWord ctx env fuel c q last (10 :: rev) next
      else if q != .single && b == 92 then append (escape s)
      else if q != .single && b == 126 && last != some q then append (tilde ctx env s)
      else if q != .single && b == 36 then append (expandVar env s)
      else
        match quote q b with
        | some q' => step q' last rev s
        | none => step q (some q) (b :: rev) s

def isAssignment (word : Bytes) : Bool :=
  match word with
  | [] => false
  | b :: rest => isVar b true && (rest.dropWhile (fun c => isVar c false)).head? == some 61

def classifyWord (word : Bytes) : Token :=
  if isAssignment word then .equals word else .word word

def scanResult (kind : Bytes → Token) (out : Expansion) : Token × LexCursor :=
  ((out.1.map fun word => kind (cString word)).getD .error, out.2)

def cr (b : UInt8) (s : LexCursor) : UInt8 × LexCursor :=
  if b = 13 then
    match read s with
    | (some 10, next) => (10, next)
    | (c, next) => (13, unget c next)
  else (b, s)

inductive Dispatch where
  | endOfInput
  | emit (token : Token) (eol : Bool := false) (condition : Bool := false)

def scanHash (condition : Bool) (s : LexCursor) : Option Token × LexCursor :=
  match read s with
  | (none, next) => (none, next)
  | (some b, next) =>
    if condition && b == 123 then
      let (token, done) := scanResult Token.format (scanFormat (next.weight + 1) 1 [123, 35] next)
      (some token, done)
    else if b == 10 then
      (some .newline, { next with currentLine := next.currentLine + 1 })
    else
      match takeUntil (· == 10) (next.weight + 1) next with
      | (some _, done) => (some .newline, { done with currentLine := done.currentLine + 1 })
      | (none, done) => (none, done)

def dispatchByte (ctx : Ctx) (env : Env) (b : UInt8) (s : LexCursor) :
    Dispatch × LexCursor :=
  let (b, next) := cr b s
  if b = 10 then (.emit .newline true, next)
  else if b = 59 then (.emit .semicolon, next)
  else if b = 123 then (.emit .lbrace, next)
  else if b = 125 then (.emit .rbrace, next)
  else if b = 37 then
    let (word, after) := scanPercent (next.weight + 1) [37] next
    let (token, condition) := percentToken word
    (.emit token false condition, after)
  else
    let (token, done) :=
      scanResult classifyWord (scanWord ctx env (next.weight + 2) (some b) .bare none [] next)
    (.emit token, done)

def dispatch (ctx : Ctx) (env : Env) (condition : Bool) :
    Nat → LexCursor → Dispatch × LexCursor
  | 0, s => (.emit .error, s)
  | fuel + 1, s =>
    match read s with
    | (none, next) => (.endOfInput, next)
    | (some b, next) =>
      if space b then dispatch ctx env condition fuel next
      else if b = 35 then
        match scanHash condition next with
        | (some token, done) => (.emit token, done)
        | (none, done) => dispatch ctx env condition fuel done
      else dispatchByte ctx env b next

def finishDispatch (eof : Bool) : Dispatch × LexCursor → Token × LexState
  | (.endOfInput, next) => (if eof then .eof else .newline, { toLexCursor := next, eof := true })
  | (.emit token eol condition, next) => (token, { toLexCursor := next, eol, eof, condition })

end Lex

def LexState.enter (s : LexState) : LexCursor :=
  { s.toLexCursor with currentLine := if s.eol then s.line + 1 else s.line }

def lexNext (ctx : Ctx) (env : Env) (s : LexState) : Token × LexState :=
  Lex.finishDispatch s.eof (Lex.dispatch ctx env s.condition (s.weight + 1) s.enter)

def lexer (ctx : Ctx) : Lexer LexState :=
  ⟨lexNext ctx, LexState.line, LexState.diagnostic⟩

def lexAll (ctx : Ctx) (env : Env) (input : Bytes) (firstLine : Nat) : List Token × LexState :=
  let rec loop : Nat → List Token → LexState → List Token × LexState
    | 0, rev, s => (rev.reverse, s)
    | fuel + 1, rev, s =>
      let (t, next) := lexNext ctx env s
      if t == .eof || t == .error then ((t :: rev).reverse, next)
      else loop fuel (t :: rev) next
  loop (input.length + 2) [] (LexState.start input firstLine)

example :
    let input := (LexState.start (bytes "U00110000") 1).toLexCursor
    (@Lex.escape .glibc input).1 = some [0xf4, 0x90, 0x80, 0x80] ∧
    (@Lex.escape .darwin input).2.firstError = some (bytes "invalid \\U argument") := by
  decide +kernel

end Tmuxspec.Parse
