import Tmuxspec.Format.RegexSyntax

namespace Tmuxspec.Format.Regex

open Tmuxspec.Find (CharacterTable charClass)
open Tmuxspec.Find.FnmatchImpl (Symbol)

abbrev Span := Nat × Nat

structure Cursor where
  position : Nat
  captures : List (Nat × Span) := []
  visited : List (List Nat) := []
deriving Inhabited, DecidableEq

structure Hit where
  start : Nat
  cursor : Cursor
deriving Inhabited, DecidableEq

structure Subject where
  bytes : Bytes
  units : Array (Option (Nat × Nat))
  previous : Array (Option Nat)
  interior : Array (Option Nat)
  multibyte : Bool

def subject (input : Bytes) (multibyte : Bool) : Subject := Id.run do
  let mut units := #[]
  let mut remaining := input
  for _ in [:input.length] do
    units := units.push (readUnit remaining)
    remaining := remaining.tail
  let mut previous := Array.replicate (input.length + 1) none
  let mut interior := Array.replicate input.length none
  for i in [:input.length] do
    if (interior[i]?.getD none).isNone then
      match units[i]?.getD none with
      | some (point, size) =>
        if !surrogate point then
          previous := previous.set! (i + size) (some point)
          for offset in [1:size] do
            interior := interior.set! (i + offset) (some i)
        else if let some byte := input[i]? then
          previous := previous.set! (i + 1) (some byte.toNat)
      | none =>
        if let some byte := input[i]? then
          previous := previous.set! (i + 1) (some byte.toNat)
  return ⟨input, units, previous, interior, multibyte⟩

def Subject.unit (s : Subject) (i : Nat) : Option (Nat × Nat) :=
  s.units[i]?.getD none

def encodedShape (n : Nat) : Nat × Nat :=
  if n < 0x80 then (1, 0)
  else if n < 0x800 then (2, 0xc0)
  else if n < 0x10000 then (3, 0xe0)
  else if n < 0x200000 then (4, 0xf0)
  else if n < 0x4000000 then (5, 0xf8)
  else (6, 0xfc)

def rawAt (table : CharacterTable) (fold : Bool) (s : Subject) (position : Nat) : Option UInt8 :=
  if !fold then s.bytes[position]?
  else
    let start := (s.interior[position]?.getD none).getD position
    match s.unit start with
    | some (cp, _) =>
      if surrogate cp then s.bytes[position]?
      else
        let upper := point table true cp
        let (size, lead) := encodedShape upper
        let offset := position - start
        if offset ≥ size then none
        else
          let byte := upper / (64 ^ (size - 1 - offset))
          some ((if offset == 0 then lead + byte else 128 + byte % 64).toUInt8)
    | none => s.bytes[position]?

def latin1Word (b : Nat) : Bool :=
  b == 0xaa || b == 0xb5 || b == 0xba ||
    (0xc0 ≤ b && b ≤ 0xff && b != 0xd7 && b != 0xf7)

def wordPoint (table : CharacterTable) (n : Nat) : Bool :=
  n == 95 || charClass table "alnum" n

def wordBoundaryPoint (table : CharacterTable) (n : Nat) : Bool :=
  if 128 ≤ n && n < 256 then latin1Word n else wordPoint table n

def wordAt (table : CharacterTable) (s : Subject) (i : Nat) : Bool :=
  match s.unit i with
  | some (n, _) =>
    if !surrogate n then wordBoundaryPoint table n
    else (s.bytes[i]?).any fun b => latin1Word b.toNat
  | none => (s.bytes[i]?).any fun b => latin1Word b.toNat

def assertion (table : CharacterTable) (s : Subject) (i : Nat) : Assertion → Bool
  | .first | .bufFirst => i == 0
  | .last | .bufLast => i == s.bytes.length
  | test =>
    let before := (s.previous[i]?.getD none).any (wordBoundaryPoint table)
    let after := wordAt table s i
    match test with
    | .boundary => before != after
    | .interior => before == after
    | .wordStart => !before && after
    | .wordEnd => before && !after
    | _ => false

def matchBracket (table : CharacterTable) (fold : Bool) (n : Nat) : BracketAtom → Bool
  | .undecodable => false
  | .literal c => c == point table fold n
  | .range lo hi => let p := point table fold n; lo ≤ p && p ≤ hi
  | .named cls => charClass table cls n

def captureText (text : Bytes) (span : Span) : Bytes :=
  (text.drop span.1).take (span.2 - span.1)

def referenceLength (table : CharacterTable) (fold : Bool) (s : Subject)
    (position : Nat) (value : Bytes) : Option Nat :=
  if !fold then
    if (s.bytes.drop position).take value.length == value then some value.length else none
  else
    (tokens value).foldlM (fun consumed symbol => do
      let pos := position + consumed
      match symbol with
      | .byte n =>
        if n ≥ 128 then
          if rawAt table true s pos == some n.toUInt8 then some (consumed + 1) else none
        else do
          let (n', size) ← s.unit pos
          if point table true n == point table true n' then some (consumed + size) else none
      | .multibyte n _ => do
        let (n', size) ← s.unit pos
        if point table true n == point table true n' then some (consumed + size) else none) 0

abbrev Search := StateT Nat (Except Reason)

def spend : Search Unit := do
  let left ← get
  if left == 0 then throw .regex
  set (left - 1)

def repeatMandatory (step : Nat → Cursor → Search (List Cursor)) :
    Nat → Nat → List (Cursor × Option Cursor) → Search (List (Cursor × Option Cursor))
  | 0, _, front => pure front
  | _ + 1, _, [] => pure []
  | remaining + 1, idx, front => do
    spend
    let next ← front.flatMapM fun (cursor, lastProg) => do
      let steps ← step idx cursor
      return steps.map fun found =>
        (found, if found.position > cursor.position then some found else lastProg)
    repeatMandatory step remaining (idx + 1) next

def repeatOptional (step : Nat → Cursor → Search (List Cursor)) :
    Nat → Nat → List Cursor → List Cursor → Search (List Cursor)
  | 0, _, _, acc => pure acc
  | _ + 1, _, [], acc => pure acc
  | remaining + 1, idx, front, acc => do
    spend
    let next ← front.flatMapM (step idx)
    repeatOptional step remaining (idx + 1) next (next ++ acc)

def visitedBranches (visited : List (List Nat)) : Nat :=
  (visited.filter fun
    | 2 :: _ | 3 :: _ => true
    | _ => false).length

def markVisited (tag : List Nat) (cursor : Cursor) : Cursor :=
  if cursor.visited.contains tag then cursor
  else { cursor with visited := tag :: cursor.visited }

def repeatStar (step : Cursor → Search (List Cursor)) (rollback : Bool) :
    Nat → Bool → Bool → Cursor → Search (List Cursor)
  | 0, _, _, cursor => pure [cursor]
  | remaining + 1, progressed, afterEmpty, cursor => do
    spend
    let steps ← step cursor
    let next ← steps.flatMapM fun found =>
      if found.position == cursor.position then
        if visitedBranches found.visited > visitedBranches cursor.visited || (!progressed && !afterEmpty) then
          let emptyCur := if rollback && progressed then
            { cursor with visited := found.visited }
          else found
          repeatStar step rollback remaining progressed true emptyCur
        else pure []
      else repeatStar step rollback remaining true false found
    return if afterEmpty then cursor :: next else next ++ [cursor]

def Expr.isCapture : Expr → Bool
  | .capture _ _ => true
  | .repeat body 1 (some 1) _ => Expr.isCapture body
  | _ => false

def Expr.emptyGroupRepeat : Expr → Bool
  | .repeat (.capture _ .empty) _ _ _ => true
  | .capture _ body | .repeat body _ _ _ => Expr.emptyGroupRepeat body
  | .sequence a b => Expr.emptyGroupRepeat a || Expr.emptyGroupRepeat b
  | .alternate a b => Expr.emptyGroupRepeat a && Expr.emptyGroupRepeat b
  | _ => false

def restoreCapture (body : Expr) (minimum : Nat) (unbounded duplicated : Bool) (start : Nat) (cursor : Cursor) : Cursor :=
  match body with
  | .capture id child =>
    if minimum == 0 && unbounded && !duplicated && child.emptyGroupRepeat && start < cursor.position then
      { cursor with captures := (id, start, cursor.position) :: cursor.captures }
    else cursor
  | _ => cursor

def rollbackOpt (mc : Cursor) (lastProg : Option Cursor) (sc : Cursor) : Cursor :=
  match lastProg with
  | some lp =>
    if sc.position == mc.position then { lp with visited := sc.visited }
    else sc
  | none => sc

def Expr.acceptsEmpty : Expr → Bool
  | .empty => true
  | .capture _ body => Expr.acceptsEmpty body
  | .repeat _ minimum _ _ => minimum == 0
  | .sequence a b => Expr.acceptsEmpty a && Expr.acceptsEmpty b
  | .alternate a b => Expr.acceptsEmpty a || Expr.acceptsEmpty b
  | _ => false

def Expr.startsCapture : Expr → Bool
  | .capture _ _ => true
  | .repeat body _ _ _ => Expr.startsCapture body
  | .sequence a b => Expr.startsCapture a || (a.acceptsEmpty && Expr.startsCapture b)
  | .alternate a b => Expr.startsCapture a || Expr.startsCapture b
  | _ => false

inductive MbMode where
  | strict
  | record
  | sift (allowed : List (List Nat))

def MbMode.isSift : MbMode → Bool
  | .sift _ => true
  | _ => false

def preserveVisited (visited : List (List Nat)) : List (List Nat) :=
  visited.filter fun
    | [1] | 5 :: _ => true
    | _ => false

def advanceCursor (cursor : Cursor) (count : Nat) : Cursor :=
  { cursor with position := cursor.position + count,
                visited := if count > 0 then preserveVisited cursor.visited else cursor.visited }

def mbAdvance (table : CharacterTable) (fold : Bool) (mbMode : MbMode) (exitTag : List Nat)
    (cursor : Cursor) (n size : Nat) : List Cursor :=
  let isMb := size > 1 && (!fold || (encodedShape (point table true n)).1 > 1)
  let nextPos := cursor.position + size
  match mbMode with
  | .strict => [advanceCursor cursor size]
  | .record =>
    let next := advanceCursor cursor size
    [if isMb then markVisited (5 :: nextPos :: exitTag) next else next]
  | .sift allowed =>
    if cursor.visited.contains [4] then
      if isMb && allowed.contains (nextPos :: exitTag) then [advanceCursor cursor size] else []
    else [advanceCursor cursor size]

def evalAt (table : CharacterTable) (fold : Bool) (s : Subject) (start : Nat) (mbMode : MbMode) :
    Expr → List Nat → List Nat → List Nat → Bool → Bool → Bool → Cursor → Search (List Cursor)
  | expr, path, nodeTag, exitTag, duplicated, dropInner, dropExit, cursor => do
    spend
    let one := fun yes => if yes then [markVisited [0] cursor] else []
    let dropStart := fun yes => if yes then [cursor] else [markVisited [1] cursor]
    let mbMark := fun prevOk => if mbMode.isSift && prevOk then [markVisited [4] cursor] else []
    let byLiteral := fun test =>
      if cursor.visited.contains [4] then []
      else match s.unit cursor.position with
        | some (n, size) => if test n then [advanceCursor cursor size] else []
        | none => []
    let byMb := fun test => match s.unit cursor.position with
      | some (n, size) => if test n then mbAdvance table fold mbMode exitTag cursor n size else []
      | none => []
    match expr with
    | .never => return []
    | .empty => return [cursor]
    | .literal (.byte n) =>
      if cursor.visited.contains [4] then return []
      else if n ≥ 128 then
        return if rawAt table fold s cursor.position == some n.toUInt8 then [advanceCursor cursor 1] else []
      else return byLiteral (fun p => point table fold n == point table fold p)
    | .literal (.multibyte n _) => return byLiteral (fun p => point table fold n == point table fold p)
    | .dot => return byMb (fun n => n != 0 && (!s.multibyte || !surrogate n))
    | .bracket neg atoms =>
      return byMb (fun n => !surrogate n && (atoms.any (matchBracket table fold n)) != neg)
    | .word neg => return byMb (fun n => !surrogate n && wordPoint table n != neg)
    | .space neg => return byMb (fun n => !surrogate n && charClass table "space" n != neg)
    | .assertion .first =>
      let ok := cursor.position == 0 ||
        (cursor.position > start && s.bytes[cursor.position - 1]? == some 10)
      return if dropExit then dropStart ok else one ok
    | .assertion .bufFirst =>
      let ok := cursor.position == 0
      return if dropExit then dropStart ok else one ok
    | .assertion .wordStart =>
      let before := (s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table)
      let after := wordAt table s cursor.position
      if dropExit then return dropStart (!before && after)
      else if !before && after then return [markVisited [0] cursor]
      else return mbMark (!before)
    | .assertion .wordEnd =>
      let before := (s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table)
      let after := wordAt table s cursor.position
      if dropExit then return [cursor]
      else if before && !after then return [markVisited [0] cursor]
      else return mbMark before
    | .assertion .last =>
      if dropExit then return [cursor]
      else if cursor.position == s.bytes.length then return [markVisited [0] cursor]
      else if s.bytes[cursor.position]? == some 10 then
        return [markVisited [] (markVisited [0] cursor)]
      else return mbMark true
    | .assertion .bufLast =>
      if dropExit then return [cursor]
      else if cursor.position == s.bytes.length then return [markVisited [0] cursor]
      else return mbMark true
    | .assertion test =>
      if dropExit then return [cursor]
      else if assertion table s cursor.position test then return [markVisited [0] cursor]
      else return mbMark true
    | .reference id =>
      if cursor.visited.contains [4] then return []
      else
        let some span := cursor.captures.lookup id | return []
        let some size := referenceLength table fold s cursor.position (captureText s.bytes span) | return []
        return [advanceCursor cursor size]
    | .capture id body =>
      return (← evalAt table fold s start mbMode body (0 :: path) (0 :: nodeTag) (0 :: nodeTag) duplicated dropInner false cursor).map fun next =>
        { next with captures := (id, cursor.position, next.position) :: next.captures }
    | .sequence first rest =>
      (← evalAt table fold s start mbMode first (0 :: path) (0 :: nodeTag) (1 :: nodeTag) duplicated dropInner (dropInner && !rest.startsCapture) cursor).flatMapM
        (evalAt table fold s start mbMode rest (1 :: path) (1 :: nodeTag) exitTag duplicated dropInner dropExit)
    | .alternate first second =>
      let leftTag := 2 :: path
      let rightTag := 3 :: path
      let leftCur := { cursor with visited := leftTag :: cursor.visited }
      let rightCur := { cursor with visited := rightTag :: cursor.visited }
      let left ← if cursor.visited.contains leftTag then pure []
        else evalAt table fold s start mbMode first leftTag (2 :: nodeTag) exitTag duplicated dropInner dropExit leftCur
      let right ← if cursor.visited.contains rightTag then pure []
        else evalAt table fold s start mbMode second rightTag (3 :: nodeTag) exitTag duplicated dropInner dropExit rightCur
      return left ++ right
    | .repeat body minimum maximum _ =>
      let choices ← match maximum with
        | none =>
          if minimum == 0 then
            let count := 2 * (s.bytes.length - cursor.position) + 1
            repeatStar (evalAt table fold s start mbMode body (0 :: path) (0 :: nodeTag) (2 :: nodeTag) duplicated dropInner dropInner)
              (!duplicated && body.isCapture) count false false cursor
          else do
            let mand ← repeatMandatory
              (fun idx c => evalAt table fold s start mbMode body ((idx + 1) :: path)
                ((idx + 1) :: nodeTag)
                (if idx + 1 == minimum then 2 :: nodeTag else (idx + 3) :: nodeTag)
                (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) c)
              minimum 0 [(cursor, none)]
            mand.flatMapM fun (mc, lp) => do
              let count := 2 * (s.bytes.length - mc.position) + 1
              let st ← repeatStar (evalAt table fold s start mbMode body (0 :: path) (0 :: nodeTag) (2 :: nodeTag) true true false)
                (!duplicated && body.isCapture) count
                (mc.position > cursor.position) (mc.position == cursor.position) mc
              if !duplicated && body.isCapture then
                return st.map (rollbackOpt mc lp)
              else return st
        | some hi =>
          if hi < minimum then pure []
          else do
            let extra := hi - minimum
            let mand ← repeatMandatory
              (fun idx c => evalAt table fold s start mbMode body ((2 * idx) :: path)
                ((2 * idx) :: nodeTag)
                (if idx + 1 == minimum && extra == 0 then exitTag else (2 * idx + 3) :: nodeTag)
                (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) c)
              minimum 0 [(cursor, none)]
            mand.flatMapM fun (mc, lp) =>
              match extra with
              | 0 => pure [mc]
              | rem + 1 =>
                if minimum ≥ 1 && !duplicated && body.isCapture then do
                  let first ← evalAt table fold s start mbMode body (1 :: path) (1 :: nodeTag) (1 :: nodeTag)
                    true true false mc
                  let next := first.map (rollbackOpt mc lp)
                  repeatOptional
                    (fun idx c => evalAt table fold s start mbMode body ((2 * idx + 1) :: path)
                      (1 :: nodeTag) (1 :: nodeTag) true true false c)
                    rem 1 next (next ++ [mc])
                else
                  repeatOptional
                    (fun idx c => evalAt table fold s start mbMode body ((2 * idx + 1) :: path)
                      (1 :: nodeTag) (1 :: nodeTag)
                      (duplicated || minimum > 0 || rem > 0)
                      (dropInner || minimum > 0 || idx > 0)
                      (if minimum > 0 || idx > 0 then false else dropExit) c)
                    (rem + 1) 0 [mc] [mc]
      return choices.map (restoreCapture body minimum maximum.isNone duplicated cursor.position)
termination_by expr _ _ _ _ _ _ _ => sizeOf expr

def evalWith (table : CharacterTable) (fold : Bool) (s : Subject) (mbMode : MbMode)
    (expr : Expr) (cursor : Cursor) : Search (List Cursor) := do
  let choices ← evalAt table fold s cursor.position mbMode expr [] [] [] false false false cursor
  let valid := choices.filter fun c => !c.visited.contains [] && !c.visited.contains [4]
  return valid.filter (fun c => !c.visited.contains [0]) ++
    valid.filter (fun c => c.visited.contains [0])

def eval (table : CharacterTable) (fold : Bool) (s : Subject)
    (expr : Expr) (cursor : Cursor) : Search (List Cursor) :=
  evalWith table fold s .strict expr cursor

def longest : List Cursor → Option Cursor
  | [] => none
  | first :: rest =>
    match longest rest with
    | none => some first
    | some next => some (if first.position ≥ next.position then first else next)

def firstMatch (candidates : Nat → Except Reason (List Cursor)) :
    Nat → Nat → Except Reason (Option Hit)
  | 0, _ => pure none
  | fuel + 1, position => do
    match longest (← candidates position) with
    | some cursor => return some ⟨position, cursor⟩
    | none => firstMatch candidates fuel (position + 1)

def matchBudget : Nat := 20000

def Expr.needsMultibyte : Expr → Bool
  | .word _ | .space _ => true
  | .assertion test => test != .first && test != .last && test != .bufFirst && test != .bufLast
  | .bracket neg atoms => neg || atoms.any (fun
      | .literal n => n ≥ 128
      | .range .. | .named .. => true
      | .undecodable => false)
  | .repeat body _ maximum _ => maximum != some 0 && Expr.needsMultibyte body
  | .capture _ body => Expr.needsMultibyte body
  | .sequence a b | .alternate a b => Expr.needsMultibyte a || Expr.needsMultibyte b
  | _ => false

def languageOn (table : CharacterTable) (fold : Bool) (expr : Expr) (s : Subject)
    (position : Nat) : Except Reason (List Cursor) :=
  if s.multibyte && (s.interior[position]?.getD none).isSome then .ok []
  else (eval table fold s expr ⟨position, [], []⟩).run' matchBudget

def languageAt (table : CharacterTable) (fold : Bool) (expr : Expr) (input : Bytes)
    (position : Nat) : Except Reason (List Cursor) :=
  languageOn table fold expr (subject input (fold || expr.needsMultibyte)) position

def search (table : CharacterTable) (fold : Bool) (expr : Expr) (input : Bytes) :
    Except Reason (Option Hit) :=
  let s := subject input (fold || expr.needsMultibyte)
  firstMatch (languageOn table fold expr s) (input.length + 1) 0

def Expr.usesClasses : Expr → Bool
  | .word _ | .space _ => true
  | .assertion test => test != .first && test != .last && test != .bufFirst && test != .bufLast
  | .bracket _ atoms => atoms.any fun
    | .named _ => true
    | _ => false
  | .capture _ body | .repeat body _ _ _ => Expr.usesClasses body
  | .sequence a b | .alternate a b => Expr.usesClasses a || Expr.usesClasses b
  | _ => false

def hasCharacterInfo (table : CharacterTable) (input : Bytes) : Bool :=
  (tokens input).all fun
    | .multibyte n _ => n > 0x10ffff || (table n).isSome
    | .byte _ => true

def checkCharacterInfo (table : CharacterTable) (fold : Bool) (expr : Expr)
    (pattern input : Bytes) : Except Reason Unit := do
  if fold && !(hasCharacterInfo table pattern) then throw .regex
  if (fold || expr.usesClasses) && !(hasCharacterInfo table input) then throw .regex

def Expr.references : Expr → List Nat
  | .reference id => [id]
  | .capture _ body | .repeat body _ _ _ => Expr.references body
  | .sequence a b | .alternate a b => Expr.references a ++ Expr.references b
  | _ => []

def Expr.fixedUnits : Expr → Option Nat
  | .never | .empty | .assertion _ => some 0
  | .literal _ | .dot | .bracket _ _ | .word _ | .space _ => some 1
  | .capture _ body => Expr.fixedUnits body
  | .reference _ => none
  | .sequence a b => return (← Expr.fixedUnits a) + (← Expr.fixedUnits b)
  | .alternate a b => do
    let left ← Expr.fixedUnits a
    let right ← Expr.fixedUnits b
    if left == right then some left else none
  | .repeat body lo hi _ =>
    if hi == some lo then (Expr.fixedUnits body).map (lo * ·) else none

def Expr.unequalAlternatives : Expr → Bool
  | .alternate a b => (Expr.alternate a b).fixedUnits.isNone ||
      Expr.unequalAlternatives a || Expr.unequalAlternatives b
  | .sequence a b => Expr.unequalAlternatives a || Expr.unequalAlternatives b
  | .capture _ body | .repeat body _ _ _ => Expr.unequalAlternatives body
  | _ => false

def ambiguousInterval (references : List Nat) : Expr → Bool
  | .repeat body _ hi interval =>
    let nested := ambiguousInterval references body
    match body with
    | .capture id inner => nested ||
        (interval && hi.any (· > 1) && references.contains id && inner.unequalAlternatives)
    | _ => nested
  | .capture _ body => ambiguousInterval references body
  | .sequence a b | .alternate a b => ambiguousInterval references a || ambiguousInterval references b
  | _ => false

def deadIntervalRefs (capture : Bool) (references : List Nat) : Expr → List Nat
  | .repeat body minimum maximum true =>
    let nested := deadIntervalRefs capture references body
    match body, maximum with
    | .capture id (.repeat _ lo none _), some hi =>
      if hi > 1 && minimum != 1 && references.contains id && (lo > 0 || capture) then
        id :: nested
      else nested
    | _, _ => nested
  | .repeat body _ _ false | .capture _ body => deadIntervalRefs capture references body
  | .sequence a b | .alternate a b =>
    deadIntervalRefs capture references a ++ deadIntervalRefs capture references b
  | _ => []

def killReferences (dead : List Nat) : Expr → Expr
  | .reference id => if dead.contains id then .never else .reference id
  | .capture id body => .capture id (killReferences dead body)
  | .repeat body lo hi interval => .repeat (killReferences dead body) lo hi interval
  | .sequence a b => .sequence (killReferences dead a) (killReferences dead b)
  | .alternate a b => .alternate (killReferences dead a) (killReferences dead b)
  | expr => expr

def intervalReferencesCore (references : List Nat) : Expr → Expr
  | .repeat body minimum maximum true =>
    let walked := intervalReferencesCore references body
    match body, maximum with
    | .capture id inner, some hi =>
      if hi > 1 && references.contains id then
        match inner with
        | .repeat _ _ none _ => .repeat walked minimum maximum true
        | _ =>
          let upper := Expr.repeat walked hi (some hi) true
          if minimum == hi then upper
          else .alternate upper (.repeat walked minimum (some minimum) true)
      else .repeat walked minimum maximum true
    | _, _ => .repeat walked minimum maximum true
  | .repeat body lo hi false => .repeat (intervalReferencesCore references body) lo hi false
  | .capture id body => .capture id (intervalReferencesCore references body)
  | .sequence a b => .sequence (intervalReferencesCore references a) (intervalReferencesCore references b)
  | .alternate a b => .alternate (intervalReferencesCore references a) (intervalReferencesCore references b)
  | expr => expr

def intervalReferences (capture : Bool) (references : List Nat) (expr : Expr) : Expr :=
  let dead := deadIntervalRefs capture references expr
  killReferences dead (intervalReferencesCore references expr)

def Expr.hasAssertion : Expr → Bool
  | .assertion _ => true
  | .capture _ body | .repeat body _ _ _ => Expr.hasAssertion body
  | .sequence a b | .alternate a b => Expr.hasAssertion a || Expr.hasAssertion b
  | _ => false

def Expr.relaxAssertions (dropInner dropExit : Bool) : Expr → Expr
  | .assertion a => if dropExit then .empty else .assertion a
  | .capture id body => .capture id (body.relaxAssertions dropInner dropExit)
  | .repeat body lo hi interval =>
    match hi with
    | none =>
      if lo == 0 then
        .repeat (body.relaxAssertions dropInner dropInner) 0 none interval
      else
        .repeat (body.relaxAssertions dropInner dropExit) lo none interval
    | some _ =>
      .repeat (body.relaxAssertions dropInner dropExit) lo hi interval
  | .alternate a b =>
    .alternate (a.relaxAssertions dropInner dropExit) (b.relaxAssertions dropInner dropExit)
  | .sequence a b =>
    .sequence (a.relaxAssertions dropInner dropInner) (b.relaxAssertions dropInner dropExit)
  | expr => expr

def Expr.forward : Expr → Expr
  | .repeat body lo hi interval =>
    let item := Expr.forward body
    let has := body.hasAssertion
    let itemL := item.relaxAssertions true false
    let itemT := item.relaxAssertions false true
    let itemLT := item.relaxAssertions true true
    match hi with
    | none =>
      if lo == 0 then .repeat item 0 none interval
      else if !has then .repeat item lo none interval
      else if lo == 1 then .sequence item (.repeat itemL 0 none interval)
      else
        let mand := if lo == 2 then .sequence itemT itemL
          else .sequence itemT (.sequence (.repeat itemLT (lo - 2) (some (lo - 2)) interval) itemL)
        .sequence mand (.repeat itemL 0 none interval)
    | some n =>
      let k := n - lo
      if n < lo || n ≤ 1 || !has then
        .repeat item lo (some n) interval
      else
        let mandOpt :=
          if lo == 0 then none
          else if lo == 1 then some item
          else if lo == 2 then some (.sequence itemT itemL)
          else some (.sequence itemT (.sequence (.repeat itemLT (lo - 2) (some (lo - 2)) interval) itemL))
        let optOpt :=
          if k == 0 then none
          else if k == 1 then some (.repeat (if lo == 0 then item else itemL) 0 (some 1) interval)
          else if lo == 0 then
            let pfx := if k == 2 then .alternate itemT .empty
              else .sequence (.alternate itemT .empty) (.repeat itemLT 0 (some (k - 2)) interval)
            some (.alternate (.sequence pfx itemL) .empty)
          else
            some (.alternate (.sequence (.repeat itemLT 0 (some (k - 1)) interval) itemL) .empty)
        match mandOpt, optOpt with
        | some m, some o => .sequence m o
        | some m, none => m
        | none, some o => o
        | none, none => .empty
  | .capture id body => .capture id (Expr.forward body)
  | .sequence a b => .sequence (Expr.forward a) (Expr.forward b)
  | .alternate a b => .alternate (Expr.forward a) (Expr.forward b)
  | expr => expr

def Expr.hasNextAssertion : Expr → Bool
  | .assertion .first | .assertion .bufFirst => false
  | .assertion _ => true
  | .capture _ body | .repeat body _ _ _ => Expr.hasNextAssertion body
  | .sequence a b | .alternate a b => Expr.hasNextAssertion a || Expr.hasNextAssertion b
  | _ => false

def Expr.hasMbAtom : Expr → Bool
  | .dot | .bracket _ _ | .word _ | .space _ => true
  | .capture _ body | .repeat body _ _ _ => Expr.hasMbAtom body
  | .sequence a b | .alternate a b => Expr.hasMbAtom a || Expr.hasMbAtom b
  | _ => false

def Subject.hasMb (s : Subject) : Bool :=
  s.units.any fun
    | some (_, size) => size > 1
    | none => false

def mbAllowed (cursors : List Cursor) (target : Nat) : List (List Nat) :=
  (cursors.filter fun c => c.position == target && !c.visited.contains [1]).flatMap fun c =>
    c.visited.filterMap fun
      | 5 :: tail => some tail
      | _ => none

def captureSearch (table : CharacterTable) (fold : Bool) (expr : Expr) (input : Bytes) :
    Except Reason (Option Hit) := do
  match ← search table fold expr input with
  | none => return none
  | some hit =>
    if hit.cursor.visited.contains [1] then return none
    let s := subject input (fold || expr.needsMultibyte)
    if !expr.hasNextAssertion || !expr.hasMbAtom || !s.hasMb then
      return some hit
    let recorded ← (evalWith table fold s .record expr ⟨hit.start, [], []⟩).run' matchBudget
    let allowed := (mbAllowed recorded hit.cursor.position).eraseDups
    if allowed.isEmpty then return some hit
    let sifted ← (evalWith table fold s (.sift allowed) expr ⟨hit.start, [], []⟩).run' matchBudget
    match (sifted.filter fun c => c.position == hit.cursor.position).head? with
    | some best => return if best.visited.contains [1] then none else some ⟨hit.start, best⟩
    | none => return some hit

def test (table : CharacterTable) (fold : Bool) (pattern input : Bytes) :
    Except Reason Bool := do
  if pattern.length > 512 || input.length > 4096 then throw .regex
  let some expr := compile table fold pattern | return false
  checkCharacterInfo table fold expr pattern input
  let references := expr.references
  if ambiguousInterval references expr then throw .regex
  let expr := (intervalReferences false references expr).forward
  if expr.acceptsEmpty then return true
  return (← search table fold expr input).isSome

def replacement (text : Bytes) (hit : Hit) : Bytes → Bytes
  | 92 :: byte :: tail =>
    let cap := if byte == 48 then some (hit.start, hit.cursor.position)
      else if 49 ≤ byte && byte ≤ 57 then hit.cursor.captures.lookup (byte.toNat - 48)
      else none
    let bytes := match cap with
      | some span => if span.1 == span.2 then [byte] else captureText text span
      | none => [byte]
    bytes ++ replacement text hit tail
  | byte :: tail => byte :: replacement text hit tail
  | [] => []

abbrev Matcher := Bytes → Except Reason (Option Hit)

def substitutionCredit (input : Bytes) (start : Nat) (empty : Bool) : Nat :=
  2 * (input.length + 1 - start) + if empty then 1 else 0

def substituteFrom (find : Matcher) (anchored : Bool) (withText input : Bytes)
    (start : Nat) (empty : Bool) : Except Reason (Bytes × Nat) := do
  if _over : start > input.length then return ([], 0)
  let suffix := input.drop start
  let some hit ← find suffix | return (suffix, 1)
  if _bogus : hit.cursor.position < hit.start then throw .regex
  let last := if empty then start - 1 else start
  let before := (input.drop last).take (start + hit.start - last)
  let stop := start + hit.cursor.position
  let replaced := replacement suffix hit withText
  if anchored then return (before ++ replaced ++ input.drop stop, 1)
  if _stays : hit.cursor.position = 0 then
    if _wasEmpty : empty then
      let (rest, count) ← substituteFrom find anchored withText input start false
      return (before ++ replaced ++ rest, count + 1)
    else
      let (rest, count) ← substituteFrom find anchored withText input (start + 1) true
      return (before ++ rest, count + 1)
  else
    let (rest, count) ← substituteFrom find anchored withText input stop false
    return (before ++ replaced ++ rest, count + 1)
termination_by substitutionCredit input start empty
decreasing_by
  all_goals simp_all [substitutionCredit] <;> first | omega | (split <;> omega)

def substitute (table : CharacterTable) (fold : Bool) (pattern withText input : Bytes) : Result := do
  if input.isEmpty || pattern.isEmpty then return input
  if pattern.length > 512 || input.length > 4096 then throw .regex
  let some expr := compile table fold pattern | return input
  checkCharacterInfo table fold expr pattern input
  let references := expr.references
  if ambiguousInterval references expr then throw .regex
  let expr := intervalReferences true references expr
  (substituteFrom (captureSearch table fold expr) (pattern.head? == some 94)
    withText input 0 false).map Prod.fst

end Tmuxspec.Format.Regex
