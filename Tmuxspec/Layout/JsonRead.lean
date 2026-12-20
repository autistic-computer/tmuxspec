import Tmuxspec.Layout.JsonLex
import Tmuxspec.Layout.Json

namespace Tmuxspec.LayoutV2

open LayoutJson

structure Geometry where
  x : Int
  y : Int
  w : Nat
  h : Nat
deriving Repr, DecidableEq

structure Leaf where
  index : Nat
  active : Option Bool := none
  last : Option Nat := none
  zindex : Option Nat := none
deriving Repr, DecidableEq

inductive ParsedCell where
  | pane (rect : Geometry) (data : Leaf)
  | node (dir : Dir) (rect : Geometry) (children : List ParsedCell)
deriving Repr

mutual
def ParsedCell.leaves : ParsedCell → List Leaf
  | .pane _ leaf => [leaf]
  | .node _ _ cs => leavesList cs
def ParsedCell.leavesList : List ParsedCell → List Leaf
  | [] => []
  | c :: cs => c.leaves ++ leavesList cs
end

mutual
def ParsedCell.toCell : ParsedCell → Cell
  | .pane r p => .pane p.index r.w r.h
  | .node d r cs => .node d r.w r.h (toCells cs)
def ParsedCell.toCells : List ParsedCell → List Cell
  | [] => []
  | c :: cs => c.toCell :: toCells cs
end

abbrev Fields := List (Bytes × Value)

def field (fields : Fields) (key : String) : Option Value :=
  ((fields.find? (fun pair => pair.1 == bytes key)).map (·.2))

def typed (fields : Fields) (key kind : String) (get : Value → Option α) : Except Error α :=
  match field fields key with
  | none => .error (.text s!"key \"{key}\" not found")
  | some value =>
    match get value with
    | some parsed => .ok parsed
    | none => .error (.text s!"key \"{key}\" expected {kind}")

def number (fields : Fields) (key : String) : Except Error Int :=
  typed fields key "a number" fun | .num n => some n | _ => none

def intField (fields : Fields) (key name : String) (lo hi : Int) : Except Error Int := do
  let n ← number fields key
  if lo ≤ n && n ≤ hi then return n
  else .error (.text s!"invalid {name} {n}")

def geometry (fields : Fields) : Except Error Geometry := do
  let w ← intField fields "w" "width" 1 10000
  let h ← intField fields "h" "height" 1 10000
  let x ← intField fields "x" "x-offset" (-10000) 10000
  let y ← intField fields "y" "y-offset" (-10000) 10000
  return ⟨x, y, w.toNat, h.toNat⟩

def optionalNat (fields : Fields) (key name : String) (hi : Int) : Except Error (Option Nat) :=
  if (field fields key).isSome then
    (intField fields key name 0 hi).map (some ∘ Int.toNat)
  else .ok none

def readLeaf (fields : Fields) : Except Error Leaf := do
  if (field fields "c").isSome then
    .error (.text "panes cannot have children")
  else
    let index ← intField fields "i" "index" 0 2147483647
    let active ←
      if (field fields "a").isSome then
        (typed fields "a" "a boolean" fun | .bool b => some b | _ => none).map some
      else .ok none
    let last ← if active.isSome then .ok none else optionalNat fields "l" "last" 2147483647
    let zindex ← optionalNat fields "z" "floating zindex" 2147483646
    return ⟨index.toNat, active, last, zindex⟩

def cellKind (fields : Fields) : Except Error (Option Dir) := do
  let kind ← typed fields "t" "a string" fun | .str s => some s | _ => none
  if kind == bytes "p" then return none
  else if kind == bytes "h" then return some .lr
  else if kind == bytes "v" then return some .tb
  else .error ⟨bytes "unknown cell type \"" ++ kind ++ bytes "\""⟩

def readCell : Nat → Value → Except Error ParsedCell
  | depth + 1, .object fields => do
    let kind ← cellKind fields
    let rect ← geometry fields
    match kind with
    | none => return .pane rect (← readLeaf fields)
    | some dir =>
      let children ← typed fields "c" "an array" fun | .array cs => some cs | _ => none
      if children.length < 2 then .error (.text "nodes must have more than one child") else
        return .node dir rect (← children.mapM (readCell depth))
  | 0, _ => .error (.text "parse depth exceeded")
  | _, _ => .error (.text "invalid layout json")
termination_by structural depth => depth

def mergeRanks (le : α → α → Bool) : Nat → List α → List α → List α
  | _, [], right => right
  | _, left, [] => left
  | 0, left, right => left ++ right
  | fuel + 1, a :: left, b :: right =>
    if le a b then a :: mergeRanks le fuel left (b :: right)
    else b :: mergeRanks le fuel (a :: left) right

def mergeRankRuns (le : α → α → Bool) : List (List α) → List (List α)
  | left :: right :: rest =>
    mergeRanks le (left.length + right.length) left right :: mergeRankRuns le rest
  | rest => rest

def sortRankRuns (le : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [run] => run
  | 0, runs => runs.flatten
  | fuel + 1, runs => sortRankRuns le fuel (mergeRankRuns le runs)

def sortRanks (le : α → α → Bool) (entries : List α) : List α :=
  sortRankRuns le entries.length (entries.map (· :: []))

def distinctRanks (ranks : List Nat) : Bool :=
  let sorted := sortRanks (· ≤ ·) ranks
  (sorted.zip (sorted.drop 1)).all fun (a, b) => a != b

def validateLeaves (root : ParsedCell) : Except Error ParsedCell :=
  let leaves := root.leaves
  if 1 < (leaves.filter (·.active == some true)).length then
    .error (.text "more than one active pane")
  else if leaves.isEmpty then .error (.text "no panes")
  else if !distinctRanks (leaves.map (·.index)) then .error (.text "duplicate pane index")
  else if !distinctRanks (leaves.filterMap (·.zindex)) then .error (.text "duplicate pane z-index")
  else if !distinctRanks (leaves.filterMap (·.last)) then .error (.text "duplicate last pane index")
  else .ok root

def interpret : Value → Except Error ParsedCell
  | .object fields => do
    let version ← number fields "V"
    let layout ← typed fields "L" "an object" fun | .object fs => some (.object fs) | _ => none
    let root ← readCell 199 layout
    if version != 2 then .error (.text "version mismatch") else validateLeaves root
  | _ => .error (.text "invalid layout json")

def read (input : Bytes) : Except Error ParsedCell :=
  readValue (input.dropWhile cSpace) >>= interpret

end Tmuxspec.LayoutV2
