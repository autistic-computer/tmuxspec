import Tmuxspec.Format.Modifiers

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

def optionScope (flags : Bytes) : Option OptionScope :=
  let global := flags.contains 103
  if flags.contains 118 then some .server
  else if flags.contains 119 then some (if global then .globalWindow else .window)
  else if flags.isEmpty || flags.contains 115 then some (if global then .globalSession else .session)
  else if flags.contains 112 then if global then none else some .pane
  else if global then some .globalSession else none

def environmentScope : Bytes → Option EnvironmentScope
  | [] | [115] => some .session
  | [103] => some .global
  | [99] => some .client
  | _ => none

def LoopKind.activeTemplate : LoopKind → Bool
  | .sessions | .windows | .panes => true
  | .clients | .options _ | .environment _ => false

def LoopKind.sortScratch : LoopKind → Bool
  | .sessions | .windows | .panes | .clients => true
  | .options _ | .environment _ => false

def neighbour (leading : Bytes) (row : Option (LoopItem σ)) : Locals :=
  match row with
  | none => []
  | some row =>
    [(leading ++ bytes "_window_index", decimal (Int.ofNat row.index)),
     (leading ++ bytes "_window_active", boolean row.current)] ++
    row.userOptions.map (fun (name, value) => (leading ++ [95] ++ name, value))

def rowLocals (kind : LoopKind) (rows : Array (LoopItem σ)) (index : Nat) : Locals :=
  let base := [(bytes "loop_index", decimal (Int.ofNat index)),
    (bytes "loop_last_flag", boolean (index + 1 == rows.size))]
  if kind != .windows then base
  else
    let previous := if index == 0 then none else rows[index - 1]?
    let next := rows[index + 1]?
    base ++ [(bytes "window_after_active", boolean (previous.any (·.current))),
      (bytes "window_before_active", boolean (next.any (·.current)))] ++
      neighbour (bytes "prev") previous ++ neighbour (bytes "next") next

abbrev Evaluate (σ : Type) := σ → Locals → Flags → List LoopKind → Bytes → Result

def expandLoop (sources : Given σ) (eval : Evaluate σ) (scope : σ) (flags : Flags)
    (ancestors : List LoopKind) (set : Settings) (kind : LoopKind) (body : Bytes) :
    Except Reason (Option Bytes) := do
  if (kind == .windows && !sources.hasObject scope .session) ||
      (kind == .panes && !sources.hasObject scope .window) then return none
  if (kind == .options .session || kind == .environment .session) &&
      !sources.hasObject scope .session then return some []
  if kind == .options .window && !sources.hasObject scope .window then return some []
  if kind == .options .pane && !sources.hasObject scope .pane then return some []
  if kind.sortScratch && ancestors.contains kind then throw .loopReentry
  if let some reason := sources.loopError scope kind set.sort then throw reason
  let templates := if kind.activeTemplate then choose body else none
  let (normal, active) := templates.getD (body, body)
  let rows := (sources.loopRows scope kind set.sort).toArray
  let values ← rows.toList.zipIdx.mapM fun (row, index) =>
    eval row.scope (rowLocals kind rows index ++ row.entries) flags (kind :: ancestors)
      (if row.current then active else normal)
  return some values.flatten

end Tmuxspec.Format
