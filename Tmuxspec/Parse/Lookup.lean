import Tmuxspec.Parse.Types

namespace Tmuxspec.Parse

namespace Lookup

inductive Match where
  | none
  | abbrevMatch (index : Nat)
  | exact (index : Nat)
  | alias (index : Nat)
  | ambiguous

def scan (name : Bytes) : List (Entry × Nat) → Match
  | [] => .none
  | (entry, index) :: rest =>
    if entry.alias = some name then .alias index
    else if entry.name = name then .exact index
    else if name <+: entry.name then
      match scan name rest with
      | .none => .abbrevMatch index
      | .alias other => .alias other
      | .abbrevMatch _ | .exact _ | .ambiguous => .ambiguous
    else scan name rest

def ambiguousNames (table : Array Entry) (name : Bytes) : Bytes :=
  let names := table.toList.filter (fun entry => decide (name <+: entry.name))
  let buffer := ((names.map (fun entry => entry.name ++ bytes ", ")).flatten).take 8191
  buffer.take (buffer.length - 2)

end Lookup

def lookup (table : Array Entry) (name : Bytes) : Except Bytes Nat :=
  match Lookup.scan name table.toList.zipIdx with
  | .none => .error (bytes "unknown command: " ++ name)
  | .ambiguous =>
    .error (bytes "ambiguous command: " ++ name ++ bytes ", could be: " ++
      Lookup.ambiguousNames table name)
  | .abbrevMatch index | .exact index | .alias index => .ok index

end Tmuxspec.Parse
