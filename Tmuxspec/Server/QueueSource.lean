import Tmuxspec.Server.QueueCore
import Tmuxspec.Find.Fnmatch

namespace Tmuxspec.Server.Queue

open Parse (bytes)

def pathParts (path : Bytes) : List Bytes :=
  (path.splitOn 47).filter (!·.isEmpty)

def pathPush (base : List Bytes) (name : Bytes) : List Bytes :=
  if name == bytes "." then base
  else if name == bytes ".." then base.dropLast
  else base ++ [name]

def pathKey (path : Bytes) : List Bytes :=
  (pathParts path).foldl pathPush []

def SourceTree.directory (tree : SourceTree) (path : List Bytes) : Bool :=
  path.isEmpty || tree.directories.any (fun name => path.isPrefixOf (pathKey name)) ||
    tree.files.any (fun (name, _) => name != bytes "-" && path.isPrefixOf (pathKey name).dropLast)

def SourceTree.children (tree : SourceTree) (path : List Bytes) : List Bytes :=
  let paths := tree.directories ++ (tree.files.map Prod.fst).filter (· != bytes "-")
  (paths.filterMap fun name =>
    let key := pathKey name
    if path.isPrefixOf key then key[path.length]? else none).eraseDups

def SourceTree.read (tree : SourceTree) (path : Bytes) : Except Bytes Bytes :=
  if path == bytes "-" then (get tree.files path).getD (.error (bytes "Bad file descriptor"))
  else
    let key := pathKey path
    match tree.files.find? (fun (name, _) => name != bytes "-" && pathKey name == key) with
    | some (_, value) => value
    | none => .error (if tree.directory key then bytes "Is a directory" else bytes "No such file or directory")

def startsDot : Bytes → Bool
  | 46 :: _ | 92 :: 46 :: _ => true
  | _ => false

def hasCharacterClass : Bytes → Bool
  | 92 :: _ :: rest => hasCharacterClass rest
  | 91 :: 58 :: _ => true
  | _ :: rest => hasCharacterClass rest
  | [] => false

def hasPathMagic : Bytes → Bool
  | 92 :: _ :: rest => hasPathMagic rest
  | 42 :: _ | 63 :: _ => true
  | 91 :: rest => rest.contains 93 || hasPathMagic rest
  | _ :: rest => hasPathMagic rest
  | [] => false

def pathPatternParts : List Bytes → Bytes → List (Bytes × Bytes)
  | [], _ => []
  | [] :: rest, separators => pathPatternParts rest (47 :: separators)
  | name :: rest, separators =>
    let slashCount := (name.reverse.takeWhile (· == 92)).length
    let pattern := if !rest.isEmpty && slashCount % 2 == 1 then name.dropLast else name
    (separators, pattern) :: pathPatternParts rest [47]

def matchPathPart (tree : SourceTree) (pattern name : Bytes) : Except Bytes Bool :=
  if name.head? == some 46 && !startsDot pattern then .ok false
  else match tree.classify with
    | some classify => .ok (Find.fnmatchWith classify pattern name)
    | none =>
      if hasCharacterClass pattern && name.any (128 ≤ ·) then
        .error (bytes "source-file glob character class locale unavailable")
      else .ok (Find.fnmatch pattern name)

def globPaths (tree : SourceTree) (trailingSlash directoryOnly : Bool) :
    List (Bytes × Bytes) → List Bytes → Bytes → Except Bytes (List Bytes)
  | [], actual, printed =>
    let directory := tree.directory actual
    if directoryOnly && !directory then .ok []
    else .ok [printed ++ if trailingSlash && directory then [47] else []]
  | (separators, pattern) :: rest, actual, printed => do
    if !tree.directory actual then return []
    let children := tree.children actual
    let candidates := if startsDot pattern then bytes "." :: bytes ".." :: children else children
    let candidates ← candidates.filterM (matchPathPart tree pattern)
    let paths ← candidates.mapM fun name =>
      globPaths tree trailingSlash directoryOnly rest (pathPush actual name) (printed ++ separators ++ name)
    return paths.flatten

def SourceTree.glob (tree : SourceTree) (cwd : Bytes) (path : Bytes) : Except Bytes (List Bytes) := do
  if path.isEmpty then
    if tree.directory (pathKey cwd) then
      return [if cwd.all (· == 47) then [47] else cwd ++ [47]]
    else return []
  let absolute := path.head? == some 47
  let actual := if absolute then [] else pathKey cwd
  let printed := if absolute then [] else cwd
  let parts := pathPatternParts (path.splitOn 47) (if absolute then [] else [47])
  if parts.isEmpty then return [bytes "/"]
  let trailingSlash := path.getLast? == some 47
  let directoryOnly := trailingSlash && (parts.getLast?).any (hasPathMagic ∘ Prod.snd)
  let paths ← globPaths tree trailingSlash directoryOnly parts actual printed
  return paths.mergeSort (fun a b => bytesLE a b)

def sourceMatches (p : Params) (st : State) (client : Option Nat) (path : Bytes) :
    Except Bytes (List Bytes) := do
  if path == bytes "-" then return [path]
  let absolute := path.head? == some 47
  let cwd ← if absolute then .ok [47] else
    match p.cwd st client with
    | some cwd => .ok cwd
    | none => .error (bytes "source-file cwd unavailable")
  if let some tree := p.sourceTree then return ← tree.glob cwd path
  if path.any (fun b => [42, 63, 91, 92].contains b) then
    throw (bytes "source-file directory snapshot unavailable")
  let full := if absolute then path else cwd ++ [47] ++ path
  return if (p.file full).isSome then [full] else []

def readSource (p : Params) (st : State) (client : Option Nat) (path : Bytes) : Option (Except Bytes Bytes) :=
  match p.sourceTree with
  | some tree =>
    if path == bytes "-" then
      (get tree.files path).orElse fun _ => (p.file path).map Except.ok
    else
      let result := tree.read path
      let remote := (clientAt st client).any (fun c => c.session.isNone)
      some (result.mapError (fun cause =>
        if remote && cause == bytes "Is a directory" then bytes "Input/output error" else cause))
  | none => (p.file path).map Except.ok

end Tmuxspec.Server.Queue
