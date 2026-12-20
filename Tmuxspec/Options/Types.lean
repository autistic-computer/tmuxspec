import Tmuxspec.Parse.Types

namespace Tmuxspec.Options

abbrev Bytes := Tmuxspec.Parse.Bytes

inductive OptType where
  | string
  | number
  | key
  | colour
  | flag
  | choice
  | command
deriving DecidableEq, Repr, Inhabited

structure Row where
  name : Bytes
  type : OptType
  server : Bool
  session : Bool
  window : Bool
  pane : Bool
  isArray : Bool
  isHook : Bool
  isStyle : Bool
  isColour : Bool
  minimum : Nat
  maximum : Nat
  choices : List Bytes
  defaultStr : Option Bytes
  defaultNum : Int
  defaultArr : Option (List Bytes)
  separator : Option Bytes
  pattern : Option Bytes
  unit : Option Bytes
deriving DecidableEq, Repr, Inhabited

structure Catalog where
  rows : Array Row
  renames : List (Bytes × Bytes)
deriving Repr, Inhabited

inductive Key where
  | index (n : Nat)
  | text (name : Bytes)
deriving DecidableEq, Repr, Inhabited

inductive Scalar where
  | string (text : Bytes)
  | number (n : Int)
  | command (printed : Bytes)
deriving DecidableEq, Repr, Inhabited

inductive Value where
  | scalar (value : Scalar)
  | array (items : List (Key × Scalar))
deriving DecidableEq, Repr, Inhabited

structure Entry where
  name : Bytes
  value : Value
deriving DecidableEq, Repr, Inhabited

structure Tree where
  entries : List Entry
deriving DecidableEq, Repr, Inhabited

structure PaneTree where
  id : Nat
  window : Nat
  tree : Tree
deriving DecidableEq, Repr, Inhabited

structure World where
  server : Tree
  globalSession : Tree
  globalWindow : Tree
  sessions : List (Nat × Tree)
  windows : List (Nat × Tree)
  panes : List PaneTree
deriving DecidableEq, Repr, Inhabited

inductive Node where
  | server
  | globalSession
  | globalWindow
  | session (id : Nat)
  | window (id : Nat)
  | pane (id : Nat)
deriving DecidableEq, Repr, Inhabited

structure Target where
  session : Option Nat := none
  window : Option Nat := none
  pane : Option Nat := none
deriving DecidableEq, Repr, Inhabited

structure Convert where
  colourFromString : Bytes → Option Int
  colourToString : Int → Bytes
  keyFromString : Bytes → Option Int
  keyToString : Int → Bytes
  styleValid : Bytes → Bool
  fnmatch : Bytes → Bytes → Bool
  shellValid : Bytes → Bool
  expand : Bytes → Bytes
  parseCommand : List Bytes → Bytes → Except Bytes Bytes

structure Startup where
  shell : Bytes
  editor : Option Bytes
deriving DecidableEq, Repr, Inhabited

structure Output where
  world : World
  lines : List Bytes
  error : Option Bytes
deriving DecidableEq, Repr, Inhabited

end Tmuxspec.Options
