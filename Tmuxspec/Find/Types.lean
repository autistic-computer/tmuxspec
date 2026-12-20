import Tmuxspec.Parse.Types

namespace Tmuxspec.Find

abbrev Bytes := Tmuxspec.Parse.Bytes

structure Stamp where
  sec : Int
  usec : Int
deriving DecidableEq, Repr, Inhabited

structure Rect where
  x : Int
  y : Int
  sx : Nat
  sy : Nat
deriving DecidableEq, Repr, Inhabited

inductive Border where
  | off
  | top
  | bottom
deriving DecidableEq, Repr, Inhabited

structure Pane where
  id : Nat
  tty : Bytes
  hasPty : Bool
  activePoint : Nat
  raw : Rect
  full : Rect
  visible : Bool
  floating : Bool
  borderless : Bool
deriving DecidableEq, Repr, Inhabited

structure Window where
  id : Nat
  name : Bytes
  sx : Nat
  sy : Nat
  panes : List Pane
  active : Option Nat
  lastPanes : List Nat
  zIndex : List Nat
  modal : Option Nat
  paneBaseIndex : Nat
  status : Border
deriving DecidableEq, Repr, Inhabited

structure Winlink where
  index : Nat
  window : Nat
deriving DecidableEq, Repr, Inhabited

structure Session where
  id : Nat
  name : Bytes
  activity : Stamp
  attached : Nat
  links : List Winlink
  current : Option Nat
  lastWindows : List Nat
deriving DecidableEq, Repr, Inhabited

structure Client where
  name : Bytes
  tty : Bytes
  session : Option Nat
  activity : Stamp
  tmuxPane : Option Bytes
deriving DecidableEq, Repr, Inhabited

structure LinkRef where
  session : Nat
  index : Nat
deriving DecidableEq, Repr, Inhabited

structure FindState where
  session : Option Nat := none
  link : Option LinkRef := none
  window : Option Nat := none
  pane : Option Nat := none
  index : Int := -1
deriving DecidableEq, Repr, Inhabited

structure Server where
  sessions : List Session
  windows : List Window
  clients : List Client
  marked : FindState
deriving Repr, Inhabited

inductive FindType where
  | pane
  | window
  | session
deriving DecidableEq, Repr, Inhabited

structure Flags where
  preferUnattached : Bool := false
  quiet : Bool := false
  windowIndex : Bool := false
  defaultMarked : Bool := false
  exactSession : Bool := false
  exactWindow : Bool := false
  canFail : Bool := false
deriving DecidableEq, Repr, Inhabited

structure Context where
  client : Option Nat := none
  current : FindState := {}
deriving DecidableEq, Repr, Inhabited

inductive Outcome where
  | found (state : FindState)
  | failed (message : Bytes) (reported : Bool) (state : FindState)
  | fatal
deriving DecidableEq, Repr, Inhabited

inductive Direction where
  | up
  | down
  | left
  | right
deriving DecidableEq, Repr, Inhabited

structure Given where
  fnmatch : Bytes → Bytes → Bool
  position : Window → Bytes → Option Nat
  neighbor : Window → Nat → Direction → Option Nat

end Tmuxspec.Find
