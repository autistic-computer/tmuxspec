import Tmuxspec.Layout.Floating
import Tmuxspec.Find.Types
import Tmuxspec.Options.Types
import Tmuxspec.Server.Env
import Tmuxspec.Server.WinlinkTree
import Tmuxspec.Format.Types

namespace Tmuxspec.Server

abbrev Bytes := Tmuxspec.Parse.Bytes

structure Pane where
  id : Nat
  title : Bytes := []
  startCommand : Bytes := []
  startPath : Bytes := []
  tty : Bytes := []
  pid : Nat := 0
  activePoint : Nat := 0
  inputOff : Bool := false
  dead : Bool := false
deriving DecidableEq, Repr, Inhabited

structure Window where
  id : Nat
  name : Bytes
  layout : Tmuxspec.Layout
  focus : Tmuxspec.Focus
  panes : List Pane
  zoom : Option (List (Nat × Tmuxspec.Rect)) := none
  floating : Option Tmuxspec.Floating.Layout := none
  floatCascade : Int × Int := (0, 0)
  tiledZOrder : Option (List Nat) := none
  tiledOrderValid : ∀ order, tiledZOrder = some order → order.Perm (panes.map Pane.id) := by simp
deriving Repr, Inhabited

structure Winlink where
  index : Nat
  window : Nat
deriving DecidableEq, Repr, Inhabited

structure Session where
  id : Nat
  name : Bytes
  links : List Winlink
  current : Nat
  lastWindows : List Nat := []
  group : Option Bytes := none
  attached : Nat := 0
  created : Nat := 0
  activity : Nat := 0
  cwd : Bytes := []
  environment : List (Bytes × Option Bytes × Bool) := []
  groupPosition : Nat := 0
  linkAlerts : List (Nat × Nat) := []
  windowActivity : List (Nat × (Nat × Nat)) := []
  dormantMark : Option (Tmuxspec.Find.LinkRef × Nat × Nat) := none
  lockDeadline : Option Nat := none
  linkGeneration : Nat := 0
  winlinkTree : Option WinlinkTree := none
  linkBirths : List (Nat × (Nat ⊕ Nat)) := []
  nextLinkBirth : Nat := 0
deriving DecidableEq, Repr, Inhabited

structure Client where
  name : Bytes
  tty : Bytes := []
  session : Option Nat := none
  activity : Nat := 0
  control : Bool := true
  tmuxPane : Option Bytes := none
  lastSession : Option Nat := none
  flags : List Bytes := []
  keyTable : Bytes := Parse.bytes "root"
  width : Nat := 80
  height : Nat := 24
  sizeChanged : Bool := false
  windowSizeChanged : Bool := false
  windowSizes : List (Nat × (Nat × Nat)) := []
  paneStates : List (Nat × (Bool × Bool)) := []
  subscriptions : List (Bytes × (Bytes × Bytes)) := []
  pauseAge : Nat := 0
  created : Nat := 0
  termName : Bytes := Parse.bytes "unknown"
  serverOwner : Bool := true
  uid : Nat := 0
  user : Bytes := []
  environment : List (Bytes × Bytes) := []
  focused : Bool := true
  lockRequest : Option Bytes := none
  peerGid : Option Nat := none
  accessExit : Option Bytes := none
  returnCode : Nat := 0
  countedExit : Bool := false
  detachNoticePending : Bool := false
  exitDetach : Bool := false
  exitSession : Bytes := []
deriving DecidableEq, Repr, Inhabited

structure Mark where
  session : Nat
  index : Nat
  pane : Nat
deriving DecidableEq, Repr, Inhabited

structure DisplacedMark where
  session : Nat
  linkSession : Nat
  generation : Nat
  link : Nat ⊕ Nat
  window : Nat
  pane : Nat
deriving DecidableEq, Repr

structure PaneHistory where
  limit : Nat := 2000
  size : Nat := 0
  scrolled : Nat := 0
  collected : Nat := 0
deriving DecidableEq, Repr

structure PromptHistory where
  command : List Bytes := []
  search : List Bytes := []
deriving DecidableEq, Repr

structure State where
  sessions : List Session
  windows : List Window
  clients : List Client
  marked : Option Mark
  nextSession : Nat
  nextWindow : Nat
  nextPane : Nat
  nextActivePoint : Nat
  clock : Nat
  options : Tmuxspec.Options.World
  serverUid : Nat := 0
  accessList : List ((Bool × Nat) × Bool) := [((false, 0), false)]
  floatOverZoom : List Nat := []
  displacedMark : Option DisplacedMark := none
  renamePending : List Nat := []
  renameActive : List (Nat × (Nat × Nat)) := []
  scrollbarStyles : List (Nat × (Nat × Nat)) := []
  keptRects : List (Nat × Tmuxspec.Rect) := []
  paneHistory : List (Nat × PaneHistory) := []
  promptHistory : PromptHistory := {}
deriving Repr, Inhabited

inductive Status where
  | ok
  | error
  | outside (reason : Bytes)
deriving DecidableEq, Repr, Inhabited

inductive InvariantCheck where
  | session
  | groupedSession
  | family
  | json
  | disposition
  | publication
  | bufferStore
deriving DecidableEq, Repr, Inhabited

def InvariantCheck.message : InvariantCheck → Bytes
  | .session => Parse.bytes "server state invariant check"
  | .groupedSession | .disposition => Parse.bytes "command invariant"
  | .family | .publication => Parse.bytes "invariant"
  | .json => Parse.bytes "not yet modelled"
  | .bufferStore => Parse.bytes "invalid buffer store"

structure Step where
  state : State
  status : Status := .ok
  lines : List Bytes := []
  error : Option Bytes := none
  current : Option Tmuxspec.Find.FindState := none
  events : List Bytes := []
deriving Repr, Inhabited

abbrev CheckedStep := Except InvariantCheck Step

structure Invocation where
  client : Option Nat := none
  current : Tmuxspec.Find.FindState := {}
  callerDirectory : Option Bytes := none
  callerHome : Option Bytes := none
  formatLocals : List (Bytes × Bytes) := []
  savedTarget : Option (Tmuxspec.Find.FindState × Nat × Nat × (Nat ⊕ Nat)) := none
  callerEnvironment : Option (List (Bytes × Bytes)) := none
deriving DecidableEq, Repr, Inhabited

structure ListFormat where
  scratch : Option Format.LoopKind
  rows : List Find.FindState
  filter : Option Bytes
  template : Bytes
  line : Nat → Nat

structure Given where
  find : Tmuxspec.Find.Given
  convert : Tmuxspec.Options.Convert
  catalog : Tmuxspec.Options.Catalog
  expand : State → Invocation → Tmuxspec.Find.FindState → Bytes → Option Bytes
  listFormat : Option (State → Invocation → ListFormat → Except String (List Bytes)) := none
  defaultCommand : Bytes
  paneTty : Nat → Bytes
  panePid : Nat → Nat
  deferWindowSizes : Bool := false
  latestWindowClient : Nat → Option Bytes := fun _ => none
  aclUserByName : Bytes → Option (Nat × Bytes) := fun _ => none
  aclGroupByName : Bytes → Option (Nat × Bytes) := fun _ => none
  aclUserById : Nat → Option Bytes := fun _ => none
  aclGroupById : Nat → Option Bytes := fun _ => none
  width : UInt32 → Option Nat := fun _ => none
  spawnEnvironment : Option (Env.Store × Env.PaneEnvArgs) := none
  directoryExists : Bytes → Bool := fun _ => true
  utcTimestamps : Bool := false
  guardGroupRenumber : Bool := false
  recordStyles : State → State := id
  direction : Option (Tmuxspec.Find.Window → Nat → Tmuxspec.Find.Direction → Option Nat) := none
  expandError : State → Invocation → Tmuxspec.Find.FindState → Bytes → Option Format.Reason :=
    fun _ _ _ _ => none

def Given.paneDirection (g : Given) : Tmuxspec.Find.Window → Nat → Tmuxspec.Find.Direction → Option Nat :=
  g.direction.getD g.find.neighbor

def formatFailure (fallback : String) : Format.Reason → String
  | .unspecifiedTimeRender => Format.Reason.unspecifiedTimeRender.message
  | _ => fallback

def Given.formatFailure (g : Given) (st : State) (inv : Invocation)
    (target : Tmuxspec.Find.FindState) (input : Bytes) (fallback : String) : String :=
  (g.expandError st inv target input).elim fallback (Server.formatFailure fallback)

end Tmuxspec.Server
