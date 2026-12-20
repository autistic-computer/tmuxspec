import Tmuxspec.Parse.Types
import Tmuxspec.Find.FnmatchFold

namespace Tmuxspec.Format

abbrev Bytes := Tmuxspec.Parse.Bytes

inductive Reason where
  | job | regex | strftime | paneSearch | arithmetic | nonAsciiWidth
  | loopReentry | timeOverflow | globLocale | observation | unspecifiedTimeRender
deriving DecidableEq, Repr

def Reason.message : Reason → String
  | .job => "job"
  | .regex => "regex"
  | .strftime => "strftime"
  | .paneSearch => "pane search"
  | .arithmetic => "floating-point arithmetic"
  | .nonAsciiWidth => "non-ASCII display width"
  | .loopReentry => "same-kind loop reentry"
  | .timeOverflow => "time overflow"
  | .globLocale => "locale-dependent glob"
  | .observation => "unmodelled server observation"
  | .unspecifiedTimeRender => "unspecified time render"

inductive Value where
  | missing
  | text (value : Bytes)
  | time (seconds : Int)
  | outside (reason : Reason)
deriving DecidableEq, Repr

abbrev Result := Except Reason Bytes
deriving instance DecidableEq for Except

structure Flags where
  time : Bool := false
  noJobs : Bool := false
  status : Bool := false
  noCycle : Bool := false
deriving DecidableEq, Repr

inductive LookupMode where
  | ordinary | withoutEnvironment
deriving DecidableEq, Repr

abbrev Locals := List (Bytes × Bytes)

inductive Order where
  | natural | index | name | activity | creation | zIndex
deriving DecidableEq, Repr

structure SortCriteria where
  order : Order := .natural
  reversed : Bool := false
deriving DecidableEq, Repr

inductive OptionScope where
  | server | session | window | pane | globalSession | globalWindow
deriving DecidableEq, Repr

inductive EnvironmentScope where
  | session | global | client
deriving DecidableEq, Repr

inductive LoopKind where
  | sessions | windows | panes | clients
  | options (scope : OptionScope)
  | environment (scope : EnvironmentScope)
deriving DecidableEq, Repr

structure LoopItem (σ : Type) where
  scope : σ
  current : Bool := false
  index : Nat := 0
  userOptions : Locals := []
  entries : Locals := []

inductive ObjectKind where
  | session | window | pane
deriving DecidableEq, Repr

inductive ClientQuery where
  | capability | feature | environment
deriving DecidableEq, Repr

inductive Alignment where
  | left | centre | right | absoluteCentre
deriving DecidableEq, Repr, Inhabited

structure TimeZone where
  offset : Int
  abbreviation : Bytes
deriving DecidableEq, Repr

def TimeZone.utc : TimeZone := ⟨0, [85, 84, 67]⟩

structure Given (σ : Type) where
  lookup : σ → LookupMode → Locals → Bytes → Value
  loopRows : σ → LoopKind → SortCriteria → List (LoopItem σ) := fun _ _ _ => []
  hasObject : σ → ObjectKind → Bool := fun _ _ => false
  nameExists : σ → ObjectKind → Bytes → Bool := fun _ _ _ => false
  clientQuery : σ → ClientQuery → Bytes → Bytes := fun _ _ _ => []
  themeColour : σ → Nat → Option Int := fun _ _ => none
  glob : Bool → Bytes → Bytes → Option Bool := fun _ _ _ => none
  now : Int := 0
  originMs : Nat := 0
  wallClock : Bool := true
  loopError : σ → LoopKind → SortCriteria → Option Reason := fun _ _ _ => none
  width : Nat → Option Nat := fun _ => none
  zone : Option TimeZone := none
  utcTimestamps : Bool := false
  characters : Tmuxspec.Find.CharacterTable := fun _ => none
  sortScratchEnabled : Bool := false
  loopRebase : LoopKind → σ → σ → Option σ := fun _ _ _ => none

def depthLimit : Nat := 100

end Tmuxspec.Format
