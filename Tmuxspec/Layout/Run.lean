import Tmuxspec.Layout.Ops
import Tmuxspec.Layout.Full
import Tmuxspec.Layout.Geometry
import Tmuxspec.Layout.Swap
import Tmuxspec.Layout.Preset
import Tmuxspec.Layout.Select

namespace Tmuxspec

open Cell

def resizeWindowBorder (border : Option Bool) (extra sx sy : Nat) (c : Cell) : Cell :=
  match border with
  | none => resizeWindow extra sx sy c
  | some top =>
    (resizeWindow extra sx (max 1 (sy - 1)) (c.mapBorderHeight top (· - 1))).mapBorderHeight top (· + 1)

structure Layout where
  root : Cell
  next : Nat
  manual : Option (Nat × Nat)
  paneOrder : Option (List Nat) := none
  lastPreset : Option Preset := none
  presetOptions : Preset.Options := {}
deriving Repr, Inhabited

inductive Cmd where
  | split (target : Nat) (t : Dir) (before : Bool) (size : Option Size)
  | splitFull (t : Dir) (before : Bool) (size : Option Size)
  | resize (target : Nat) (t : Dir) (change : Int)
  | resizeTo (target : Nat) (t : Dir) (size : Size)
  | kill (target : Nat)
  | window (sx sy : Nat)
  | swap (source target : Nat)
  | rotate (dir : RotateDir)
  | preset (preset : Preset)
  | spread (target : Nat)
  | selectLayout (input : String)
deriving Repr, Inhabited

namespace Layout

def init (sx sy : Nat) : Layout := { root := pane 0 sx sy, next := 1, manual := none }

def refit (l : Layout) (extra : Nat := 0) : Layout :=
  match l.manual with
  | some (sx, sy) => { l with root := resizeWindow extra sx sy l.root }
  | none => l

def refitBorder (border : Option Bool) (extra : Nat) (l : Layout) : Layout :=
  match l.manual with
  | some (sx, sy) => { l with root := resizeWindowBorder border extra sx sy l.root }
  | none => l

inductive Outcome where
  | done (l : Layout)
  | noop
  | undefined

def ofOption : Option Layout → Outcome
  | some l => .done l
  | none => .noop

def paneIds (l : Layout) : List Nat :=
  l.paneOrder.getD ((l.root.panes 0 0).map (·.1))

def insertPane (target new : Nat) (before : Bool) : List Nat → List Nat
  | [] => [new]
  | id :: ids =>
    if id = target then (if before then [new, id] else [id, new]) ++ ids
    else id :: insertPane target new before ids

def windowMinimum : Nat := 1

def windowMaximum : Nat := 10000

abbrev WindowSizeInBounds (sx sy : Nat) : Prop :=
  windowMinimum ≤ sx ∧ sx ≤ windowMaximum ∧ windowMinimum ≤ sy ∧ sy ≤ windowMaximum

def resizeToError (l : Layout) (t : Dir) (size : Size) : Option String :=
  if size.resizeTooLarge (l.root.sz t) then
    some (match t with | .lr => "width too large" | .tb => "height too large")
  else none

def exec (l : Layout) (cmd : Cmd) (extra : Nat := 0) : Outcome :=
  match cmd with
  | .split target t before size =>
    ofOption ((split l.next target t before size l.root).map fun r =>
      { l with
        root := r
        next := l.next + 1
        paneOrder := some (insertPane target l.next before l.paneIds) })
  | .splitFull t before size =>
    match splitFull extra l.next t before size l.root with
    | .done r => .done { l with
        root := r
        next := l.next + 1
        paneOrder := some (if before then l.next :: l.paneIds else l.paneIds ++ [l.next]) }
    | .noSpace => .noop
    | .undefined => .undefined
  | .resize target t change =>
    match resize extra target t (.rel change) l.root with
    | .done r => .done { l with root := r }
    | _ => .noop
  | .resizeTo target t size =>
    match resize extra target t (.abs (size.resolve (l.root.sz t))) l.root with
    | .done r => .done { l with root := r }
    | _ => .noop
  | .kill target =>
    ofOption ((kill target l.root).map fun r =>
      { l with root := r, paneOrder := some (l.paneIds.filter (· != target)) })
  | .window sx sy =>
    if WindowSizeInBounds sx sy then .done { l with manual := some (sx, sy) }
    else .noop
  | .swap source target =>
    if l.paneIds.contains source && l.paneIds.contains target then
      .done { l with
        root := l.root.swapPanes source target
        paneOrder := l.paneOrder.map (·.map (swapId source target)) }
    else .noop
  | .rotate dir =>
    .done { l with
      root := l.root.mapPaneIds (rotateId dir l.paneIds)
      paneOrder := l.paneOrder.map (·.map (rotateId dir l.paneIds)) }
  | .preset preset =>
    match preset.select l.root l.paneIds l.presetOptions with
    | some r => .done { l with root := r, paneOrder := some l.paneIds, lastPreset := some preset }
    | none => .undefined
  | .spread target =>
    match spreadOut target l.root extra with
    | .changed r => .done { l with root := r, paneOrder := some l.paneIds }
    | .undefined => .undefined
    | _ => .noop
  | .selectLayout input =>
    match LayoutV1.select input l.paneIds with
    | .done root => .done { l with root := root }
    | .refused => .noop
    | .undefined => .undefined

def execCommand (l : Layout) (cmd : Cmd) : Outcome :=
  match cmd with
  | .resizeTo _ t size =>
    if (l.resizeToError t size).isSome then .noop else l.exec cmd
  | _ => l.exec cmd

theorem execCommand_done {l l' : Layout} {cmd : Cmd}
    (h : l.execCommand cmd = .done l') : l.exec cmd = .done l' := by
  cases cmd <;> try exact h
  case resizeTo target t size =>
    by_cases tooLarge : (l.resizeToError t size).isSome = true
    · simp [execCommand, tooLarge] at h
    · simpa [execCommand, tooLarge] using h

def step (l : Layout) (c : Cmd) (extra : Nat := 0) : Layout :=
  match l.exec c extra with
  | .done l' => l'.refit extra
  | .noop =>
    match c with
    | .window .. => l
    | _ => l.refit extra
  | .undefined => l.refit extra

def run (l : Layout) (cs : List Cmd) : Layout := cs.foldl step l

end Layout

end Tmuxspec
