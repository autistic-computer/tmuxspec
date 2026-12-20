import Tmuxspec.Layout.Run

namespace Tmuxspec

structure Focus where
  active : Nat
  last : List Nat
deriving Repr, Inhabited, DecidableEq

namespace Focus

def init (l : Layout) : Focus := ⟨l.paneIds.headD 0, []⟩

def select (f : Focus) (id : Nat) : Focus :=
  if id = f.active then f
  else ⟨id, f.active :: (f.last.erase id).erase f.active⟩

def remove (f : Focus) (before after : List Nat) (id : Nat) : Focus :=
  let last := f.last.erase id
  if id = f.active then
    let predecessor := (before.takeWhile (· != id)).getLast?
    let active := (last.head?.or (predecessor.or after.head?)).getD f.active
    ⟨active, last.erase active⟩
  else { f with last }

def step (f : Focus) (before : Layout) (c : Cmd) (detached : Bool) (after : Layout) : Focus :=
  match c with
  | .split .. | .splitFull .. =>
    if !detached && before.next < after.next then f.select before.next else f
  | .kill id =>
    if before.paneIds.contains id && !after.paneIds.contains id then
      f.remove before.paneIds after.paneIds id
    else f
  | .swap source target =>
    if source == target || !before.paneIds.contains source || !before.paneIds.contains target then f
    else if !detached then f.select target
    else
      let f := if f.active == source then f.select target else f
      if f.active == target then f.select source else f
  | .rotate dir => f.select (Cell.rotateId dir before.paneIds f.active)
  | .resize .. | .resizeTo .. | .window .. | .preset .. | .spread .. | .selectLayout .. => f

inductive Action where
  | command (cmd : Cmd) (detached : Bool)
  | select (id : Nat)

def advance (state : Layout × Focus) : Action → Layout × Focus
  | .command cmd detached =>
    let after := state.1.step cmd
    (after, state.2.step state.1 cmd detached after)
  | .select id =>
    if state.1.paneIds.contains id then (state.1, state.2.select id) else state

def run (sx sy : Nat) (actions : List Action) : Layout × Focus :=
  let l := Layout.init sx sy
  actions.foldl advance (l, init l)

end Focus

end Tmuxspec
