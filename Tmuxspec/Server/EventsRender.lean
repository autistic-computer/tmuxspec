import Tmuxspec.Server.SessionsCore
import Tmuxspec.Server.FormatsVariables
import Tmuxspec.Layout.Json
import Tmuxspec.Options.Model

namespace Tmuxspec.Server.Events

open Parse (bytes)

inductive Event where
  | paneCreated (target : Find.FindState) (command cwd : Bytes) (empty respawn : Bool)
  | paneResized (window pane : Nat) (oldSize newSize : Nat × Nat)
  | paneMoved (pane oldWindow newWindow : Nat) (oldIndex newIndex : Option Nat)
  | paneTitleChanged (window pane : Nat) (title : Bytes)
  | markedPaneChanged (window pane : Nat) (oldPane newPane : Option Nat)
  | windowCreated (window : Nat)
  | windowClosed (window : Nat)
  | windowLinked (session : Nat) (link : Winlink)
  | windowUnlinked (session : Nat) (link : Winlink)
  | windowRenamed (window : Nat) (oldName newName : Bytes)
  | windowPaneChanged (window pane : Nat) (oldPane : Option Nat)
  | windowLayoutChanged (window : Nat) (hasRoot : Bool := true) (unassigned : Option Nat := none)
  | windowResized (window : Nat) (oldSize newSize : Nat × Nat)
  | windowZoomed (window : Nat)
  | windowUnzoomed (window : Nat)
  | sessionCreated (session : Nat)
  | sessionClosed (session : Nat)
  | sessionAddedToGroup (session : Nat) (group : Bytes) (size : Nat)
  | sessionRemovedFromGroup (session : Nat) (group : Bytes) (size : Nat)
  | sessionRenamed (session : Nat) (oldName newName : Bytes)
  | sessionWindowChanged (session : Nat) (link : Winlink) (oldLink : Option Winlink)
  | clientSessionChanged (client : Nat) (session : Nat) (oldSession : Option Nat)
  | clientDetached (name : Bytes)
  | pasteBufferChanged (name : Bytes)
  | pasteBufferDeleted (name : Bytes)
  | paneModeChanged (pane : Bytes)
  | afterCommand (name : Bytes) (command : Parse.Cmd) (target : Find.FindState)
  | commandError (command : Parse.Cmd) (target : Find.FindState)

abbrev Occurrence := State × Event

def encodeWithId (tag : String) (id : Nat) : Bytes :=
  bytes (tag ++ " @" ++ toString id)

def paneId (id : Nat) : Bytes := bytes ("%" ++ toString id)

def sessionId (id : Nat) : Bytes := bytes ("$" ++ toString id)

def field (line value : Bytes) : Bytes := line ++ [32] ++ value

def recipient (st : State) (client : Nat) : Option Client :=
  st.clients[client]?.filter (·.control)

def firstLink (s : Session) (window : Nat) : Option Winlink :=
  (s.links.filter (·.window == window)).foldl (fun best link =>
    if best.any (fun old => old.index ≤ link.index) then best else some link) none

def rawFlags (st : State) (s : Session) (link : Winlink) : Bytes :=
  Formats.alertLetters (Formats.linkAlertMask s link) false ++
  (if s.current == link.index then bytes "*" else []) ++
  (if s.lastWindows.head? == some link.index then bytes "-" else []) ++
  (if (findMark st).any (fun mark =>
    mark.session == some s.id && mark.link.any (·.index == link.index))
   then bytes "M" else []) ++
  (if (windowById st link.window).any (fun w => w.floating.any (·.modal.isSome)) then bytes "O" else []) ++
  (if (windowById st link.window).any (·.zoom.isSome) then bytes "Z" else [])

mutual
def layoutBody (unassigned : Nat) (x y : Nat) : Cell → List Char
  | .pane pane sx sy =>
    if pane == unassigned then Cell.layoutHeader sx sy x y
    else (Cell.pane pane sx sy).dumpChars x y
  | .node dir sx sy children =>
    Cell.layoutHeader sx sy x y ++
      (match dir with | .lr => '{' | .tb => '[') ::
      layoutChildren unassigned dir x y children ++ [match dir with | .lr => '}' | .tb => ']']
def layoutChildren (unassigned : Nat) (dir : Dir) (x y : Nat) : List Cell → List Char
  | [] => []
  | child :: rest =>
    layoutBody unassigned x y child ++
      (if rest.isEmpty then [] else ',' :: layoutChildren unassigned dir
        (stepX dir x child) (stepY dir y child) rest)
end

def layoutText (st : State) (w : Window) (json : Bool) (unassigned : Option Nat := none) : Bytes :=
  if json then
    if unassigned.isSome then [] else
    let base := Options.get ⟨#[], []⟩ st.options (.window w.id) (bytes "pane-base-index")
    let index := match base.map (·.2.value) with
      | some (.scalar (.number n)) => n.toNat
      | _ => 0
    (layoutV2Bytes w.layout w.focus index).getD []
  else match unassigned with
    | none => layoutV1Bytes w.layout.root
    | some pane => charsBytes (LayoutV1.frame (layoutBody pane 0 0 w.layout.root))

def floatingLayoutText (st : State) (w : Window) (layout : Floating.Layout)
    (json visible : Bool) : Bytes :=
  let context : Formats.Context := {
    catalog := Options.catalog, convert := Options.convert {}, environment := {}, newLayouts := fun _ => json }
  let scope : Formats.Scope := { creator := some { name := [] } }
  match Formats.renderFloatingWindow context st scope w layout visible with
  | .text line => line
  | _ => []

def layoutLine (st : State) (s : Session) (link : Winlink) (w : Window)
    (json : Bool) (unassigned : Option Nat) : Bytes :=
  let (value, visible) := match w.floating with
    | none =>
      let value := layoutText st w json unassigned
      (value, if w.zoom.isNone then value
        else layoutText st { w with layout := { w.layout with
          root := Formats.visibleRoot w, paneOrder := some (w.panes.map Pane.id) } } json)
    | some layout =>
      match unassigned with
      | none => (floatingLayoutText st w layout json false, floatingLayoutText st w layout json true)
      | some pane =>
        let value := if json then [] else layout.root.tiles.elim (bytes "0000,") fun root =>
          charsBytes (LayoutV1.frame (layoutBody pane 0 0 root))
        (value, value)
  field (field (field (encodeWithId "%layout-change" w.id) value) visible) (rawFlags st s link)

def windowPrefix (tag : String) (s : Session) (window : Nat) : Bytes :=
  encodeWithId ((if (firstLink s window).isSome then "%window-" else "%unlinked-window-") ++ tag)
    window

def renderEligible (st : State) (client : Nat) (c : Client) (json : Bool) : Event → Option Bytes
  | .windowLayoutChanged window root unassigned => do
    if !root then none else
    let s ← c.session >>= sessionById st
    let link ← firstLink s window
    let w ← windowById st window
    return layoutLine st s link w json unassigned
  | .windowPaneChanged window _ _ => do
    let w ← windowById st window
    let pane ← paneIn w w.focus.active
    return field (encodeWithId "%window-pane-changed" window) (paneId pane.id)
  | .windowLinked _ link => do
    let s ← c.session >>= sessionById st
    return windowPrefix "add" s link.window
  | .windowUnlinked _ link => do
    let s ← c.session >>= sessionById st
    return windowPrefix "close" s link.window
  | .windowRenamed window _ _ => do
    let s ← c.session >>= sessionById st
    let w ← windowById st window
    return field (windowPrefix "renamed" s window) w.name
  | .clientSessionChanged subject _ _ => do
    let _ ← c.session
    let subjectClient ← st.clients[subject]?
    let session ← subjectClient.session >>= sessionById st
    let tag := if client == subject then bytes "%session-changed"
      else field (bytes "%client-session-changed") subjectClient.name
    return field (field tag (sessionId session.id)) session.name
  | .clientDetached name => some (field (bytes "%client-detached") name)
  | .sessionRenamed session _ _ => do
    let s ← sessionById st session
    return field (field (bytes "%session-renamed") (sessionId session)) s.name
  | .sessionCreated _ | .sessionClosed _ => some (bytes "%sessions-changed")
  | .sessionWindowChanged session _ _ => do
    let s ← sessionById st session
    let link ← linkAt s s.current
    return field (field (bytes "%session-window-changed") (sessionId session))
      (bytes ("@" ++ toString link.window))
  | .pasteBufferChanged name => some (field (bytes "%paste-buffer-changed") name)
  | .pasteBufferDeleted name => some (field (bytes "%paste-buffer-deleted") name)
  | .paneModeChanged pane => some (field (bytes "%pane-mode-changed") pane)
  | _ => none

def renderWith (st : State) (client : Nat) (json : Bool) (event : Event) : Option Bytes :=
  (recipient st client).bind fun c => renderEligible st client c json event

def render (st : State) (client : Nat) (event : Event) : Option Bytes :=
  renderWith st client false event

end Tmuxspec.Server.Events
