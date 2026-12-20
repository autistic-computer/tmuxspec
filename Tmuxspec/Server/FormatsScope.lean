import Tmuxspec.Server.Base
import Tmuxspec.Server.Env
import Tmuxspec.Format.Expand
import Tmuxspec.Layout.Json
import Tmuxspec.Layout.Str

namespace Tmuxspec.Server.Formats

open Tmuxspec.Parse (bytes)

structure Context where
  catalog : Options.Catalog
  convert : Options.Convert
  environment : Env.Store
  newLayouts : Client → Bool := fun _ => false
  utcTimestamps : Bool := false
  width : Format.Widths := fun _ => none
  defaultBuffer : List (Bytes × Format.Value) := []

inductive ScopeKind where
  | unspecified | session | window | pane
deriving DecidableEq, Repr, Inhabited

structure Scope where
  client : Option Client := none
  creator : Option Client := none
  session : Option Session := none
  link : Option (Session × Winlink) := none
  window : Option Window := none
  pane : Option (Window × Pane) := none
  kind : ScopeKind := .unspecified
  names : Format.Locals := []
  buffer : List (Bytes × Format.Value) := []
deriving Repr, Inhabited

def defaults (st : State) (creator client : Option Client) (session : Option Session)
    (link : Option (Session × Winlink)) (pane : Option (Window × Pane))
    (names : Format.Locals) : Scope :=
  let kind := if pane.isSome then ScopeKind.pane else if link.isSome then .window
    else if session.isSome then .session else .unspecified
  let session := session.orElse fun _ => client.bind (fun c => c.session.bind (sessionById st))
  let link := link.orElse fun _ => session.bind (fun s => (linkAt s s.current).map (s, ·))
  let linkedWindow := link.bind (fun (_, l) => windowById st l.window)
  let pane := pane.orElse fun _ => linkedWindow.bind (fun w => (paneIn w w.focus.active).map (w, ·))
  { creator, client, session, link, window := linkedWindow.orElse (fun _ => pane.map Prod.fst)
    pane, kind, names }

def resolveLink (st : State) (ref : Find.LinkRef) : Option (Session × Winlink) := do
  let session ← sessionById st ref.session
  let link ← linkAt session ref.index
  return (session, link)

def bestFormatClient (st : State) (s : Session) : Option Client :=
  st.clients.foldl (fun best candidate =>
    if candidate.session.isSome && (s.attached == 0 || candidate.session == some s.id) &&
        best.all (fun previous => previous.activity < candidate.activity)
    then some candidate else best) none

def formatClient (st : State) (creator : Option Client) (session : Option Session)
    (pane : Option (Window × Pane)) : Option Client :=
  if pane.isSome then
    session.bind fun s => (creator.filter (·.session == some s.id)).orElse fun _ =>
      bestFormatClient st s
  else
    creator.orElse fun _ => session.map fun _ => { name := [], control := false }

def scopeOf (st : State) (invocation : Invocation) (target : Find.FindState) : Scope :=
  let creator := invocation.client.bind (fun i => st.clients[i]?)
  let session := target.session.bind (sessionById st)
  let pane := target.pane.bind (paneById st)
  defaults st creator (formatClient st creator session pane) session
    (target.link.bind (resolveLink st)) pane []

def Scope.hasObject (scope : Scope) : Format.ObjectKind → Bool
  | .session => scope.session.isSome
  | .window => scope.window.isSome
  | .pane => scope.pane.isSome

def nameExists (st : State) (scope : Scope) (kind : Format.ObjectKind) (name : Bytes) : Bool :=
  match kind with
  | .session => st.sessions.any (fun s => Format.cString s.name == name)
  | .window => scope.session.any fun s =>
    s.links.any (fun link => (windowById st link.window).any (fun w => Format.cString w.name == name))
  | .pane => false

def optionNodes (scope : Scope) : List Options.Node :=
  [.server] ++ (scope.pane.map (fun (_, p) => Options.Node.pane p.id)).toList ++
  (scope.window.map (fun w => Options.Node.window w.id)).toList ++ [.globalWindow] ++
  (scope.session.map (fun s => Options.Node.session s.id)).toList ++ [.globalSession]

def optionValue (ctx : Context) (st : State) (scope : Scope) (name : Bytes) : Option Bytes := do
  let parsed ← Options.options_parse name
  let (_, entry) ← (optionNodes scope).findSome? (fun node => Options.options_get ctx.catalog st.options node parsed.1)
  return Options.options_to_string ctx.convert ctx.catalog entry parsed.2 true

def optionNumber (ctx : Context) (st : State) (node : Options.Node) (name : String) : Int :=
  (Options.options_get_number ctx.catalog st.options node (bytes name)).toOption.getD 0

def natText (n : Nat) : Bytes := (Nat.toDigits 10 n).map (fun c => UInt8.ofNat c.toNat)

def objectId (sigil : UInt8) (n : Nat) : Bytes := sigil :: natText n

def text (value : Option Bytes) : Format.Value := value.map Format.Value.text |>.getD .missing

def timestamp (time : Option Nat) : Format.Value :=
  (time.map (fun time => Format.Value.time (Int.ofNat time))).getD .missing

def bool (flag : Bool) : Format.Value := .text (Format.boolean flag)

def number (value : Nat) : Format.Value := .text (natText value)

def fromObject (object : Option α) (render : α → Format.Value) : Format.Value :=
  (object.map render).getD .missing

def paneBaseIndex (ctx : Context) (st : State) (window : Window) : Nat :=
  (optionNumber ctx st (.window window.id) "pane-base-index").toNat

def panePosition (ctx : Context) (st : State) (window : Window) (pane : Pane) : Option Nat :=
  ((window.panes.map Pane.id).idxOf? pane.id).map (paneBaseIndex ctx st window + ·)

def validMark (st : State) : Option Mark := do
  let target ← findMark st
  let link ← target.link
  let pane ← target.pane
  return ⟨link.session, link.index, pane⟩

def markedLink (st : State) (session : Session) (link : Winlink) : Bool :=
  (validMark st).any (fun mark => mark.session == session.id && mark.index == link.index)

def nameList (names : List Bytes) : Format.Value :=
  let value := names.foldl (fun acc name =>
    if acc.isEmpty then Format.cString name else acc ++ 44 :: Format.cString name) []
  if value.isEmpty then .missing else .text value

def unorderedNameList (names : List Bytes) : Format.Value :=
  let names := names.map Format.cString
  if names.all (· == names.headD []) then nameList names
  else .outside .observation

def groupMembers (st : State) (group : Bytes) : List Session :=
  st.sessions.filter (·.group == some group)

def linkedRows (st : State) (window : Nat) : List (Session × Winlink) :=
  st.sessions.flatMap fun s => (s.links.filter (·.window == window)).map (s, ·)

def activeClients (st : State) (window : Nat) : Option (List Client) :=
  st.clients.filterM fun c => do
    let some id := c.session | return false
    let s ← sessionById st id
    let link ← linkAt s s.current
    return link.window == window

end Tmuxspec.Server.Formats
