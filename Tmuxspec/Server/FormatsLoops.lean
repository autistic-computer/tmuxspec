import Tmuxspec.Server.FormatsVariables

namespace Tmuxspec.Server.Formats

open Tmuxspec.Parse (bytes)
open Tmuxspec.Format (LoopItem SortCriteria Order)

def mergeRows (before : α → α → Bool) : Nat → List α → List α → List α
  | _, [], right => right
  | _, left, [] => left
  | 0, left, right => left ++ right
  | remaining + 1, a :: left, b :: right =>
    if before a b then a :: mergeRows before remaining left (b :: right)
    else b :: mergeRows before remaining (a :: left) right

def sortRows (before : α → α → Bool) : Nat → List α → List α
  | _, [] => []
  | _, [row] => [row]
  | 0, rows => rows
  | remaining + 1, rows =>
    let (left, right) := rows.splitAt ((rows.length + 1) / 2)
    mergeRows before rows.length (sortRows before remaining left) (sortRows before remaining right)

def sortedRows (sort : SortCriteria) (cmp : Order → α → α → Ordering)
    (rows : List α) : List α :=
  if sort.order == .natural then
    if sort.reversed then rows.reverse else rows
  else
    let before := fun a b =>
      if sort.reversed then cmp sort.order a b != .lt else cmp sort.order a b != .gt
    sortRows before rows.length rows

def compareSession (order : Order) (a b : Session) : Ordering :=
  let primary := match order with
    | .index => compare a.id b.id
    | .activity => compare b.activity a.activity
    | .creation => compare a.created b.created
    | .natural | .name | .zIndex => .eq
  primary.then (compare a.name b.name)

def Scope.commandNames (scope : Scope) : Format.Locals :=
  scope.names.filter (fun (name, _) => name == bytes "command")

def sessionRows (st : State) (scope : Scope) (sort : SortCriteria) : List (LoopItem Scope) :=
  (sortedRows sort compareSession st.sessions).map fun s =>
    { scope := defaults st scope.creator scope.client (some s) none none scope.commandNames
      current := scope.client.any (·.session == some s.id) }

def userOptions (ctx : Context) (st : State) (window : Nat) : Format.Locals :=
  ((Options.options_entries st.options (.window window)).filter (Options.isUser ∘ Options.Entry.name)).map
    (fun entry => (entry.name, Options.options_to_string ctx.convert ctx.catalog entry none true))

def windowRow (ctx : Context) (st : State) (scope : Scope) (s : Session) (l : Winlink) : LoopItem Scope :=
  { scope := defaults st scope.creator scope.client (some s) (some (s, l)) none scope.commandNames
    current := l.index == s.current
    index := l.index
    userOptions := userOptions ctx st l.window }

def compareLink (st : State) (order : Order) (a b : Winlink) : Ordering :=
  if order == .creation then compare a.window b.window
  else compare ((windowById st a.window).map Window.name) ((windowById st b.window).map Window.name)

def orderedLinks (st : State) (sort : SortCriteria) (links : List Winlink) : List Winlink :=
  if sort.order == .index then
    if sort.reversed then links.reverse else links
  else sortedRows sort (compareLink st) links

def windowRows (ctx : Context) (st : State) (scope : Scope) (sort : SortCriteria) :
    List (LoopItem Scope) :=
  scope.session.toList.flatMap fun s => (orderedLinks st sort s.links).map (windowRow ctx st scope s)

def comparePane (window : Window) (order : Order) (a b : Pane) : Ordering :=
  let primary := match order with
    | .creation => compare a.id b.id
    | .activity => compare a.activePoint b.activePoint
    | .index => compare ((window.panes.map Pane.id).idxOf? a.id) ((window.panes.map Pane.id).idxOf? b.id)
    | .zIndex => compare (floatingPaneRank window a.id) (floatingPaneRank window b.id)
    | .natural | .name => .eq
  primary.then (compare a.title b.title)

def paneRows (st : State) (scope : Scope) (sort : SortCriteria) : List (LoopItem Scope) :=
  scope.window.toList.flatMap fun w =>
    (sortedRows sort (comparePane w) w.panes).map fun p =>
      { scope := defaults st scope.creator scope.client scope.session scope.link (some (w, p)) scope.commandNames
        current := p.id == w.focus.active }

def compareClient (order : Order) (a b : Client) : Ordering :=
  let primary := match order with
    | .activity => compare b.activity a.activity
    | .creation => compare a.created b.created
    | .natural | .index | .name | .zIndex => .eq
  primary.then (compare a.name b.name)

def clientRows (st : State) (scope : Scope) (sort : SortCriteria) : List (LoopItem Scope) :=
  let clients := st.clients.filter (·.session.isSome)
  (sortedRows sort compareClient clients).map fun client =>
    { scope := defaults st (some client) (some client) scope.session scope.link scope.pane scope.commandNames
      current := scope.client.any (·.name == client.name) }

def optionNode (scope : Scope) : Format.OptionScope → Option Options.Node
  | .server => some .server
  | .globalSession => some .globalSession
  | .globalWindow => some .globalWindow
  | .session => scope.session.map (fun s => .session s.id)
  | .window => scope.window.map (fun w => .window w.id)
  | .pane => scope.pane.map (fun (_, p) => .pane p.id)

def recreated (st : State) (scope : Scope) : Scope :=
  defaults st scope.creator scope.client scope.session scope.link scope.pane scope.commandNames

def optionRows (ctx : Context) (st : State) (scope : Scope) (selected : Format.OptionScope) :
    List (LoopItem Scope) :=
  (optionNode scope selected).toList.flatMap fun node =>
  (Options.options_entries st.options node).flatMap fun entry =>
  let row := Options.options_table_entry ctx.catalog entry
  let isArray := row.any (·.isArray)
  let items := Options.options_array_items entry
  let keys := if !isArray || items.isEmpty then [none] else items.map (some ∘ Prod.fst)
  keys.zipIdx.map fun (key, i) =>
    let keyText := (key.map Options.keyBytes).getD []
    { scope := recreated st scope
      entries :=
        [ (bytes "option_name", entry.name)
        , (bytes "option_value", Options.options_to_string ctx.convert ctx.catalog entry key false)
        , (bytes "option_is_array", Format.boolean isArray)
        , (bytes "option_array_key", keyText)
        , (bytes "option_array_index", keyText)
        , (bytes "option_array_first", Format.boolean (isArray && i == 0))
        , (bytes "option_array_last", Format.boolean (isArray && i + 1 == keys.length))
        , (bytes "option_array_count", natText items.length)
        , (bytes "option_is_hook", Format.boolean (row.any (·.isHook)))
        , (bytes "option_is_user", Format.boolean row.isNone) ] }

def environmentRows (ctx : Context) (st : State) (scope : Scope) (selected : Format.EnvironmentScope) :
    List (LoopItem Scope) :=
  let env := match selected with
    | .global => some ctx.environment.global
    | .session => scope.session.bind (fun s => ctx.environment.sessions[s.id]?)
    | .client => none
  env.toList.flatMap fun entries => entries.toList.map fun (name, entry) =>
    { scope := recreated st scope
      entries :=
        [ (bytes "environ_name", name.data)
        , (bytes "environ_value", (entry.value.map Env.CStringBytes.data).getD [])
        , (bytes "environ_hidden", Format.boolean entry.hidden)
        , (bytes "environ_removed", Format.boolean entry.value.isNone) ] }

def loopRows (ctx : Context) (st : State) (scope : Scope) (kind : Format.LoopKind) (sort : SortCriteria) :
    List (LoopItem Scope) :=
  match kind with
  | .sessions => sessionRows st scope sort
  | .windows => windowRows ctx st scope sort
  | .panes => paneRows st scope sort
  | .clients => clientRows st scope sort
  | .options selected => optionRows ctx st scope selected
  | .environment selected => environmentRows ctx st scope selected

def paneZTitleTie (w : Window) : Bool :=
  let keys := w.panes.map fun p => (p.id, floatingPaneRank w p.id, p.title.isEmpty)
  keys.any fun (id, rank, missing) => missing &&
    keys.any fun (other, otherRank, _) => id != other && rank == otherRank

def loopError (_st : State) (scope : Scope) (kind : Format.LoopKind) (sort : SortCriteria) :
    Option Format.Reason :=
  let unavailable : Bool := match kind with
    | .windows => sort.order == .activity &&
      scope.session.any (fun s => 1 < (s.links.map Winlink.window).eraseDups.length)
    | .panes => sort.order == .zIndex && scope.window.any paneZTitleTie
    | .environment .client => scope.creator.isSome
    | _ => false
  if unavailable then some .observation else none

end Tmuxspec.Server.Formats
