import Tmuxspec.Server.FormatsScope

namespace Tmuxspec.Server.PaneHistory

open Parse (bytes)

def optionLimit (catalog : Options.Catalog) (st : State) (node : Options.Node) : Nat :=
  ((Options.options_get_number catalog st.options node (bytes "history-limit")).toOption.getD 2000).toNat

def current (catalog : Options.Catalog) (st : State) (w : Window) (p : Pane) : PaneHistory :=
  match st.paneHistory.lookup p.id with
  | some history => history
  | none =>
    let owner := (Formats.linkedRows st w.id).head?.map (fun (s, _) => Options.Node.session s.id)
    { limit := optionLimit catalog st (owner.getD .globalSession) }

def clear (catalog : Options.Catalog) (st : State) (w : Window) (p : Pane) : State :=
  let history := { current catalog st w p with size := 0, scrolled := 0 }
  { st with paneHistory := (p.id, history) :: st.paneHistory.filter (·.1 != p.id) }

def setLimit (history : PaneHistory) (limit : Nat) : PaneHistory :=
  if history.size == 0 || history.size < limit then { history with limit }
  else
    let removed := min history.size (max 1 (history.size - limit))
    let size := history.size - removed
    { limit, size, scrolled := min history.scrolled size,
      collected := (history.collected + removed) % (2 ^ 32) }

def reload (catalog : Options.Catalog) (st : State) : State :=
  let live := st.windows.flatMap fun w => w.panes.map fun p => (p.id, current catalog st w p)
  let history := st.sessions.foldl (fun previous session =>
    let limit := optionLimit catalog st (.session session.id)
    session.links.foldl (fun rows l =>
      match windowById st l.window with
      | none => rows
      | some w => w.panes.foldl (fun rows p =>
        let summary := (rows.lookup p.id).getD {}
        (p.id, setLimit summary limit) :: rows.filter (fun row => row.1 != p.id)) rows) previous) live
  { st with paneHistory := history }

end Tmuxspec.Server.PaneHistory
