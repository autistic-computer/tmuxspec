import Tmuxspec.Server.Base

namespace Tmuxspec.Server.Sessions

def decideMembers (xs : List α) (p : α → Prop) (test : ∀ x, Decidable (p x)) :
    Decidable (∀ x ∈ xs, p x) :=
  match xs with
  | [] => isTrue (by simp)
  | x :: xs =>
    match test x, decideMembers xs p test with
    | isTrue head, isTrue tail =>
      isTrue (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact head
        · exact tail y hy)
    | isFalse head, _ => isFalse (fun h => head (h x (by simp)))
    | _, isFalse tail =>
      isFalse (fun h => tail (fun x hx => h x (List.mem_cons_of_mem _ hx)))

def decideWitness (xs : List α) (p : α → Prop) (test : ∀ x, Decidable (p x)) :
    Decidable (∃ x ∈ xs, p x) :=
  match xs with
  | [] => isFalse (by simp)
  | x :: xs =>
    match test x, decideWitness xs p test with
    | isTrue head, _ => isTrue ⟨x, by simp, head⟩
    | _, isTrue tail =>
      isTrue (by
        obtain ⟨y, hy, hp⟩ := tail
        exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩)
    | isFalse head, isFalse tail =>
      isFalse (by
        rintro ⟨y, hy, hp⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact head hp
        · exact tail ⟨y, hy, hp⟩)

def decideSessionValid (s : Session) : Decidable s.Valid := by
  let current := ∃ l ∈ s.links, l.index = s.current
  let history := ∀ i ∈ s.lastWindows, ∃ l ∈ s.links, l.index = i
  letI : Decidable current := decideWitness s.links _ fun _ => inferInstance
  letI : Decidable history := decideMembers s.lastWindows _ fun _ =>
    decideWitness s.links _ fun _ => inferInstance
  apply decidable_of_iff
    (s.links.Pairwise (fun a b => a.index < b.index) ∧ current ∧ s.lastWindows.Nodup ∧ history)
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun h =>
    ⟨h.linkOrder, h.currentLink, h.lastWindows.1, h.lastWindows.2⟩⟩

def decideWindowValid (w : Window) : Decidable w.Valid := by
  let history := ∀ id ∈ w.focus.last, id ∈ w.panes.map Pane.id
  letI : Decidable history := decideMembers w.focus.last _ fun _ => inferInstance
  apply decidable_of_iff (w.layout.root.paneIds ≠ [] ∧ w.panes.map Pane.id = w.layout.paneIds ∧
    w.layout.paneIds.Perm w.layout.root.paneIds ∧ w.focus.active ∈ w.panes.map Pane.id ∧
    w.focus.last.Nodup ∧ history)
  exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun h =>
    ⟨h.layoutHasPane, h.paneOrder, h.paneCells, h.activePane, h.lastPanes.1, h.lastPanes.2⟩⟩

def decideRegistry (st : State) : Decidable (RegistryWF st) := by
  let sessionBound := ∀ s ∈ st.sessions, s.id < st.nextSession
  let windowBound := ∀ w ∈ st.windows, w.id < st.nextWindow
  let paneBound := ∀ id ∈ (paneOwners st.windows).map Prod.fst, id < st.nextPane
  let sessions := ∀ s ∈ st.sessions, s.Valid
  let windows := ∀ w ∈ st.windows, w.Valid
  letI : Decidable sessionBound := decideMembers st.sessions _ fun _ => inferInstance
  letI : Decidable windowBound := decideMembers st.windows _ fun _ => inferInstance
  letI : Decidable paneBound := decideMembers _ _ fun _ => inferInstance
  letI : Decidable sessions := decideMembers _ _ decideSessionValid
  letI : Decidable windows := decideMembers _ _ decideWindowValid
  apply decidable_of_iff ((st.sessions.map Session.id).Nodup ∧ (st.windows.map Window.id).Nodup ∧
    ((paneOwners st.windows).map Prod.fst).Nodup ∧
    st.sessions.Pairwise (fun a b => List.Lex (· < ·) a.name b.name) ∧
    st.windows.Pairwise (fun a b => a.id < b.id) ∧
    sessionBound ∧ windowBound ∧ paneBound ∧ sessions ∧ windows)
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩, fun h =>
    ⟨h.sessionIds, h.windowIds, h.paneIds, h.sessionOrder, h.windowOrder, h.sessionBound,
      h.windowBound, h.paneBound, h.sessionsValid, h.windowsValid⟩⟩

def decideMark (st : State) (m : Mark) : Decidable (MarkValid st.sessions st.windows m) :=
  decideWitness st.sessions _ fun s =>
    decideWitness s.links _ fun _ =>
      decideWitness st.windows _ fun _ => inferInstance

def decideMarked (st : State) : Decidable (∀ m, st.marked = some m → MarkValid st.sessions st.windows m) :=
  match st.marked with
  | none => isTrue (by simp)
  | some m =>
    match decideMark st m with
    | isTrue valid => isTrue (by intro n hn; exact (Option.some.inj hn) ▸ valid)
    | isFalse invalid => isFalse (fun h => invalid (h m rfl))

def decideClient (st : State) (c : Client) :
    Decidable (∀ id, c.session = some id → ∃ s ∈ st.sessions, s.id = id) :=
  match c.session with
  | none => isTrue (by simp)
  | some id =>
    match decideWitness st.sessions (fun s => s.id = id) (fun _ => inferInstance) with
    | isTrue found => isTrue (by intro i hi; exact (Option.some.inj hi) ▸ found)
    | isFalse missing => isFalse (fun h => missing (h id rfl))

def decideReferences (st : State) : Decidable (ReferencesMatch st) := by
  let linkWindows := ∀ s ∈ st.sessions, ∀ l ∈ s.links, ∃ w ∈ st.windows, w.id = l.window
  let windowLinks := ∀ w ∈ st.windows, LinkExists st.sessions w.id
  let clientSessions := ∀ c ∈ st.clients, ∀ id, c.session = some id → ∃ s ∈ st.sessions, s.id = id
  let markedPane := ∀ m, st.marked = some m → MarkValid st.sessions st.windows m
  letI : Decidable linkWindows := decideMembers st.sessions _ fun s =>
    decideMembers s.links _ fun _ => decideWitness st.windows _ fun _ => inferInstance
  letI : Decidable windowLinks := decideMembers st.windows _ fun _ =>
    decideWitness st.sessions _ fun s => decideWitness s.links _ fun _ => inferInstance
  letI : Decidable clientSessions := decideMembers st.clients _ (decideClient st)
  letI : Decidable markedPane := decideMarked st
  apply decidable_of_iff (linkWindows ∧ windowLinks ∧ clientSessions ∧ markedPane)
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun h =>
    ⟨h.linkWindows, h.windowLinks, h.clientSessions, h.markedPane⟩⟩

def decideOptions (st : State) : Decidable (OptionsMatch st) := by
  apply decidable_of_iff ((st.options.sessions.map Prod.fst).Perm (st.sessions.map Session.id) ∧
    (st.options.windows.map Prod.fst).Perm (st.windows.map Window.id) ∧
    (st.options.panes.map fun p => (p.id, p.window)).Perm (paneOwners st.windows))
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun h => ⟨h.sessions, h.windows, h.panes⟩⟩

def decideState (st : State) : Decidable (WellFormed st) := by
  letI := decideRegistry st
  letI := decideReferences st
  letI := decideOptions st
  apply decidable_of_iff (RegistryWF st ∧ ReferencesMatch st ∧ OptionsMatch st)
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun h => ⟨h.toRegistryWF, h.toReferencesMatch, h.optionsMatch⟩⟩

end Tmuxspec.Server.Sessions
