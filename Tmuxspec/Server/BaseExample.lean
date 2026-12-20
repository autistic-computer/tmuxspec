import Tmuxspec.Server.UpdateThm

namespace Tmuxspec.Server

def workedGiven : Given :=
  { find := ⟨(· == ·), Find.position, Find.neighbor⟩
    convert :=
      { colourFromString := fun _ => none
        colourToString := fun _ => []
        keyFromString := fun _ => none
        keyToString := fun _ => []
        styleValid := fun _ => true
        fnmatch := (· == ·)
        shellValid := fun _ => true
        expand := id
        parseCommand := fun _ => .ok }
    catalog := ⟨#[], []⟩
    expand := fun _ _ _ => some
    defaultCommand := []
    paneTty := fun n => Parse.bytes ("/dev/pts/" ++ toString n)
    panePid := (· + 100) }

def workedStartup : Options.Startup := ⟨Parse.bytes "/bin/sh", none⟩

def workedSession (id : Nat) (name : String) (index window clock : Nat) : Session :=
  { id, name := Parse.bytes name, links := [⟨index, window⟩], current := index
    created := clock, activity := clock }

def workedSplit (layout : Layout) (focus : Focus) (id target : Nat) (axis : Dir) (before : Bool) :
    Layout × Focus :=
  let layout := { layout with next := id }
  let cmd := Cmd.split target axis before none
  let after := layout.step cmd
  (after, focus.step layout cmd false after)

def workedState : State := Id.run do
  let st := initial workedGiven workedStartup
  let (wid, st) := freshWindow st
  let (a, st) := freshPane st
  let (b, st) := freshPane st
  let (c, st) := freshPane st
  let (pa, st) := freshActivePoint st
  let (pb, st) := freshActivePoint st
  let (pc, st) := freshActivePoint st
  let root : Layout := { Layout.init 80 24 with root := .pane a 80 24 }
  let (layout, focus) := workedSplit root (Focus.init root) b a .lr false
  let (layout, focus) := workedSplit layout focus c b .tb true
  let pane := fun id stamp => { paneWithProcess workedGiven id with activePoint := stamp }
  let w : Window := { id := wid, name := Parse.bytes "shared", layout := layout, focus := focus, panes := [pane a pa, pane c pc, pane b pb] }
  let st := insertWindow st w
  let (first, st) := freshSession st
  let (created, st) := tick st
  let st := insertSession st { workedSession first "name" 1 wid created with attached := 1 }
  let (second, st) := freshSession st
  let (created, st) := tick st
  let st := insertSession st (workedSession second "peer" 3 wid created)
  let opts := Options.addSession (Options.addSession st.options first) second
  let opts := Options.addWindow opts wid
  let opts := (w.panes.map Pane.id).foldl (fun opts id => Options.addPane opts id wid) opts
  return { st with
    options := opts
    clients := [{ name := Parse.bytes "control", session := some first, activity := 1 }]
    marked := some ⟨first, 1, c⟩ }

def workedWindow : Window := workedState.windows.headD default

def workedName : Session := { workedSession 0 "name" 1 0 1 with attached := 1 }

def workedPeer : Session := workedSession 1 "peer" 3 0 2

theorem workedWindow_valid : workedWindow.Valid := by
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · exact List.Perm.refl _
  · constructor
    · decide
    · change ∀ id ∈ [1, 0], id ∈ [0, 2, 1]
      simp

theorem workedName_valid : workedName.Valid :=
  ⟨by decide, ⟨⟨1, 0⟩, by decide, rfl⟩, by simp [workedName, workedSession]⟩

theorem workedPeer_valid : workedPeer.Valid :=
  ⟨by decide, ⟨⟨3, 0⟩, by decide, rfl⟩, by simp [workedPeer, workedSession]⟩

theorem workedState_wellFormed : WellFormed workedState := by
  have sessions : workedState.sessions = [workedName, workedPeer] := by decide +kernel
  have windows : workedState.windows = [workedWindow] := rfl
  have nameLinks : workedName.links = [⟨1, 0⟩] := rfl
  have peerLinks : workedPeer.links = [⟨3, 0⟩] := rfl
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rw [sessions]
      decide +kernel
    · change ([0] : List Nat).Nodup
      decide
    · change ([0, 2, 1] : List Nat).Nodup
      decide
    · rw [sessions]
      decide +kernel
    · rw [windows]
      decide
    · rw [sessions]
      intro s hs
      rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hs :
        s = workedName ∨ s = workedPeer) with rfl | rfl <;> decide
    · rw [windows]
      simp
      decide
    · change ∀ id ∈ ([0, 2, 1] : List Nat), id < 3
      simp
    · rw [sessions]
      simpa using And.intro workedName_valid workedPeer_valid
    · rw [windows]
      simpa using workedWindow_valid
  · constructor
    · rw [sessions, windows]
      intro s hs l hl
      refine ⟨workedWindow, by simp, ?_⟩
      rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hs :
        s = workedName ∨ s = workedPeer) with rfl | rfl
      · rw [nameLinks] at hl
        obtain rfl := List.mem_singleton.mp hl
        rfl
      · rw [peerLinks] at hl
        obtain rfl := List.mem_singleton.mp hl
        rfl
    · rw [windows]
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨workedName, by rw [sessions]; simp, ⟨1, 0⟩, by rw [nameLinks]; simp, rfl⟩
    · change ∀ c ∈ [({ name := Parse.bytes "control", session := some 0, activity := 1 } : Client)],
        ∀ id, c.session = some id → _
      intro c hc id eq
      obtain rfl := List.mem_singleton.mp hc
      cases eq
      exact ⟨workedName, by rw [sessions]; simp, rfl⟩
    · intro m eq
      change some (⟨0, 1, 2⟩ : Mark) = some m at eq
      cases eq
      exact ⟨workedName, by rw [sessions]; simp, ⟨1, 0⟩, by rw [nameLinks]; simp,
        workedWindow, by rw [windows]; simp, rfl, rfl, rfl, by decide⟩
  · constructor
    · have ids : workedState.options.sessions.map Prod.fst = [1, 0] := by decide +kernel
      rw [ids, sessions]
      exact .swap 0 1 []
    · exact .refl _
    · change ([(1, 0), (2, 0), (0, 0)] : List (Nat × Nat)).Perm [(0, 0), (2, 0), (1, 0)]
      exact (List.Perm.swap _ _ [_]).trans
        ((List.Perm.cons _ (.swap _ _ [])).trans (.swap _ _ [_]))

def workedResolve (text : String) (type : Find.FindType) :
    Option (Options.Target × Option Find.LinkRef) :=
  match resolveTarget workedGiven workedState { client := some 0 } (some (Parse.bytes text)) type {} with
  | .found target => some (targetOf target, target.link)
  | _ => none

theorem worked_resolutions :
    workedResolve "$1" .session = some (⟨some 1, some 0, some 2⟩, some ⟨1, 3⟩) ∧
    workedResolve "name:1.2" .pane = some (⟨some 0, some 0, some 1⟩, some ⟨0, 1⟩) ∧
    workedResolve "{last}" .pane = some (⟨some 0, some 0, some 1⟩, some ⟨0, 1⟩) ∧
    workedResolve "{top-right}" .pane = some (⟨some 0, some 0, some 2⟩, some ⟨0, 1⟩) := by
  decide +kernel

theorem layoutWF_counterexamples :
    let unary := ((Layout.init 80 24).step
      (.selectLayout "2a46,10x4,0,0{10x4,0,0,0}")).root
    let zero := ({ Layout.init 3 5 with presetOptions := { mainHeight := some (.cells 0) } }.run
      [.split 0 .tb false none, .preset .mainHorizontal]).root
    unary.paneIds ≠ [] ∧ ¬ WF unary ∧ zero.paneIds ≠ [] ∧ ¬ WF zero := by
  decide +kernel

def workedSmallerWindow : Window :=
  { workedWindow with
    layout := Layout.init 80 24
    focus := ⟨0, []⟩
    panes := [paneWithProcess workedGiven 0]
    tiledZOrder := none, tiledOrderValid := by simp }

theorem replaceWindow_layout_only_counterexample :
    WF workedSmallerWindow.layout.root ∧ ¬ WellFormed (replaceWindow workedState workedSmallerWindow) := by
  refine ⟨by decide, fun wf => ?_⟩
  have lengths := wf.optionsMatch.panes.length_eq
  have unequal : (replaceWindow workedState workedSmallerWindow).options.panes.length ≠
      (paneOwners (replaceWindow workedState workedSmallerWindow).windows).length := by decide +kernel
  simp only [List.length_map] at lengths
  exact unequal lengths

def workedNulClient : Client := { name := [0] }

def workedNulState : State := { workedState with clients := [workedNulClient] }

theorem toFind_without_strings_counterexample :
    WellFormed workedNulState ∧ ¬ Find.WellFormed (toFind workedGiven workedNulState) := by
  refine ⟨{ workedState_wellFormed with
    clientSessions := ?_
    optionsMatch := { workedState_wellFormed.optionsMatch with } }, ?_⟩
  · intro c mem _ eq
    have hc : c = workedNulClient := List.mem_singleton.mp mem
    cases hc
    contradiction
  · intro wf
    have mem : findClient workedNulClient ∈ (toFind workedGiven workedNulState).clients :=
      List.mem_map_of_mem (List.mem_cons_self)
    exact (wf.cStrings.2.2.2 _ mem).1 (by decide)

def workedFreshState : State := (freshSession workedState).2

def workedUnlinkedSession : Session := workedSession (freshSession workedState).1 "unused" 1 10 2

theorem insertSession_fresh_keys_counterexample :
    workedUnlinkedSession.id ∉ workedFreshState.sessions.map Session.id ∧
    workedUnlinkedSession.id < workedFreshState.nextSession ∧
    (∀ s ∈ workedFreshState.sessions, s.name ≠ workedUnlinkedSession.name) ∧
    ¬ WellFormed (insertSession workedFreshState workedUnlinkedSession) := by
  refine ⟨by decide +kernel, by decide, by decide +kernel, fun wf => ?_⟩
  have mem : workedUnlinkedSession ∈ (insertSession workedFreshState workedUnlinkedSession).sessions :=
    (insertOrdered_perm (fun a b : Session => List.Lex (· < ·) a.name b.name) _ _).mem_iff.mpr
      List.mem_cons_self
  obtain ⟨w, wm, eq⟩ := wf.linkWindows _ mem ⟨1, 10⟩ (by decide)
  have only : w = workedWindow := List.mem_singleton.mp wm
  subst w
  exact (by decide : workedWindow.id ≠ 10) eq

end Tmuxspec.Server

