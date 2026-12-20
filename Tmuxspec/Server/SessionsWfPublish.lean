import Tmuxspec.Server.SessionsWfLink

namespace Tmuxspec.Server.Sessions

theorem optionId_absent {α} {B : List α} {key : α → Nat} {i : Nat}
    (absent : i ∉ B.map key) : B.find? (fun v => key v == i) = none := by
  apply List.find?_eq_none.mpr
  intro a hm
  have ne : key a ≠ i := fun eq => absent ((List.mem_map).mpr ⟨a, hm, eq⟩)
  simp [ne]

theorem optionModify_keys (options : Options.World) (node : Options.Node) (f : Options.Tree → Options.Tree) :
    let next := Options.modifyTree options node f
    next.sessions.map Prod.fst = options.sessions.map Prod.fst ∧
    next.windows.map Prod.fst = options.windows.map Prod.fst ∧
    next.panes.map (fun p => (p.id, p.window)) = options.panes.map (fun p => (p.id, p.window)) := by
  have pairs (id : Nat) (trees : List (Nat × Options.Tree)) :
      (trees.map (fun pair => if pair.1 == id then (pair.1, f pair.2) else pair)).map Prod.fst =
      trees.map Prod.fst := by
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro p _
    split <;> rfl
  have panes (id : Nat) :
      (options.panes.map (fun p => if p.id == id then { p with tree := f p.tree } else p)).map
        (fun p => (p.id, p.window)) = options.panes.map (fun p => (p.id, p.window)) := by
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro p _
    split <;> rfl
  cases node with
  | session id => exact ⟨pairs id _, rfl, rfl⟩
  | window id => exact ⟨rfl, pairs id _, rfl⟩
  | pane id => exact ⟨rfl, rfl, panes id⟩
  | server | globalSession | globalWindow => exact ⟨rfl, rfl, rfl⟩

theorem optionModify_match {st : State} (opt : OptionsMatch st) (node : Options.Node)
    (f : Options.Tree → Options.Tree) :
    OptionsMatch { st with options := Options.modifyTree st.options node f } := by
  have keys := optionModify_keys st.options node f
  exact ⟨keys.1.symm ▸ opt.sessions, keys.2.1.symm ▸ opt.windows, keys.2.2.symm ▸ opt.panes⟩

theorem putOption_match {st : State} (opt : OptionsMatch st) (node : Options.Node)
    (name : String) (value : Options.Scalar) : OptionsMatch (putOption st node name value) :=
  optionModify_match opt node _

theorem putOption_wf {st : State} (wf : WellFormed st) (node : Options.Node)
    (name : String) (value : Options.Scalar) : WellFormed (putOption st node name value) :=
  ⟨{ wf.toRegistryWF with }, { wf.toReferencesMatch with }, putOption_match wf.optionsMatch _ _ _⟩

theorem StagedWF.with_counters {st : State} {id : Nat} {orphans : List Nat}
    (wf : StagedWF st id orphans) (sessions windows panes active clock : Nat)
    (hs : st.nextSession ≤ sessions) (hw : st.nextWindow ≤ windows) (hp : st.nextPane ≤ panes) :
    StagedWF { st with
      nextSession := sessions
      nextWindow := windows
      nextPane := panes
      nextActivePoint := active
      clock } id orphans :=
  ⟨⟨wf.registry.sessionIds, wf.registry.sessionOrder, fun s hm =>
    Nat.lt_of_lt_of_le (wf.registry.sessionBound s hm) hs,
    { wf.registry.windows with
      sessionBound := by simp
      windowBound := fun w hm => Nat.lt_of_lt_of_le (wf.registry.windows.windowBound w hm) hw
      paneBound := fun p hm => Nat.lt_of_lt_of_le (wf.registry.windows.paneBound p hm) hp }⟩,
    wf.sessions, { wf.options with }, wf.linked, wf.hosted, wf.clients, wf.mark⟩

theorem makeWindow_valid (g : Given) (st : State) (s : Session) (req : SpawnRequest)
    (wid pid time : Nat) : (makeWindow g st s req wid pid time).Valid := by
  let w := makeWindow g st s req wid pid time
  have ids : w.panes.map Pane.id = [pid] := (makeWindow_ids g st s req wid pid time).2
  have root : w.layout.root.paneIds = [pid] := rfl
  have layout : w.layout.paneIds = [pid] := rfl
  have active : w.focus.active = pid := rfl
  have last : w.focus.last = [] := rfl
  change w.Valid
  refine ⟨by simp [root], ids.trans layout.symm, ?_, ?_, ?_⟩
  · rw [layout, root]
  · simp [active, ids]
  · simp [last]

def stockWindow (st : State) (w : Window) (pid : Nat) : State :=
  { insertWindow st w with options := Options.addPane (Options.addWindow st.options w.id) pid w.id }

theorem stockWindow_staged {st : State} {w : Window} {pending pid : Nat}
    (wf : StagedWF st pending []) (unusedWindow : w.id ∉ st.windows.map Window.id)
    (windowBound : w.id < st.nextWindow) (valid : w.Valid) (ids : w.panes.map Pane.id = [pid])
    (unusedPane : pid ∉ (paneOwners st.windows).map Prod.fst) (paneBound : pid < st.nextPane) :
    StagedWF (stockWindow st w pid) pending [w.id] := by
  have perm : (stockWindow st w pid).windows.Perm (w :: st.windows) :=
    insertOrdered_perm (fun a b : Window => a.id < b.id) w st.windows
  have keep (a : Window) (ha : a ∈ st.windows) : a ∈ (stockWindow st w pid).windows :=
    perm.mem_iff.mpr (List.mem_cons_of_mem _ ha)
  have added : w ∈ (stockWindow st w pid).windows := perm.mem_iff.mpr (by simp)
  have own : (paneOwners (stockWindow st w pid).windows).Perm ((pid, w.id) :: paneOwners st.windows) := by
    have layout : w.panes.map (fun p => (p.id, w.id)) = [(pid, w.id)] := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map (·, w.id)) ids
    simpa [paneOwners, layout] using
      perm.flatMap_right (fun w => w.panes.map fun p => (p.id, w.id))
  have pidEq (i : Nat) (hm : i ∈ w.panes.map Pane.id) : i = pid := by simpa [ids] using hm
  have windows : RegistryWF { stockWindow st w pid with sessions := [] } :=
    { insertWindow_registry wf.registry.windows unusedWindow windowBound valid
      (by simp [ids]) (fun i hm => (pidEq i hm).symm ▸ paneBound)
      (fun i hm => (pidEq i hm).symm ▸ unusedPane) with }
  have noWindow : Options.nodeTree st.options (.window w.id) = none := by
    have absent : w.id ∉ st.options.windows.map Prod.fst :=
      fun hm => unusedWindow (wf.options.windows.mem_iff.mp hm)
    simp [Options.nodeTree, optionId_absent absent]
  have noPane : Options.paneRecord (Options.addWindow st.options w.id) pid = none := by
    have owners := wf.options.panes.map Prod.fst
    have absent : pid ∉ st.options.panes.map Options.PaneTree.id := fun hm => unusedPane
      (owners.mem_iff.mp (by simpa [List.map_map, Function.comp_def] using hm))
    unfold Options.paneRecord
    simp only [Options.addWindow, noWindow, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact optionId_absent absent
  have opts : OptionsMatch (stockWindow st w pid) := by
    have addedTrees : (stockWindow st w pid).options =
        { st.options with
          windows := (w.id, ⟨[]⟩) :: st.options.windows
          panes := ⟨pid, w.id, ⟨[]⟩⟩ :: st.options.panes } := by
      change Options.addPane (Options.addWindow st.options w.id) pid w.id = _
      unfold Options.addPane
      rw [noPane]
      simp [Options.addWindow, noWindow]
    constructor
    · rw [addedTrees]
      exact wf.options.sessions
    · rw [addedTrees]
      exact (wf.options.windows.cons w.id).trans (perm.map Window.id).symm
    · rw [addedTrees]
      exact (wf.options.panes.cons (pid, w.id)).trans own.symm
  refine ⟨⟨wf.registry.sessionIds, wf.registry.sessionOrder, wf.registry.sessionBound, windows⟩,
    wf.sessions, opts, ?_, ?_, wf.clients, ?_⟩
  · intro s hs l hl
    obtain ⟨a, ha, id⟩ := wf.linked s hs l hl
    exact ⟨a, keep a ha, id⟩
  · intro a ha
    rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | old
    · exact Or.inr (by simp)
    · exact (wf.hosted a old).imp id (fun h => by simp at h)
  · intro m hm
    obtain ⟨s, hs, l, hl, a, ha, sid, idx, wid, pane⟩ := wf.mark m hm
    exact ⟨s, hs, l, hl, a, keep a ha, sid, idx, wid, pane⟩

theorem publishWindow_wf {st : State} {s : Session} {w : Window} {pid idx : Nat}
    (wf : StagedWF st s.id []) (member : s ∈ st.sessions) (force named : Bool)
    (available : linkAt s idx = none)
    (current : force = false → ∃ l ∈ s.links, l.index = s.current)
    (unusedWindow : w.id ∉ st.windows.map Window.id)
    (windowBound : w.id < st.nextWindow) (valid : w.Valid) (ids : w.panes.map Pane.id = [pid])
    (unusedPane : pid ∉ (paneOwners st.windows).map Prod.fst) (paneBound : pid < st.nextPane) :
    let l : Winlink := ⟨idx, w.id⟩
    let t := if force then { insertLink s l with current := idx } else insertLink s l
    WellFormed (publishWindow st t w pid named) ∧ t ∈ (publishWindow st t w pid named).sessions := by
  let l : Winlink := ⟨idx, w.id⟩
  let t := if force then { insertLink s l with current := idx } else insertLink s l
  let grown := stockWindow st w pid
  have stage := stockWindow_staged wf unusedWindow windowBound valid ids unusedPane paneBound
  have added : w ∈ grown.windows := (insertOrdered_perm (fun a b : Window => a.id < b.id) w st.windows).mem_iff.mpr
    (by simp)
  have attached := addLink_open (l := l) stage member force available current ⟨w, added, rfl⟩
  have ready : WellFormed (replaceSession grown t) := (attached.1.mono (b := []) (by simp [l])).close
  cases named
  · exact ⟨ready, attached.2⟩
  · exact ⟨putOption_wf ready _ _ _, attached.2⟩

end Tmuxspec.Server.Sessions
