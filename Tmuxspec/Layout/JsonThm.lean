import Tmuxspec.Layout.Json
import Tmuxspec.Layout.IdsThm

namespace Tmuxspec

namespace Focus

def HistoryOk (f : Focus) : Prop := f.last.Nodup ∧ f.active ∉ f.last

theorem select_history (f : Focus) (id : Nat) (h : f.HistoryOk) :
    (f.select id).HistoryOk := by
  by_cases he : id = f.active
  · simpa [select, he] using h
  · simp only [select, he, ite_false, HistoryOk]
    have hn := h.1.erase id
    refine ⟨?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨hn.not_mem_erase, hn.erase f.active⟩
    · intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact he hm
      · exact h.1.not_mem_erase (List.mem_of_mem_erase hm)

theorem remove_history (f : Focus) (before after : List Nat) (id : Nat) (h : f.HistoryOk) :
    (f.remove before after id).HistoryOk := by
  unfold remove
  split
  · exact ⟨(h.1.erase id).erase _, (h.1.erase id).not_mem_erase⟩
  · exact ⟨h.1.erase id, fun hm => h.2 (List.mem_of_mem_erase hm)⟩

theorem step_history (f : Focus) (before after : Layout) (c : Cmd) (d : Bool)
    (h : f.HistoryOk) : (f.step before c d after).HistoryOk := by
  cases c <;> simp only [step] <;>
    repeat' first | exact h | (apply select_history) | (apply remove_history) | split

theorem advance_history (state : Layout × Focus) (a : Action)
    (h : state.2.HistoryOk) : (advance state a).2.HistoryOk := by
  cases a with
  | command => exact step_history _ _ _ _ _ h
  | select =>
    simp only [advance]
    split
    · exact select_history _ _ h
    · exact h

end Focus

theorem focus_history (sx sy : Nat) (actions : List Focus.Action) :
    (Focus.run sx sy actions).2.HistoryOk := by
  have preserve (start : Layout × Focus) (h : start.2.HistoryOk) :
      (actions.foldl Focus.advance start).2.HistoryOk := by
    induction actions generalizing start with
    | nil => exact h
    | cons a actions ih => exact ih _ (Focus.advance_history start a h)
  exact preserve _ (by simp [Focus.init, Focus.HistoryOk])

namespace Focus

def LiveIn (f : Focus) (ids : List Nat) : Prop :=
  f.active ∈ ids ∧ f.last ⊆ ids

theorem LiveIn.subset {f : Focus} {ids ids' : List Nat} (h : f.LiveIn ids)
    (keep : ids ⊆ ids') : f.LiveIn ids' :=
  ⟨keep h.1, fun _ hm => keep (h.2 hm)⟩

theorem select_live {f : Focus} {ids : List Nat} {id : Nat}
    (h : f.LiveIn ids) (live : id ∈ ids) : (f.select id).LiveIn ids := by
  by_cases he : id = f.active
  · simpa [select, he] using h
  · simp only [LiveIn, select, he, ite_false]
    refine ⟨live, ?_⟩
    intro other hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact h.2 (List.mem_of_mem_erase (List.mem_of_mem_erase hm))

theorem remove_live {f : Focus} {ids ids' before after : List Nat} {id : Nat}
    (h : f.LiveIn ids) (history : f.HistoryOk) (keep : ids.filter (· != id) ⊆ ids')
    (listed : before ⊆ ids) (remaining : after ⊆ ids') (nonempty : after ≠ []) :
    (f.remove before after id).LiveIn ids' := by
  have survivor {i : Nat} (hi : i ∈ ids) (hne : i ≠ id) : i ∈ ids' :=
    keep (by simp [hi, hne])
  have lastLive {i : Nat} (hi : i ∈ f.last.erase id) : i ∈ ids' := by
    obtain ⟨hne, hm⟩ := history.1.mem_erase_iff.mp hi
    exact survivor (h.2 hm) hne
  by_cases he : id = f.active
  · subst id
    simp only [remove, LiveIn]
    refine ⟨?_, fun _ hi => lastLive (List.mem_of_mem_erase hi)⟩
    cases hh : (f.last.erase f.active).head? with
    | some i => simpa [hh] using lastLive (List.mem_of_head? hh)
    | none =>
      cases hp : (before.takeWhile (· != f.active)).getLast? with
      | some i =>
        have hm := List.mem_of_getLast? hp
        have hs : i ∈ before ∧ i ≠ f.active := by
          refine ⟨List.takeWhile_subset _ hm, ?_⟩
          have pass : (i != f.active) = true := List.all_eq_true.mp List.all_takeWhile i hm
          simpa using pass
        simpa [hh, hp] using survivor (listed hs.1) hs.2
      | none =>
        cases ha : after.head? with
        | none => exact False.elim (nonempty (List.head?_eq_none_iff.mp ha))
        | some i => simpa [hh, hp, ha] using remaining (List.mem_of_head? ha)
  · simp only [remove, he, ite_false, LiveIn]
    exact ⟨survivor h.1 (Ne.symm he), fun _ hi => lastLive hi⟩

theorem rotate_live {ids : List Nat} {id : Nat} (dir : RotateDir) (h : id ∈ ids) :
    Cell.rotateId dir ids id ∈ ids := by
  unfold Cell.rotateId
  cases he : ((ids.zip (Cell.rotateOrder dir ids)).find? fun move => move.1 == id) with
  | none => simpa [he]
  | some move =>
    have hm := (List.of_mem_zip (List.mem_of_find?_eq_some he)).2
    suffices move.2 ∈ ids by simpa [he]
    cases ids with
    | nil => simp at h
    | cons first rest =>
      cases dir with
      | up =>
        simp only [Cell.rotateOrder, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact List.mem_cons_of_mem _ hm
        · simp
      | down =>
        simp only [Cell.rotateOrder, List.mem_append, Option.mem_toList] at hm
        rcases hm with hm | hm
        · exact List.mem_of_getLast? hm
        · exact List.dropLast_subset _ hm

def StepKeepsPanes (before after : Layout) (c : Cmd) (detached : Bool) : Prop :=
  match c with
  | .split .. | .splitFull .. =>
    before.root.paneIds ⊆ after.root.paneIds ∧
      (detached = false → before.next < after.next → before.next ∈ after.root.paneIds)
  | .kill id =>
    if before.paneIds.contains id && !after.paneIds.contains id then
      before.root.paneIds.filter (· != id) ⊆ after.root.paneIds ∧
        after.paneIds ⊆ after.root.paneIds ∧ after.paneIds ≠ []
    else before.root.paneIds ⊆ after.root.paneIds
  | _ => before.root.paneIds ⊆ after.root.paneIds

theorem step_live (f : Focus) (before after : Layout) (c : Cmd) (d : Bool)
    (live : f.LiveIn before.root.paneIds) (history : f.HistoryOk)
    (listed : before.paneIds ⊆ before.root.paneIds) (keep : StepKeepsPanes before after c d) :
    (f.step before c d after).LiveIn after.root.paneIds := by
  cases c <;> simp only [step, StepKeepsPanes] at keep ⊢
  case split | splitFull =>
    split
    · rename_i success
      have h : d = false ∧ before.next < after.next := by simpa using success
      exact select_live (live.subset keep.1) (keep.2 h.1 h.2)
    · exact live.subset keep.1
  case kill id =>
    split
    · rename_i hit
      simp only [hit, ite_true] at keep
      exact remove_live live history keep.1 listed keep.2.1 keep.2.2
    · rename_i miss
      simp only [miss] at keep
      exact live.subset keep
  case swap source target =>
    have next := live.subset keep
    split
    · exact next
    · rename_i swapped
      have present : source ∈ before.paneIds ∧ target ∈ before.paneIds := by
        constructor
        · by_cases h : source ∈ before.paneIds
          · exact h
          · exact False.elim (swapped (by simp [List.contains_eq_mem, h]))
        · by_cases h : target ∈ before.paneIds
          · exact h
          · exact False.elim (swapped (by simp [List.contains_eq_mem, h]))
      have hs := keep (listed present.1)
      have ht := keep (listed present.2)
      split
      · exact select_live next ht
      · let intermediate := if f.active == source then f.select target else f
        have liveIntermediate : intermediate.LiveIn after.root.paneIds := by
          dsimp [intermediate]
          split
          · exact select_live next ht
          · exact next
        change (if intermediate.active == target then intermediate.select source else intermediate).LiveIn _
        split
        · exact select_live liveIntermediate hs
        · exact liveIntermediate
  case rotate dir =>
    apply select_live (live.subset keep)
    by_cases h : f.active ∈ before.paneIds
    · exact keep (listed (rotate_live dir h))
    · have hn : (before.paneIds.zip (Cell.rotateOrder dir before.paneIds)).find?
          (fun move => move.1 == f.active) = none := by
        apply List.find?_eq_none.mpr
        intro p hm he
        have he' : p.1 = f.active := by simpa using he
        exact h (he' ▸ (List.of_mem_zip hm).1)
      simpa [Cell.rotateId, hn] using keep live.1
  all_goals exact live.subset keep

def FollowsPaneLists (l : Layout) : List Action → Prop
  | [] => True
  | .select _ :: rest => l.paneIds ⊆ l.root.paneIds ∧ FollowsPaneLists l rest
  | .command cmd d :: rest =>
    l.paneIds ⊆ l.root.paneIds ∧ StepKeepsPanes l (l.step cmd) cmd d ∧
      FollowsPaneLists (l.step cmd) rest

theorem run_live (state : Layout × Focus) (actions : List Action)
    (live : state.2.LiveIn state.1.root.paneIds) (history : state.2.HistoryOk)
    (safe : FollowsPaneLists state.1 actions) :
    let result := actions.foldl advance state
    result.2.LiveIn result.1.root.paneIds := by
  induction actions generalizing state with
  | nil => exact live
  | cons a actions ih =>
    have nextLive : (advance state a).2.LiveIn (advance state a).1.root.paneIds := by
      cases a with
      | command cmd d => exact step_live _ _ _ cmd d live history safe.1 safe.2.1
      | select id =>
        simp only [advance]
        split
        · rename_i hm
          exact select_live live (safe.1 (by simpa using hm))
        · exact live
    have nextSafe : FollowsPaneLists (advance state a).1 actions := by
      cases a with
      | command => exact safe.2.2
      | select =>
        simp only [advance]
        split <;> exact safe.2
    exact ih (advance state a) nextLive (advance_history state a history) nextSafe

end Focus

theorem focus_ok (sx sy : Nat) (actions : List Focus.Action)
    (safe : Focus.FollowsPaneLists (Layout.init sx sy) actions) :
    let (l, f) := Focus.run sx sy actions
    f.LiveIn l.root.paneIds ∧ f.HistoryOk :=
  ⟨Focus.run_live _ _ (by simp [Focus.LiveIn, Focus.init, Layout.init, Layout.paneIds, Cell.paneIds,
      Cell.panes]) (by simp [Focus.HistoryOk, Focus.init]) safe, focus_history sx sy actions⟩

def layoutCommands : List Focus.Action → List Cmd
  | [] => []
  | .command cmd _ :: rest => cmd :: layoutCommands rest
  | .select _ :: rest => layoutCommands rest

theorem run_layout (actions : List Focus.Action) (state : Layout × Focus) :
    (actions.foldl Focus.advance state).1 = state.1.run (layoutCommands actions) := by
  induction actions generalizing state with
  | nil => rfl
  | cons action actions ih =>
    cases action with
    | command => exact ih _
    | select id =>
      rw [List.foldl_cons, ih]
      simp only [Focus.advance, layoutCommands]
      split <;> rfl

namespace LayoutV2

inductive Printable (panes : List Nat) : Cell → Prop where
  | pane {id sx sy : Nat} : id ∈ panes → Printable panes (.pane id sx sy)
  | node {dir : Dir} {sx sy : Nat} {children : List Cell} :
    children ≠ [] → (∀ c ∈ children, Printable panes c) →
    Printable panes (.node dir sx sy children)

theorem printable_of_wf {panes : List Nat} {root : Cell} (wf : WF root)
    (attached : ∀ id ∈ root.paneIds, id ∈ panes) : Printable panes root := by
  induction root using Cell.induct with
  | hp id sx sy => exact .pane (attached id (by simp))
  | hn dir sx sy children ih =>
    obtain ⟨hlen, hc, _⟩ := wf_node_iff.mp wf
    refine .node (by rintro rfl; simp at hlen) ?_
    intro c hm
    apply ih c hm (hc c hm).1
    intro id hi
    exact attached id (by simpa using List.mem_flatMap.mpr ⟨c, hm, hi⟩)

theorem snapshot_exists {panes : List Nat} (focus : Focus) (base : Nat)
    {c : Cell} (good : Printable panes c) (x y : Nat) :
    ∃ s, snapshot panes focus base x y c = some s := by
  induction good generalizing x y with
  | @pane id sx sy h =>
    cases he : panes.idxOf? id with
    | none => exact False.elim ((List.idxOf?_eq_none_iff.mp he) h)
    | some i => exact ⟨.pane ⟨x, y, sx, sy⟩ ⟨id, base + i, paneMark focus id⟩,
        by simp [snapshot, he]⟩
  | @node dir sx sy children hn hchild ih =>
    have listExists : ∀ x y, ∃ ss, snapshotList panes focus base dir x y children = some ss := by
      clear hn hchild
      induction children with
      | nil => exact fun _ _ => ⟨[], rfl⟩
      | cons child children tail =>
        intro x y
        obtain ⟨first, hf⟩ := ih child (by simp) x y
        obtain ⟨rest, hr⟩ := tail (fun c hm => ih c (by simp [hm])) (stepX dir x child) (stepY dir y child)
        exact ⟨first :: rest, by simp [snapshotList, hf, hr]⟩
    obtain ⟨ss, hs⟩ := listExists x y
    cases children with
    | nil => contradiction
    | cons child children => exact ⟨.node dir ⟨x, y, sx, sy⟩ ss, by simp [snapshot, hs]⟩

def markedPanes (s : Snapshot) : List (Nat × PaneMark) :=
  s.leaves.map fun p => (p.id, p.mark)

open LayoutIds in
theorem snapshot_marks (panes : List Nat) (focus : Focus) (base : Nat)
    (c : Cell) (x y : Nat) (s : Snapshot) (hs : snapshot panes focus base x y c = some s) :
    markedPanes s = c.paneIds.map (fun id => (id, paneMark focus id)) := by
  induction c using Cell.induct generalizing x y s with
  | hp id sx sy =>
    simp only [snapshot] at hs
    cases hi : panes.idxOf? id <;> simp [hi] at hs
    subst s
    rfl
  | hn dir sx sy children ih =>
    have listMarks : ∀ x y ss, snapshotList panes focus base dir x y children = some ss →
        (Snapshot.leavesList ss).map (fun p => (p.id, p.mark)) =
          (idsList children).map (fun id => (id, paneMark focus id)) := by
      clear hs
      induction children with
      | nil => intro x y ss h; cases h; rfl
      | cons child children tail =>
        intro x y ss h
        cases hf : snapshot panes focus base x y child with
        | none => simp [snapshotList, hf] at h
        | some first =>
          cases hr : snapshotList panes focus base dir (stepX dir x child) (stepY dir y child) children with
          | none => simp [snapshotList, hf, hr] at h
          | some rest =>
            simp [snapshotList, hf, hr] at h
            subst ss
            simp only [Snapshot.leavesList, List.map_append, List.flatMap_cons]
            change markedPanes first ++ _ = _
            rw [ih child (by simp) x y first hf, tail (fun c hm => ih c (by simp [hm])) _ _ _ hr]
    cases children with
    | nil => simp [snapshot] at hs
    | cons child children =>
      cases ht : snapshotList panes focus base dir x y (child :: children) with
      | none => simp [snapshot, ht] at hs
      | some ss =>
        simp [snapshot, ht] at hs
        subst s
        rw [ids_node]
        exact listMarks x y ss ht

theorem active_marks (focus : Focus) (ids : List Nat) (distinct : ids.Nodup)
    (active : focus.active ∈ ids) :
    (ids.map fun id => (id, paneMark focus id)).filterMap
      (fun p => if p.2 = .active then some p.1 else none) = [focus.active] := by
  have marked (id : Nat) : paneMark focus id = .active ↔ id = focus.active := by
    by_cases h : id = focus.active
    · simp [paneMark, h]
    · simp [paneMark, h]
      split <;> simp
  simp only [List.filterMap_map, Function.comp_def, marked]
  induction ids with
  | nil => simp at active
  | cons id ids ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    by_cases h : id = focus.active
    · subst id
      have empty : ids.filterMap (fun id => if id = focus.active then some id else none) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro id hm
        have hn : id ≠ focus.active := fun he => fresh (he ▸ hm)
        simp [hn]
      simp [empty]
    · have hm : focus.active ∈ ids := by simpa [Ne.symm h] using active
      simp [h, ih rest hm]

end LayoutV2

theorem printV2_isSome (l : Layout) (f : Focus) (base : Nat)
    (good : LayoutV2.Printable l.paneIds l.root) : (printV2 l f base).isSome = true := by
  obtain ⟨s, hs⟩ := LayoutV2.snapshot_exists f base good 0 0
  simp [printV2, LayoutV2.printChars, LayoutV2.prepare, hs]

theorem printV2_panes {l : Layout} {f : Focus} {base : Nat} {s : LayoutV2.Snapshot}
    (printed : LayoutV2.prepare l f base = some s)
    (distinct : l.root.paneIds.Nodup) (active : f.active ∈ l.root.paneIds) :
    s.leaves.map LayoutV2.Pane.id = l.root.paneIds ∧
      s.leaves.filterMap (fun p => if p.mark = .active then some p.id else none) = [f.active] := by
  have hm := LayoutV2.snapshot_marks l.paneIds f base l.root 0 0 s printed
  constructor
  · simpa [LayoutV2.markedPanes, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hm
  · have h := congrArg (List.filterMap (fun (p : Nat × LayoutV2.PaneMark) =>
        if p.2 = .active then some p.1 else none)) hm
    rw [LayoutV2.active_marks f _ distinct active] at h
    simpa [LayoutV2.markedPanes, List.filterMap_map, Function.comp_def] using h

theorem printV2_run_panes (sx sy : Nat) (actions : List Focus.Action)
    (safe : Focus.FollowsPaneLists (Layout.init sx sy) actions)
    (base : Nat) (s : LayoutV2.Snapshot)
    (printed : LayoutV2.prepare (Focus.run sx sy actions).1 (Focus.run sx sy actions).2 base = some s) :
    let (l, f) := Focus.run sx sy actions
    s.leaves.map LayoutV2.Pane.id = l.root.paneIds ∧
      s.leaves.filterMap (fun p => if p.mark = .active then some p.id else none) = [f.active] := by
  have distinct : (Focus.run sx sy actions).1.root.paneIds.Nodup := by
    unfold Focus.run
    rw [run_layout]
    exact (run_ids_distinct sx sy (layoutCommands actions)).1
  exact printV2_panes printed distinct (focus_ok sx sy actions safe).1.1

set_option maxRecDepth 8192
set_option Elab.async false

macro "fixtureChars " s:str : term => do
  let chars : Array (Lean.TSyntax `term) := s.getString.toList.toArray.map fun c =>
    ⟨(Lean.Syntax.mkCharLit c).raw⟩
  `([$chars,*])

def fixturePrint (actions : List Focus.Action) (base : Nat) : Option (List Char) :=
  let (layout, focus) := Focus.run 81 25 actions
  LayoutV2.printChars layout focus base

def fixture01 : List Focus.Action :=
  []

def fixture02 : List Focus.Action :=
  fixture01 ++ [.command (.split 0 .lr false none) true]

def fixture03 : List Focus.Action :=
  fixture01 ++ [.command (.split 0 .lr false none) false]

def fixture04 : List Focus.Action :=
  fixture01 ++ [.command (.split 0 .tb false none) true]

def fixture06 : List Focus.Action :=
  fixture01 ++ [.command (.split 0 .lr true (some (.cells 20))) false]

def fixture09 : List Focus.Action :=
  fixture02 ++ [.command (.split 0 .tb false none) true]

def fixture13 : List Focus.Action :=
  fixture09 ++ [.select 1]

def fixture14 : List Focus.Action :=
  fixture13 ++ [.select 2]

def fixture15 : List Focus.Action :=
  fixture14 ++ [.select 0]

example : fixturePrint fixture01 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"p","w":81,"h":25,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}"#) := rfl

example : fixturePrint fixture02 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":25,"x":41,"y":0,"i":1,"I":"%1"}]}}"#) := rfl

example : fixturePrint fixture03 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":25,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}"#) := rfl

example : fixturePrint fixture04 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":12,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":81,"h":12,"x":0,"y":13,"i":1,"I":"%1"}]}}"#) := rfl

example : fixturePrint (fixture01 ++ [.command (.split 0 .tb false none) false]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":81,"h":12,"x":0,"y":13,"a":true,"i":1,"I":"%1"}]}}"#) := rfl

example : fixturePrint fixture06 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":20,"h":25,"x":0,"y":0,"a":true,"i":0,"I":"%1"},{"t":"p","w":60,"h":25,"x":21,"y":0,"l":0,"i":1,"I":"%0"}]}}"#) := rfl

example : fixturePrint (fixture01 ++ [.command (.split 0 .tb true (some (.cells 8))) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":8,"x":0,"y":0,"i":0,"I":"%1"},{"t":"p","w":81,"h":16,"x":0,"y":9,"a":true,"i":1,"I":"%0"}]}}"#) := rfl

example : fixturePrint (fixture04 ++ [.select 1, .select 0]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":12,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":81,"h":12,"x":0,"y":13,"l":0,"i":1,"I":"%1"}]}}"#) := rfl

example : fixturePrint fixture09 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":12,"x":0,"y":13,"i":1,"I":"%2"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"i":2,"I":"%1"}]}}"#) := rfl

example : fixturePrint (fixture02 ++ [.command (.split 0 .tb false none) false]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":12,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"i":2,"I":"%1"}]}}"#) := rfl

example : fixturePrint (fixture02 ++ [.command (.split 1 .tb true (some (.cells 8))) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"v","w":40,"h":25,"x":41,"y":0,"c":[{"t":"p","w":40,"h":8,"x":41,"y":0,"i":1,"I":"%2"},{"t":"p","w":40,"h":16,"x":41,"y":9,"i":2,"I":"%1"}]}]}}"#) := rfl

example : fixturePrint (fixture04 ++ [.command (.split 1 .lr false none) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":12,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"h","w":81,"h":12,"x":0,"y":13,"c":[{"t":"p","w":40,"h":12,"x":0,"y":13,"i":1,"I":"%1"},{"t":"p","w":40,"h":12,"x":41,"y":13,"i":2,"I":"%2"}]}]}}"#) := rfl

example : fixturePrint fixture13 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":12,"x":0,"y":13,"i":1,"I":"%2"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"a":true,"i":2,"I":"%1"}]}}"#) := rfl

example : fixturePrint fixture14 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":12,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":0,"i":2,"I":"%1"}]}}"#) := rfl

example : fixturePrint fixture15 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":12,"x":0,"y":13,"l":0,"i":1,"I":"%2"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":1,"i":2,"I":"%1"}]}}"#) := rfl

example : fixturePrint (fixture14 ++ [.command (.swap 0 1) false]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"a":true,"i":0,"I":"%1"},{"t":"p","w":40,"h":12,"x":0,"y":13,"l":0,"i":1,"I":"%2"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":1,"i":2,"I":"%0"}]}}"#) := rfl

example : fixturePrint (fixture14 ++ [.command (.swap 0 2) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%2"},{"t":"p","w":40,"h":12,"x":0,"y":13,"a":true,"i":1,"I":"%0"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":1,"i":2,"I":"%1"}]}}"#) := rfl

example : fixturePrint (fixture14 ++ [.command (.swap 2 0) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"a":true,"i":0,"I":"%2"},{"t":"p","w":40,"h":12,"x":0,"y":13,"l":0,"i":1,"I":"%0"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":1,"i":2,"I":"%1"}]}}"#) := rfl

example : fixturePrint (fixture14 ++ [.command (.rotate .down) false]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%1"},{"t":"p","w":40,"h":12,"x":0,"y":13,"a":true,"i":1,"I":"%0"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":0,"i":2,"I":"%2"}]}}"#) := rfl

example : fixturePrint (fixture14 ++ [.command (.rotate .up) false]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"v","w":40,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%2"},{"t":"p","w":40,"h":12,"x":0,"y":13,"a":true,"i":1,"I":"%1"}]},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":1,"i":2,"I":"%0"}]}}"#) := rfl

example : fixturePrint (fixture15 ++ [.command (.kill 0) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":0,"I":"%2"},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}"#) := rfl

example : fixturePrint (fixture14 ++ [.command (.kill 1) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":81,"h":12,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]}}"#) := rfl

example : fixturePrint (fixture09 ++ [.command (.kill 0) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":0,"I":"%2"},{"t":"p","w":40,"h":25,"x":41,"y":0,"i":1,"I":"%1"}]}}"#) := rfl

example : fixturePrint (fixture02 ++ [.command (.resizeTo 0 .lr (.cells 30)) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":30,"h":25,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":50,"h":25,"x":31,"y":0,"i":1,"I":"%1"}]}}"#) := rfl

example : fixturePrint (fixture02 ++ [.command (.window 85 27) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":85,"h":27,"x":0,"y":0,"c":[{"t":"p","w":42,"h":27,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":42,"h":27,"x":43,"y":0,"i":1,"I":"%1"}]}}"#) := rfl

set_option maxRecDepth 32768 in
example : fixturePrint (fixture14 ++ [.command (.preset .evenVertical) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":8,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":81,"h":8,"x":0,"y":9,"a":true,"i":1,"I":"%2"},{"t":"p","w":81,"h":7,"x":0,"y":18,"l":0,"i":2,"I":"%1"}]}}"#) := by decide

set_option maxRecDepth 32768 in
example : fixturePrint (fixture14 ++ [.command (.preset (Preset.next none)) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":27,"h":25,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":26,"h":25,"x":28,"y":0,"a":true,"i":1,"I":"%2"},{"t":"p","w":26,"h":25,"x":55,"y":0,"l":0,"i":2,"I":"%1"}]}}"#) := by decide

set_option maxRecDepth 32768 in
example : fixturePrint (fixture14 ++ [.command (.preset (Preset.previous none)) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"h","w":81,"h":12,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":12,"x":41,"y":0,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":81,"h":12,"x":0,"y":13,"l":0,"i":2,"I":"%1"}]}}"#) := by decide

example : fixturePrint (fixture06 ++ [.command (.spread 1) true]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":0,"I":"%1"},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":0,"i":1,"I":"%0"}]}}"#) := rfl

example : fixturePrint (fixture02 ++ [.command (.splitFull .tb true (some (.cells 5))) false]) 0 =
    some (fixtureChars r#"{"V":2,"L":{"t":"v","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":81,"h":5,"x":0,"y":0,"a":true,"i":0,"I":"%2"},{"t":"h","w":81,"h":19,"x":0,"y":6,"c":[{"t":"p","w":40,"h":19,"x":0,"y":6,"l":0,"i":1,"I":"%0"},{"t":"p","w":40,"h":19,"x":41,"y":6,"i":2,"I":"%1"}]}]}}"#) := rfl

example : fixturePrint fixture02 5 =
    some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":5,"I":"%0"},{"t":"p","w":40,"h":25,"x":41,"y":0,"i":6,"I":"%1"}]}}"#) := rfl

example : let l := (Focus.run 81 25 fixture02).1
    let f : Focus := ⟨0, [0, 1]⟩
    f.active ∈ f.last ∧
      LayoutV2.printChars l f 0 =
        some (fixtureChars r#"{"V":2,"L":{"t":"h","w":81,"h":25,"x":0,"y":0,"c":[{"t":"p","w":40,"h":25,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":25,"x":41,"y":0,"l":1,"i":1,"I":"%1"}]}}"#) := by decide

example : let l := Layout.init 80 24
    let root := Cell.node .tb 80 24 [.pane 0 80 24, .node .lr 80 0 []]
    printV2 { l with root } (Focus.init l) 0 = none := by decide

example : let l := Layout.init 80 24
    printV2 { l with paneOrder := some [] } (Focus.init l) 0 = none := by decide

end Tmuxspec
