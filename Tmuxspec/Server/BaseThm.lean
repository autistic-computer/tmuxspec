import Tmuxspec.Server.Base
import Tmuxspec.Server.BaseExample
import Tmuxspec.Find.ValidThm

namespace Tmuxspec.Server

theorem initial_wellFormed (g : Given) (startup : Options.Startup) :
    WellFormed (initial g startup) := by
  refine ⟨?_, ?_, ⟨List.Perm.nil, List.Perm.nil, List.Perm.nil⟩⟩
  all_goals constructor <;> simp [initial, paneOwners]

@[simp] theorem findWindow_paneIds (g : Given) (st : State) (w : Window) :
    (findWindow g st w).panes.map Find.Pane.id = w.panes.map Pane.id := by
  simp [findWindow, Function.comp_def]

@[simp] theorem findWindow_zIndex (g : Given) (st : State) (w : Window) :
    (findWindow g st w).zIndex = w.layout.root.paneIds := rfl

theorem toFind_paneIds (g : Given) (st : State) :
    ((Find.Resolution.ownedPanes (toFind g st)).map (·.2.id)) =
      (paneOwners st.windows).map Prod.fst := by
  simp [Find.Resolution.ownedPanes, toFind, paneOwners, List.flatMap_map,
    Function.comp_def, List.map_flatMap, List.map_map]

structure FindBounds (g : Given) (st : State) : Prop where
  counters : st.nextSession ≤ 2 ^ 32 ∧ st.nextWindow ≤ 2 ^ 32 ∧ st.nextPane ≤ 2 ^ 32
  links : ∀ s ∈ st.sessions, ∀ l ∈ s.links, l.index ≤ 2147483647
  attached : ∀ s ∈ st.sessions, s.attached ≤ 4294967295
  windows : ∀ w ∈ st.windows,
    w.layout.root.sx ≤ 4294967295 ∧ w.layout.root.sy ≤ 4294967295 ∧
      (findWindow g st w).paneBaseIndex ≤ 65535
  panes : ∀ w ∈ st.windows, ∀ p ∈ (findWindow g st w).panes,
    p.activePoint ≤ 4294967295 ∧ Find.Resolution.rectInRange p.raw ∧
      Find.Resolution.rectInRange p.full

structure FindStrings (st : State) : Prop where
  sessions : ∀ s ∈ st.sessions, 0 ∉ s.name
  windows : ∀ w ∈ st.windows, 0 ∉ w.name
  panes : ∀ w ∈ st.windows, ∀ p ∈ w.panes, 0 ∉ p.tty
  clients : ∀ c ∈ st.clients, 0 ∉ c.name ∧ 0 ∉ c.tty ∧ ∀ text, c.tmuxPane = some text → 0 ∉ text

theorem mem_toFind_panes {g : Given} {st : State} {wp : Find.Window × Find.Pane}
    (h : wp ∈ Find.Resolution.ownedPanes (toFind g st)) :
    ∃ w ∈ st.windows, wp.1 = findWindow g st w ∧ wp.2 ∈ (findWindow g st w).panes := by
  obtain ⟨fw, hw, hp⟩ := List.mem_flatMap.mp h
  change fw ∈ st.windows.map (findWindow g st) at hw
  obtain ⟨w, wm, eq⟩ := List.mem_map.mp hw
  subst fw
  change wp ∈ (findWindow g st w).panes.map (fun p => (findWindow g st w, p)) at hp
  obtain ⟨p, pm, eq⟩ := List.mem_map.mp hp
  subst wp
  exact ⟨w, wm, rfl, pm⟩

theorem toFind_wellFormed {g : Given} {st : State} (wf : WellFormed st)
    (bounds : FindBounds g st) (strings : FindStrings st) : Find.WellFormed (toFind g st) := by
  constructor
  · simpa [toFind, findSession, List.map_map, Function.comp_def] using wf.sessionIds
  · simpa [toFind, findWindow, Find.windowOf, List.map_map, Function.comp_def] using wf.windowIds
  · rw [toFind_paneIds]
    exact wf.paneIds
  · simpa [toFind, findSession, List.pairwise_map] using wf.sessionOrder
  · intro fs hfs
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hfs
    simpa [findSession, findWinlink, List.pairwise_map] using (wf.sessionsValid s hs).linkOrder
  · intro fs hfs fl hfl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hfs
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hfl
    obtain ⟨w, hw, eq⟩ := wf.linkWindows s hs l hl
    exact ⟨findWindow g st w, List.mem_map_of_mem hw, eq⟩
  · intro fs hfs
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hfs
    obtain ⟨l, hl, eq⟩ := (wf.sessionsValid s hs).currentLink
    exact ⟨findWinlink l, List.mem_map_of_mem hl, congrArg some eq.symm⟩
  · intro fs hfs
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hfs
    refine ⟨(wf.sessionsValid s hs).lastWindows.1, ?_⟩
    intro i hi
    obtain ⟨l, hl, eq⟩ := (wf.sessionsValid s hs).lastWindows.2 i hi
    exact ⟨findWinlink l, List.mem_map_of_mem hl, eq⟩
  · intro fw hfw
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hfw
    have hm := (wf.windowsValid w hw).activePane
    rw [← findWindow_paneIds g st w] at hm
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp hm
    exact ⟨p, hp, congrArg some eq.symm⟩
  · intro fw hfw
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hfw
    obtain ⟨nd, hall⟩ := (wf.windowsValid w hw).lastPanes
    refine ⟨nd, fun i hi => ?_⟩
    rw [findWindow_paneIds]
    exact hall i hi
  · intro fw hfw i
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hfw
    exact fun h => nomatch h
  · intro fw hfw
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hfw
    rw [findWindow_zIndex, findWindow_paneIds, (wf.windowsValid w hw).paneOrder]
    exact (wf.windowsValid w hw).paneCells.symm
  · intro fc hfc id eq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hfc
    obtain ⟨s, hs, eq⟩ := wf.clientSessions c hc id eq
    exact ⟨findSession s, List.mem_map_of_mem hs, eq⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro fs hfs
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hfs
      have hb := wf.sessionBound s hs
      have maxId := bounds.counters.1
      change s.id ≤ 4294967295
      omega
    · intro fw hfw
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hfw
      have hb := wf.windowBound w hw
      have maxId := bounds.counters.2.1
      change w.id ≤ 4294967295
      omega
    · intro wp hwp
      have hp := List.mem_map_of_mem (f := fun wp : Find.Window × Find.Pane => wp.2.id) hwp
      rw [toFind_paneIds] at hp
      have hb := wf.paneBound _ hp
      have maxId := bounds.counters.2.2
      change wp.2.id ≤ 4294967295
      omega
  · intro fs hfs fl hfl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hfs
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hfl
    exact bounds.links s hs l hl
  · intro fs hfs
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hfs
    exact bounds.attached s hs
  · intro fw hfw
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hfw
    exact bounds.windows w hw
  · intro wp hwp
    obtain ⟨w, hw, _, hp⟩ := mem_toFind_panes hwp
    exact bounds.panes w hw _ hp
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro fs hfs
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hfs
      exact strings.sessions s hs
    · intro fw hfw
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hfw
      exact strings.windows w hw
    · intro wp hwp
      obtain ⟨w, hw, _, hp⟩ := mem_toFind_panes hwp
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp hp
      have tty : wp.2.tty = p.tty := congrArg Find.Pane.tty eq.symm
      rw [tty]
      exact strings.panes w hw p hp
    · intro fc hfc
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hfc
      exact strings.clients c hc

structure TargetExists (st : State) (target : Find.FindState) : Prop where
  witness : ∃ s ∈ st.sessions, ∃ l ∈ s.links, ∃ w ∈ st.windows, ∃ p ∈ w.panes,
    target.session = some s.id ∧ target.link = some ⟨s.id, l.index⟩ ∧
    target.window = some w.id ∧ w.id = l.window ∧ target.pane = some p.id

theorem targetExists_of_validState {g : Given} {st : State} {target : Find.FindState}
    (valid : Find.validState (toFind g st) target = true) : TargetExists st target := by
  open Find.Resolution in
  unfold Find.validState at valid
  split at valid
  next sid ref wid pid hs hr hw hp =>
    simp only [Bool.and_eq_true_iff, and_assoc] at valid
    obtain ⟨same, hl, hwp⟩ := valid
    have same : ref.session = sid := by simpa using same
    cases hsession : Find.Resolution.sessionById (toFind g st) sid with
    | none => simp [hsession, Option.any] at hl
    | some fs =>
      cases hlink : Find.Resolution.linkAt fs ref.index with
      | none => simp [hsession, hlink, Option.any] at hl
      | some fl =>
        cases hwindow : Find.Resolution.windowById (toFind g st) wid with
        | none => simp [hwindow, Option.any] at hwp
        | some fw =>
          have linked : fl.window = wid := by simpa [hsession, hlink, Option.any] using hl
          have hasPane : windowHasPane fw pid = true := by simpa [hwindow, Option.any] using hwp
          obtain ⟨s, sm, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hsession)
          obtain ⟨l, lm, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hlink)
          obtain ⟨w, wm, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hwindow)
          have sidEq : s.id = sid := by simpa [findSession] using List.find?_some hsession
          have idxEq : l.index = ref.index := by simpa [findWinlink] using List.find?_some hlink
          have widEq : w.id = wid := by
            simpa [findWindow, Find.windowOf] using List.find?_some hwindow
          have paneMem : pid ∈ (findWindow g st w).panes.map Find.Pane.id := by
            unfold windowHasPane at hasPane
            obtain ⟨p, ph, eq⟩ := List.any_eq_true.mp hasPane
            exact List.mem_map.mpr ⟨p, ph, by simpa using eq⟩
          rw [findWindow_paneIds] at paneMem
          obtain ⟨p, pm, rfl⟩ := List.mem_map.mp paneMem
          have refEq : ref = ⟨s.id, l.index⟩ := by cases ref; simp_all
          exact ⟨s, sm, l, lm, w, wm, p, pm, by simpa [sidEq] using hs,
            by simpa [refEq] using hr, by simpa [widEq] using hw,
            widEq.trans linked.symm, hp⟩
  next => contradiction

theorem resolveTarget_valid {g : Given} {st : State} {inv : Invocation} {input : Option Bytes}
    {type : Find.FindType} {flags : Find.Flags} {target : Find.FindState}
    (wf : WellFormed st) (bounds : FindBounds g st) (strings : FindStrings st)
    (sound : Find.GivenSound g.find (toFind g st))
    (found : resolveTarget g st inv input type flags = .found target)
    (noIndex : flags.windowIndex = false) (ordinary : Find.isClientTarget input = false) :
    TargetExists st target :=
  targetExists_of_validState
    (Find.resolve_found_valid (toFind_wellFormed wf bounds strings) sound found noIndex ordinary)

end Tmuxspec.Server
