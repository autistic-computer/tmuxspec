import Tmuxspec.Server.PanesThm
import Tmuxspec.Layout.IdsFacts
import Tmuxspec.Layout.BorderWf
import Tmuxspec.Layout.MinWidthSizeThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)
open Tmuxspec.LayoutIds

def paneRegistry (s : State) : List Nat :=
  (paneOwners s.windows).map Prod.fst

def TilingKept (s r : State) : Prop :=
  ∀ w ∈ r.windows, ∃ old ∈ s.windows, old.id = w.id ∧ (WF old.layout.root → WF w.layout.root)

theorem TilingKept.trans {s u r : State} (a : TilingKept s u) (b : TilingKept u r) :
    TilingKept s r := by
  intro w hw
  obtain ⟨mid, hm, hmId, hmRoot⟩ := b w hw
  obtain ⟨old, ho, hoId, hoRoot⟩ := a mid hm
  exact ⟨old, ho, hoId.trans hmId, hmRoot ∘ hoRoot⟩

theorem replaceWindow_tiling {st : State} {w updated : Window} (wf : WellFormed st)
    (member : w ∈ st.windows) (key : w.id = updated.id)
    (geometry : WF w.layout.root → WF updated.layout.root) :
    TilingKept st (replaceWindow st updated) := by
  intro new hn
  obtain ⟨old, ho, eq⟩ := List.mem_map.mp hn
  by_cases hi : old.id = updated.id
  · have hnew : updated = new := by simpa [hi] using eq
    rw [← hnew]
    have hold := same_of_mem_nodup_map wf.windowIds ho member (hi.trans key.symm)
    exact ⟨old, ho, hi, fun h => geometry (hold ▸ h)⟩
  · have hnew : old = new := by simpa [hi] using eq
    rw [← hnew]
    exact ⟨old, ho, rfl, id⟩

structure Preserves (s r : State) : Prop where
  wf : WellFormed s → WellFormed r
  panes : (paneRegistry r).Perm (paneRegistry s)
  geometry : TilingKept s r

theorem Preserves.refl (s : State) : Preserves s s :=
  ⟨id, .refl _, fun w hw => ⟨w, hw, rfl, fun h => h⟩⟩

theorem Preserves.trans {s u r : State} (a : Preserves s u) (b : Preserves u r) :
    Preserves s r := by
  exact ⟨b.wf ∘ a.wf, b.panes.trans a.panes, a.geometry.trans b.geometry⟩

theorem wellFormed_withKept {s : State} (k : List (Nat × Rect)) (wf : WellFormed s) :
    WellFormed { s with keptRects := k } :=
  ⟨{ wf.toRegistryWF with }, { wf.toReferencesMatch with }, { wf.optionsMatch with }⟩

theorem Preserves.withKept {s r : State} (p : Preserves s r) (k : List (Nat × Rect)) :
    Preserves s { r with keptRects := k } :=
  ⟨fun h => wellFormed_withKept k (p.wf h), p.panes, p.geometry⟩

theorem replace_metadata {st : State} {w : Window} (wf : WellFormed st)
    (valid : w.Valid)
    (same : ∀ old ∈ st.windows, old.id = w.id → w.panes.map Pane.id = old.panes.map Pane.id)
    (geometry : ∀ old ∈ st.windows, old.id = w.id → old.layout.root = w.layout.root) :
    Preserves st (replaceWindow st w) := by
  have perms : ∀ old ∈ st.windows, old.id = w.id →
      (w.panes.map Pane.id).Perm (old.panes.map Pane.id) :=
    fun old ho hi => (same old ho hi) ▸ .refl _
  refine ⟨fun _ => replaceWindow_samePanes_wellFormed wf valid perms,
    replace_preserves_pane_ids perms, ?_⟩
  intro new hn
  obtain ⟨old, ho, eq⟩ := List.mem_map.mp hn
  by_cases hi : old.id = w.id
  · have hw : w = new := by simpa [hi] using eq
    rw [← hw]
    exact ⟨old, ho, hi, fun tiled => geometry old ho hi ▸ tiled⟩
  · have he : old = new := by simpa [hi] using eq
    rw [← he]
    exact ⟨old, ho, rfl, fun h => h⟩

theorem replace_metadata_of_mem {st : State} {old w : Window} (wf : WellFormed st)
    (live : old ∈ st.windows) (key : w.id = old.id) (valid : w.Valid)
    (panes : w.panes.map Pane.id = old.panes.map Pane.id) (root : old.layout.root = w.layout.root) :
    Preserves st (replaceWindow st w) := by
  apply replace_metadata wf valid <;> intro other hm hi
  all_goals
    have eq := same_of_mem_nodup_map wf.windowIds hm live (hi.trans key)
    subst other
    assumption

theorem modifyPane_valid {w : Window} (wf : w.Valid) {pane : Nat} {f : Pane → Pane}
    (same : ∀ p, (f p).id = p.id) : (modifyPane w pane f).Valid := by
  have ids := modifyPane_ids w pane f same
  exact ⟨wf.layoutHasPane, ids.trans wf.paneOrder, wf.paneCells,
    ids.symm ▸ wf.activePane, ⟨wf.lastPanes.1, fun i hi => by
      rw [ids]
      exact wf.lastPanes.2 i hi⟩⟩

theorem modifyPane_preserves {st : State} {w : Window} {pane : Nat} {f : Pane → Pane}
    (wf : WellFormed st) (live : w ∈ st.windows) (same : ∀ p, (f p).id = p.id) :
    Preserves st (replaceWindow st (modifyPane w pane f)) :=
  replace_metadata_of_mem wf live rfl (modifyPane_valid (wf.windowsValid w live) same)
    (modifyPane_ids w pane f same) rfl

theorem modifyTree_keys (w : Options.World) (node : Options.Node) (f : Options.Tree → Options.Tree) :
    let next := Options.modifyTree w node f
    next.sessions.map Prod.fst = w.sessions.map Prod.fst ∧
      next.windows.map Prod.fst = w.windows.map Prod.fst ∧
      (next.panes.map fun p => (p.id, p.window)) = (w.panes.map fun p => (p.id, p.window)) := by
  cases node
  case session =>
    refine ⟨?_, rfl, rfl⟩
    simp only [Options.modifyTree, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro p _
    split <;> rfl
  case window =>
    refine ⟨rfl, ?_, rfl⟩
    simp only [Options.modifyTree, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro p _
    split <;> rfl
  case pane =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [Options.modifyTree, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro p _
    split <;> rfl
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem modifyTree_preserves (st : State) (node : Options.Node) (f : Options.Tree → Options.Tree) :
    Preserves st { st with options := Options.modifyTree st.options node f } := by
  refine ⟨?_, .refl _, fun w hw => ⟨w, hw, rfl, fun h => h⟩⟩
  intro wf
  obtain ⟨sessions, windows, panes⟩ := modifyTree_keys st.options node f
  apply registry_with_options wf.toRegistryWF wf.toReferencesMatch
  exact ⟨sessions.symm ▸ wf.optionsMatch.sessions, windows.symm ▸ wf.optionsMatch.windows,
    panes.symm ▸ wf.optionsMatch.panes⟩

theorem setOption_preserves (st : State) (node : Options.Node) (name : Bytes) (value : Options.Scalar) :
    Preserves st (setOption st node name value) := by
  unfold setOption Options.options_remove Options.options_replace
  let remove : Options.Tree → Options.Tree := fun tree => ⟨tree.entries.filter (fun e => e.name != name)⟩
  let next : State := { st with options := Options.modifyTree st.options node remove }
  exact (modifyTree_preserves st node _).trans (modifyTree_preserves next node _)

theorem assignStyle_preserves (st : State) (id : Nat) (style : Bytes) :
    Preserves st (assignStyle st id style) :=
  (setOption_preserves st (.pane id) _ _).trans (setOption_preserves _ (.pane id) _ _)

theorem withWindow_prop {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {kind : Find.FindType} {k : Find.FindState → Window → Step} {P : State → Prop}
    (base : P st) (branch : ∀ t w, targetWindow st t = some w → P (k t w).state) :
    P (withWindow g st inv cmd kind k).state := by
  unfold withWindow withTarget
  split
  · rename_i t _
    cases h : targetWindow st t with
    | none => simpa only [h, silentError] using base
    | some w => simpa only [h] using branch t w h
  · unfold failedTarget
    split <;> exact base
  · exact base

theorem targetWindow_mem {st : State} {t : Find.FindState} {w : Window}
    (h : targetWindow st t = some w) : w ∈ st.windows := by
  cases ht : t.window with
  | none => simp [targetWindow, ht] at h
  | some wid =>
    have h : windowById st wid = some w := by simpa [targetWindow, ht] using h
    exact List.mem_of_find?_eq_some h

theorem findMark_valid {st : State} {m : Mark} {t : Find.FindState}
    (hm : st.marked = some m) (h : findMark st = some t) :
    MarkValid st.sessions st.windows m := by
  unfold findMark at h
  simp only [hm, Option.orElse_some] at h
  cases hs : sessionById st m.session with
  | none => simp [hm, hs] at h
  | some s =>
    cases hl : linkAt s m.index with
    | none => simp [hm, hs, hl] at h
    | some l =>
      cases hw : windowById st l.window with
      | none => simp [hm, hs, hl, hw] at h
      | some w =>
        cases hp : paneIn w m.pane with
        | none => simp [hm, hs, hl, hw, hp] at h
        | some p =>
          exact ⟨s, List.mem_of_find?_eq_some hs, l, List.mem_of_find?_eq_some hl,
            w, List.mem_of_find?_eq_some hw, by simpa using List.find?_some hs,
            by simpa using List.find?_some hl, by simpa using List.find?_some hw,
            List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp⟩⟩

theorem findDisplacedMark_valid {st : State} {m : Mark}
    (found : findDisplacedMark st = some m) : MarkValid st.sessions st.windows m := by
  unfold findDisplacedMark at found
  cases stored : st.displacedMark with
  | none => simp [stored, bind, Option.bind] at found
  | some mark =>
    cases session : sessionById st mark.session with
    | none => simp [stored, session, bind, Option.bind] at found
    | some s =>
      cases slot : displacedLink s mark with
      | none => simp [stored, session, slot, bind, Option.bind] at found
      | some l =>
        by_cases window : l.window = mark.window
        · cases lookup : windowById st mark.window with
          | none => simp [stored, session, slot, window, lookup, bind, Option.bind] at found
          | some w =>
            cases pane : paneIn w mark.pane with
            | none => simp [stored, session, slot, window, lookup, pane, bind, Option.bind] at found
            | some p =>
              simp [stored, session, slot, window, lookup, pane, bind, Option.bind] at found
              subst m
              have linked : l ∈ s.links := by
                unfold displacedLink at slot
                split at slot
                · cases slot
                · exact List.mem_of_find?_eq_some slot
              have wid : w.id = mark.window := by simpa using List.find?_some lookup
              have pid : p.id = mark.pane := by simpa using List.find?_some pane
              exact ⟨s, List.mem_of_find?_eq_some session, l, linked,
                w, List.mem_of_find?_eq_some lookup, rfl, rfl, wid.trans window.symm,
                pid ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some pane)⟩
        · simp [stored, session, slot, window, bind, Option.bind] at found

example :
    let back := sequence [["swap-pane", "-s", "%0", "-t", "%1"]] afterMarkedSwap.state
    MarkValid back.state.sessions back.state.windows ⟨0, 0, 0⟩ := by
  apply findDisplacedMark_valid
  simp only [afterMarkedSwap, beforeMarkedSwap]
  checkPaneSequence

theorem updateMarkFields_preserves (st : State) (mark : Option Mark)
    (displacedMark : Option DisplacedMark)
    (valid : ∀ m, mark = some m → MarkValid st.sessions st.windows m) :
    Preserves st { st with marked := mark, displacedMark } :=
  ⟨fun wf => { wf with markedPane := valid, optionsMatch := { wf.optionsMatch with } },
    .refl _, fun w hw => ⟨w, hw, rfl, fun h => h⟩⟩

theorem displacePaneMark_provenance (st : State) (source target : Nat) (stored : DisplacedMark) :
    (displacePaneMark st source target).displacedMark = some stored →
      st.displacedMark = some stored ∨
        ∃ mark session link,
          st.marked = some mark ∧ (mark.pane = source ∨ mark.pane = target) ∧
          sessionById st mark.session = some session ∧ linkAt session mark.index = some link ∧
          stored = ⟨mark.session, session.id, session.linkGeneration,
            winlinkBirth session link.index, link.window, mark.pane⟩ := by
  cases active : st.marked with
  | none => simp [displacePaneMark, active]
  | some mark =>
    by_cases swapped : mark.pane = source ∨ mark.pane = target
    · cases session : sessionById st mark.session with
      | none => simp [displacePaneMark, saveDisplacedMark, active, Option.filter, swapped, bind, Option.bind, session]
      | some s =>
        cases slot : linkAt s mark.index with
        | none => simp [displacePaneMark, saveDisplacedMark, active, Option.filter, swapped, bind, Option.bind, session, slot]
        | some l =>
          intro h
          simp [displacePaneMark, saveDisplacedMark, active, Option.filter, swapped, bind, Option.bind, session, slot] at h
          exact .inr ⟨mark, s, l, rfl, swapped, session, slot, h.symm⟩
    · simp [displacePaneMark, active, Option.filter, swapped]

theorem relinkPaneMark_provenance (st : State) (source target fromIndex toIndex : Nat)
    (stored : DisplacedMark) :
    (relinkPaneMark st source target fromIndex toIndex).displacedMark = some stored →
      st.displacedMark = some stored ∨
        ∃ prior session link,
          Sessions.trackedMark st = some prior ∧ prior.link = ⟨source, fromIndex⟩ ∧
          sessionById st target = some session ∧ linkAt session toIndex = some link ∧
          stored = ⟨prior.origin, session.id, session.linkGeneration,
            winlinkBirth session link.index, prior.window, prior.pane⟩ := by
  unfold relinkPaneMark
  dsimp only
  split
  · exact Or.inl
  · cases tracked : Sessions.trackedMark st with
    | none => simp
    | some prior =>
      by_cases oldLink : prior.link = ⟨source, fromIndex⟩
      · cases session : sessionById st target with
        | none => simp [Option.filter, oldLink, bind, Option.bind, saveDisplacedLink, session]
        | some s =>
          cases slot : linkAt s toIndex with
          | none => simp [Option.filter, oldLink, bind, Option.bind, saveDisplacedLink, session, slot]
          | some l =>
            intro h
            simp [Option.filter, oldLink, bind, Option.bind, saveDisplacedLink, session, slot] at h
            exact .inr ⟨prior, s, l, rfl, oldLink, rfl, slot, h.symm⟩
      · simp [Option.filter, oldLink, bind, Option.bind]

theorem displacedMark_removal (st : State) (session index window pane : Nat) :
    (removeSession st session).displacedMark = st.displacedMark ∧
    (Sessions.clearLinkMark st session index).displacedMark = st.displacedMark ∧
    (removeWindow st window).displacedMark =
      st.displacedMark.filter (fun mark => (windowById st window).all fun w => (paneIn w mark.pane).isNone) ∧
    (clearPaneMark st pane).displacedMark = st.displacedMark.filter (·.pane != pane) := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  unfold removeWindow
  cases stored : st.displacedMark with
  | none => rfl
  | some mark =>
    cases windowById st window with
    | none => rfl
    | some w => cases found : paneIn w mark.pane <;> simp [Option.filter, Option.any, Option.all, found]

theorem findDisplacedMark_exact (st : State) (mark : Mark) :
    findDisplacedMark st = some mark ↔
      ∃ stored session link window pane,
        st.displacedMark = some stored ∧ sessionById st stored.session = some session ∧
        displacedLink session stored = some link ∧ link.window = stored.window ∧
        windowById st stored.window = some window ∧ paneIn window stored.pane = some pane ∧
        mark = ⟨session.id, link.index, stored.pane⟩ := by
  constructor
  · intro found
    unfold findDisplacedMark at found
    cases stored : st.displacedMark with
    | none => simp [stored, bind, Option.bind] at found
    | some record =>
      cases session : sessionById st record.session with
      | none => simp [stored, session, bind, Option.bind] at found
      | some s =>
        cases slot : displacedLink s record with
        | none => simp [stored, session, slot, bind, Option.bind] at found
        | some l =>
          by_cases owner : l.window = record.window
          · cases window : windowById st record.window with
            | none => simp [stored, session, slot, owner, window, bind, Option.bind] at found
            | some w =>
              cases pane : paneIn w record.pane with
              | none => simp [stored, session, slot, owner, window, pane, bind, Option.bind] at found
              | some p =>
                simp [stored, session, slot, owner, window, pane, bind, Option.bind] at found
                exact ⟨record, s, l, w, p, rfl, session, slot, owner, window, pane, found.symm⟩
          · simp [stored, session, slot, owner, bind, Option.bind] at found
  · rintro ⟨record, s, l, w, p, stored, session, slot, owner, window, pane, rfl⟩
    simp [findDisplacedMark, stored, session, slot, owner, window, pane, bind, Option.bind]

example :
    let swapped := afterMarkedSwap.state
    let moved := sequence [["break-pane", "-ds", "%1", "-t", "s:5"]] swapped
    swapped.displacedMark = some ⟨0, 0, 0, .inl 0, 0, 0⟩ ∧
      (swapped.displacedMark.map (fun m => (m.session, m.window, m.pane))) =
        (moved.state.displacedMark.map (fun m => (m.session, m.window, m.pane))) ∧
      (removeSession swapped 0).displacedMark = swapped.displacedMark ∧
      (Sessions.clearLinkMark swapped 0 0).displacedMark = swapped.displacedMark ∧
      (removeWindow swapped 1).displacedMark = none ∧ (clearPaneMark swapped 0).displacedMark = none := by
  simp only [afterMarkedSwap, beforeMarkedSwap]
  checkPaneSequence

example : WellFormed { beforeMarkedSwap with displacedMark := afterMarkedSwap.state.displacedMark } :=
  (updateMarkFields_preserves beforeMarkedSwap beforeMarkedSwap.marked afterMarkedSwap.state.displacedMark
    beforeMarkedSwap_wellFormed.markedPane).wf beforeMarkedSwap_wellFormed

theorem updateMark_preserves (st : State) (mark : Option Mark)
    (valid : ∀ m, mark = some m → MarkValid st.sessions st.windows m) :
    Preserves st { st with marked := mark } :=
  updateMarkFields_preserves st mark st.displacedMark valid

theorem clearPaneMark_preserves (st : State) (pane : Nat) : Preserves st (clearPaneMark st pane) := by
  unfold clearPaneMark
  refine ⟨fun wf => { wf with markedPane := ?_, optionsMatch := { wf.optionsMatch with } },
    .refl _, fun w hw => ⟨w, hw, rfl, fun h => h⟩⟩
  exact fun m hm => wf.markedPane m (Option.eq_some_of_filter_eq_some hm)

theorem changeMark_preserves (st : State) (cmd : Command) (t : Find.FindState) (id : Nat) :
    Preserves st (changeMark st cmd t id).state := by
  cases hl : t.link with
  | none => simpa [changeMark, hl, silentError] using Preserves.refl st
  | some link =>
    unfold changeMark
    rw [hl]
    dsimp only
    let mark : Mark := ⟨link.session, link.index, id⟩
    by_cases remove : (has cmd 'M' || (st.marked.orElse fun () => findDisplacedMark st) == some mark) = true
    · rw [if_pos remove]
      simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false, success]
      exact updateMarkFields_preserves st none none (by simp)
    · rw [if_neg remove]
      let next := { st with marked := some mark, displacedMark := none }
      cases h : findMark next with
      | none =>
        simp only [show findMark { st with marked := some mark, displacedMark := none } =
          none from h, Option.isSome_some, Option.isNone_none, Bool.and_self, ite_true]
        exact Preserves.refl st
      | some target =>
        simp only [show findMark { st with marked := some mark, displacedMark := none } =
          some target from h, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false, success]
        exact updateMarkFields_preserves st (some mark) none
          (fun _ hm => findMark_valid (st := next) hm h)

theorem selectId_preserves {st : State} {w : Window} {t : Find.FindState} {id : Nat}
    {hook clearZoom : Bool} (wf : WellFormed st) (live : w ∈ st.windows)
    (pane : id ∈ w.panes.map Pane.id) : Preserves st (selectId st t w id hook clearZoom).state := by
  by_cases same : id = w.focus.active
  · simpa [selectId, same, success] using Preserves.refl st
  · have hb : (id == w.focus.active) = false := by simpa using same
    let next := (freshActivePoint st).2
    let updated := modifyPane w id fun p => { p with activePoint := st.nextActivePoint }
    let selected : Window := { updated with focus := w.focus.select id, zoom := if clearZoom then none else w.zoom }
    have h : (selectId st t w id hook clearZoom).state = replaceWindow next selected := by
      simp [selectId, activate, hb, success, next, updated, selected, modifyPane, freshActivePoint]
    have ids : selected.panes.map Pane.id = w.panes.map Pane.id := modifyPane_ids w id _ (fun _ => rfl)
    have p : Preserves next (replaceWindow next selected) := by
      apply replace_metadata_of_mem (w := selected) (freshActivePoint_wellFormed wf) live rfl _ ids rfl
      have v := selectFocus_valid (wf.windowsValid w live) pane
      exact ⟨v.layoutHasPane, ids.trans v.paneOrder, v.paneCells, ids.symm ▸ v.activePane,
        ⟨v.lastPanes.1, fun i hi => ids.symm ▸ v.lastPanes.2 i hi⟩⟩
    rw [h]
    exact (show Preserves st next from
      ⟨freshActivePoint_wellFormed, .refl _, fun w hw => ⟨w, hw, rfl, fun h => h⟩⟩).trans p

theorem inputControl_preserves {st : State} {w : Window} {cmd : Command} {id : Nat} {r : Step}
    (wf : WellFormed st) (live : w ∈ st.windows) (h : inputControl st w cmd id = some r) :
    Preserves st r.state := by
  unfold inputControl at h
  split at h
  · cases h
    exact modifyPane_preserves wf live (fun _ => rfl)
  · contradiction

theorem lastId_live {w : Window} {id : Nat} (wf : w.Valid) (h : lastId w = some id) :
    id ∈ w.panes.map Pane.id := by
  unfold lastId at h
  cases hlast : w.focus.last.head? with
  | some i =>
    have eq : i = id := by simpa [hlast] using h
    exact eq ▸ wf.lastPanes.2 i (List.mem_of_head? hlast)
  | none =>
    simp only [hlast, Option.or] at h
    split at h
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      exact List.mem_map_of_mem (List.mem_of_find?_eq_some hp)
    · contradiction

theorem lastSelection_preserves {st : State} {w : Window} (cmd : Command) (t : Find.FindState)
    (wf : WellFormed st) (live : w ∈ st.windows) : Preserves st (lastSelection st cmd t w).state := by
  unfold lastSelection
  split
  · exact Preserves.refl _
  · rename_i id h
    cases hc : inputControl st w cmd id with
    | none => exact selectId_preserves wf live (lastId_live (wf.windowsValid w live) h)
    | some r => exact inputControl_preserves wf live hc

theorem lastPane_preserves (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) : Preserves st (lastPane g st inv cmd).state := by
  apply withWindow_prop (Preserves.refl _) _
  intro t w hw
  exact lastSelection_preserves cmd t wf (targetWindow_mem hw)

theorem selectPane_preserves (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) : Preserves st (selectPane g st inv cmd).state := by
  apply withWindow_prop (Preserves.refl _) _
  intro t w hw
  have live := targetWindow_mem hw
  simp only [Id.run, pure, Id.instMonad]
  split
  · exact lastSelection_preserves cmd t wf live
  cases hi : t.pane with
  | none => simp [hi, silentError]; exact Preserves.refl _
  | some id =>
    simp only [hi]
    split
    · exact changeMark_preserves _ _ _ _
    let styled := (flag cmd 'P').elim st (assignStyle st id)
    have style : Preserves st styled := by
      cases hp : flag cmd 'P' with
      | none => exact (by simpa [styled, hp] using Preserves.refl st)
      | some p => exact (by simpa [styled, hp] using assignStyle_preserves st id p)
    have styledWf := style.wf wf
    have hw' : w ∈ styled.windows := by
      cases hp : flag cmd 'P' <;> simpa [styled, hp, assignStyle, setString, setOption] using live
    split
    · exact style
    split
    next p _ =>
      split
      · exact style
      · rename_i present
        have hp : p ∈ w.panes.map Pane.id := by
          cases hPane : paneIn w p with
          | none => simp [hPane] at present
          | some pane =>
            exact List.mem_map.mpr ⟨pane, List.mem_of_find?_eq_some hPane,
              by simpa using List.find?_some hPane⟩
        split
        next r hi =>
          exact style.trans (inputControl_preserves styledWf hw' hi)
        next =>
          split
          next raw _ =>
            split
            next expanded _ =>
              split
              · exact style.trans (modifyPane_preserves styledWf hw' (fun _ => rfl))
              · exact style
            next => exact Preserves.refl _
          next => exact style.trans (selectId_preserves styledWf hw' hp)
    next => exact style

theorem forIn_keeps {α β : Type} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (P : β → Prop) (h : P init)
    (hf : ∀ x ∈ xs, ∀ b, P b → match f x b with | .done z | .yield z => P z) :
    P ((forIn xs init f : Id β).run) := by
  induction xs generalizing init with
  | nil => exact h
  | cons x xs ih =>
    rw [List.forIn_cons]
    have fx := hf x (by simp) init h
    cases e : f x init with
    | done next => simpa [e, Id.run, Bind.bind, Pure.pure, Id.instMonad] using fx
    | yield next =>
      simp only [e, Bind.bind, Id.instMonad]
      apply ih next
      · simpa [e, Id.run, Bind.bind, Pure.pure, Id.instMonad] using fx
      · intro x hx
        exact hf x (by simp [hx])

theorem listPanes_state (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    (listPanes g st inv cmd).state = st := by
  apply withWindow_prop (P := fun s => s = st) rfl _
  intro t w _
  simp only [Id.run, pure, Id.instMonad]
  split
  · rfl
  · split
    · split <;> rfl
    simp only [Bind.bind, Id.instMonad]
    generalize hLoop : (forIn (listLinks st cmd t) _ _ : Id (Option Step × List Bytes)) = loop
    have base : ∀ r, loop.1 = some r → r.state = st := by
      rw [← hLoop]
      apply forIn_keeps (P := fun b : Option Step × List Bytes => ∀ r, b.1 = some r → r.state = st)
      · simp
      · intro link _ b _
        rcases link with ⟨s, l⟩
        cases hWin : windowById st l.window with
        | none => simp [hWin]
        | some window =>
          simp only [hWin, Bind.bind]
          generalize hInner : (forIn
            (sortedPanes g st window ((flag cmd 'O').bind sortByName) (has cmd 'r'))
            _ _ : Id (Option Step × List Bytes)) = inner
          have hi : ∀ r, inner.1 = some r → r.state = st := by
            rw [← hInner]
            apply forIn_keeps (P := fun b : Option Step × List Bytes => ∀ r, b.1 = some r → r.state = st)
            · simp
            · intro pane _ b _
              generalize Sessions.withListLine inv window.panes.length = row
              let format := (flag cmd 'F').getD (listTemplate cmd)
              let target := linkTarget s l pane.id
              cases hFilter : flag cmd 'f' with
              | none =>
                cases hOut : g.expand st row target format <;>
                  simp [hFilter, target, format, hOut, outside]
              | some filter =>
                cases hIn : g.expand st row target filter with
                | none => simp [hFilter, target, hIn, outside]
                | some value =>
                  by_cases pass : formatTrue value = true
                  · cases hOut : g.expand st row target format <;>
                      simp [hFilter, target, format, hIn, pass, hOut, outside]
                  · simp [hFilter, target, hIn, pass]
          cases h : inner.1 with
          | none => simp
          | some r => simpa [h] using hi r h
    cases h : loop.1 with
    | none => simp [h, success]
    | some r => simpa [h] using base r h

theorem displayMessage_state (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    (displayMessage g st inv cmd).state = st := by
  unfold displayMessage
  simp only [Id.run, pure, Id.instMonad]
  repeat' first | rfl | split

structure ResizeFrom (before after : Layout) : Prop where
  paneIds : after.paneIds = before.paneIds
  cells : after.root.paneIds = before.root.paneIds
  geometry : WF before.root → WF after.root

theorem ResizeFrom.refl (l : Layout) : ResizeFrom l l := ⟨rfl, rfl, fun h => h⟩

theorem ResizeFrom.trans {a b c : Layout} (x : ResizeFrom a b) (y : ResizeFrom b c) :
    ResizeFrom a c :=
  ⟨y.paneIds.trans x.paneIds, y.cells.trans x.cells, y.geometry ∘ x.geometry⟩

theorem splitGeometry_paneIds (liveSize : Bool) (l : Layout) (extra : Nat := 0) :
    (splitGeometry liveSize l extra).paneIds = l.refit.paneIds := by
  unfold splitGeometry
  split
  · change l.paneOrder.getD l.root.paneIds = l.refit.paneOrder.getD l.refit.root.paneIds
    rw [refit_paneOrder, ids_refit]
  · change (l.refit extra).paneOrder.getD (l.refit extra).root.paneIds =
      l.refit.paneOrder.getD l.refit.root.paneIds
    rw [refit_paneOrder, refit_paneOrder, LayoutIds.ids_refit, ids_refit]

theorem splitGeometry_rootIds (liveSize : Bool) (l : Layout) (extra : Nat := 0) :
    (splitGeometry liveSize l extra).root.paneIds = l.refit.root.paneIds := by
  unfold splitGeometry
  split <;> simp [LayoutIds.ids_refit]

theorem manualRefit_paneOrder (g : Given) (st : State) (w : Window) (l : Layout) :
    (manualRefit g st w l).paneOrder = l.paneOrder := by
  unfold manualRefit
  split
  · rfl
  · split <;> rfl

theorem manualRefit_ids (g : Given) (st : State) (w : Window) (l : Layout) :
    (manualRefit g st w l).root.paneIds = l.root.paneIds := by
  unfold manualRefit
  split
  · rfl
  · split
    · rfl
    · exact ids_of_shape (shape_resizeWindowBorder _ _ _ _ _)

theorem manualRefit_wf (g : Given) (st : State) (w : Window) (l : Layout) (h : WF l.root) :
    WF (manualRefit g st w l).root := by
  unfold manualRefit
  split
  · exact h
  · split
    · exact h
    · exact wf_resizeWindowBorder _ _ _ _ _ h

theorem resizeStep_from (extra : Nat) (l : Layout) (cmd : Cmd) (kind : cmd.isResize = true) :
    ResizeFrom l (l.step cmd extra) := by
  have shape := Layout.step_resize_shape (extra := extra) l cmd kind
  have cells : (l.step cmd extra).root.paneIds = l.root.paneIds := ids_of_shape shape
  have order : (l.step cmd extra).paneOrder = l.paneOrder := step_paneOrder_resize extra l cmd kind
  refine ⟨?_, cells, fun h => wf_step_resize extra l cmd h kind⟩
  change (l.step cmd extra).paneOrder.getD (l.step cmd extra).root.paneIds =
    l.paneOrder.getD l.root.paneIds
  rw [order, cells]

theorem adjustBorder_paneIds (top : Bool) (height : Nat → Nat) (l : Layout) :
    (adjustBorder top height l).paneIds = l.paneIds ∧
      (adjustBorder top height l).root.paneIds = l.root.paneIds := by
  have hRoot : (adjustBorder top height l).root.paneIds = l.root.paneIds :=
    mapBorderHeight_paneIds top height l.root
  refine ⟨?_, hRoot⟩
  change l.paneOrder.getD (adjustBorder top height l).root.paneIds = l.paneOrder.getD l.root.paneIds
  rw [hRoot]

theorem resizeBorderStep_from (border : Option Bool) (layout : Layout) (cmd : Cmd)
    {extra : Nat} (kind : cmd.isResize = true) :
    ResizeFrom layout (resizeBorderStep border layout cmd extra) := by
  unfold resizeBorderStep
  cases border with
  | none => exact resizeStep_from extra layout cmd kind
  | some top =>
    dsimp only
    have hAdj (c : Cmd) (hc : c.isResize = true) :
        ResizeFrom layout
          { adjustBorder top (· + 1) ((adjustBorder top (· - 1) layout).step c extra) with
            manual := (layout.step cmd extra).manual } := by
      have hSub := adjustBorder_paneIds top (· - 1) layout
      have hStep := resizeStep_from extra (adjustBorder top (· - 1) layout) c hc
      have hAdd := adjustBorder_paneIds top (· + 1) ((adjustBorder top (· - 1) layout).step c extra)
      refine ⟨hAdd.1.trans (hStep.paneIds.trans hSub.1),
        hAdd.2.trans (hStep.cells.trans hSub.2), ?_⟩
      intro wf
      exact wf_mapBorderHeight_add top true _
        (borderWF_step_resize (extra := extra) top _ c (borderWF_map_sub top layout.root wf) hc)
    apply hAdj
    cases cmd <;> simp [Cmd.isResize] at kind
    · rfl
    · rename_i id dir size
      cases dir <;> cases size <;> rfl
    · rfl

theorem borderWF_heightOne_top_resize :
    let root : Cell := .node .tb 20 3 [.pane 0 20 1, .pane 1 20 1]
    let layout : Layout := { Layout.init 20 3 with root, next := 2 }
    WF root ∧
      BorderWF true true (adjustBorder true (· - 1) layout).root ∧
      WF (resizeBorderStep (some true) layout (.resize 0 .tb (-1))).root ∧
      WF (resizeBorderStep (some true) layout (.window 20 1)).root := by
  have wf0 : WF (.node .tb 20 3 [.pane 0 20 1, .pane 1 20 1]) :=
    (wfb_iff _).mp (by decide)
  exact ⟨wf0, borderWF_map_sub true _ wf0,
    (resizeBorderStep_from (some true) _ (.resize 0 .tb (-1)) rfl).geometry wf0,
    (resizeBorderStep_from (some true) _ (.window 20 1) rfl).geometry wf0⟩

theorem localWindow_preserves {st : State} {w updated : Window} (wf : WellFormed st)
    (member : w ∈ st.windows) (key : w.id = updated.id) (valid : updated.Valid)
    (ids : (updated.panes.map Pane.id).Perm (w.panes.map Pane.id))
    (geometry : WF w.layout.root → WF updated.layout.root) :
    Preserves st (replaceWindow st updated) := by
  have same : ∀ old ∈ st.windows, old.id = updated.id →
      (updated.panes.map Pane.id).Perm (old.panes.map Pane.id) := by
    intro old hm h
    have eq := same_of_mem_nodup_map wf.windowIds hm member (h.trans key.symm)
    simpa only [eq] using ids
  exact ⟨fun _ => replaceWindow_samePanes_wellFormed wf valid same,
    replace_preserves_pane_ids same, replaceWindow_tiling wf member key geometry⟩

theorem resizeReplace_preserves {st : State} {w : Window} (wf : WellFormed st)
    (member : w ∈ st.windows) {l : Layout} {cache : Option (List (Nat × Rect))}
    (change : ResizeFrom w.layout l) :
    Preserves st (replaceWindow st { w with layout := l, zoom := cache }) := by
  have v := wf.windowsValid w member
  let updated : Window := { w with layout := l, zoom := cache }
  have valid : updated.Valid :=
    ⟨change.cells.symm ▸ v.layoutHasPane, change.paneIds.symm ▸ v.paneOrder,
      change.paneIds.symm ▸ change.cells.symm ▸ v.paneCells, v.activePane, v.lastPanes⟩
  exact localWindow_preserves wf member rfl valid (.refl _) change.geometry

theorem mapped_resize {α : Type} {x : Except Bytes α} {f : α → Cmd} {c : Cmd}
    (ok : Except.ok c = x.map f) (kind : ∀ a, (f a).isResize = true) :
    c.isResize = true := by
  cases x with
  | error => contradiction
  | ok a =>
    cases ok
    exact kind a

theorem paneResizeArguments_kind (g : Given) (st : State) (w : Window) (cmd : Command)
    (id : Nat) {c : Cmd} (mem : .ok c ∈ paneResizeArguments g st w cmd id) : c.isResize = true := by
  simp only [paneResizeArguments, List.mem_append] at mem
  rcases mem with (((((mem | mem) | mem) | mem) | mem) | mem) <;> split at mem
  all_goals try contradiction
  all_goals
    simp only [List.mem_singleton] at mem
    exact mapped_resize mem (fun _ => rfl)

theorem setWindowSize_preserves {st : State} {w : Window} (wf : WellFormed st)
    (member : w ∈ st.windows) (sx sy : Nat) :
    Preserves st (setNumber (replaceWindow st { w with layout := w.layout.step (.window sx sy) })
      (.window w.id) "window-size" 2) :=
  (resizeReplace_preserves wf member (resizeStep_from 0 _ (.window sx sy) rfl)).trans
    (setOption_preserves _ _ _ _)

theorem resizeWindow_preserves (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) : Preserves st (resizeWindow g st inv cmd).state := by
  apply withWindow_prop (Preserves.refl _) _
  intro t w hw
  simp only [Id.run, pure]
  repeat' first | exact Preserves.refl _ | split
  all_goals
    exact (resizeReplace_preserves wf (targetWindow_mem hw) (cache := none)
      (resizeBorderStep_from _ _ (.window _ _) rfl)).trans (setOption_preserves _ _ _ _)

theorem resizePane_preserves (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) : Preserves st (resizePane g st inv cmd).state := by
  apply withWindow_prop (Preserves.refl _) _
  intro t w hw
  simp only [Id.run, pure]
  split
  · exact Preserves.refl _
  split
  · exact Preserves.refl _
  split
  · rename_i id _
    split
    · exact Preserves.refl _
    simp only [Bind.bind]
    generalize hLoop : (forIn (paneResizeArguments g st w cmd id)
      _ _ : Id (Option Step × State × Layout)) = loop
    let Inv := fun (b : Option Step × State × Layout) =>
      (∀ r, b.1 = some r → Preserves st r.state) ∧ Preserves st b.2.1 ∧ ResizeFrom w.layout b.2.2
    have effect : Inv loop := by
      rw [← hLoop]
      apply forIn_keeps (P := Inv)
      · exact ⟨by simp, Preserves.refl _, ResizeFrom.refl _⟩
      · intro arg hm b hb
        rcases arg with err | c
        · refine ⟨?_, hb.2⟩
          intro r hr
          cases hr
          exact hb.2.1
        · have change := hb.2.2.trans (resizeBorderStep_from (paneBorder g st w) _
            (c : Cmd) (extra := scrollbarExtra g st w) (paneResizeArguments_kind g st w cmd id hm))
          exact ⟨by simp, resizeReplace_preserves wf (targetWindow_mem hw) (cache := none) change, change⟩
    cases h : loop.1 with
    | none => exact effect.2.1
    | some r => exact effect.1 r h
  · exact Preserves.refl _

theorem mapped_cell_ids (root : Cell) (f : Nat → Nat) :
    (root.mapPaneIds f).paneIds = root.paneIds.map f := by
  simp only [Cell.paneIds, Cell.panes_mapPaneIds, List.map_map, Function.comp_def]

theorem rotate_order_perm (d : RotateDir) (ids : List Nat) : (Cell.rotateOrder d ids).Perm ids := by
  cases ids with
  | nil => cases d <;> rfl
  | cons a ids =>
    cases d with
    | up => exact List.perm_append_singleton _ _
    | down =>
      have nonempty : a :: ids ≠ [] := by simp
      rw [Cell.rotateOrder, List.getLast?_eq_some_getLast nonempty]
      simpa only [Option.toList_some, List.cons_append, List.nil_append,
        List.dropLast_concat_getLast] using
        (List.perm_append_singleton ((a :: ids).getLast nonempty) ((a :: ids).dropLast)).symm

theorem map_zipped_lookup (keys vals : List Nat) (unique : keys.Nodup)
    (length : keys.length = vals.length) :
    (keys.map fun id => ((keys.zip vals).find? fun p => p.1 == id).map Prod.snd |>.getD id) = vals := by
  induction keys generalizing vals with
  | nil => cases vals <;> simp_all
  | cons key keys ih =>
    cases vals with
    | nil => simp at length
    | cons val vals =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
      simp only [List.zip_cons_cons, List.map_cons, List.find?_cons, beq_self_eq_true,
        Option.map_some, Option.getD_some]
      congr 1
      refine (List.map_congr_left ?_).trans (ih vals tail (by simpa using length))
      intro i hi
      have different : (key == i) = false := by
        apply beq_eq_false_iff_ne.mpr
        exact fun eq => fresh (eq ▸ hi)
      simp only [different]

theorem rotate_id_perm (d : RotateDir) {ids : List Nat} (unique : ids.Nodup) :
    (ids.map (Cell.rotateId d ids)).Perm ids := by
  have order := rotate_order_perm d ids
  unfold Cell.rotateId
  rw [map_zipped_lookup ids _ unique order.length_eq.symm]
  exact order

theorem stampReplace_preserves {st : State} {w updated : Window} (wf : WellFormed st)
    (member : w ∈ st.windows) (key : w.id = updated.id) (valid : updated.Valid)
    (ids : (updated.panes.map Pane.id).Perm (w.panes.map Pane.id))
    (geometry : WF w.layout.root → WF updated.layout.root) :
    let (next, changed) := stampFocus st w updated
    Preserves st (replaceWindow next changed) := by
  by_cases same : (w.focus.active == updated.focus.active) = true
  · simpa only [stampFocus, same, ite_true] using
      localWindow_preserves wf member key valid ids geometry
  · let next := (freshActivePoint st).2
    let stamp := fun p : Pane => { p with activePoint := st.nextActivePoint }
    have hnext : Preserves st next :=
      ⟨freshActivePoint_wellFormed, .refl _, fun w hw => ⟨w, hw, rfl, fun h => h⟩⟩
    have hIds : ((modifyPane updated updated.focus.active stamp).panes.map Pane.id).Perm
        (w.panes.map Pane.id) := by
      rwa [modifyPane_ids updated updated.focus.active stamp (fun _ => rfl)]
    have result := hnext.trans (localWindow_preserves
      (updated := modifyPane updated updated.focus.active stamp) (freshActivePoint_wellFormed wf)
      member key (modifyPane_valid (f := stamp) valid (fun _ => rfl)) hIds geometry)
    simpa [stampFocus, same, next, stamp, freshActivePoint] using result

theorem flatMap_has_sublist {xs : List α} {x : α} (h : x ∈ xs) (f : α → List β) :
    (f x).Sublist (xs.flatMap f) := by
  induction xs with
  | nil => contradiction
  | cons head tail ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.sublist_append_left _ _
    · exact (ih hm).trans (List.sublist_append_right _ _)

theorem rotate_window_preserves {st : State} {w : Window} (wf : WellFormed st)
    (member : w ∈ st.windows) (d : RotateDir) :
    let before := { w.layout with paneOrder := some w.layout.paneIds }
    let cmd := Cmd.rotate d
    let after := match before.exec cmd with | .done l => l | _ => before
    let focus := w.focus.step before cmd false after
    let (next, updated) := stampFocus st w (withRotatedLayout w after d focus)
    Preserves st (replaceWindow next updated) := by
  let before := { w.layout with paneOrder := some w.layout.paneIds }
  let after := match before.exec (.rotate d) with | .done l => l | _ => before
  let f := Cell.rotateId d w.layout.paneIds
  let focus := w.focus.select (f w.focus.active)
  have old := wf.windowsValid w member
  have unique : w.layout.paneIds.Nodup := by
    rw [← old.paneOrder]
    exact (flatMap_has_sublist member (fun w => w.panes.map Pane.id)).nodup (by simpa [paneRegistry, paneOwners_ids] using wf.paneIds)
  have paneIds : after.paneIds = w.layout.paneIds.map f := by
    change after.paneOrder.getD after.root.paneIds = _
    simp only [after, before, f, Layout.exec]
    rfl
  have cells : after.root.paneIds = w.layout.root.paneIds.map f := by
    dsimp [after, before, Layout.exec, f]
    rw [mapped_cell_ids]
    rfl
  have perm := rotate_id_perm d unique
  have listed : after.paneIds.Perm (w.panes.map Pane.id) := by
    rw [paneIds]
    exact old.paneOrder.symm ▸ perm
  have ordered : (rotatePaneRecords d w.panes).map Pane.id = after.paneIds := by
    rw [rotatePaneRecords_ids, old.paneOrder, paneIds]
    unfold f Cell.rotateId
    exact (map_zipped_lookup _ _ unique (rotate_order_perm d _).length_eq.symm).symm
  have live : f w.focus.active ∈ w.panes.map Pane.id :=
    listed.mem_iff.mp (paneIds.symm ▸ List.mem_map_of_mem (old.paneOrder ▸ old.activePane))
  have focusValid := selectFocus_valid old live
  have newValid : (withRotatedLayout w after d focus).Valid := by
    refine ⟨?_, ordered, ?_, ?_, ?_⟩
    · intro empty
      apply old.layoutHasPane
      change after.root.paneIds = [] at empty
      rw [cells] at empty
      exact List.map_eq_nil_iff.mp empty
    · change after.paneIds.Perm after.root.paneIds
      rw [paneIds, cells]
      exact old.paneCells.map f
    · change focus.active ∈ (rotatePaneRecords d w.panes).map Pane.id
      rw [ordered]
      exact listed.mem_iff.mpr focusValid.activePane
    · refine ⟨focusValid.lastPanes.1, ?_⟩
      intro i hi
      exact ordered.symm ▸ listed.mem_iff.mpr (focusValid.lastPanes.2 i hi)
  apply stampReplace_preserves (updated := withRotatedLayout w after d focus) wf member rfl newValid
  · change ((rotatePaneRecords d w.panes).map Pane.id).Perm _
    rwa [ordered]
  · intro hwf
    exact Cell.mapPaneIds_wf _ _ hwf

theorem rotateWindow_preserves (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) : Preserves st (rotateWindow g st inv cmd).state := by
  apply withWindow_prop (Preserves.refl _) _
  intro t w hw
  have base := rotate_window_preserves wf (targetWindow_mem hw) (if has cmd 'D' then .down else .up)
  dsimp only at base ⊢
  exact base.withKept _

end Tmuxspec.Server.Panes
