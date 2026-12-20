import Tmuxspec.Server.PanesWfLocal
import Tmuxspec.Server.Exec
import Tmuxspec.Layout.JsonAcceptanceThm
import Tmuxspec.Layout.IdsFacts

namespace Tmuxspec.Server.Exec

theorem json_refit_paneIds (layout : Layout) : layout.refit.paneIds = layout.paneIds := by
  simp only [Layout.paneIds, refit_paneOrder, LayoutIds.ids_at, LayoutIds.ids_refit]

theorem jsonLayoutWindow_applies_iff (g : Given) (st : State) (inv : Invocation)
    (window : Window) (raw : Bytes) {parsed : LayoutV2.ParsedCell}
    (read : LayoutV2.read (LayoutJson.bytes (Panes.textOf raw)) = .ok parsed)
    (geometry : WF parsed.toCell) :
    (jsonLayoutWindow g st inv window raw).status = .ok ↔
      let count := window.layout.paneIds.length
      0 < count ∧ count ≤ LayoutV1.paneCount parsed.toCell ∧
        parsed.leaves.any (·.zindex.isSome) = false ∧
        ∃ trimmed,
          LayoutV1.trim (LayoutV1.paneCount parsed.toCell - count) parsed.toCell = some trimmed ∧
          let records := LayoutV2.boundRecords parsed.leaves trimmed.paneIds
            (LayoutV2.bindPanes trimmed.paneIds window.layout.paneIds)
          (Panes.scrollbarExtraOption g st window (LayoutV2.applyFocus window.focus records).active).isSome = true := by
  have selectEq : selectLayoutV2 window.layout window.focus (Panes.textOf raw) window.id =
      LayoutV2.apply window.layout window.focus parsed window.id := by
    simp [selectLayoutV2, selectLayoutV2Bytes, read, Except.mapError, bind, Except.bind]
  rw [jsonLayoutWindow, selectEq]
  cases applied : LayoutV2.apply window.layout window.focus parsed window.id with
  | error error =>
    constructor
    · intro ok
      cases error <;> cases zoom : window.zoom <;>
        simp [zoom, Panes.message, Panes.outside] at ok
    · rintro ⟨positive, within, noFloats, trimmed, cut, _⟩
      have prepared : LayoutV2.prepareSelection window.layout.paneIds.length parsed window.id = .ok trimmed :=
        (LayoutV2.prepareSelection_ok_iff geometry).mpr ⟨positive, within, noFloats, trimmed, cut, rfl⟩
      simp [LayoutV2.apply, prepared, bind, Except.bind, pure, Except.pure] at applied
  | ok result =>
    obtain ⟨layout, focus⟩ := result
    dsimp only
    obtain ⟨prepared, preparedOk, focusEq⟩ := LayoutV2.apply_focus_exact applied
    obtain ⟨positive, within, noFloats, trimmed, cut, eq⟩ :=
      (LayoutV2.prepareSelection_ok_iff geometry).mp preparedOk
    subst prepared
    cases hsb : Panes.scrollbarExtraOption g st window focus.active with
    | none =>
      simp only [Panes.outside, reduceCtorEq, false_iff, not_and, not_exists]
      intro _ _ _ trimmed' cut'
      have same : trimmed' = trimmed := Option.some.inj (cut'.symm.trans cut)
      subst same
      rw [← focusEq, hsb]
      decide
    | some extra =>
      simp only [Panes.success, true_iff]
      refine ⟨positive, within, noFloats, trimmed, cut, ?_⟩
      rw [← focusEq, hsb]
      rfl

theorem jsonLayoutWindow_focus (g : Given) (st : State) (inv : Invocation)
    {window : Window} {raw : Bytes} {parsed : LayoutV2.ParsedCell}
    (member : window ∈ st.windows) (valid : window.Valid)
    (distinct : (window.panes.map Pane.id).Nodup)
    (read : LayoutV2.read (LayoutJson.bytes (Panes.textOf raw)) = .ok parsed)
    (geometry : WF parsed.toCell) (applied : (jsonLayoutWindow g st inv window raw).status = .ok) :
    ∃ trimmed after,
      LayoutV1.trim (LayoutV1.paneCount parsed.toCell - window.layout.paneIds.length) parsed.toCell =
        some trimmed ∧
      after ∈ (jsonLayoutWindow g st inv window raw).state.windows ∧ after.id = window.id ∧
      let records := LayoutV2.boundRecords parsed.leaves trimmed.paneIds
        (LayoutV2.bindPanes trimmed.paneIds window.layout.paneIds)
      after.focus = LayoutV2.applyFocus window.focus records ∧
        after.focus.LiveIn (window.panes.map Pane.id) ∧ after.focus.last.Nodup := by
  obtain ⟨positive, within, noFloats, trimmed, cut, hsbSome⟩ :=
    (jsonLayoutWindow_applies_iff g st inv window raw read geometry).mp applied
  have preparedOk : LayoutV2.prepareSelection window.layout.paneIds.length parsed window.id = .ok trimmed :=
    (LayoutV2.prepareSelection_ok_iff geometry).mpr ⟨positive, within, noFloats, trimmed, cut, rfl⟩
  have selectedRoot : ∃ layout focus,
      LayoutV2.apply window.layout window.focus parsed window.id = .ok (layout, focus) := by
    simp [LayoutV2.apply, preparedOk, bind, Except.bind, pure, Except.pure]
  obtain ⟨layout, focus, selectedRoot⟩ := selectedRoot
  have selected : selectLayoutV2 window.layout window.focus (Panes.textOf raw) window.id = .ok (layout, focus) := by
    simpa only [selectLayoutV2, selectLayoutV2Bytes, read, Except.mapError, bind, Except.bind] using selectedRoot
  obtain ⟨prepared', preparedOk', focusEq⟩ := LayoutV2.apply_focus_exact selectedRoot
  have samePrep : prepared' = trimmed := Except.ok.inj (preparedOk'.symm.trans preparedOk)
  subst prepared'
  dsimp only at hsbSome
  rw [← focusEq] at hsbSome
  obtain ⟨extra, hextra⟩ := Option.isSome_iff_exists.mp hsbSome
  have live := LayoutV2.selectLayoutV2_focus_live selected (valid.paneOrder ▸ valid.activePane)
  have perm := (LayoutV2.selectLayoutV2_wf selected).2.2.trans (List.Perm.of_eq valid.paneOrder.symm)
  let after : Window :=
    { window with layout := layout.refitBorder (Panes.paneBorder g st window) extra,
                  focus, zoom := none }
  refine ⟨trimmed, after, cut, ?_, rfl, focusEq, ⟨perm.mem_iff.mp live.1, ?_⟩, ?_⟩
  · simp only [jsonLayoutWindow, selected, hextra, Panes.success, replaceWindow, List.mem_map]
    exact ⟨window, member, by rw [beq_self_eq_true]; rfl⟩
  · intro id listed
    exact perm.mem_iff.mp (live.2 listed)
  · exact LayoutV2.selectLayoutV2_last_nodup (valid.paneOrder ▸ distinct) selected

theorem json_window_valid_border {window : Window} {layout : Layout} {focus : Focus} {input : String}
    (border : Option Bool) (extra : Nat)
    (old : window.Valid)
    (selected : selectLayoutV2 window.layout window.focus input window.id = .ok (layout, focus))
    (active : focus.active ∈ window.panes.map Pane.id)
    (last : focus.last.Nodup ∧ ∀ id ∈ focus.last, id ∈ window.panes.map Pane.id) :
    ({ window with layout := layout.refitBorder border extra, focus } : Window).Valid := by
  obtain ⟨_, sameOrder, sameCells⟩ := LayoutV2.selectLayoutV2_wf selected
  have order : window.panes.map Pane.id = (layout.refitBorder border extra).paneIds :=
    old.paneOrder.trans (sameOrder.symm.trans (refitBorder_ids border extra layout).symm)
  have cells : (layout.refitBorder border extra).paneIds.Perm (layout.refitBorder border extra).root.paneIds := by
    rw [refitBorder_ids, sameOrder, ids_refitBorder]
    exact sameCells.symm
  refine ⟨?_, order, cells, active, last⟩
  have live : focus.active ∈ (layout.refitBorder border extra).root.paneIds := cells.mem_iff.mp (order ▸ active)
  intro empty
  simpa only [empty, List.not_mem_nil] using live

theorem json_window_valid {window : Window} {layout : Layout} {focus : Focus} {input : String}
    (old : window.Valid)
    (selected : selectLayoutV2 window.layout window.focus input window.id = .ok (layout, focus))
    (active : focus.active ∈ window.panes.map Pane.id)
    (last : focus.last.Nodup ∧ ∀ id ∈ focus.last, id ∈ window.panes.map Pane.id) :
    ({ window with layout := layout.refit, focus } : Window).Valid := by
  obtain ⟨_, sameOrder, sameCells⟩ := LayoutV2.selectLayoutV2_wf selected
  have order : window.panes.map Pane.id = layout.refit.paneIds :=
    old.paneOrder.trans (sameOrder.symm.trans (json_refit_paneIds layout).symm)
  have cells : layout.refit.paneIds.Perm layout.refit.root.paneIds := by
    rw [json_refit_paneIds, sameOrder, LayoutIds.ids_refit]
    exact sameCells.symm
  refine ⟨?_, order, cells, active, last⟩
  have live : focus.active ∈ layout.refit.root.paneIds := cells.mem_iff.mp (order ▸ active)
  intro empty
  simpa only [empty, List.not_mem_nil] using live

theorem json_replacement_wellFormed {st : State} {window : Window}
    {layout : Layout} {focus : Focus} {input : String}
    (before : Server.WellFormed st) (live : window ∈ st.windows)
    (selected : selectLayoutV2 window.layout window.focus input window.id = .ok (layout, focus))
    (active : focus.active ∈ window.panes.map Pane.id)
    (last : focus.last.Nodup ∧ ∀ id ∈ focus.last, id ∈ window.panes.map Pane.id) :
    Server.WellFormed (replaceWindow (Panes.saveLayout st window) { window with layout := layout.refit, focus }) := by
  have saved : Server.WellFormed (Panes.saveLayout st window) := (Panes.setOption_preserves _ _ _ _).wf before
  apply replaceWindow_samePanes_wellFormed saved (json_window_valid (before.windowsValid window live) selected active last)
  intro old member key
  have same := Panes.same_of_mem_nodup_map before.windowIds (show old ∈ st.windows from member) live key
  rw [same]

theorem json_may_list_active_as_last :
    ((selectLayoutV2 (Layout.init 80 24) ⟨0, []⟩
      "{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"i\":0,\"l\":0}}").toOption.map Prod.snd) =
      some ⟨0, [0]⟩ := by decide +kernel

end Tmuxspec.Server.Exec
