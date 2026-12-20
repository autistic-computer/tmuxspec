import Tmuxspec.Server.PanesZoomThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

structure ZoomEditRun (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (raw result : Step) : Prop where
  wf : WellFormed st
  zoomOK : ZoomOKState g st
  ungrouped : Ungrouped st
  counts : PaneCountsFit st
  tiled : AllTiled st
  bounds : TileBounds g st inv cmd
  ordinary : ¬ Exceptional g st inv cmd
  plainStep : runPlain (paneRunArgs g st inv cmd).1 st inv (paneRunArgs g st inv cmd).2 = some raw
  rawOK : raw.status = .ok
  ran : run g st inv cmd = some result
  resultOK : result.status = .ok

theorem ZoomEditRun.resultZoomOK {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {raw result : Step} (edit : ZoomEditRun g st inv cmd raw result) : ZoomOKState g result.state :=
  run_checked_zoomOK edit.zoomOK edit.wf edit.ungrouped edit.counts edit.tiled edit.bounds edit.ran edit.ordinary

theorem finishZoomPlan_ok_state (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (plan : ZoomPlan) (raw : Step) (ok : raw.status = .ok) (execute : plan.suppress = false)
    (resultOK : (finishZoomPlan g st inv cmd plan raw).status = .ok) :
    (finishZoomPlan g st inv cmd plan raw).state = zoomResultState g plan raw.state
      (if textOf (entryName cmd) == "split-window" && has cmd 'Z' then some st.nextPane else none)
      (raw.state.keptRects.filter (!st.keptRects.contains ·)) := by
  unfold finishZoomPlan at resultOK ⊢
  simp only [ok, execute, Bool.false_eq_true, ite_false, beq_self_eq_true, bne_self_eq_false,
    Bool.and_false, Bool.and_true, ite_true, Id.run, Pure.pure] at resultOK ⊢
  split at ⊢
  · split
    · unfold printResult at resultOK ⊢
      split
      · split
        · simp_all [outside]
        · rfl
      · rfl
    · rfl
  · rfl

def ZoomEditingCommand (cmd : Command) : Prop :=
  textOf (entryName cmd) ∈
    ["split-window", "kill-pane", "break-pane", "join-pane", "move-pane", "swap-pane", "resize-window"]

theorem ZoomEditingCommand.dispatch {cmd : Command} (editing : ZoomEditingCommand cmd) :
    isZoomToggle cmd = false ∧ zoomReadOnly cmd = false ∧ zoomStyleQuery cmd = false := by
  simp only [ZoomEditingCommand, List.mem_cons, List.not_mem_nil, or_false] at editing
  rcases editing with h | h | h | h | h | h | h <;>
    simp [isZoomToggle, zoomReadOnly, zoomStyleQuery, h]

theorem windowById_id {st : State} {id : Nat} {w : Window}
    (found : windowById st id = some w) : w.id = id := by
  unfold windowById at found
  exact beq_iff_eq.mp (List.find?_some (p := fun row : Window => row.id == id) found)

theorem ZoomEditRun.project {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {raw result : Step} (edit : ZoomEditRun g st inv cmd raw result)
    (editing : ZoomEditingCommand cmd) (notFast : zoomFastPath st cmd = false)
    {plan : ZoomPlan} (planned : zoomPlan (zoomTargetGiven g st cmd) st inv cmd = plan)
    (suppress : plan.suppress = false) (cycle : plan.cycle = []) (id : Nat) :
    (windowById result.state id).map (·.zoom.isSome) =
      (windowById raw.state id).map (fun w =>
        if plan.resume.contains w.id && 1 < w.panes.length then true
        else if plan.leave.any (·.id == w.id) then false
        else w.zoom.isSome && decide (1 < w.panes.length)) := by
  obtain ⟨toggle, reader, style⟩ := editing.dispatch
  have ran := edit.ran
  rw [run_eq_unchecked_of_tiled edit.wf edit.tiled edit.bounds] at ran
  obtain ⟨execute, entry, rawEq⟩ := run_finish edit.plainStep
  rw [paneRunArgs_name] at entry rawEq
  have resultEq : result =
      completePaneStep g cmd (finishZoomPlan (zoomTargetGiven g st cmd) st inv cmd plan raw) := by
    simp only [runUnchecked, entry, Option.map_some, paneTransition, toggle, Bool.false_eq_true,
      ite_false, rawEq, decoratePaneStep, notFast, reader, Bool.or_self, planned,
      Option.some.injEq] at ran
    exact ran.symm
  have final : (finishZoomPlan (zoomTargetGiven g st cmd) st inv cmd plan raw).status = .ok := by
    simpa [resultEq, completePaneStep, reader, style] using edit.resultOK
  have state := finishZoomPlan_ok_state _ _ _ _ _ _ edit.rawOK suppress final
  rw [resultEq]
  simp only [completePaneStep, reader, style, Bool.or_self, Bool.false_eq_true, ite_false, state,
    zoomResultState, windowById_zoomState, Option.map_map]
  apply Option.map_congr
  intro w hw
  simp only [Function.comp_apply]
  have cached := runPlain_zoomOK
    (fun w live => zoomOK_irrelevant g (paneRunArgs g st inv cmd).1 st st (edit.zoomOK w live))
    edit.plainStep w (List.mem_of_find?_eq_some hw)
  have enoughIf : ∀ rects, w.zoom = some rects → 1 < w.panes.length :=
    fun rects present => (cached rects present).2.1
  by_cases enough : 1 < w.panes.length
  · cases resume : plan.resume.contains w.id <;> cases leave : plan.leave.any (·.id == w.id) <;>
      simp [cycle, resume, leave, enough]
  · have off : w.zoom = none := by
      cases present : w.zoom with
      | none => rfl
      | some cache => exact (enough (enoughIf cache present)).elim
    cases resume : plan.resume.contains w.id <;> cases leave : plan.leave.any (·.id == w.id) <;>
      simp [cycle, resume, leave, enough, off]

theorem zoomFastPath_false_of_live_zoom {st : State} {cmd : Command} {w : Window}
    (live : w ∈ st.windows) (zoomed : w.zoom.isSome) : zoomFastPath st cmd = false := by
  cases flag : zoomFastPath st cmd
  · rfl
  · have all := (Bool.and_eq_true_iff.mp flag).2
    have off := List.all_eq_true.mp all w live
    cases h : w.zoom <;> simp_all

theorem zoomPlan_ordinary_target {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {w : Window} {t : Find.FindState}
    (name : textOf (entryName cmd) = "split-window" ∨
      textOf (entryName cmd) = "kill-pane" ∨ textOf (entryName cmd) = "resize-window")
    (target : zoomTarget g st inv cmd 't'
      (if textOf (entryName cmd) = "resize-window" then .window else .pane) = some (t, w))
    (filter : textOf (entryName cmd) = "kill-pane" → (has cmd 'f' && !has cmd 'a') = false) :
    zoomPlan g st inv cmd = {
      leave := [w]
      resume := if (textOf (entryName cmd) == "split-window" && has cmd 'Z') ||
        (w.zoom.isSome && textOf (entryName cmd) == "resize-window") then [w.id] else []
      successOnly := textOf (entryName cmd) == "resize-window" } := by
  rcases name with h | h | h
  · simp_all [zoomPlan]
  · have legal := filter h
    cases f : has cmd 'f' <;> cases a : has cmd 'a' <;>
      simp_all [zoomPlan]
  · simp_all [zoomPlan]

theorem split_window_zoom {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {w : Window} {t : Find.FindState} {raw result : Step}
    (edit : ZoomEditRun g st inv cmd raw result) (name : textOf (entryName cmd) = "split-window")
    (live : w ∈ st.windows) (zoomed : w.zoom.isSome)
    (target : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w)) :
    (windowById result.state w.id).map (·.zoom.isSome) =
      (windowById raw.state w.id).map (fun out => has cmd 'Z' && decide (1 < out.panes.length)) ∧
      ZoomOKState g result.state := by
  have planned := zoomPlan_ordinary_target (Or.inl name) (by simpa [name] using target)
    (fun h => by rw [name] at h; contradiction)
  simp only [name, beq_self_eq_true, Bool.true_and, Bool.and_false, Bool.or_false] at planned
  refine ⟨?_, edit.resultZoomOK⟩
  have projection := edit.project (by simp [ZoomEditingCommand, name])
    (zoomFastPath_false_of_live_zoom live zoomed) planned rfl rfl w.id
  rw [projection]
  apply Option.map_congr
  intro out found
  have key : out.id = w.id := windowById_id found
  cases h : has cmd 'Z' <;> simp [key, h]

theorem kill_pane_zoom {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {w : Window} {t : Find.FindState} {raw result : Step}
    (edit : ZoomEditRun g st inv cmd raw result) (name : textOf (entryName cmd) = "kill-pane")
    (live : w ∈ st.windows) (zoomed : w.zoom.isSome)
    (target : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (filter : (has cmd 'f' && !has cmd 'a') = false) :
    (windowById result.state w.id).map (·.zoom.isSome) =
      (windowById raw.state w.id).map (fun _ => false) ∧ ZoomOKState g result.state := by
  have planned := zoomPlan_ordinary_target (Or.inr (Or.inl name)) (by simpa [name] using target)
    (fun _ => filter)
  simp only [name, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false] at planned
  refine ⟨?_, edit.resultZoomOK⟩
  rw [edit.project (by simp [ZoomEditingCommand, name])
    (zoomFastPath_false_of_live_zoom live zoomed) planned rfl rfl]
  apply Option.map_congr
  intro found entry
  have key : found.id = w.id := windowById_id entry
  simp [key]

theorem resize_window_zoom {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {w : Window} {t : Find.FindState} {raw result : Step}
    (edit : ZoomEditRun g st inv cmd raw result) (name : textOf (entryName cmd) = "resize-window")
    (live : w ∈ st.windows) (zoomed : w.zoom.isSome)
    (target : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 't' .window = some (t, w)) :
    (windowById result.state w.id).map (·.zoom.isSome) =
      (windowById raw.state w.id).map (fun out => decide (1 < out.panes.length)) ∧
      ZoomOKState g result.state := by
  have planned := zoomPlan_ordinary_target (Or.inr (Or.inr name)) (by simpa [name] using target)
    (fun h => by rw [name] at h; contradiction)
  simp only [name, Bool.false_and, beq_self_eq_true, Bool.and_true, Bool.false_or, zoomed, ite_true] at planned
  refine ⟨?_, edit.resultZoomOK⟩
  rw [edit.project (by simp [ZoomEditingCommand, name])
    (zoomFastPath_false_of_live_zoom live zoomed) planned rfl rfl]
  apply Option.map_congr
  intro found entry
  have key : found.id = w.id := windowById_id entry
  simp [key]

theorem break_pane_zoom {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {w : Window} {source target : Find.FindState} {session : Session} {raw result : Step}
    (edit : ZoomEditRun g st inv cmd raw result) (name : textOf (entryName cmd) = "break-pane")
    (live : w ∈ st.windows) (zoomed : w.zoom.isSome)
    (sourceFound : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 's' .pane = some (source, w))
    (destinationFound : resolveTarget (zoomTargetGiven g st cmd) st inv (flag cmd 't') .window
      { windowIndex := true } = .found target)
    (sessionFound : target.session.bind (sessionById st) = some session)
    (tiledBreak : has cmd 'W' = false)
    (validName : (flag cmd 'n').any (fun n => (cleanTitle n).isNone) = false)
    (index : (breakIndex st session source target cmd).isNone = false) :
    (windowById result.state w.id).map (·.zoom.isSome) =
      (windowById raw.state w.id).map (fun _ => false) ∧ ZoomOKState g result.state := by
  have planned : zoomPlan (zoomTargetGiven g st cmd) st inv cmd = { leave := [w] } := by
    simp [zoomPlan, name, sourceFound, destinationFound, sessionFound, tiledBreak, validName, index]
  refine ⟨?_, edit.resultZoomOK⟩
  rw [edit.project (by simp [ZoomEditingCommand, name])
    (zoomFastPath_false_of_live_zoom live zoomed) planned rfl rfl]
  apply Option.map_congr
  intro out found
  have key : out.id = w.id := windowById_id found
  simp [key]

theorem transfer_plan {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {src dst : Window} {s t : Find.FindState}
    (name : textOf (entryName cmd) = "join-pane" ∨ textOf (entryName cmd) = "move-pane")
    (plain : textOf (entryName cmd) = "move-pane" →
      has cmd 'M' = false ∧ ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (has cmd) = false)
    (source : zoomTarget g st inv cmd 's' .pane { defaultMarked := true } = some (s, src))
    (target : zoomTarget g st inv cmd 't' .pane = some (t, dst)) :
    zoomPlan g st inv cmd = { leave := if src.id == dst.id then [dst] else [dst, src] } := by
  rcases name with h | h
  · simp [zoomPlan, h, source, target]
  · obtain ⟨hM, hF⟩ := plain h
    simp [zoomPlan, h, hM, hF, source, target]

theorem transfer_zoom {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {src dst : Window} {s t : Find.FindState} {raw result : Step}
    (edit : ZoomEditRun g st inv cmd raw result)
    (name : textOf (entryName cmd) = "join-pane" ∨ textOf (entryName cmd) = "move-pane")
    (plain : textOf (entryName cmd) = "move-pane" →
      has cmd 'M' = false ∧ ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (has cmd) = false)
    (liveZoom : ∃ w ∈ st.windows, w.zoom.isSome)
    (source : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 's' .pane
      { defaultMarked := true } = some (s, src))
    (target : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 't' .pane = some (t, dst)) :
    (∀ id, id = src.id ∨ id = dst.id →
      (windowById result.state id).map (·.zoom.isSome) =
        (windowById raw.state id).map (fun _ => false)) ∧ ZoomOKState g result.state := by
  obtain ⟨w, live, zoomed⟩ := liveZoom
  have editing : ZoomEditingCommand cmd := by rcases name with h | h <;> simp [ZoomEditingCommand, h]
  refine ⟨?_, edit.resultZoomOK⟩
  intro id affected
  rw [edit.project editing (zoomFastPath_false_of_live_zoom live zoomed)
    (transfer_plan name plain source target) rfl rfl]
  apply Option.map_congr
  intro out found
  have key : out.id = id := windowById_id found
  by_cases same : src.id = dst.id
  · rcases affected with h | h <;> simp_all
  · rcases affected with h | h <;> simp_all

theorem join_pane_zoom {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {src dst : Window} {s t : Find.FindState} {raw result : Step}
    (edit : ZoomEditRun g st inv cmd raw result) (name : textOf (entryName cmd) = "join-pane")
    (liveZoom : ∃ w ∈ st.windows, w.zoom.isSome)
    (source : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 's' .pane
      { defaultMarked := true } = some (s, src))
    (target : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 't' .pane = some (t, dst)) :
    (∀ id, id = src.id ∨ id = dst.id →
      (windowById result.state id).map (·.zoom.isSome) =
        (windowById raw.state id).map (fun _ => false)) ∧ ZoomOKState g result.state :=
  transfer_zoom edit (.inl name) (fun h => absurd (name.symm.trans h) (by decide)) liveZoom source target

theorem move_pane_zoom {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {src dst : Window} {s t : Find.FindState} {raw result : Step}
    (edit : ZoomEditRun g st inv cmd raw result) (name : textOf (entryName cmd) = "move-pane")
    (plain : has cmd 'M' = false ∧ ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (has cmd) = false)
    (liveZoom : ∃ w ∈ st.windows, w.zoom.isSome)
    (source : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 's' .pane
      { defaultMarked := true } = some (s, src))
    (target : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 't' .pane = some (t, dst)) :
    (∀ id, id = src.id ∨ id = dst.id →
      (windowById result.state id).map (·.zoom.isSome) =
        (windowById raw.state id).map (fun _ => false)) ∧ ZoomOKState g result.state :=
  transfer_zoom edit (.inr name) (fun _ => plain) liveZoom source target

theorem move_pane_float_flag_plan {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (name : textOf (entryName cmd) = "move-pane")
    (flag : has cmd 'M' = true ∨ ['P', 'z', 'X', 'Y', 'U', 'D', 'L', 'R'].any (has cmd) = true) :
    zoomPlan g st inv cmd = {} := by
  unfold zoomPlan
  simp only [Id.run, Pure.pure, name, beq_self_eq_true]
  cases hz : zoomTarget g st inv cmd 't' .pane with
  | none => simp [hz]
  | some pair =>
    rcases flag with h | h <;> simp [hz, h]

theorem swap_pane_zoom {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {src dst : Window} {s t : Find.FindState} {raw result : Step}
    (edit : ZoomEditRun g st inv cmd raw result) (name : textOf (entryName cmd) = "swap-pane")
    (liveZoom : ∃ w ∈ st.windows, w.zoom.isSome)
    (source : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 's' .pane
      { defaultMarked := true } = some (s, src))
    (target : zoomTarget (zoomTargetGiven g st cmd) st inv cmd 't' .pane = some (t, dst)) :
    let participants := if src.id == dst.id || has cmd 'D' || has cmd 'U' then [dst] else [dst, src]
    (∀ w ∈ participants, (windowById result.state w.id).map (·.zoom.isSome) =
      (windowById raw.state w.id).map (fun out =>
        (has cmd 'Z' && (participants.any fun old => old.id == w.id && old.zoom.isSome)) &&
          decide (1 < out.panes.length))) ∧ ZoomOKState g result.state := by
  obtain ⟨w, live, zoomed⟩ := liveZoom
  dsimp only
  let participants := if src.id == dst.id || has cmd 'D' || has cmd 'U' then [dst] else [dst, src]
  let plan : ZoomPlan := {
    leave := participants
    resume := if has cmd 'Z' then (participants.reverse.filter (·.zoom.isSome)).map Window.id else [] }
  have planned : zoomPlan (zoomTargetGiven g st cmd) st inv cmd = plan := by
    cases z : has cmd 'Z' <;>
      simp [zoomPlan, name, source, target, plan, participants, Bool.or_assoc, z]
  refine ⟨?_, edit.resultZoomOK⟩
  intro old member
  change old ∈ participants at member
  rw [edit.project (by simp [ZoomEditingCommand, name])
    (zoomFastPath_false_of_live_zoom live zoomed) planned rfl rfl]
  apply Option.map_congr
  intro out found
  have key : out.id = old.id := windowById_id found
  have affected : participants.any (·.id == out.id) = true :=
    List.any_eq_true.mpr ⟨old, member, by simp [key]⟩
  have keeps : (participants.reverse.filter (·.zoom.isSome) |>.map Window.id).contains out.id =
      (participants.any fun w => w.id == old.id && w.zoom.isSome) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, List.mem_reverse,
      List.any_eq_true, Bool.and_eq_true_iff, beq_iff_eq, key]
    exact ⟨fun ⟨row, ⟨hm, hz⟩, hi⟩ => ⟨row, hm, hi, hz⟩,
      fun ⟨row, hm, hi, hz⟩ => ⟨row, ⟨hm, hz⟩, hi⟩⟩
  change (if plan.resume.contains out.id && 1 < out.panes.length then true
    else if plan.leave.any (·.id == out.id) then false
    else out.zoom.isSome && decide (1 < out.panes.length)) =
      ((has cmd 'Z' && (participants.any fun row => row.id == old.id && row.zoom.isSome)) &&
        decide (1 < out.panes.length))
  cases z : has cmd 'Z'
  · simp only [plan, z, Bool.false_eq_true, ite_false, List.contains_nil, Bool.false_and,
      affected, ite_true]
  · simp only [plan, z, ite_true, keeps, affected, Bool.true_and]
    cases armed : (participants.any fun row => row.id == old.id && row.zoom.isSome) <;>
      by_cases enough : 1 < out.panes.length <;> simp [armed, enough]

end Tmuxspec.Server.Panes
