import Tmuxspec.Server.ExecRawPaneIdentity
import Tmuxspec.Server.PanesFloatingThm

namespace Tmuxspec.Server.Exec.RawClientFrame

open Parse (bytes)
open Panes

private theorem installMixedPane_keeps (g : Given) (st : State) (w : Window) (l : Floating.Layout)
    (cmd : Command) (tiled : Bool) (target : Nat) (p : Pane) (cascade : Int × Int)
    (detached restore : Bool) (zoomTarget : Window → Nat) :
    Keeps st (installMixedPane g st w l cmd tiled target p cascade detached restore zoomTarget).1 :=
  chooseActivation_keeps (freshPane st).2 _ p.id detached

private theorem finishMixedSpawn_keeps (g : Given) {st next : State} (earlier : Keeps st next)
    (inv : Invocation) (cmd : Command) (t : Find.FindState) (w changed : Window) (restore : Bool) :
    StepKeeps st (finishMixedSpawn g st inv cmd t w changed next restore) := by
  unfold finishMixedSpawn
  simp only [Id.run, Pure.pure]
  have ready := earlier.trans (splitStyleOptions_keeps next cmd st.nextPane)
  repeat' first
    | exact Keeps.refl st
    | exact panePrint_keeps (setCurrent_keeps ready _ _)
    | split

private theorem spawnMixed_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (target : Nat) (tiled : Bool)
    (l : Floating.Layout) (root : Floating.Tree) (cascade : Int × Int) :
    StepKeeps st (spawnMixed g st inv cmd t w target tiled l root cascade) := by
  unfold spawnMixed
  simp only [Id.run, Pure.pure]
  exact finishMixedSpawn_keeps g (installMixedPane_keeps ..) inv cmd t w _ _

private theorem floatCreate_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (target : Nat) (isSplit : Bool) :
    StepKeeps st (floatCreate g st inv cmd t w target isSplit) := by
  unfold floatCreate
  simp only [Id.run, Pure.pure]
  generalize floatLayoutOf g st w = initial
  generalize (mixedUnzoom w initial).floating.getD initial = layout
  repeat' first | exact Keeps.refl st | exact spawnMixed_keeps .. | dsimp only | split

private theorem mixedTileCreate_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (l : Floating.Layout) (id : Nat) :
    StepKeeps st (mixedTileCreate g st inv cmd t w l id) := by
  unfold mixedTileCreate
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | exact spawnMixed_keeps .. | split

private theorem floatActivateStep_keeps (st : State) (cmd : Command) (w : Window) (l : Floating.Layout)
    (id : Nat) : StepKeeps st (floatActivateStep st cmd w l id) :=
  chooseActivation_keeps st _ id _

private theorem convertToFloat_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (convertToFloat g st inv cmd) := by
  apply withTarget_keeps
  intro target
  apply withTarget_keeps
  intro _
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | exact floatActivateStep_keeps .. | split

private theorem retileFloating_keeps (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) : StepKeeps st (retileFloating g st cmd w l id) := by
  unfold retileFloating
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | exact floatActivateStep_keeps .. | split

private theorem moveFloating_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (l : Floating.Layout) (id : Nat) :
    StepKeeps st (moveFloating g st inv cmd t w l id) := by
  unfold moveFloating
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | split

private theorem resizeFloating_keeps (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) : StepKeeps st (resizeFloating g st cmd w l id) := by
  unfold resizeFloating
  repeat' first | exact Keeps.refl st | dsimp only | split

private theorem resizeOverZoomFloating_keeps (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) : StepKeeps st (resizeOverZoomFloating g st cmd w l id) := by
  unfold resizeOverZoomFloating
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | split

private theorem resizeMixedTile_keeps (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (id : Nat) : StepKeeps st (resizeMixedTile g st cmd w l id) := by
  unfold resizeMixedTile
  dsimp only [Id.run, Pure.pure]
  split
  · split
    · exact Keeps.refl st
    · generalize loopEq : (forIn (m := Id) (paneResizeArguments g st _ cmd id) _ _ :
          Id (Option Step × Layout × Window)) = loop
      let Valid := fun (b : Option Step × Layout × Window) => ∀ step, b.1 = some step → StepKeeps st step
      have valid : Valid loop := by
        rw [← loopEq]
        apply forIn_keeps (P := Valid)
        · intro _ ran; contradiction
        · intro arg _ b _
          rcases arg with err | operation
          · intro _ ran; cases ran; exact Keeps.refl st
          · intro _ ran; contradiction
      obtain ⟨early, next⟩ := loop
      cases ran : early with
      | none => exact Keeps.refl st
      | some raw => exact valid raw ran
  · exact Keeps.refl st

private theorem resizeMixedWindow_keeps (g : Given) (st : State) (cmd : Command) (w : Window)
    (l : Floating.Layout) (session : Option Nat) :
    StepKeeps st (resizeMixedWindow g st cmd w l session) := by
  unfold resizeMixedWindow
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | split

private theorem floatEditSelect_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (w : Window) (l : Floating.Layout) (select : Bool) :
    StepKeeps st (floatEditSelect g st inv cmd w l select) := by
  unfold floatEditSelect
  simp only [Id.run, Pure.pure]
  split
  · split
    · exact Keeps.refl st
    · have selected := selectPane_keeps g st inv (withoutFlags cmd [Parse.Args.ascii 'Z'])
      repeat' first | exact selected | exact selected.trans (activate_keeps _ _ _) | split
  · let effective := withoutFlags cmd [Parse.Args.ascii 'Z']
    have ready : StepKeeps st ((if select then selectPane else lastPane) g st inv effective) := by
      cases select
      · exact lastPane_keeps ..
      · exact selectPane_keeps ..
    repeat' first | exact ready | exact Keeps.refl st | split

private theorem removeFromMixed_keeps {st : State} {w : Window} {l : Floating.Layout} {id : Nat} {status : Int}
    {pair : State × List String} (ran : removeFromMixed st w l id status = some pair) : Keeps st pair.1 := by
  unfold removeFromMixed at ran
  obtain ⟨l', _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨next, events⟩, removed, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  have kept := killFromWindow_keeps removed
  exact kept

private theorem killMixed_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) (t : Find.FindState)
    (w : Window) (id : Nat) (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    StepKeeps st (killMixed g st inv cmd t w id dispose) := by
  unfold killMixed
  dsimp only [Id.run, Pure.pure]
  split
  · exact Keeps.refl st
  · split
    · exact killPaneForGroups_keeps dispose safe g st inv cmd
    · generalize loopEq : (forIn (m := Id)
        (if has cmd 'a' then w.panes.filter (·.id != id) else w.panes.filter (·.id == id)) _ _ :
          Id (Option Step × State × List String)) = loop
      let Valid := fun (b : Option Step × State × List String) =>
        (∀ r, b.1 = some r → StepKeeps st r) ∧ Keeps st b.2.1
      have valid : Valid loop := by
        rw [← loopEq]
        apply forIn_keeps (P := Valid)
        · exact ⟨by simp, by simpa only [Keeps, killMixedStart_clients, killMixedStart_clock]
            using (Keeps.refl st)⟩
        · rintro p _ ⟨result, mid, events⟩ frame
          dsimp only [Valid] at frame
          dsimp only [Id.run, Pure.pure, Bind.bind]
          have keepGoing : Valid (none, mid, events) := ⟨by simp, frame.2⟩
          have early (step : Step) (h : StepKeeps st step) : Valid (some step, mid, events) :=
            ⟨fun _ eq => Option.some.inj eq ▸ h, frame.2⟩
          cases filter : flag cmd 'f'
          case' none => simp only [ite_true]
          case' some format =>
            cases expanded : g.expand mid { inv with client := none } (paneTarget t p.id) format
            case' none =>
              simp only [expanded]
              exact early (outside st "kill-pane filter format") (Keeps.refl st)
            case' some value =>
              simp only [expanded]
              by_cases passes : formatTrue value = true <;> simp only [passes, ite_true]
              case neg => exact keepGoing
          all_goals
            cases found : windowById mid w.id with
            | none => exact early (silentError st) (Keeps.refl st)
            | some old =>
              cases floating : old.floating with
              | none => simp only [floating]; exact early (silentError st) (Keeps.refl st)
              | some layout =>
                simp only [floating]
                cases removed : removeFromMixed mid old layout p.id
                    (Formats.paneStatus (zoomContext g) mid old) with
                | none => exact early (outside st "kill mixed layout") (Keeps.refl st)
                | some out =>
                  obtain ⟨next, notes⟩ := out
                  exact ⟨by simp, frame.2.trans (removeFromMixed_keeps (pair := (next, notes)) removed)⟩
      obtain ⟨early, next, events⟩ := loop
      cases done : early with
      | some step => exact valid.1 step done
      | none =>
        have ready := valid.2
        change Keeps st (if (has cmd 'a' == false && w.floating.any (·.overZoom.contains id)) &&
          w.zoom.isSome then _ else _ : State × Bool).1
        split
        · split
          · split <;> exact ready
          · exact ready
        · exact ready

private theorem breakMixed_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (w : Window) (l : Floating.Layout) (id : Nat) (dispose : Option Groups.Dispose) (safe : DisposeKeeps dispose) :
    StepKeeps st (breakMixed g st inv cmd w l id dispose) := by
  unfold breakMixed
  simp only [Id.run, Pure.pure]
  split
  · exact Keeps.refl st
  · have result := breakPaneForGroups_keeps dispose safe g st inv (withoutFlags cmd [Parse.Args.ascii 'P'])
    have printed (step : Step) (ready : StepKeeps st step) :
        StepKeeps st (withTarget g st inv cmd 't' .window { windowIndex := true } fun target =>
          match target.session.bind (sessionById step.state), paneById step.state id with
          | some session, some (owner, _) =>
            match session.links.find? (·.window == owner.id) with
            | some link => printResult g st inv cmd (linkTarget session link id) step
            | none => step
          | _, _ => step) := by
      apply withTarget_keeps
      intro target
      split
      · split
        · exact panePrint_keeps ready
        · exact ready
      · exact ready
    split
    · refine unzoomMixedBreakError_property _ _ _ _ _ _ _ (Keeps st) result ?_
      simpa only [Keeps, unzoomMixedAt_clients, unzoomMixedAt_clock] using result
    · split
      · exact printed _ result
      · split
        · next changed _ =>
          split
          · next created _ =>
            split
            · next layout _ =>
              let raw := breakPaneForGroups dispose g st inv (withoutFlags cmd [Parse.Args.ascii 'P'])
              let root := Cell.pane id l.width l.height
              let final := replaceWindow (updateFloatingWindow raw.state (unzoom changed)
                (layout.fixStatus (Formats.paneStatus (zoomContext g) st w)))
                { created with layout := { created.layout with root } }
              exact printed { raw with state := final, events := leaveZoomEvents g st w ++ raw.events } result
            · exact Keeps.refl st
          · exact result
        · exact result

private theorem swapMixed_keeps (g : Given) (st : State) (cmd : Command) (src dst : Window)
    (source target : Pane) : StepKeeps st (swapMixed g st cmd src dst source target) := by
  unfold swapMixed
  simp only [Id.run, Pure.pure]
  repeat' first
    | exact Keeps.refl st
    | (change Keeps st (List.foldl _ _ _)
       refine Keeps.trans ?_ (fold_keeps (α := Window × Floating.Layout) _ id _ ?_ _)
       · exact applySwap_keeps ..
       · rintro acc ⟨old, data⟩
         dsimp only [id]
         split <;> exact Keeps.refl _)
    | dsimp only
    | split

private theorem rotateMixed_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (w : Window) (l : Floating.Layout) : StepKeeps st (rotateMixed g st inv cmd w l) := by
  unfold rotateMixed
  simp only [Id.run, Pure.pure]
  split <;> exact rotateWindow_keeps _ _ _ _

private theorem joinMixed_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (src dst : Window) (p : Pane) (id : Nat) (dispose : Option Groups.Dispose)
    (safe : DisposeKeeps dispose) : StepKeeps st (joinMixed g st inv cmd t src dst p id dispose) := by
  unfold joinMixed
  by_cases blocked : ((floatLayoutOf g st src).modal == some p.id ||
      (floatLayoutOf g st dst).modal == some id) = true
  · simp only [blocked, ite_true, Id.run, Pure.pure]
    exact Keeps.refl st
  · let dstPlain := if dst.floating.isSome then mixedUnzoom dst (floatLayoutOf g st dst) else unzoom dst
    let srcPlain := if src.id == dst.id then dstPlain
      else if src.floating.isSome then mixedUnzoom src (floatLayoutOf g st src) else unzoom src
    let base := replaceWindow st dstPlain
    let next := if src.id == dst.id then base else replaceWindow base srcPlain
    have ready : Keeps st next := by unfold next; split <;> exact Keeps.refl st
    let backed := addFloatingSlot dstPlain st.nextPane
      (Layout.insertPane id st.nextPane (has cmd 'b') dstPlain.layout.paneIds)
    let raw := transferPaneForGroups g next cmd t srcPlain dstPlain p id backed dispose
    have transferred : StepKeeps st raw :=
      ready.trans (transferPaneForGroups_keeps g next cmd t srcPlain dstPlain p id backed dispose safe)
    have dstEq : (if dst.floating.isSome then mixedUnzoom dst (floatLayoutOf g st dst) else unzoom dst) = dstPlain :=
      rfl
    have srcEq : (if src.id == dst.id then dstPlain else
        if src.floating.isSome then mixedUnzoom src (floatLayoutOf g st src) else unzoom src) = srcPlain := rfl
    have nextEq : (if src.id == dst.id then replaceWindow st dstPlain
        else replaceWindow (replaceWindow st dstPlain) srcPlain) = next := rfl
    have backedEq : addFloatingSlot dstPlain st.nextPane
        (Layout.insertPane id st.nextPane (has cmd 'b') dstPlain.layout.paneIds) = backed := rfl
    have rawEq : transferPaneForGroups g next cmd t srcPlain dstPlain p id backed dispose = raw := rfl
    simp only [blocked, Id.run, Pure.pure, dstEq, srcEq, nextEq, backedEq, rawEq]
    rw [dstEq]
    repeat' first
      | exact Keeps.refl st
      | exact ready
      | exact transferred
      | exact ready.trans (retileFloating_keeps g next cmd dstPlain _ id)
      | dsimp only [StepKeeps]
      | split

private theorem arrangeMixedJson_keeps (g : Given) {st saved : State} (ready : Keeps st saved)
    (w shell : Window) (l : Floating.Layout) (raw : Bytes) :
    StepKeeps st (arrangeMixedJson g st saved w shell l raw) := by
  unfold arrangeMixedJson
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | exact ready.trans (stampFocus_keeps _ _ _) | split

private theorem arrangeMixedStep_keeps (g : Given) {st saved : State} (ready : Keeps st saved) (hook : String)
    (w shell : Window) (l : Floating.Layout) (choice : Cmd) :
    StepKeeps st (arrangeMixedStep g st saved hook w shell l choice) := by
  unfold arrangeMixedStep
  simp only [Id.run, Pure.pure]
  repeat' first | exact Keeps.refl st | exact ready | exact arrangeMixedJson_keeps g ready _ _ _ _ | split

private theorem arrangeMixed_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (mode : LayoutSelection) (t : Find.FindState) (w : Window) (l : Floating.Layout) :
    StepKeeps st (arrangeMixed g st inv cmd mode t w l) := by
  unfold arrangeMixed
  let shell := if w.zoom.isSome then fixWindowStatus g st (mixedUnzoom w l) else mixedUnzoom w l
  let old := Formats.renderFloatingWindow (zoomContext g) st
    { creator := inv.client.bind (fun i => st.clients[i]?) } shell (shell.floating.getD l) false
  let saved := replaceWindow (match old with
    | .text raw => setOption st (.window w.id) undoName (.string raw)
    | _ => st) shell
  have ready : Keeps st saved := by
    unfold saved
    cases old <;> exact Keeps.refl st
  cases arrangeMixedChoice mode st cmd t w with
  | none => exact ready
  | some choice => exact arrangeMixedStep_keeps g ready _ w shell (shell.floating.getD l) choice

private theorem unchecked_default_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st ((Panes.runUnchecked g st inv cmd).getD (silentError st)) := by
  cases ran : Panes.runUnchecked g st inv cmd with
  | none => exact Keeps.refl _
  | some raw => exact runPaneUnchecked_keeps ran

private theorem newPane_keeps (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    StepKeeps st (withWindow g st inv cmd .pane fun t w =>
      match t.pane with
      | none => silentError st
      | some id =>
        if has cmd 'L' then
          if has cmd 'O' then message st (bytes "modal pane must be floating")
          else if w.floating.any (fun l => l.root.isFloat id) then
            message st (bytes "can't split a floating pane")
          else if let some l := w.floating then mixedTileCreate g st inv cmd t w l id
          else if w.zoom.isSome || has cmd 'Z' then
            let synthetic := match cmd with
              | .mk _ line group flags args =>
                .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args
            (Panes.runUnchecked g st inv synthetic).getD (silentError st)
          else splitWindow g st inv cmd
        else floatCreate g st inv cmd t w id false) := by
  apply withWindow_keeps
  intro t w
  repeat' first
    | exact Keeps.refl st
    | exact floatCreate_keeps ..
    | exact mixedTileCreate_keeps ..
    | exact unchecked_default_keeps ..
    | exact splitWindow_keeps ..
    | split

private theorem mixedZoomSelection_keeps (st : State) (target : Find.FindState) (w : Window)
    (id : Nat) (keepFocus : Bool) :
    StepKeeps st (if keepFocus then success st else selectId st target w id false) := by
  split
  · exact Keeps.refl _
  · exact selectId_keeps _ _ _ _ _ _

set_option maxHeartbeats 800000 in
private theorem floatTransition_keeps {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} {dispose : Option Groups.Dispose} (safe : DisposeKeeps dispose)
    (ran : floatTransition g st inv cmd dispose = some step) : StepKeeps st step := by
  unfold floatTransition at ran
  let given := floatingTargetGiven g st cmd
  by_cases creating : (textOf (entryName cmd) == "new-pane") = true
  · simp only [creating, ite_true, Pure.pure, Option.some.injEq] at ran
    exact ran ▸ newPane_keeps given st inv cmd
  simp only [creating, Bool.false_eq_true, ite_false] at ran
  by_cases breaking : (textOf (entryName cmd) == "break-pane") = true
  · simp only [breaking, ite_true] at ran
    by_cases floating : has cmd 'W' = true
    · simp only [floating, ite_true, Pure.pure, Option.some.injEq] at ran
      exact ran ▸ convertToFloat_keeps given st inv cmd
    · simp only [floating, Bool.false_eq_true, ite_false] at ran
      obtain ⟨⟨source, w⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨l, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨id, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      exact breakMixed_keeps given st inv cmd w l id dispose safe
  simp only [breaking, Bool.false_eq_true, ite_false] at ran
  by_cases outsideRoute : (!["split-window", "resize-pane", "resize-window", "move-pane", "join-pane",
      "kill-pane", "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout",
      "next-layout", "previous-layout"].contains (textOf (entryName cmd))) = true
  · simp only [outsideRoute, ite_true] at ran
    cases ran
  simp only [outsideRoute, Bool.false_eq_true, ite_false] at ran
  obtain ⟨⟨t, w⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  by_cases transfer : (textOf (entryName cmd) == "swap-pane" || textOf (entryName cmd) == "join-pane" ||
      (textOf (entryName cmd) == "move-pane" && !has cmd 'M' && !floatMoveFlags.any (has cmd))) = true
  · simp only [transfer, ite_true] at ran
    obtain ⟨⟨source, src⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨pane, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    by_cases tiled : (src.floating.isNone && w.floating.isNone) = true
    · simp only [tiled, ite_true] at ran
      cases ran
    · simp only [tiled, Bool.false_eq_true, ite_false] at ran
      by_cases swapping : (textOf (entryName cmd) == "swap-pane") = true
      · simp only [swapping, ite_true] at ran
        obtain ⟨target, _, ran⟩ := Option.bind_eq_some_iff.mp ran
        cases ran
        exact swapMixed_keeps given st cmd src w pane target
      · simp only [swapping, Bool.false_eq_true, ite_false] at ran
        cases ran
        exact joinMixed_keeps given st inv cmd t src w pane _ dispose safe
  simp only [transfer, Bool.false_eq_true, ite_false] at ran
  by_cases json : (textOf (entryName cmd) == "select-layout" && w.floating.isNone &&
      (positionals cmd).head?.any LayoutV2.isJsonBytes) = true
  · simp only [json, ite_true] at ran
    obtain ⟨raw, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases parsed : LayoutV2.read raw with
    | error _ => rw [parsed] at ran; cases ran
    | ok layout =>
      rw [parsed] at ran
      by_cases hasZ : layout.leaves.any (·.zindex.isSome) = true
      · simp only [hasZ, ite_true, Pure.pure, Option.some.injEq] at ran
        exact ran ▸ arrangeMixed_keeps given st inv cmd .select t w (floatLayoutOf given st w)
      · simp only [hasZ, Bool.false_eq_true, ite_false] at ran
        cases ran
  simp only [json, Bool.false_eq_true, ite_false] at ran
  obtain ⟨l, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  simp only [Pure.pure] at ran
  repeat' first
    | (have same := Option.some.inj ran
       subst step
       first
       | exact mixedZoomSelection_keeps st _ _ _ _
       | exact Keeps.refl st
       | exact floatCreate_keeps ..
       | exact mixedTileCreate_keeps ..
       | exact resizeFloating_keeps ..
       | exact resizeOverZoomFloating_keeps ..
       | exact resizeMixedTile_keeps ..
       | exact killMixed_keeps _ _ _ _ _ _ _ _ safe
       | exact rotateMixed_keeps ..
       | exact resizeMixedWindow_keeps ..
       | exact arrangeMixed_keeps ..
       | exact floatEditSelect_keeps ..
       | exact withTarget_keeps (fun _ => moveFloating_keeps ..))
    | (have absent : none = some step := ran; cases absent)
    | split at ran
    | dsimp only at ran

theorem runFloatingUnchecked_keeps {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} {dispose : Option Groups.Dispose} (safe : DisposeKeeps dispose)
    (ran : runFloatingUnchecked g st inv cmd dispose = some step) : StepKeeps st step := by
  obtain ⟨raw, picked, rfl⟩ := Option.map_eq_some_iff.mp ran
  exact finishFloating_property (Keeps.refl st) (floatTransition_keeps safe picked)

end Tmuxspec.Server.Exec.RawClientFrame
