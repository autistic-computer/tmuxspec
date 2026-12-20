import Tmuxspec.Server.ExecExeThm
import Tmuxspec.Server.ExecJsonThm
import Tmuxspec.Server.ExecLiveGroupsThm
import Tmuxspec.Server.PanesFloatingThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open Panes (has flag entryName)

theorem panes_entryName_eq (cmd : Parse.Cmd) : Sessions.entryName cmd = Panes.entryName cmd := by
  cases cmd; rfl

theorem panes_has_eq (cmd : Parse.Cmd) (c : Char) : Sessions.has cmd c = Panes.has cmd c := by
  cases cmd; rfl

theorem panes_has_fun_eq (cmd : Parse.Cmd) : Sessions.has cmd = Panes.has cmd :=
  funext (panes_has_eq cmd)

theorem panes_flag_eq (cmd : Parse.Cmd) (c : Char) : Sessions.flag cmd c = Panes.flag cmd c := by
  cases cmd; rfl

theorem panes_positionals_eq (cmd : Parse.Cmd) : Sessions.positionals cmd = Panes.positionals cmd := by
  cases cmd; rfl

theorem safeAutomaticRenumberBool_iff (g : Given) (st : State) :
    safeAutomaticRenumberBool g st = true ↔ Sessions.SafeAutomaticRenumber g st := by
  unfold safeAutomaticRenumberBool Sessions.SafeAutomaticRenumber
    Sessions.AutomaticRenumberOff Sessions.DistinctSessionWindows
  simp only [Bool.or_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro (hOff | hDist)
    · left
      rintro id ⟨p, hp, rfl⟩
      exact hOff p hp
    · right
      exact hDist
  · rintro (hOff | hDist)
    · left
      intro p hp
      exact hOff p.1 ⟨p, hp, rfl⟩
    · right
      exact hDist

theorem safeAutomaticRenumber_of_same {g : Given} {a b : State}
    (hSess : b.sessions = a.sessions) (hOpts : b.options = a.options)
    (h : Sessions.SafeAutomaticRenumber g a) : Sessions.SafeAutomaticRenumber g b := by
  rcases h with off | dist
  · left
    intro id hid
    rw [hOpts] at hid
    have eq := off id hid
    simpa only [Sessions.optionNumber, hOpts] using eq
  · right
    intro s hs
    rw [hSess] at hs
    exact dist s hs

theorem selectLayoutV2_last_nodup {l l' : Layout} {f f' : Focus} {input : String} {windowId : Nat}
    (unique : l.paneIds.Nodup)
    (h : selectLayoutV2 l f input windowId = .ok (l', f')) : f'.last.Nodup :=
  LayoutV2.selectLayoutV2_last_nodup unique h

theorem saveLayoutFor_preserves (g : Given) (st : State) (inv : Invocation) (w : Window) :
    Panes.Preserves st (Panes.saveLayoutFor g st inv w) := by
  unfold Panes.saveLayoutFor Panes.saveLayout
  exact Panes.setOption_preserves _ _ _ _

theorem jsonLayout_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (wf : Server.WellFormed full.state)
    (ran : jsonLayout params full inv cmd = some step) : Server.WellFormed step.state := by
  unfold jsonLayout at ran
  split at ran
  · cases ran
  · cases hHead : (Sessions.positionals cmd).head? with
    | none => simp [hHead, bind, Option.bind] at ran
    | some raw =>
      simp only [hHead, bind, Option.bind] at ran
      split at ran
      · cases ran
      · injection ran with ran
        rw [← ran]
        apply Panes.withWindow_prop (P := Server.WellFormed) wf
        intro _ window hw
        have live := Panes.targetWindow_mem hw
        have old := wf.windowsValid window live
        unfold jsonLayoutWindow
        cases hSel : selectLayoutV2 window.layout window.focus (Panes.textOf raw) window.id with
        | error err =>
          cases err with
          | rejected e =>
            dsimp only
            split
            · exact wf
            · exact (Panes.replace_metadata_of_mem (w := Panes.unzoom window) wf live rfl (Panes.unzoom_valid window old) rfl rfl).wf wf
          | outside => exact wf
          | undefined => exact wf
        | ok pair =>
          rcases pair with ⟨layout, focus⟩
          dsimp only
          cases hextra : Panes.scrollbarExtraOption (given params full) full.state window focus.active with
          | none => exact wf
          | some extra =>
            dsimp only
            obtain ⟨_, _, permCells⟩ := LayoutV2.selectLayoutV2_wf hSel
            have hLive := LayoutV2.selectLayoutV2_focus_live hSel (old.paneOrder ▸ old.activePane)
            have hCellsToPanes : layout.root.paneIds.Perm (window.panes.map Pane.id) :=
              permCells.trans (List.Perm.of_eq old.paneOrder.symm)
            have hAct : focus.active ∈ window.panes.map Pane.id :=
              hCellsToPanes.mem_iff.mp hLive.1
            have hNodup : focus.last.Nodup :=
              selectLayoutV2_last_nodup (old.paneOrder ▸ Panes.window_pane_ids_nodup wf live) hSel
            have hLast : focus.last.Nodup ∧
                ∀ id ∈ focus.last, id ∈ window.panes.map Pane.id :=
              ⟨hNodup, fun _ hid => hCellsToPanes.mem_iff.mp (hLive.2 hid)⟩
            have hValid : ({ window with
                layout := layout.refitBorder (Panes.paneBorder (given params full) full.state window) extra,
                focus, zoom := none } : Window).Valid := by
              have v := json_window_valid_border (Panes.paneBorder (given params full) full.state window)
                extra old hSel hAct hLast
              exact ⟨v.layoutHasPane, v.paneOrder, v.paneCells, v.activePane, v.lastPanes⟩
            have savedWf : Server.WellFormed (Panes.saveLayoutFor (given params full) full.state
                (Sessions.withTargetClient (given params full) full.state inv) window) :=
              (saveLayoutFor_preserves _ _ _ _).wf wf
            have savedWin : (Panes.saveLayoutFor (given params full) full.state
                (Sessions.withTargetClient (given params full) full.state inv) window).windows =
                full.state.windows := rfl
            apply replaceWindow_samePanes_wellFormed savedWf hValid
            intro other hm key
            have eq := Panes.same_of_mem_nodup_map wf.windowIds (savedWin ▸ hm) live key
            rw [eq]

theorem decoratePaneStep_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {r : Step} (wfSt : Server.WellFormed st) (wf : Server.WellFormed r.state) :
    Server.WellFormed (Panes.decoratePaneStep g st inv cmd r).state :=
  Panes.decoratePaneStep_property (P := Server.WellFormed) wfSt wf
    (fun f => Panes.zoomState_wellFormed wf f)

theorem completePaneStep_wellFormed {g : Given} {cmd : Parse.Cmd} {r : Step}
    (wf : Server.WellFormed r.state) :
    Server.WellFormed (Panes.completePaneStep g cmd r).state := wf

theorem syntheticSplit_wellFormed (given : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (wf : Server.WellFormed st) :
    let synthetic : Parse.Cmd := match cmd with
      | .mk _ line group flags args =>
        .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args
    Server.WellFormed ((Panes.runUnchecked given st inv synthetic).getD (Panes.silentError st)).state := by
  let synthetic : Parse.Cmd := match cmd with
    | .mk _ line group flags args =>
      .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args
  have hName : Panes.textOf (Panes.entryName synthetic) = "split-window" := by
    cases cmd with
    | mk _ line group flags args =>
      change Panes.textOf ((Parse.table[(Parse.table.toList.map (·.name)).idxOf (bytes "split-window")]?).map
        Parse.Entry.name |>.getD []) = "split-window"
      decide +kernel
  have hExec : Panes.executor (Panes.textOf (Panes.entryName synthetic)) = some Panes.splitWindow := by
    rw [hName]; rfl
  have hNotZoom : Panes.isZoomToggle synthetic = false := by
    simp [Panes.isZoomToggle, hName]
  change Server.WellFormed ((Panes.runUnchecked given st inv synthetic).getD (Panes.silentError st)).state
  simp only [Panes.runUnchecked, hExec, Option.map_some, Option.getD_some, Panes.paneTransition,
    hNotZoom, Bool.false_eq_true, ite_false]
  apply completePaneStep_wellFormed
  apply decoratePaneStep_wellFormed wf
  apply Panes.finish_property wf
  exact (Panes.splitWindow_effect _ inv _ wf).valid

theorem newPaneBody_wellFormed (given : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (wf : Server.WellFormed st) :
    Server.WellFormed (Panes.withWindow given st inv cmd .pane fun t w =>
      match t.pane with
      | none => Panes.silentError st
      | some id =>
        if Panes.has cmd 'L' then
          if Panes.has cmd 'O' then Panes.message st (bytes "modal pane must be floating")
          else if w.floating.any (fun l => l.root.isFloat id) then
            Panes.message st (bytes "can't split a floating pane")
          else if let some l := w.floating then Panes.mixedTileCreate given st inv cmd t w l id
          else if w.zoom.isSome || Panes.has cmd 'Z' then
            let synthetic : Parse.Cmd := match cmd with
              | .mk _ line group flags args =>
                .mk ((Parse.table.toList.map (·.name)).idxOf (bytes "split-window")) line group flags args
            (Panes.runUnchecked given st inv synthetic).getD (Panes.silentError st)
          else Panes.splitWindow given st inv cmd
        else Panes.floatCreate given st inv cmd t w id false).state := by
  apply Panes.withWindow_prop (P := Server.WellFormed) wf
  intro t w hw
  have live := Panes.targetWindow_mem hw
  cases t.pane with
  | none => exact wf
  | some id =>
    dsimp only
    split
    · split
      · exact wf
      · split
        · exact wf
        · split
          · exact (Panes.mixedTileCreate_effect given inv cmd t _ id wf live).valid
          · split
            · exact syntheticSplit_wellFormed given inv cmd wf
            · exact (Panes.splitWindow_effect given inv cmd wf).valid
    · exact (Panes.floatCreate_effect given inv cmd t id false wf live).valid

theorem convertToFloat_wellFormed_of_guard (given : Given) {st : State} (inv : Invocation)
    (cmd : Parse.Cmd) (wf : Server.WellFormed st)
    (guard : ∀ t w id,
      resolveTarget given st inv (Panes.flag cmd 's') .pane {} = .found t →
      Panes.targetWindow st t = some w → t.pane = some id → (paneIn w id).isSome = true) :
    Server.WellFormed (Panes.convertToFloat given st inv cmd).state := by
  unfold Panes.convertToFloat Panes.withTarget
  cases hr : resolveTarget given st inv (Panes.flag cmd 's') .pane {} with
  | fatal => simp only [hr]; exact wf
  | failed _ _ _ => simp only [hr]; unfold Panes.failedTarget; split <;> exact wf
  | found t =>
    simp only [hr]
    cases hr2 : resolveTarget given st inv (Panes.flag cmd 't') .window { windowIndex := true } with
    | fatal => simp only [hr2]; exact wf
    | failed _ _ _ => simp only [hr2]; unfold Panes.failedTarget; split <;> exact wf
    | found _ =>
      simp only [hr2, Id.run, Pure.pure]
      cases hw : Panes.targetWindow st t with
      | none => exact wf
      | some w =>
        have live := Panes.targetWindow_mem hw
        have valid := wf.windowsValid w live
        cases hp : t.pane with
        | none => exact wf
        | some id =>
          have hSome := guard t w id hr hw hp
          have hMem : id ∈ w.panes.map Pane.id := by
            cases hIn : paneIn w id with
            | none => simp [hIn] at hSome
            | some p =>
              exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hIn,
                by simpa [paneIn] using List.find?_some hIn⟩
          have cascade (pos : Int × Int) :
              Server.WellFormed (replaceWindow st { w with floatCascade := pos }) :=
            (Panes.replace_metadata_of_mem (w := { w with floatCascade := pos }) wf live rfl
              ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩ rfl rfl).wf wf
          have activateOk (pos : Int × Int) (data : Floating.Layout) :
              Server.WellFormed (Panes.floatActivateStep st cmd { w with floatCascade := pos } data id).state :=
            (Panes.floatActivateStep_preserves (w := { w with floatCascade := pos }) cmd data id wf live rfl rfl rfl
              ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩ hMem).wf wf
          simp only
          repeat first
            | exact wf
            | exact cascade _
            | exact activateOk _ _
            | split

theorem breakMixed_live (given : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    {source : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (hz : resolveTarget given st inv (Panes.flag cmd 's') .pane {} = .found source)
    (hw : Panes.targetWindow st source = some w) (hp : source.pane = some id)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial) :
    Server.WellFormed (Panes.breakMixed given st inv cmd w l id dispose).state ∧
      Groups.GroupsOK (Panes.breakMixed given st inv cmd w l id dispose).state := by
  unfold Panes.breakMixed
  simp only [Id.run, Pure.pure]
  by_cases hMod : (l.modal == some id) = true
  · simp only [hMod, ite_true]; exact ⟨wf, groups⟩
  · simp only [hMod, Bool.false_eq_true, ite_false]
    let res := Panes.breakPaneForGroups dispose given st inv (Panes.withoutFlags cmd [Parse.Args.ascii 'P'])
    have hRes : Server.WellFormed res.state ∧ Groups.GroupsOK res.state :=
      breakPaneForGroups_live given inv _ wf groups (dispose := dispose) (contract := contract)
    have printedLive (step : Step) (hStep : Server.WellFormed step.state ∧ Groups.GroupsOK step.state) :
        Server.WellFormed (Panes.withTarget given st inv cmd 't' .window { windowIndex := true } fun target =>
          match target.session.bind (sessionById step.state), paneById step.state id with
          | some session, some (owner, _) =>
            match session.links.find? (·.window == owner.id) with
            | some link => Panes.printResult given st inv cmd (Panes.linkTarget session link id) step
            | none => step
          | _, _ => step).state ∧
        Groups.GroupsOK (Panes.withTarget given st inv cmd 't' .window { windowIndex := true } fun target =>
          match target.session.bind (sessionById step.state), paneById step.state id with
          | some session, some (owner, _) =>
            match session.links.find? (·.window == owner.id) with
            | some link => Panes.printResult given st inv cmd (Panes.linkTarget session link id) step
            | none => step
          | _, _ => step).state := by
      apply Panes.withTarget_prop (P := fun s => Server.WellFormed s ∧ Groups.GroupsOK s) ⟨wf, groups⟩
      intro target
      split
      · split
        · exact Panes.printResult_property (P := fun s => Server.WellFormed s ∧ Groups.GroupsOK s) ⟨wf, groups⟩ hStep
        · exact hStep
      · exact hStep
    by_cases hStat : ((Panes.breakPaneForGroups dispose given st inv (Panes.withoutFlags cmd [Parse.Args.ascii 'P'])).status != .ok) = true
    · simp only [hStat, ite_true]
      refine Panes.unzoomMixedBreakError_property _ _ _ _ _ _ _
        (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) hRes ?_
      exact ⟨(Panes.unzoomMixedAt_preserves given hRes.1 _).wf hRes.1,
        Groups.groupsOK_of_sessions (Panes.unzoomMixedAt_sessions ..) hRes.2⟩
    · simp only [hStat, Bool.false_eq_true, ite_false]
      by_cases hOne : (w.panes.length == 1) = true
      · simp only [hOne, ite_true]
        exact printedLive res hRes
      · simp only [hOne, Bool.false_eq_true, ite_false]
        have more : w.panes.length ≠ 1 := fun eq => hOne (beq_iff_eq.mpr eq)
        cases hCh : windowById res.state w.id with
        | none => exact hRes
        | some changed =>
          cases hCr : windowById res.state st.nextWindow with
          | none => exact hRes
          | some created =>
            cases hLay : Panes.removeFloatMetadata ((Panes.mixedUnzoom w l).floating.getD l) id with
            | none => exact ⟨wf, groups⟩
            | some layout =>
              dsimp only
              let lFixed := layout.fixStatus (Formats.paneStatus (Panes.zoomContext given) st w)
              apply Panes.withTarget_prop (P := fun s => Server.WellFormed s ∧ Groups.GroupsOK s) ⟨wf, groups⟩
              intro target
              have hStep : Server.WellFormed (replaceWindow (Panes.updateFloatingWindow res.state (Panes.unzoom changed) lFixed)
                  { created with layout := { created.layout with root := .pane id l.width l.height } }) ∧
                  Groups.GroupsOK (replaceWindow (Panes.updateFloatingWindow res.state (Panes.unzoom changed) lFixed)
                  { created with layout := { created.layout with root := .pane id l.width l.height } }) := by
                have hChMem : changed ∈ res.state.windows := List.mem_of_find?_eq_some hCh
                have hMidWf : Server.WellFormed (Panes.updateFloatingWindow res.state (Panes.unzoom changed) lFixed) :=
                  (Panes.updateFloatingWindow_after_unzoom_preserves hRes.1 hChMem lFixed).wf hRes.1
                have hCrIds := breakPaneForGroups_created_ids wf hz hw hp more (dispose := dispose) hCr
                have hCrMem : created ∈ res.state.windows := List.mem_of_find?_eq_some hCr
                have hCrId : created.id = st.nextWindow := by simpa [windowById] using List.find?_some hCr
                have hCrValid := hRes.1.windowsValid created hCrMem
                let newCreated : Window := { created with layout := { created.layout with root := .pane id l.width l.height } }
                have hNewValid : newCreated.Valid := by
                  have hRootIds : newCreated.layout.root.paneIds = created.layout.root.paneIds := by
                    rw [hCrIds.1]; rfl
                  have hPaneIds : newCreated.layout.paneIds = created.layout.paneIds := by
                    change (newCreated.layout.paneOrder).getD newCreated.layout.root.paneIds =
                      (created.layout.paneOrder).getD created.layout.root.paneIds
                    rw [show newCreated.layout.paneOrder = created.layout.paneOrder from rfl, hCrIds.2]
                    simpa only [Option.getD_none] using hRootIds
                  exact ⟨hRootIds.symm ▸ hCrValid.layoutHasPane, hPaneIds.symm ▸ hCrValid.paneOrder,
                    hPaneIds.symm ▸ hRootIds.symm ▸ hCrValid.paneCells, hCrValid.activePane, hCrValid.lastPanes⟩
                have hFinWf : Server.WellFormed (replaceWindow (Panes.updateFloatingWindow res.state (Panes.unzoom changed) lFixed) newCreated) := by
                  apply replaceWindow_samePanes_wellFormed hMidWf hNewValid
                  intro other hm key
                  obtain ⟨orig, hOrig, hEq⟩ := List.mem_map.mp hm
                  have hOrigId : orig.id = other.id := by
                    dsimp only at hEq
                    split at hEq
                    · next hHit => subst hEq; exact beq_iff_eq.mp hHit
                    · subst hEq; rfl
                  have hSameOrig : orig = created :=
                    Panes.same_of_mem_nodup_map hRes.1.windowIds hOrig hCrMem (hOrigId.trans key)
                  subst orig
                  dsimp only at hEq
                  split at hEq
                  · next hHit =>
                    subst hEq
                    have hEqCh : changed = created :=
                      Panes.same_of_mem_nodup_map hRes.1.windowIds hChMem hCrMem (beq_iff_eq.mp hHit).symm
                    subst hEqCh
                    exact .refl _
                  · subst hEq
                    exact .refl _
                exact ⟨hFinWf, hRes.2⟩
              split
              · split
                · exact Panes.printResult_property (P := fun s => Server.WellFormed s ∧ Groups.GroupsOK s) ⟨wf, groups⟩ hStep
                · exact hStep
              · exact hStep

theorem swapMixed_wellFormed_of_guard (given : Given) {st : State} (cmd : Parse.Cmd)
    {src dst : Window} {source target : Pane}
    (wf : Server.WellFormed st) (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (sp : source ∈ src.panes) (tp : target ∈ dst.panes) :
    Server.WellFormed (Panes.swapMixed given st cmd src dst source target).state := by
  let left := Panes.floatLayoutOf given st src
  let right := Panes.floatLayoutOf given st dst
  have unzoomed : Server.WellFormed (replaceWindow st (Panes.swapUnzoom dst right)) := by
    unfold Panes.swapUnzoom
    split
    · exact (Panes.replace_metadata_of_mem wf dm (Panes.mixedUnzoom_id dst right)
        (Panes.mixedUnzoom_valid dst right (wf.windowsValid dst dm))
        (congrArg (List.map Pane.id) (Panes.mixedUnzoom_panes dst right))
        (congrArg Layout.root (Panes.mixedUnzoom_layout dst right)).symm).wf wf
    · exact (Panes.replace_metadata_of_mem (w := Panes.unzoom dst) wf dm rfl
        (Panes.unzoom_valid dst (wf.windowsValid dst dm)) rfl rfl).wf wf
  have noExchange : Server.WellFormed
      (if Panes.has cmd 'Z' || dst.zoom.isNone then st else replaceWindow st (Panes.swapUnzoom dst right)) := by
    split
    · exact wf
    · exact unzoomed
  have rezoomed (fl : Floating.Layout) (tgt : Nat) :
      Server.WellFormed (replaceWindow st
        (Panes.mixedZoom given st (Panes.unzoom (Panes.floatWindowWith dst fl)) fl tgt)) :=
    (Panes.replace_metadata_of_mem
      (w := Panes.mixedZoom given st (Panes.unzoom (Panes.floatWindowWith dst fl)) fl tgt)
      wf dm (Panes.mixedZoom_id ..)
      (Panes.mixedZoom_valid _ _ _ _ _
        (Panes.unzoom_valid _ (Panes.floatWindowWith_valid dst fl (wf.windowsValid dst dm))))
      (congrArg (List.map Pane.id) (Panes.mixedZoom_ids ..))
      (congrArg Layout.root
        (Panes.mixedZoom_layout given st (Panes.unzoom (Panes.floatWindowWith dst fl)) fl tgt).symm)).wf wf
  have foldWf : ∀ (rename : Nat → Nat) (xs : List (Window × Floating.Layout)) (acc : State),
      Server.WellFormed acc →
      Server.WellFormed (xs.foldl (fun acc (pair : Window × Floating.Layout) =>
        match windowById acc pair.1.id with
        | none => acc
        | some w =>
          let plain := (Panes.mixedUnzoom pair.1 pair.2).floating.getD { pair.2 with live := none }
          let overZoom := (w.panes.map Pane.id).filter fun i =>
            st.floatOverZoom.contains i || left.overZoom.contains i || right.overZoom.contains i
          let swapped := (Panes.swapFloatTree { plain with live := none, overZoom } rename).fixStatus
            (Formats.paneStatus (Panes.zoomContext given) acc w)
          let w := Panes.unzoom (Panes.floatWindowWith w swapped)
          let w := if pair.1.zoom.isSome && Panes.has cmd 'Z' then
              Panes.mixedZoom given acc w swapped (Panes.rezoomTarget pair.1 w swapped)
            else w
          replaceWindow acc w) acc) := by
    intro rename xs
    induction xs with
    | nil => intro acc hAcc; exact hAcc
    | cons hd tl ih =>
      intro acc hAcc
      apply ih
      dsimp only
      cases hw : windowById acc hd.1.id with
      | none => exact hAcc
      | some w =>
        dsimp only
        have wMem := List.mem_of_find?_eq_some hw
        have wValid := hAcc.windowsValid w wMem
        have baseValid (fl : Floating.Layout) : (Panes.unzoom (Panes.floatWindowWith w fl)).Valid :=
          Panes.unzoom_valid _ (Panes.floatWindowWith_valid w fl wValid)
        have zoomOk (fl : Floating.Layout) (tgt : Nat) :
            Server.WellFormed (replaceWindow acc
              (Panes.mixedZoom given acc (Panes.unzoom (Panes.floatWindowWith w fl)) fl tgt)) :=
          (Panes.replace_metadata_of_mem
            (w := Panes.mixedZoom given acc (Panes.unzoom (Panes.floatWindowWith w fl)) fl tgt)
            hAcc wMem (Panes.mixedZoom_id ..)
            (Panes.mixedZoom_valid _ _ _ _ _ (baseValid fl))
            (congrArg (List.map Pane.id) (Panes.mixedZoom_ids ..))
            (congrArg Layout.root (Panes.mixedZoom_layout given acc (Panes.unzoom (Panes.floatWindowWith w fl)) fl tgt).symm)).wf hAcc
        split
        · exact zoomOk _ _
        · exact (Panes.replace_metadata_of_mem (w := Panes.unzoom (Panes.floatWindowWith w _)) hAcc wMem rfl (baseValid _) rfl rfl).wf hAcc
  unfold Panes.swapMixed
  simp only [Id.run, Pure.pure]
  by_cases hMod : ((Panes.floatLayoutOf given st src).modal == some source.id ||
      (Panes.floatLayoutOf given st dst).modal == some target.id) = true
  · simp only [hMod, ite_true]; exact wf
  · simp only [hMod, Bool.false_eq_true, ite_false]
    have hModL : (Panes.floatLayoutOf given st src).modal ≠ some source.id := fun eq => hMod (by simp [eq])
    have hModR : (Panes.floatLayoutOf given st dst).modal ≠ some target.id := fun eq => hMod (by simp [eq])
    by_cases hDir : (Panes.has cmd 'D' || Panes.has cmd 'U') = true
    · simp only [hDir, ite_true]
      by_cases hFl : (Panes.floatLayoutOf given st dst).root.isFloat target.id = true
      · simp only [hFl, Bool.true_and, ite_true]
        split
        · split
          · exact rezoomed _ _
          · exact wf
        · exact unzoomed
      · simp only [hFl, Bool.false_eq_true, ite_false]
        let tiles := (dst.panes.map Pane.id).filter fun i => !(Panes.floatLayoutOf given st dst).root.isFloat i
        let adj := Panes.adjacentId tiles target.id (Panes.has cmd 'D')
        have hTMem : target.id ∈ tiles := List.mem_filter.mpr ⟨List.mem_map_of_mem tp, by simp [hFl]⟩
        have hAdjMem : adj ∈ dst.panes.map Pane.id := by
          have hTile : adj ∈ tiles := by
            let order := if Panes.has cmd 'D' then tiles else tiles.reverse
            have hOrdMem : ∀ x, x ∈ order → x ∈ tiles := fun x hx => by
              dsimp only [order] at hx; split at hx
              · exact hx
              · exact List.mem_reverse.mp hx
            have hDef : order.headD target.id ∈ tiles := by
              cases hO : order with
              | nil => exact hTMem
              | cons a _ => exact hOrdMem a (hO ▸ List.mem_cons_self ..)
            have mem_dropWhile : ∀ (pred : Nat → Bool) (xs : List Nat) (a : Nat),
                a ∈ xs.dropWhile pred → a ∈ xs := by
              intro pred xs a ha
              induction xs with
              | nil => simpa using ha
              | cons y ys ih =>
                simp only [List.dropWhile_cons] at ha
                split at ha
                · exact List.mem_cons_of_mem y (ih ha)
                · exact ha
            change ((order.dropWhile (· != target.id)).drop 1).headD (order.headD target.id) ∈ tiles
            cases hD : (order.dropWhile (· != target.id)).drop 1 with
            | nil => exact hDef
            | cons a _ =>
              have h1 : a ∈ (order.dropWhile (· != target.id)).drop 1 := hD ▸ List.mem_cons_self ..
              exact hOrdMem a (mem_dropWhile _ _ a (List.mem_of_mem_drop h1))
          exact (List.mem_filter.mp hTile).1
        obtain ⟨a, haMem, haId⟩ := List.mem_map.mp hAdjMem
        have hFound : (paneIn dst adj).isSome = true := by
          cases hIn : paneIn dst adj with
          | none =>
            exfalso
            have := List.find?_eq_none.mp hIn a haMem
            simp [haId] at this
          | some _ => rfl
        cases hIn : paneIn dst adj with
        | none => simp [hIn] at hFound
        | some chosen =>
          have hChMem : chosen ∈ dst.panes := List.mem_of_find?_eq_some hIn
          simp only [Option.getD_some]
          by_cases hSameP : (chosen.id == target.id) = true
          · simp only [hSameP, ite_true]
            by_cases hc : (dst.zoom.isNone || !Panes.has cmd 'Z' || dst.floating.isNone) = true
            · simp only [hc, ite_true]
              exact noExchange
            · simp only [hc, Bool.false_eq_true, ite_false]
              exact rezoomed _ _
          · simp only [hSameP, Bool.false_eq_true, ite_false]
            have hSwapWf : Server.WellFormed (Panes.applySwap st dst dst chosen target (Panes.has cmd 'd')).state :=
              (Panes.sameSwap_preserves wf dm (List.mem_map_of_mem hChMem) (List.mem_map_of_mem tp) (Panes.has cmd 'd')).wf wf
            exact foldWf _ _ _ hSwapWf
    · simp only [hDir, Bool.false_and, Bool.false_eq_true, ite_false]
      by_cases hSameP : (source.id == target.id) = true
      · simp only [hSameP, ite_true]
        by_cases hc : (dst.zoom.isNone || !Panes.has cmd 'Z' || dst.floating.isNone) = true
        · simp only [hc, ite_true]
          exact noExchange
        · simp only [hc, Bool.false_eq_true, ite_false]
          exact rezoomed _ _
      · simp only [hSameP, Bool.false_eq_true, ite_false]
        have hSwapWf := (Panes.applySwap_effect wf sm dm sp tp (Panes.has cmd 'd')).2.2
        exact foldWf _ _ _ hSwapWf

example :
    let src := (windowById Panes.beforeMarkedSwap 0).getD default
    let dst := (windowById Panes.beforeMarkedSwap 1).getD default
    let source := (paneIn src 0).getD default
    let target := (paneIn dst 1).getD default
    Server.WellFormed (Panes.swapMixed Panes.fixtureGiven Panes.beforeMarkedSwap Panes.markedSwapCmd
      src dst source target).state := by
  intro src dst source target
  have presentLeft : (windowById Panes.beforeMarkedSwap 0).isSome := by
    simp only [Panes.beforeMarkedSwap]
    checkPaneSequence
  have presentRight : (windowById Panes.beforeMarkedSwap 1).isSome := by
    simp only [Panes.beforeMarkedSwap]
    checkPaneSequence
  have left : windowById Panes.beforeMarkedSwap 0 = some src :=
    (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp presentLeft) default).symm
  have right : windowById Panes.beforeMarkedSwap 1 = some dst :=
    (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp presentRight) default).symm
  have sourcePane : paneIn src 0 = some source := by
    dsimp only [src, source, Panes.beforeMarkedSwap]
    checkPaneSequence
  have targetPane : paneIn dst 1 = some target := by
    dsimp only [dst, target, Panes.beforeMarkedSwap]
    checkPaneSequence
  exact swapMixed_wellFormed_of_guard _ _ Panes.beforeMarkedSwap_wellFormed
    (List.mem_of_find?_eq_some left) (List.mem_of_find?_eq_some right)
    (List.mem_of_find?_eq_some sourcePane) (List.mem_of_find?_eq_some targetPane)

theorem retileFloating_wellFormed_of_mem (given : Given) {st : State} (cmd : Parse.Cmd)
    {w : Window} (l : Floating.Layout) {id : Nat}
    (wf : Server.WellFormed st) (live : w ∈ st.windows) (mem : id ∈ w.panes.map Pane.id) :
    Server.WellFormed (Panes.retileFloating given st cmd w l id).state := by
  unfold Panes.retileFloating
  simp only [Id.run, Pure.pure]
  split
  · split
    · exact wf
    split
    · exact (Panes.floatActivateStep_preserves (w := Panes.unzoom w) cmd _ id wf live rfl rfl rfl
        (Panes.unzoom_valid w (wf.windowsValid w live)) mem).wf wf
    · exact (Panes.updateFloatingWindow_after_unzoom_preserves wf live _).wf wf
  · exact wf

theorem joinMixed_live_of_guard (given : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (t : Find.FindState) {src dst : Window} {p : Pane} {id : Nat}
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (sm : src ∈ st.windows) (dm : dst ∈ st.windows) (pm : p ∈ src.panes)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (guardId : (Panes.floatLayoutOf given st src).modal ≠ some p.id →
      (Panes.floatLayoutOf given st dst).modal ≠ some id → src.id ≠ dst.id → p.id ≠ id)
    (guardRen : (Panes.floatLayoutOf given st src).modal ≠ some p.id →
      (Panes.floatLayoutOf given st dst).modal ≠ some id →
      src.id ≠ dst.id → src.panes.length = 1 → (dispose.isSome || st.sessions.any (·.group.isSome)) = true →
      SafeDispositionRenumber given st) :
    Server.WellFormed (Panes.joinMixed given st inv cmd t src dst p id dispose).state ∧
      Groups.GroupsOK (Panes.joinMixed given st inv cmd t src dst p id dispose).state := by
  let dest0 := Panes.floatLayoutOf given st dst
  let origin0 := Panes.floatLayoutOf given st src
  unfold Panes.joinMixed
  simp only [Id.run, Pure.pure]
  by_cases hMod : ((Panes.floatLayoutOf given st src).modal == some p.id ||
      (Panes.floatLayoutOf given st dst).modal == some id) = true
  · simp only [hMod, ite_true]; exact ⟨wf, groups⟩
  · simp only [hMod, Bool.false_eq_true, ite_false]
    have hModO : (Panes.floatLayoutOf given st src).modal ≠ some p.id := fun eq => hMod (by simp [eq])
    have hModD : (Panes.floatLayoutOf given st dst).modal ≠ some id := fun eq => hMod (by simp [eq])
    let same := src.id == dst.id
    let dstPlain := if dst.floating.isSome then Panes.mixedUnzoom dst dest0 else Panes.unzoom dst
    let srcPlain := if same then dstPlain else if src.floating.isSome then Panes.mixedUnzoom src origin0 else Panes.unzoom src
    have hDstPlainId : dstPlain.id = dst.id := by
      dsimp only [dstPlain]; split
      · exact Panes.mixedUnzoom_id ..
      · rfl
    have hDstPlainPanes : dstPlain.panes = dst.panes := by
      dsimp only [dstPlain]; split
      · exact Panes.mixedUnzoom_panes ..
      · rfl
    have hDstPlainLayout : dstPlain.layout = dst.layout := by
      dsimp only [dstPlain]; split
      · exact Panes.mixedUnzoom_layout ..
      · rfl
    have hDstPlainValid : dstPlain.Valid := by
      dsimp only [dstPlain]; split
      · exact Panes.mixedUnzoom_valid dst dest0 (wf.windowsValid dst dm)
      · exact Panes.unzoom_valid dst (wf.windowsValid dst dm)
    have hSrcPlainId : srcPlain.id = src.id := by
      dsimp only [srcPlain]; split
      · next hEq => exact hDstPlainId.trans (beq_iff_eq.mp hEq).symm
      · split
        · exact Panes.mixedUnzoom_id ..
        · rfl
    have hSrcPlainPanes : srcPlain.panes = src.panes := by
      dsimp only [srcPlain]; split
      · next hEq =>
        have eq := Panes.same_of_mem_nodup_map wf.windowIds sm dm (beq_iff_eq.mp hEq)
        subst eq; exact hDstPlainPanes
      · split
        · exact Panes.mixedUnzoom_panes ..
        · rfl
    have hSrcPlainLayout : srcPlain.layout = src.layout := by
      dsimp only [srcPlain]; split
      · next hEq =>
        have eq := Panes.same_of_mem_nodup_map wf.windowIds sm dm (beq_iff_eq.mp hEq)
        subst eq; exact hDstPlainLayout
      · split
        · exact Panes.mixedUnzoom_layout ..
        · rfl
    have hSrcPlainValid : srcPlain.Valid := by
      dsimp only [srcPlain]; split
      · exact hDstPlainValid
      · split
        · exact Panes.mixedUnzoom_valid src origin0 (wf.windowsValid src sm)
        · exact Panes.unzoom_valid src (wf.windowsValid src sm)
    let unz1 := replaceWindow st dstPlain
    have wfUnz1 : Server.WellFormed unz1 :=
      (Panes.replace_metadata_of_mem wf dm hDstPlainId hDstPlainValid
        (congrArg (List.map Pane.id) hDstPlainPanes) (congrArg Layout.root hDstPlainLayout.symm)).wf wf
    let unzoomed := if same then unz1 else replaceWindow unz1 srcPlain
    have hUnzSess : unzoomed.sessions = st.sessions := by dsimp only [unzoomed]; split <;> rfl
    have hUnzOpts : unzoomed.options = st.options := by dsimp only [unzoomed]; split <;> rfl
    have hUnzNextP : unzoomed.nextPane = st.nextPane := by dsimp only [unzoomed]; split <;> rfl
    have wfUnz : Server.WellFormed unzoomed := by
      dsimp only [unzoomed]
      split
      · exact wfUnz1
      · next hDiff =>
        have hNeF : (src.id == dst.id) = false := Bool.eq_false_iff.mpr hDiff
        have hSrcIn1 : src ∈ unz1.windows :=
          List.mem_map.mpr ⟨src, sm, by simp [hDstPlainId, hNeF]⟩
        exact (Panes.replace_metadata_of_mem wfUnz1 hSrcIn1 hSrcPlainId hSrcPlainValid
          (congrArg (List.map Pane.id) hSrcPlainPanes) (congrArg Layout.root hSrcPlainLayout.symm)).wf wfUnz1
    have grpUnz : Groups.GroupsOK unzoomed := Groups.groupsOK_of_sessions hUnzSess groups
    have dstInUnz : dstPlain ∈ unzoomed.windows := by
      have in1 : dstPlain ∈ unz1.windows := List.mem_map.mpr ⟨dst, dm, by simp [hDstPlainId]⟩
      dsimp only [unzoomed]
      split
      · exact in1
      · next hDiff =>
        have hNe : dstPlain.id ≠ srcPlain.id := by
          rw [hDstPlainId, hSrcPlainId]
          exact fun eq => hDiff (beq_iff_eq.mpr eq.symm)
        exact List.mem_map.mpr ⟨dstPlain, in1, by simp [hNe]⟩
    have srcInUnz : srcPlain ∈ unzoomed.windows := by
      dsimp only [unzoomed]
      split
      · next hEq =>
        have eq : srcPlain = dstPlain := by simp [srcPlain, hEq]
        rw [eq]
        exact List.mem_map.mpr ⟨dst, dm, by simp [hDstPlainId]⟩
      · next hDiff =>
        have hNeF : (src.id == dst.id) = false := Bool.eq_false_iff.mpr hDiff
        have in1 : src ∈ unz1.windows := List.mem_map.mpr ⟨src, sm, by simp [hDstPlainId, hNeF]⟩
        exact List.mem_map.mpr ⟨src, in1, by simp [hSrcPlainId]⟩
    by_cases hSameP : (p.id == id) = true
    · simp only [hSameP, ite_true]
      by_cases hFl : ((if dst.floating.isSome then Panes.mixedUnzoom dst (Panes.floatLayoutOf given st dst) else Panes.unzoom dst).floating.getD (Panes.floatLayoutOf given st dst)).root.isFloat id = true
      · simp only [hFl, ite_true]
        have hEqWin : src.id = dst.id := by
          by_cases hDiff : src.id = dst.id
          · exact hDiff
          · exact (guardId hModO hModD hDiff (beq_iff_eq.mp hSameP)).elim
        have hEqW := Panes.same_of_mem_nodup_map wf.windowIds sm dm hEqWin
        subst hEqW
        have hMem : id ∈ dstPlain.panes.map Pane.id := by
          rw [hDstPlainPanes, ← beq_iff_eq.mp hSameP]
          exact List.mem_map_of_mem pm
        have hRetWf := retileFloating_wellFormed_of_mem given cmd (dstPlain.floating.getD dest0) wfUnz dstInUnz hMem
        have hRetSess := Panes.retileFloating_sessions given unzoomed cmd dstPlain (dstPlain.floating.getD dest0) id
        exact ⟨hRetWf, Groups.groupsOK_of_sessions hRetSess grpUnz⟩
      · simp only [hFl, Bool.false_eq_true, ite_false]
        exact ⟨wfUnz, grpUnz⟩
    · simp only [hSameP, Bool.false_eq_true, ite_false]
      by_cases hFl : ((if dst.floating.isSome then Panes.mixedUnzoom dst (Panes.floatLayoutOf given st dst) else Panes.unzoom dst).floating.getD (Panes.floatLayoutOf given st dst)).root.isFloat id = true
      · simp only [hFl, ite_true]
        exact ⟨wfUnz, grpUnz⟩
      · simp only [hFl, Bool.false_eq_true, ite_false]
        let dest := dstPlain.floating.getD dest0
        cases hss : Panes.splitSize given unzoomed inv cmd t
            (Panes.mixedSplitReference cmd dest
              (((dest.root.lookup id).map (fun (r, _) => Floating.dimension r (Panes.axis cmd))).getD 0)) with
        | none => exact ⟨wf, groups⟩
        | some parsed =>
          cases parsed with
          | error err => exact ⟨wfUnz, grpUnz⟩
          | ok size =>
            by_cases hsb : (!Panes.scrollbarExtraReady given unzoomed dstPlain id) = true
            · dsimp only [unzoomed, unz1, dstPlain, srcPlain, same, dest0, origin0] at hsb
              simp only [hsb, ite_true, Panes.outside]; exact ⟨wf, groups⟩
            · dsimp only [unzoomed, unz1, dstPlain, srcPlain, same, dest0, origin0] at hsb
              simp only [hsb, Bool.false_eq_true, ite_false]
              cases hres : Panes.reserveMixedTile given unzoomed dstPlain cmd dest.root id st.nextPane size with
              | none => exact ⟨wfUnz, grpUnz⟩
              | some root =>
                let backed := Panes.addFloatingSlot dstPlain st.nextPane
                  (Layout.insertPane id st.nextPane (Panes.has cmd 'b') dstPlain.layout.paneIds)
                have hAfterIds : backed.root.paneIds.Perm (unzoomed.nextPane :: dstPlain.panes.map Pane.id) := by
                  rw [hUnzNextP]
                  have h1 : backed.root.paneIds = dstPlain.layout.root.paneIds ++ [st.nextPane] := by
                    change (Cell.node .tb dstPlain.layout.root.sx (dstPlain.layout.root.sy + 2)
                      [dstPlain.layout.root, Cell.pane st.nextPane dstPlain.layout.root.sx 1]).paneIds = _
                    rw [LayoutIds.ids_node]
                    simp [List.flatMap, Cell.paneIds, Cell.panes]
                  rw [h1]
                  have h2 : (dstPlain.layout.root.paneIds ++ [st.nextPane]).Perm (st.nextPane :: dstPlain.layout.root.paneIds) :=
                    List.perm_append_singleton st.nextPane dstPlain.layout.root.paneIds
                  exact h2.trans (List.Perm.cons st.nextPane
                    ((wfUnz.windowsValid dstPlain dstInUnz).paneCells.symm.trans
                      (List.Perm.of_eq (wfUnz.windowsValid dstPlain dstInUnz).paneOrder.symm)))
                have hRes := transferPaneForGroups_live_of_perm (target := id) given cmd t wfUnz grpUnz srcInUnz dstInUnz
                  (hSrcPlainPanes.symm ▸ pm) hAfterIds (dispose := dispose) (contract := contract) fun hGrp hDiff hOne => by
                    rw [hSrcPlainId, hDstPlainId] at hDiff
                    rw [hSrcPlainPanes] at hOne
                    rw [hUnzSess] at hGrp
                    exact (guardRen hModO hModD hDiff hOne hGrp).imp_left
                      (safeAutomaticRenumber_of_same hUnzSess hUnzOpts)
                have finish (result : Step) (hR : Server.WellFormed result.state ∧ Groups.GroupsOK result.state) :
                    (fun step : Step => Server.WellFormed step.state ∧ Groups.GroupsOK step.state) (Id.run do
                      if result.status != .ok then return { result with events := (Panes.leaveZoomEvents given st dst ++ (if same then [] else Panes.leaveZoomEvents given st src)) ++ result.events }
                      let next := result.state
                      let some target := windowById next dst.id | return Panes.silentError st
                      let dest := { dstPlain.floating.getD dest0 with root }
                      let dest := if same then Panes.removeFloatMetadata dest p.id else some dest
                      let some dest := dest | return Panes.outside st "mixed transfer removal"
                      let destOver := if (st.floatOverZoom.contains p.id || (srcPlain.floating.getD origin0).overZoom.contains p.id) &&
                          !dest.overZoom.contains p.id then p.id :: dest.overZoom else dest.overZoom
                      let dest := { dest with root := (dest.root.mapIds (fun i => if i == st.nextPane then p.id else i)).fixOffsets 0 0
                                              zOrder := Layout.insertPane id p.id (Panes.has cmd 'b') dest.zOrder
                                              overZoom := destOver, live := none }
                      let next := Panes.updateFloatingWindow next (Panes.unzoom target)
                        (dest.fixStatus (Formats.paneStatus (Panes.zoomContext given) next target))
                      let next := if same then next else
                        match windowById next src.id, Panes.removeFloatMetadata (srcPlain.floating.getD origin0) p.id with
                        | some changed, some l => Panes.updateFloatingWindow next (Panes.unzoom changed)
                          ((Panes.manualRefitMixed given next changed l).fixStatus
                            (Formats.paneStatus (Panes.zoomContext given) next changed))
                        | _, _ => next
                      let events := (Panes.leaveZoomEvents given st dst ++ (if same then [] else Panes.leaveZoomEvents given st src)) ++ result.events
                      return { result with state := next, events }) := by
                  simp only [Id.run, Pure.pure]
                  cases hSt : (result.status != .ok) with
                  | true => simp only [ite_true]; exact hR
                  | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    cases hTgt : windowById result.state dst.id with
                    | none => dsimp only; exact ⟨wf, groups⟩
                    | some target =>
                      dsimp only
                      cases hRm : (if same then Panes.removeFloatMetadata { dstPlain.floating.getD dest0 with root } p.id
                          else some { dstPlain.floating.getD dest0 with root }) with
                      | none => dsimp only; exact ⟨wf, groups⟩
                      | some dest1 =>
                        dsimp only
                        let destOver := if (st.floatOverZoom.contains p.id || (srcPlain.floating.getD origin0).overZoom.contains p.id) &&
                            !dest1.overZoom.contains p.id then p.id :: dest1.overZoom else dest1.overZoom
                        let dest2 := ({ dest1 with root := (dest1.root.mapIds (fun i => if i == st.nextPane then p.id else i)).fixOffsets 0 0
                                                   zOrder := Layout.insertPane id p.id (Panes.has cmd 'b') dest1.zOrder
                                                   overZoom := destOver, live := none }).fixStatus
                          (Formats.paneStatus (Panes.zoomContext given) result.state target)
                        have hTgtMem : target ∈ result.state.windows := List.mem_of_find?_eq_some hTgt
                        have wfNext1 := (Panes.updateFloatingWindow_after_unzoom_preserves hR.1 hTgtMem dest2).wf hR.1
                        have grpNext1 : Groups.GroupsOK (Panes.updateFloatingWindow result.state (Panes.unzoom target) dest2) :=
                          Groups.groupsOK_of_sessions (by simp [Panes.updateFloatingWindow, replaceWindow]) hR.2
                        by_cases hSame : same = true
                        · simp only [hSame, ite_true]
                          exact ⟨wfNext1, grpNext1⟩
                        · simp only [hSame, Bool.false_eq_true, ite_false]
                          cases hSrcW : windowById (Panes.updateFloatingWindow result.state (Panes.unzoom target) dest2) src.id with
                          | none => exact ⟨wfNext1, grpNext1⟩
                          | some changed =>
                            cases hSrcRm : Panes.removeFloatMetadata (srcPlain.floating.getD origin0) p.id with
                            | none => exact ⟨wfNext1, grpNext1⟩
                            | some l =>
                              have hChMem := List.mem_of_find?_eq_some hSrcW
                              exact ⟨(Panes.updateFloatingWindow_after_unzoom_preserves wfNext1 hChMem
                                ((Panes.manualRefitMixed given
                                  (Panes.updateFloatingWindow result.state (Panes.unzoom target) dest2) changed l).fixStatus
                                  (Formats.paneStatus (Panes.zoomContext given)
                                    (Panes.updateFloatingWindow result.state (Panes.unzoom target) dest2) changed))).wf wfNext1,
                                Groups.groupsOK_of_sessions (by simp [Panes.updateFloatingWindow, replaceWindow]) grpNext1⟩
                exact finish _ hRes

theorem resizeMixedTile_wellFormed (given : Given) {st : State} (cmd : Parse.Cmd)
    {w : Window} (l : Floating.Layout) (id : Nat)
    (wf : Server.WellFormed st) (live : w ∈ st.windows) :
    Server.WellFormed (Panes.resizeMixedTile given st cmd w l id).state := by
  unfold Panes.resizeMixedTile
  simp only [Id.run, Pure.pure]
  split
  · split
    · exact wf
    · have loop (args : List (Except Bytes Cmd)) (lay : Layout) (cur : Window)
          (hId : cur.id = w.id) (hPanes : cur.panes = w.panes) (hLayout : cur.layout = w.layout)
          (hValid : cur.Valid) :
          Server.WellFormed (Id.run do
            let mut layout := lay
            let mut next := cur
            for argument in args do
              match argument with
              | .error err => return Panes.message (replaceWindow st next) err
              | .ok operation =>
                layout := Panes.resizeBorderStep (Panes.paneBorder given st w) layout operation
                  (Panes.scrollbarExtra given st w)
                let root := (((Panes.mixedUnzoom w l).floating.getD l).root.restoreTileSizes
                  (layout.root.panes 0 0)).fixOffsets 0 0
                next := { next with floating := some { (Panes.mixedUnzoom w l).floating.getD l with root } }
            let geometry := (next.floating.getD ((Panes.mixedUnzoom w l).floating.getD l)).fixStatus
              (Formats.paneStatus (Panes.zoomContext given) st (Panes.mixedUnzoom w l))
            let events := Panes.leaveZoomEvents given st w ++ ["window-layout-changed", "after-resize-pane"].map bytes
            return { Panes.success (Panes.updateFloatingWindow st next geometry) with events }).state := by
        induction args generalizing lay cur with
        | nil =>
          exact (Panes.replace_metadata_of_mem (w := Panes.floatWindowWith cur _) wf live hId
            (Panes.floatWindowWith_valid cur _ hValid)
            (congrArg (List.map Pane.id) hPanes) (congrArg Layout.root hLayout.symm)).wf wf
        | cons hd tl ih =>
          simp only [Id.run, Pure.pure, Bind.bind, forIn, List.forIn'_cons]
          cases hd with
          | error err =>
            exact (Panes.replace_metadata_of_mem wf live hId hValid
              (congrArg (List.map Pane.id) hPanes) (congrArg Layout.root hLayout.symm)).wf wf
          | ok op =>
            exact ih _ _ hId hPanes hLayout (Panes.floatWindowWith_valid cur _ hValid)
      exact loop _ _ (Panes.mixedUnzoom w l) (Panes.mixedUnzoom_id w l)
        (Panes.mixedUnzoom_panes w l) (Panes.mixedUnzoom_layout w l)
        (Panes.mixedUnzoom_valid w l (wf.windowsValid w live))
  · exact wf

theorem killMixed_live_of_guard (given : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (t : Find.FindState) {w : Window} (id : Nat)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) (live : w ∈ st.windows)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (guardOne : !(Panes.has cmd 'f' && !Panes.has cmd 'a') = true →
      w.panes.length = 1 → (dispose.isSome || st.sessions.any (·.group.isSome)) = true →
      SafeDispositionRenumber given st)
    (guardAll : !(Panes.has cmd 'f' && !Panes.has cmd 'a') = true →
      w.panes.length ≠ 1 → Panes.has cmd 'a' = true → (paneIn w id).isSome = true) :
    Server.WellFormed (Panes.killMixed given st inv cmd t w id dispose).state ∧
      Groups.GroupsOK (Panes.killMixed given st inv cmd t w id dispose).state := by
  have removeLive (s0 : State) (old : Window) (lay : Floating.Layout) (pid : Nat) (status : Int)
      (hWf : Server.WellFormed s0) (hGrp : Groups.GroupsOK s0) (hMem : old ∈ s0.windows)
      (hRem : (old.panes.map Pane.id).filter (· != pid) ≠ [])
      {out : State × List String} (h : Panes.removeFromMixed s0 old lay pid status = some out) :
      Server.WellFormed out.1 ∧ Groups.GroupsOK out.1 ∧
      out.1.sessions = s0.sessions ∧
      ∀ u ∈ out.1.windows, u.id = old.id →
        u.panes.map Pane.id = (old.panes.map Pane.id).filter (· != pid) := by
    unfold Panes.removeFromMixed at h
    cases hL : Panes.removeFloatMetadata ((Panes.mixedUnzoom old lay).floating.getD lay) pid with
    | none => simp [hL, bind, Option.bind] at h
    | some l' =>
      cases hK : Panes.killFromWindow s0 old pid with
      | none => simp [hL, hK, bind, Option.bind] at h
      | some kRes =>
        rcases kRes with ⟨next, evs⟩
        cases hW : windowById next old.id with
        | none => simp [hL, hK, hW, bind, Option.bind] at h
        | some changed =>
          simp only [hL, hK, hW, bind, Option.bind, pure, Pure.pure, Option.some.injEq] at h
          subst h
          have wfNext := Panes.killFromWindow_wellFormed hWf hMem hRem hK
          have sNext := Panes.killFromWindow_sessions hK
          have grpNext := Groups.groupsOK_of_sessions sNext hGrp
          have chMem := List.mem_of_find?_eq_some hW
          have chId : changed.id = old.id := by simpa [windowById] using List.find?_some hW
          have chValid := wfNext.windowsValid changed chMem
          have chPanes : changed.panes.map Pane.id = (old.panes.map Pane.id).filter (· != pid) := by
            unfold Panes.killFromWindow at hK
            cases hRt : Panes.removeTiledPane old pid with
            | none => simp [hRt, bind, Option.bind] at hK
            | some after =>
              simp only [hRt, bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hK
              obtain ⟨rfl, _⟩ := hK
              have hKey := Panes.removeTiledPane_key hRt
              have hIds := Panes.removeTiledPane_ids (hWf.windowsValid old hMem).paneOrder.symm hRt
              have hAfterIn : after ∈ (replaceWindow (Panes.clearPaneMark s0 pid) after).windows :=
                List.mem_map.mpr ⟨old, hMem, by simp [hKey]⟩
              have hEq : changed = after :=
                Panes.same_of_mem_nodup_map wfNext.windowIds chMem hAfterIn (chId.trans hKey.symm)
              rw [hEq, hIds]
          let modChanged := if lay.modal == some pid then
              match lay.modalLast with
              | some o =>
                if (paneIn changed o).isSome then
                  { changed with focus := ⟨o, changed.focus.last.erase o⟩ }
                else changed
              | none => changed
            else changed
          have modId : modChanged.id = changed.id := by
            dsimp only [modChanged]; split
            · cases lay.modalLast with
              | none => rfl
              | some o => dsimp only; split <;> rfl
            · rfl
          have modPanes : modChanged.panes = changed.panes := by
            dsimp only [modChanged]; split
            · cases lay.modalLast with
              | none => rfl
              | some o => dsimp only; split <;> rfl
            · rfl
          have modLayout : modChanged.layout = changed.layout := by
            dsimp only [modChanged]; split
            · cases lay.modalLast with
              | none => rfl
              | some o => dsimp only; split <;> rfl
            · rfl
          have modValid : modChanged.Valid := by
            dsimp only [modChanged]; split
            · cases lay.modalLast with
              | none => exact chValid
              | some o =>
                dsimp only
                split
                · next hIn =>
                  have hOMem : o ∈ changed.panes.map Pane.id := by
                    cases hP : paneIn changed o with
                    | none => simp [hP] at hIn
                    | some p =>
                      exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hP,
                        by simpa [paneIn] using List.find?_some hP⟩
                  refine ⟨chValid.layoutHasPane, chValid.paneOrder, chValid.paneCells, hOMem,
                    chValid.lastPanes.1.erase o, fun x hx => ?_⟩
                  exact chValid.lastPanes.2 x (List.mem_of_mem_erase hx)
                · exact chValid
            · exact chValid
          have wfFinal : Server.WellFormed (Panes.updateFloatingWindow next (Panes.unzoom modChanged) (l'.fixStatus status)) :=
            (Panes.replace_metadata_of_mem (w := Panes.floatWindowWith (Panes.unzoom modChanged) (l'.fixStatus status)) wfNext chMem modId
              (Panes.floatWindowWith_valid _ _ (Panes.unzoom_valid _ modValid))
              (congrArg (List.map Pane.id) modPanes) (congrArg Layout.root modLayout.symm)).wf wfNext
          refine ⟨wfFinal, grpNext, sNext, fun u hu huId => ?_⟩
          have hModIn : Panes.floatWindowWith (Panes.unzoom modChanged) (l'.fixStatus status) ∈
              (Panes.updateFloatingWindow next (Panes.unzoom modChanged) (l'.fixStatus status)).windows :=
            List.mem_map.mpr ⟨changed, chMem, by simp [Panes.floatWindowWith, Panes.unzoom, modId]⟩
          have uEq := Panes.same_of_mem_nodup_map wfFinal.windowIds hu hModIn
            (huId.trans (chId.symm.trans modId.symm))
          subst u
          simpa [Panes.floatWindowWith, Panes.unzoom, modPanes] using chPanes
  unfold Panes.killMixed
  simp only [Id.run, Pure.pure]
  by_cases hBad : (Panes.has cmd 'f' && !Panes.has cmd 'a') = true
  · simp only [hBad, ite_true]; exact ⟨wf, groups⟩
  · simp only [hBad, Bool.false_eq_true, ite_false]
    have hNotBad : !(Panes.has cmd 'f' && !Panes.has cmd 'a') = true := by simp [hBad]
    by_cases hOne : (w.panes.length == 1) = true
    · simp only [hOne, ite_true]
      unfold Panes.killPaneForGroups
      split
      · next hGrp =>
        exact killPaneGrouped_live given inv cmd wf groups (guardOne hNotBad (beq_iff_eq.mp hOne) hGrp) (dispose := dispose) (contract := contract)
      · next hNo =>
        have hUng : ∀ s ∈ st.sessions, s.group = none := by
          intro s hs
          cases hg : s.group with
          | none => rfl
          | some grp => exfalso; exact hNo (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨s, hs, by simp [hg]⟩)))
        exact ⟨Panes.killPane_wellFormed wf,
          Groups.allUngrouped_groupsOK (Panes.killPane_ungrouped given inv cmd hUng)⟩
    · simp only [hOne, Bool.false_eq_true, ite_false]
      have hMore : w.panes.length ≠ 1 := fun eq => hOne (beq_iff_eq.mpr eq)
      have finishZoom (s0 : State) (h0 : Server.WellFormed s0 ∧ Groups.GroupsOK s0) :
          let fin := (if (Panes.has cmd 'a' == false && w.floating.any (·.overZoom.contains id)) && w.zoom.isSome then
            match windowById s0 w.id with
            | some changed =>
              match changed.floating with
              | some l =>
                let zoomed := Panes.mixedZoom given s0 changed l
                  (Panes.popZoomTarget changed l ((w.floating.bind (·.live)).map Prod.fst))
                (replaceWindow s0 zoomed, zoomed.zoom.isSome)
              | none => (s0, false)
            | none => (s0, false)
          else (s0, false)).1
          Server.WellFormed fin ∧ Groups.GroupsOK fin := by
        dsimp only
        split
        · cases hW : windowById s0 w.id with
          | none => exact h0
          | some changed =>
            dsimp only
            cases changed.floating with
            | none => exact h0
            | some l =>
              have chMem := List.mem_of_find?_eq_some hW
              exact ⟨(Panes.replace_metadata_of_mem h0.1 chMem (Panes.mixedZoom_id ..)
                (Panes.mixedZoom_valid _ _ _ _ _ (h0.1.windowsValid changed chMem))
                (congrArg (List.map Pane.id) (Panes.mixedZoom_ids ..))
                (congrArg Layout.root (Panes.mixedZoom_layout ..).symm)).wf h0.1, h0.2⟩
        · exact h0
      let finishStep (next : State) (events : List String) : Step :=
        let before := w.floating.bind (·.live)
        let pushFlag := Panes.has cmd 'a' == false && w.floating.any (·.overZoom.contains id)
        let (final, rezoomed) := if pushFlag && w.zoom.isSome then
          match windowById next w.id with
          | some changed =>
            match changed.floating with
            | some l =>
              let zoomed := Panes.mixedZoom given next changed l
                (Panes.popZoomTarget changed l (before.map Prod.fst))
              (replaceWindow next zoomed, zoomed.zoom.isSome)
            | none => (next, false)
          | none => (next, false)
          else (next, false)
        let popEvents := if rezoomed then ["window-zoomed", "window-layout-changed"] else []
        let result := Panes.success final (events ++ popEvents ++ ["after-kill-pane"])
        { result with events := Panes.leaveZoomEvents given st w ++ result.events }
      have loop : ∀ (targets : List Pane) (cur : State) (evs : List String) (keep0 : Nat),
          Server.WellFormed cur ∧ Groups.GroupsOK cur →
          (∀ u ∈ cur.windows, u.id = w.id → keep0 ∈ u.panes.map Pane.id) →
          (∀ p ∈ targets, p.id ≠ keep0) →
          (fun step : Step => Server.WellFormed step.state ∧ Groups.GroupsOK step.state) (Id.run do
            let mut next := cur
            let mut events := evs
            for p in targets do
              let passes ← if let some format := Panes.flag cmd 'f' then
                match given.expand next { inv with client := none } (Panes.paneTarget t p.id) format with
                | some value => pure (Panes.formatTrue value)
                | none => return Panes.outside st "kill-pane filter format"
                else pure true
              if passes then
                let some old := windowById next w.id | return Panes.silentError st
                let some layout := old.floating | return Panes.silentError st
                let some (updated, notes) := Panes.removeFromMixed next old layout p.id
                  (Formats.paneStatus (Panes.zoomContext given) next old)
                  | return Panes.outside st "kill mixed layout"
                next := updated
                events := events ++ notes
            return finishStep next events) := by
        intro targets
        induction targets with
        | nil =>
          intro cur evs keep0 hCur _ _
          exact finishZoom cur hCur
        | cons p rest ih =>
          intro cur evs keep0 hCur hKeepCur hKeepNe
          have hPNe : p.id ≠ keep0 := hKeepNe p (List.mem_cons_self ..)
          have hRestNe : ∀ q ∈ rest, q.id ≠ keep0 := fun q hq => hKeepNe q (List.mem_cons_of_mem _ hq)
          simp only [Id.run, Pure.pure, Bind.bind, forIn, List.forIn'_cons] at ih ⊢
          cases hFlag : Panes.flag cmd 'f' with
          | none =>
            simp only [hFlag] at ih
            simp only [ite_true]
            cases hW : windowById cur w.id with
            | none => dsimp only; exact ⟨wf, groups⟩
            | some old =>
              dsimp only
              have oldMem := List.mem_of_find?_eq_some hW
              have oldId : old.id = w.id := by simpa [windowById] using List.find?_some hW
              cases hFl : old.floating with
              | none => dsimp only; exact ⟨wf, groups⟩
              | some layout =>
                dsimp only
                have hKeepOld : keep0 ∈ old.panes.map Pane.id := hKeepCur old oldMem oldId
                have hRem : (old.panes.map Pane.id).filter (· != p.id) ≠ [] := by
                  intro hEmpty
                  have hMem : keep0 ∈ (old.panes.map Pane.id).filter (· != p.id) :=
                    List.mem_filter.mpr ⟨hKeepOld, by simp [Ne.symm hPNe]⟩
                  simp [hEmpty] at hMem
                cases hRm : Panes.removeFromMixed cur old layout p.id
                    (Formats.paneStatus (Panes.zoomContext given) cur old) with
                | none => dsimp only; exact ⟨wf, groups⟩
                | some res =>
                  rcases res with ⟨updated, notes⟩
                  dsimp only
                  obtain ⟨wfU, grpU, _, hUIds⟩ := removeLive cur old layout p.id
                    (Formats.paneStatus (Panes.zoomContext given) cur old) hCur.1 hCur.2 oldMem hRem hRm
                  exact ih updated (evs ++ notes) keep0 ⟨wfU, grpU⟩ (fun u hu huId => by
                    rw [hUIds u hu (huId.trans oldId.symm)]
                    exact List.mem_filter.mpr ⟨hKeepOld, by simp [Ne.symm hPNe]⟩) hRestNe
          | some fmt =>
            simp only [hFlag] at ih
            dsimp only
            cases hExp : given.expand cur { inv with client := none } (Panes.paneTarget t p.id) fmt with
            | none => dsimp only; exact ⟨wf, groups⟩
            | some val =>
              dsimp only
              by_cases hPass : Panes.formatTrue val = true
              · simp only [hPass, ite_true]
                cases hW : windowById cur w.id with
                | none => dsimp only; exact ⟨wf, groups⟩
                | some old =>
                  dsimp only
                  have oldMem := List.mem_of_find?_eq_some hW
                  have oldId : old.id = w.id := by simpa [windowById] using List.find?_some hW
                  cases hFl : old.floating with
                  | none => dsimp only; exact ⟨wf, groups⟩
                  | some layout =>
                    dsimp only
                    have hKeepOld : keep0 ∈ old.panes.map Pane.id := hKeepCur old oldMem oldId
                    have hRem : (old.panes.map Pane.id).filter (· != p.id) ≠ [] := by
                      intro hEmpty
                      have hMem : keep0 ∈ (old.panes.map Pane.id).filter (· != p.id) :=
                        List.mem_filter.mpr ⟨hKeepOld, by simp [Ne.symm hPNe]⟩
                      simp [hEmpty] at hMem
                    cases hRm : Panes.removeFromMixed cur old layout p.id
                        (Formats.paneStatus (Panes.zoomContext given) cur old) with
                    | none => dsimp only; exact ⟨wf, groups⟩
                    | some res =>
                      rcases res with ⟨updated, notes⟩
                      dsimp only
                      obtain ⟨wfU, grpU, _, hUIds⟩ := removeLive cur old layout p.id
                        (Formats.paneStatus (Panes.zoomContext given) cur old) hCur.1 hCur.2 oldMem hRem hRm
                      exact ih updated (evs ++ notes) keep0 ⟨wfU, grpU⟩ (fun u hu huId => by
                        rw [hUIds u hu (huId.trans oldId.symm)]
                        exact List.mem_filter.mpr ⟨hKeepOld, by simp [Ne.symm hPNe]⟩) hRestNe
              · simp only [hPass, Bool.false_eq_true, ite_false]
                exact ih cur evs keep0 hCur hKeepCur hRestNe
      have hKeepInit : ∃ keep, (∀ u ∈ st.windows, u.id = w.id → keep ∈ u.panes.map Pane.id) ∧
          ∀ p ∈ (if Panes.has cmd 'a' then w.panes.filter (·.id != id) else w.panes.filter (·.id == id)), p.id ≠ keep := by
        by_cases hA : Panes.has cmd 'a' = true
        · simp only [hA, ite_true]
          have hIn := guardAll hNotBad hMore hA
          have hIdMem : id ∈ w.panes.map Pane.id := by
            cases hP : paneIn w id with
            | none => simp [hP] at hIn
            | some p =>
              exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hP,
                by simpa [paneIn] using List.find?_some hP⟩
          refine ⟨id, fun u hu huId => ?_, fun p hp => ?_⟩
          · have uEq := Panes.same_of_mem_nodup_map wf.windowIds hu live huId
            subst u; exact hIdMem
          · exact bne_iff_ne.mp (List.mem_filter.mp hp).2
        · simp only [hA, Bool.false_eq_true, ite_false]
          have hTwo : ∃ q ∈ w.panes, q.id ≠ id := by
            cases hP : w.panes with
            | nil =>
              have hAct := (wf.windowsValid w live).activePane
              simp [hP] at hAct
            | cons a rest =>
              cases rest with
              | nil => exact (hMore (by simp [hP])).elim
              | cons b rest' =>
                have nd := Panes.window_pane_ids_nodup wf live
                rw [hP] at nd
                have hAB : a.id ≠ b.id := by
                  intro eq
                  exact (List.nodup_cons.mp nd).1 (eq ▸ List.mem_cons_self ..)
                by_cases ha : a.id = id
                · exact ⟨b, by simp [hP], fun hb => hAB (ha.trans hb.symm)⟩
                · exact ⟨a, by simp [hP], ha⟩
          obtain ⟨q, hqMem, hqNe⟩ := hTwo
          refine ⟨q.id, fun u hu huId => ?_, fun p hp => ?_⟩
          · have uEq := Panes.same_of_mem_nodup_map wf.windowIds hu live huId
            subst u; exact List.mem_map_of_mem hqMem
          · have eqId : p.id = id := beq_iff_eq.mp (List.mem_filter.mp hp).2
            exact fun eq => hqNe (eq.symm.trans eqId)
      obtain ⟨keep, hKeepIn, hKeepNe⟩ := hKeepInit
      let initial := Panes.killMixedStart given st cmd w.id
      have startWF := (Panes.killMixedStart_preserves given wf cmd w.id).wf wf
      have startGroups := Groups.groupsOK_of_sessions (Panes.killMixedStart_sessions given st cmd w.id) groups
      apply loop _ initial [] keep ⟨startWF, startGroups⟩ _ hKeepNe
      intro u member idEq
      obtain ⟨old, live, key, panes⟩ := Panes.killMixedStart_windows given st cmd w.id u member
      rw [panes]
      exact hKeepIn old live (key.symm.trans idEq)

theorem rotateWindow_panes_perm (given : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    {w u : Window} (wf : Server.WellFormed st) (live : w ∈ st.windows)
    (hu : u ∈ (Panes.rotateWindow given st inv cmd).state.windows) (hId : u.id = w.id) :
    (u.panes.map Pane.id).Perm (w.panes.map Pane.id) := by
  have sameCase : ∀ {s0 : State}, s0.windows = st.windows → u ∈ s0.windows →
      (u.panes.map Pane.id).Perm (w.panes.map Pane.id) := by
    intro s0 hW hm
    rw [hW] at hm
    have eq := Panes.same_of_mem_nodup_map wf.windowIds hm live hId
    subst eq; exact .refl _
  unfold Panes.rotateWindow Panes.withWindow Panes.withTarget at hu
  cases hr : resolveTarget given st inv (Panes.flag cmd 't') .window {} with
  | fatal => simp [hr] at hu; exact sameCase rfl hu
  | failed _ _ _ => simp [hr] at hu; unfold Panes.failedTarget at hu; split at hu <;> exact sameCase rfl hu
  | found t =>
    simp only [hr] at hu
    cases hw : Panes.targetWindow st t with
    | none => simp [hw] at hu; exact sameCase rfl hu
    | some tw =>
      simp only [hw] at hu
      have twMem := Panes.targetWindow_mem hw
      let d := if Panes.has cmd 'D' then RotateDir.down else RotateDir.up
      let f := Cell.rotateId d (tw.panes.map Pane.id)
      let before : Layout := { tw.layout with paneOrder := some tw.layout.paneIds }
      let after := match before.exec (.rotate d) with | .done l => l | _ => before
      let cand := Panes.withRotatedLayout tw after d (tw.focus.step before (.rotate d) false after)
      have hStampW : (Panes.stampFocus st tw cand).1.windows = st.windows ∧
          (Panes.stampFocus st tw cand).2.id = cand.id ∧
          (Panes.stampFocus st tw cand).2.panes.map Pane.id = cand.panes.map Pane.id := by
        unfold Panes.stampFocus
        split
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, Panes.modifyPane_ids cand _ _ (fun _ => rfl)⟩
      obtain ⟨hSw, hSid, hSp⟩ := hStampW
      obtain ⟨orig, hOrig, hRepl⟩ := List.mem_map.mp hu
      change orig ∈ (Panes.stampFocus st tw cand).1.windows at hOrig
      rw [hSw] at hOrig
      have hRepl' : (if orig.id == (Panes.stampFocus st tw cand).2.id then (Panes.stampFocus st tw cand).2 else orig) = u := hRepl
      by_cases hHit : (orig.id == (Panes.stampFocus st tw cand).2.id) = true
      · simp only [hHit, ite_true] at hRepl'
        rw [← hRepl'] at hId ⊢
        have hEqW : tw = w := Panes.same_of_mem_nodup_map wf.windowIds twMem live (hSid.symm.trans hId)
        subst hEqW
        rw [hSp]
        exact (Panes.rotatePaneRecords_perm d tw.panes).map Pane.id
      · simp only [hHit, Bool.false_eq_true, ite_false] at hRepl'
        subst hRepl'
        have eq := Panes.same_of_mem_nodup_map wf.windowIds hOrig live hId
        subst eq; exact .refl _

theorem rotateMixed_wellFormed (given : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    {w : Window} (l : Floating.Layout)
    (wf : Server.WellFormed st) (live : w ∈ st.windows) :
    Server.WellFormed (Panes.rotateMixed given st inv cmd w l).state := by
  unfold Panes.rotateMixed
  simp only [Id.run, Pure.pure]
  let effective := Panes.withoutFlags cmd [Parse.Args.ascii 'Z']
  let result := Panes.rotateWindow given st inv effective
  have wfRes := (Panes.rotateWindow_preserves given inv effective wf).wf wf
  cases hU : windowById result.state w.id with
  | none => exact wfRes
  | some updated =>
    dsimp only
    have uMem := List.mem_of_find?_eq_some hU
    have uId : updated.id = w.id := by simpa [windowById] using List.find?_some hU
    have uValid := wfRes.windowsValid updated uMem
    have wValid := wf.windowsValid w live
    have hPerm := rotateWindow_panes_perm given inv effective wf live uMem uId
    let upd2 := if l.modal.any (· != updated.focus.active) then { updated with focus := w.focus } else updated
    have upd2Valid : upd2.Valid := by
      dsimp only [upd2]
      split
      · refine ⟨uValid.layoutHasPane, uValid.paneOrder, uValid.paneCells,
          hPerm.mem_iff.mpr wValid.activePane, wValid.lastPanes.1, fun i hi => ?_⟩
        exact hPerm.mem_iff.mpr (wValid.lastPanes.2 i hi)
      · exact uValid
    have upd2Id : upd2.id = updated.id := by dsimp only [upd2]; split <;> rfl
    have upd2Panes : upd2.panes = updated.panes := by dsimp only [upd2]; split <;> rfl
    have upd2Layout : upd2.layout = updated.layout := by dsimp only [upd2]; split <;> rfl
    have baseValid (fl : Floating.Layout) : (Panes.unzoom (Panes.floatWindowWith upd2 fl)).Valid :=
      Panes.unzoom_valid _ (Panes.floatWindowWith_valid upd2 fl upd2Valid)
    have zoomOk (fl : Floating.Layout) (target : Nat) (kept : List (Nat × Rect)) :
        Server.WellFormed (replaceWindow result.state
          (Panes.mixedZoom given result.state (Panes.unzoom (Panes.floatWindowWith upd2 fl)) fl target kept)) :=
      (Panes.replace_metadata_of_mem
        (w := Panes.mixedZoom given result.state (Panes.unzoom (Panes.floatWindowWith upd2 fl)) fl target kept)
        wfRes uMem ((Panes.mixedZoom_id ..).trans upd2Id)
        (Panes.mixedZoom_valid _ _ _ _ _ (baseValid fl))
        ((congrArg (List.map Pane.id) (Panes.mixedZoom_ids ..)).trans (congrArg (List.map Pane.id) upd2Panes))
        (congrArg Layout.root (upd2Layout.symm.trans
          (Panes.mixedZoom_layout given result.state (Panes.unzoom (Panes.floatWindowWith upd2 fl)) fl target).symm))).wf wfRes
    refine Panes.wellFormed_withKept _ ?_
    split
    · exact zoomOk _ _ _
    · exact (Panes.replace_metadata_of_mem (w := Panes.unzoom (Panes.floatWindowWith upd2 _)) wfRes uMem upd2Id
        (baseValid _) (congrArg (List.map Pane.id) upd2Panes) (congrArg Layout.root upd2Layout.symm)).wf wfRes

theorem arrangeMixedJson_wellFormed (given : Given) {st saved : State} {w shell : Window}
    (l : Floating.Layout) (raw : Bytes)
    (wf : Server.WellFormed st) (wfSaved : Server.WellFormed saved)
    (wLive : w ∈ st.windows) (sLive : shell ∈ saved.windows)
    (sId : shell.id = w.id) (sPanes : shell.panes = w.panes) (sLayout : shell.layout = w.layout)
    (sFocus : shell.focus = w.focus) (sValid : shell.Valid) :
    Server.WellFormed (Panes.arrangeMixedJson given st saved w shell l raw).state := by
  have failedWf : Server.WellFormed (replaceWindow st shell) :=
    (Panes.replace_metadata_of_mem wf wLive sId sValid (congrArg (List.map Pane.id) sPanes)
      (congrArg Layout.root sLayout.symm)).wf wf
  unfold Panes.arrangeMixedJson
  simp only [Id.run, Pure.pure]
  cases hRead : LayoutV2.read raw with
  | error e => exact failedWf
  | ok parsed =>
    dsimp only
    split
    · exact failedWf
    · cases (Panes.parsedMixedTree id parsed).trim (parsed.leaves.length - (w.panes.map Pane.id).length) with
      | none => exact wf
      | some trimmed =>
        dsimp only
        split
        · exact failedWf
        · try dsimp only
          have hStampEq (cand : Window) : Panes.stampFocus saved w cand = Panes.stampFocus saved shell cand := by
            unfold Panes.stampFocus; rw [sFocus]
          rw [hStampEq]
          have allLive := (wf.windowsValid w wLive).activePane
          have boundIds := LayoutV2.zip_ids_sublist
            (LayoutV2.sortRanks (fun a b : LayoutV2.Leaf => a.index ≤ b.index)
              (parsed.leaves.filter (fun entry => (trimmed.lookup entry.index).isSome))) (w.panes.map Pane.id)
          have hF := LayoutV2.applyFocus_live (f := w.focus) allLive boundIds.subset
          have unique := LayoutV2.applyFocus_last_nodup (f := w.focus)
            (boundIds.nodup (Panes.window_pane_ids_nodup wf wLive))
          exact (Panes.stampReplace_preserves
            (updated := { Panes.floatWindowWith shell _ with focus := LayoutV2.applyFocus w.focus _ })
            wfSaved sLive rfl
            ⟨sValid.layoutHasPane, sValid.paneOrder, sValid.paneCells, sPanes.symm ▸ hF.1, unique,
              fun _ hi => sPanes.symm ▸ hF.2 hi⟩
            (.refl _) (fun h => h)).wf wfSaved

theorem arrangeMixed_wellFormed (given : Given) {st : State} (inv : Invocation) (cmd : Parse.Cmd)
    (mode : Panes.LayoutSelection) (t : Find.FindState) {w : Window} (l : Floating.Layout)
    (wf : Server.WellFormed st) (live : w ∈ st.windows) :
    Server.WellFormed (Panes.arrangeMixed given st inv cmd mode t w l).state := by
  unfold Panes.arrangeMixed
  let shell := if w.zoom.isSome then Panes.fixWindowStatus given st (Panes.mixedUnzoom w l) else Panes.mixedUnzoom w l
  let l1 := shell.floating.getD l
  have sValid : shell.Valid := by
    unfold shell; split
    · exact Panes.fixWindowStatus_valid (Panes.mixedUnzoom_valid w l (wf.windowsValid w live))
    · exact Panes.mixedUnzoom_valid w l (wf.windowsValid w live)
  have sId : shell.id = w.id := by
    unfold shell; split
    · exact (Panes.fixWindowStatus_id given st _).trans (Panes.mixedUnzoom_id w l)
    · exact Panes.mixedUnzoom_id w l
  have sPanes : shell.panes = w.panes := by
    unfold shell; split
    · exact (Panes.fixWindowStatus_panes given st _).trans (Panes.mixedUnzoom_panes w l)
    · exact Panes.mixedUnzoom_panes w l
  have sLayout : shell.layout = w.layout := by
    unfold shell; split
    · exact (Panes.fixWindowStatus_layout given st _).trans (Panes.mixedUnzoom_layout w l)
    · exact Panes.mixedUnzoom_layout w l
  have sFocus : shell.focus = w.focus := by
    unfold shell; split
    · change (Panes.mixedUnzoom w l).focus = w.focus
      unfold Panes.mixedUnzoom; split <;> rfl
    · unfold Panes.mixedUnzoom; split <;> rfl
  have hSavedOf : ∀ (saved0 : State), Server.WellFormed saved0 → saved0.windows = st.windows →
      let saved := replaceWindow saved0 shell
      Server.WellFormed saved ∧ shell ∈ saved.windows := by
    intro saved0 wf0 win0
    refine ⟨(Panes.replace_metadata_of_mem wf0 (win0.symm ▸ live) sId sValid
      (congrArg (List.map Pane.id) sPanes) (congrArg Layout.root sLayout.symm)).wf wf0,
      List.mem_map.mpr ⟨w, win0.symm ▸ live, by simp [sId]⟩⟩
  have failedWf : Server.WellFormed (replaceWindow st shell) :=
    (Panes.replace_metadata_of_mem wf live sId sValid (congrArg (List.map Pane.id) sPanes)
      (congrArg Layout.root sLayout.symm)).wf wf
  have finishWith : ∀ (saved : State), Server.WellFormed saved → shell ∈ saved.windows →
      ∀ (choice : Option Cmd),
      Server.WellFormed (match choice with
        | none =>
          let hook := match mode with
            | .select => "after-select-layout"
            | .next => "after-next-layout"
            | .previous => "after-previous-layout"
          { Panes.success saved [hook] with events := Panes.leaveZoomEvents given st w ++ [Parse.bytes hook] }
        | some ch => Panes.arrangeMixedStep given st saved (match mode with
          | .select => "after-select-layout"
          | .next => "after-next-layout"
          | .previous => "after-previous-layout") w shell l1 ch).state := by
    intro saved wfSaved sInSaved choice
    have tailWf (after : Layout) (fixed : Floating.Layout) :
        Server.WellFormed (replaceWindow saved
          { Panes.floatWindowWith shell fixed with layout := { shell.layout with lastPreset := after.lastPreset } }) := by
      have uValid : ({ Panes.floatWindowWith shell fixed with layout := { shell.layout with lastPreset := after.lastPreset } } : Window).Valid :=
        ⟨sValid.layoutHasPane, sValid.paneOrder, sValid.paneCells, sValid.activePane, sValid.lastPanes⟩
      exact (Panes.replace_metadata_of_mem (w := { Panes.floatWindowWith shell fixed with layout := { shell.layout with lastPreset := after.lastPreset } })
        wfSaved sInSaved rfl uValid rfl rfl).wf wfSaved
    cases choice with
    | none => exact wfSaved
    | some ch =>
      unfold Panes.arrangeMixedStep
      cases ch with
      | selectLayout raw =>
        dsimp only [Id.run, Bind.bind, Pure.pure]
        split
        · exact arrangeMixedJson_wellFormed given l1 (bytes raw) wf wfSaved
            live sInSaved sId sPanes sLayout sFocus sValid
        · cases l1.root.tiles with
          | none => exact failedWf
          | some tile =>
            dsimp only
            repeat' first | exact wf | exact tailWf _ _ | exact failedWf | split
      | _ =>
        dsimp only [Id.run, Bind.bind, Pure.pure]
        cases l1.root.tiles with
        | none => exact wfSaved
        | some tile =>
          dsimp only
          repeat' first | exact wf | exact tailWf _ _ | split
  have wfOpt : Server.WellFormed (match Formats.renderFloatingWindow (Panes.zoomContext given) st
      { creator := inv.client.bind (fun i => st.clients[i]?) } shell l1 false with
      | .text raw => Panes.setOption st (.window w.id) Panes.undoName (.string raw)
      | _ => st) := by
    split
    · exact (Panes.setOption_preserves _ _ _ _).wf wf
    · exact wf
  have optWin : (match Formats.renderFloatingWindow (Panes.zoomContext given) st
      { creator := inv.client.bind (fun i => st.clients[i]?) } shell l1 false with
      | .text raw => Panes.setOption st (.window w.id) Panes.undoName (.string raw)
      | _ => st).windows = st.windows := by split <;> rfl
  obtain ⟨wfSaved, sInSaved⟩ := hSavedOf _ wfOpt optWin
  exact finishWith _ wfSaved sInSaved _

theorem resizePaneZoom_floating_wellFormed (given : Given) {st : State} (t : Find.FindState)
    {w : Window} (l : Floating.Layout) (id : Nat) {kept : List (Nat × Rect)}
    (wf : Server.WellFormed st) (live : w ∈ st.windows)
    (guard : w.zoom.isSome = false → ¬ w.panes.length ≤ 1 → id ∈ w.panes.map Pane.id) :
    Server.WellFormed (if w.zoom.isSome then
        let changed := Panes.fixWindowStatus given st (Panes.mixedUnzoom w l)
        { Panes.success (replaceWindow st changed) with
          events := Panes.viewportEvents given st w changed ++ [bytes "after-resize-pane"] }
      else if w.panes.length ≤ 1 then Panes.success st ["after-resize-pane"]
      else
        let keepFocus := l.modal.any (· != id) ||
          (l.overZoom.contains w.focus.active && l.root.isFloat w.focus.active)
        let selected := if keepFocus then Panes.success st else Panes.selectId st t w id false
        let next := (windowById selected.state w.id).getD w
        let changed := Panes.mixedZoom given selected.state next l id kept
        { Panes.success (replaceWindow selected.state changed) with
          events := selected.events ++ Panes.viewportEvents given st next changed ++ [bytes "after-resize-pane"] }).state := by
  by_cases hZ : w.zoom.isSome = true
  · simp only [hZ, ite_true]
    exact (Panes.replace_metadata_of_mem wf live
      ((Panes.fixWindowStatus_id given st _).trans (Panes.mixedUnzoom_id w l))
      (Panes.fixWindowStatus_valid (Panes.mixedUnzoom_valid w l (wf.windowsValid w live)))
      (congrArg (List.map Pane.id) ((Panes.fixWindowStatus_panes given st _).trans (Panes.mixedUnzoom_panes w l)))
      (congrArg Layout.root ((Panes.fixWindowStatus_layout given st _).trans (Panes.mixedUnzoom_layout w l)).symm)).wf wf
  · have hZF : w.zoom.isSome = false := Bool.eq_false_iff.mpr hZ
    simp only [hZF, Bool.false_eq_true, ite_false]
    by_cases hOne : w.panes.length ≤ 1
    · simp only [hOne, ite_true]; exact wf
    · simp only [hOne, ite_false]
      have hMem := guard hZF hOne
      let keepFocus := l.modal.any (· != id) ||
        (l.overZoom.contains w.focus.active && l.root.isFloat w.focus.active)
      let selected := if keepFocus then Panes.success st else Panes.selectId st t w id false
      have wfSel : Server.WellFormed selected.state := by
        dsimp only [selected]
        split
        · exact wf
        · exact (Panes.selectId_preserves wf live hMem).wf wf
      have hWinSel : (windowById selected.state w.id).isSome = true := by
        dsimp only [selected]
        split
        · dsimp only [Panes.success, windowById]; rw [Panes.find_member_key wf.windowIds live]; rfl
        · unfold Panes.selectId
          split
          · dsimp only [Panes.success, windowById]; rw [Panes.find_member_key wf.windowIds live]; rfl
          · have hIn : (Panes.activate st w id).2 ∈ (replaceWindow (Panes.activate st w id).1 (Panes.activate st w id).2).windows :=
              List.mem_map.mpr ⟨w, (Panes.activate_windows st w id).symm ▸ live, by simp [Panes.activate_id]⟩
            cases hFind : windowById (replaceWindow (Panes.activate st w id).1 (Panes.activate st w id).2) w.id with
            | none =>
              have hNo := List.find?_eq_none.mp hFind _ hIn
              simp [Panes.activate_id] at hNo
            | some _ => simpa [Panes.success] using congrArg Option.isSome hFind
      cases hW : windowById selected.state w.id with
      | none => simp [hW] at hWinSel
      | some next =>
        simp only [Option.getD_some]
        have nMem := List.mem_of_find?_eq_some hW
        exact (Panes.replace_metadata_of_mem wfSel nMem (Panes.mixedZoom_id ..)
          (Panes.mixedZoom_valid _ _ _ _ _ (wfSel.windowsValid next nMem))
          (congrArg (List.map Pane.id) (Panes.mixedZoom_ids ..))
          (congrArg Layout.root (Panes.mixedZoom_layout ..).symm)).wf wfSel

theorem floatTransition_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (safe : floatingUnsafeReason g st inv cmd = none)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (safeDispose : dispose.isSome = true →
      (Panes.textOf (entryName cmd) = "kill-pane" ∨
        Panes.textOf (entryName cmd) = "join-pane" ∨ Panes.textOf (entryName cmd) = "move-pane") →
      SafeDispositionRenumber (Panes.floatingTargetGiven g st cmd) st := by simp)
    (ran : Panes.floatTransition g st inv cmd dispose = some step) :
    Server.WellFormed step.state ∧ Groups.GroupsOK step.state := by
  let given := Panes.floatingTargetGiven g st cmd
  unfold Panes.floatTransition at ran
  by_cases hNew : (Panes.textOf (entryName cmd) == "new-pane") = true
  · simp only [hNew, ite_true, Pure.pure, Option.some.injEq] at ran
    rw [← ran]
    exact ⟨newPaneBody_wellFormed given inv cmd wf,
      Groups.groupsOK_of_sessions (Panes.newPaneBody_sessions given st inv cmd) groups⟩
  · simp only [hNew, Bool.false_eq_true, ite_false] at ran
    by_cases hBrk : (Panes.textOf (entryName cmd) == "break-pane") = true
    · simp only [hBrk, ite_true] at ran
      by_cases hW : has cmd 'W' = true
      · simp only [hW, ite_true, Pure.pure, Option.some.injEq] at ran
        rw [← ran]
        refine ⟨convertToFloat_wellFormed_of_guard given inv cmd wf ?_,
          Groups.groupsOK_of_sessions (Panes.convertToFloat_sessions given st inv cmd) groups⟩
        intro t w id hr hw hp
        unfold floatingUnsafeReason at safe; simp only [panes_entryName_eq, panes_has_eq, panes_has_fun_eq, panes_flag_eq] at safe
        dsimp only [given] at hr
        simp only [hBrk, hW, Bool.and_true, ite_true, hr, hw, hp] at safe
        cases hIn : paneIn w id with
        | none => simp [hIn] at safe
        | some _ => rfl
      · simp only [hW, Bool.false_eq_true, ite_false, bind, Option.bind, Pure.pure] at ran
        cases hz : Panes.zoomTarget given st inv cmd 's' .pane with
        | none => rw [hz] at ran; cases ran
        | some pair =>
          rcases pair with ⟨source, w⟩
          rw [hz] at ran; dsimp only at ran
          cases hl : w.floating with
          | none => rw [hl] at ran; cases ran
          | some l =>
            rw [hl] at ran; dsimp only at ran
            cases hp : source.pane with
            | none => rw [hp] at ran; cases ran
            | some id =>
              rw [hp] at ran
              injection ran with ran; rw [← ran]
              unfold Panes.zoomTarget at hz
              cases hr : resolveTarget given st inv (flag cmd 's') .pane {} with
              | fatal => simp [hr] at hz
              | failed _ _ _ => simp [hr] at hz
              | found s0 =>
                simp only [hr] at hz
                cases hw0 : Panes.targetWindow st s0 with
                | none => simp [hw0] at hz
                | some w0 =>
                  simp only [hw0, Option.some.injEq, Prod.mk.injEq] at hz
                  obtain ⟨rfl, rfl⟩ := hz
                  exact breakMixed_live given inv cmd wf groups hr hw0 hp (dispose := dispose) (contract := contract)
    · simp only [hBrk, Bool.false_eq_true, ite_false] at ran
      by_cases hOut : (!["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
          "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
          "previous-layout"].contains (Panes.textOf (entryName cmd))) = true
      · simp only [hOut, ite_true] at ran; cases ran
      · simp only [hOut, Bool.false_eq_true, ite_false, bind, Option.bind, Pure.pure] at ran
        cases hz : Panes.zoomTarget given st inv cmd 't' _ with
        | none => rw [hz] at ran; cases ran
        | some tpair =>
          rcases tpair with ⟨t, w⟩
          rw [hz] at ran; dsimp only at ran
          have wm : w ∈ st.windows := Panes.zoomTarget_window_mem hz
          by_cases hTrans : (Panes.textOf (entryName cmd) == "swap-pane" ||
              Panes.textOf (entryName cmd) == "join-pane" ||
              (Panes.textOf (entryName cmd) == "move-pane" && !has cmd 'M' && !Panes.floatMoveFlags.any (has cmd))) = true
          · simp only [hTrans, ite_true] at ran
            cases hsz : Panes.zoomTarget given st inv cmd 's' .pane { defaultMarked := true } with
            | none => rw [hsz] at ran; cases ran
            | some spair =>
              rcases spair with ⟨source, src⟩
              rw [hsz] at ran; dsimp only at ran
              have sm : src ∈ st.windows := Panes.zoomTarget_window_mem hsz
              cases hsp : source.pane with
              | none => rw [hsp] at ran; cases ran
              | some sp =>
                rw [hsp] at ran; dsimp only at ran
                cases hp : paneIn src sp with
                | none => rw [hp] at ran; cases ran
                | some pane =>
                  rw [hp] at ran; dsimp only at ran
                  have pm : pane ∈ src.panes := List.mem_of_find?_eq_some hp
                  by_cases hNone : (src.floating.isNone && w.floating.isNone) = true
                  · simp only [hNone, ite_true] at ran; cases ran
                  · simp only [hNone, Bool.false_eq_true, ite_false] at ran
                    by_cases hSwap : (Panes.textOf (entryName cmd) == "swap-pane") = true
                    · simp only [hSwap, ite_true] at ran
                      cases ht : paneIn w (t.pane.getD w.focus.active) with
                      | none => rw [ht] at ran; cases ran
                      | some target =>
                        rw [ht] at ran
                        injection ran with ran; rw [← ran]
                        have tm : target ∈ w.panes := List.mem_of_find?_eq_some ht
                        have hSwapKind : (if ["last-pane", "rotate-window", "resize-window", "next-layout",
                            "previous-layout"].contains (Panes.textOf (entryName cmd)) then Find.FindType.window
                            else .pane) = .pane := by rw [beq_iff_eq.mp hSwap]; rfl
                        rw [hSwapKind] at hz
                        exact ⟨swapMixed_wellFormed_of_guard given cmd wf sm wm pm tm,
                          Groups.groupsOK_of_sessions (Panes.swapMixed_sessions given st cmd src w pane target) groups⟩
                    · simp only [hSwap, Bool.false_eq_true, ite_false] at ran
                      injection ran with ran; rw [← ran]
                      have hJoinMove : (Panes.textOf (entryName cmd) == "join-pane" ||
                          (Panes.textOf (entryName cmd) == "move-pane" && !has cmd 'M' &&
                            !Panes.floatMoveFlags.any (has cmd))) = true := by
                        rcases Bool.or_eq_true_iff.mp hTrans with h1 | h2
                        · rcases Bool.or_eq_true_iff.mp h1 with hS | hJ
                          · exact (hSwap hS).elim
                          · simp [hJ]
                        · simp [h2]
                      have hNameJM : Panes.textOf (entryName cmd) = "join-pane" ∨
                          Panes.textOf (entryName cmd) = "move-pane" := by
                        rcases Bool.or_eq_true_iff.mp hJoinMove with hJ | hM
                        · exact Or.inl (beq_iff_eq.mp hJ)
                        · exact Or.inr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hM).1).1)
                      have hKind : (if ["last-pane", "rotate-window", "resize-window", "next-layout",
                          "previous-layout"].contains (Panes.textOf (entryName cmd)) then Find.FindType.window
                          else .pane) = .pane := by
                        rcases hNameJM with h | h <;> rw [h] <;> rfl
                      rw [hKind] at hz
                      have hNotBrk : (Panes.textOf (entryName cmd) == "break-pane" && has cmd 'W') = false := by
                        rcases hNameJM with h | h <;> rw [h] <;> rfl
                      have hSafeJM :
                          let origin := Panes.floatLayoutOf given st src
                          let dest := Panes.floatLayoutOf given st w
                          (if origin.modal == some pane.id || dest.modal == some (t.pane.getD w.focus.active) then none
                           else if src.id != w.id && pane.id == t.pane.getD w.focus.active then
                             some "floating target pane outside window"
                           else if src.id != w.id && src.panes.length == 1 && st.sessions.any (·.group.isSome) &&
                               !given.guardGroupRenumber && !safeAutomaticRenumberBool given st then
                             some "grouped floating transfer with renumber collision"
                           else none) = none := by
                        unfold floatingUnsafeReason at safe; simp only [panes_entryName_eq, panes_has_eq, panes_has_fun_eq, panes_flag_eq] at safe
                        dsimp only [given] at hz hsz ⊢
                        simpa only [hNotBrk, Bool.false_eq_true, ite_false, hSwap, hJoinMove, ite_true,
                          hz, hsz, hsp, bind, Option.bind_some, hp, hNone] using safe
                      apply joinMixed_live_of_guard given inv cmd t wf groups sm wm pm (dispose := dispose) (contract := contract)
                      · intro hModO hModD hDiff hEqId
                        simp [hModD, hDiff, hEqId] at hSafeJM
                        exact hModO (hEqId ▸ hSafeJM)
                      · intro hModO hModD hDiff hOne enabled
                        rcases Bool.or_eq_true_iff.mp enabled with hDisp | hGrp
                        · exact safeDispose hDisp (Or.inr hNameJM)
                        · by_cases hEqId : pane.id = t.pane.getD w.focus.active
                          · simp [hModD, hDiff, hEqId] at hSafeJM
                            exact (hModO (hEqId ▸ hSafeJM)).elim
                          · by_cases guarded : given.guardGroupRenumber = true
                            · exact Or.inr guarded
                            · apply Or.inl
                              apply (safeAutomaticRenumberBool_iff given st).mp
                              cases hRen : safeAutomaticRenumberBool given st with
                              | true => rfl
                              | false => simp [hModO, hModD, hDiff, hEqId, hOne, hGrp, hRen,
                                  Bool.eq_false_iff.mpr guarded] at hSafeJM
          · simp only [hTrans, Bool.false_eq_true, ite_false] at ran
            by_cases hJson : (Panes.textOf (entryName cmd) == "select-layout" && w.floating.isNone &&
                (Panes.positionals cmd).head?.any LayoutV2.isJsonBytes) = true
            · simp only [hJson, ite_true] at ran
              cases hHead : (Panes.positionals cmd).head? with
              | none => rw [hHead] at ran; cases ran
              | some raw =>
                rw [hHead] at ran; dsimp only at ran
                cases hRead : LayoutV2.read raw with
                | error _ => rw [hRead] at ran; cases ran
                | ok parsed =>
                  rw [hRead] at ran
                  by_cases hZ : parsed.leaves.any (·.zindex.isSome) = true
                  · simp only [hZ, ite_true] at ran
                    injection ran with ran; rw [← ran]
                    exact ⟨arrangeMixed_wellFormed given inv cmd .select t (Panes.floatLayoutOf given st w) wf wm,
                      Groups.groupsOK_of_sessions (Panes.arrangeMixed_sessions given st inv cmd .select t w _) groups⟩
                  · simp only [hZ, Bool.false_eq_true, ite_false] at ran; cases ran
            · simp only [hJson, Bool.false_eq_true, ite_false] at ran
              cases hl : w.floating with
              | none => rw [hl] at ran; cases ran
              | some l =>
                rw [hl] at ran; dsimp only at ran
                by_cases hSplit : (Panes.textOf (entryName cmd) == "split-window") = true
                · simp only [hSplit, ite_true, Option.some.injEq] at ran; rw [← ran]
                  split
                  · exact ⟨(Panes.floatCreate_effect given inv cmd t _ true wf wm).valid,
                      Groups.groupsOK_of_sessions (Panes.floatCreate_sessions ..) groups⟩
                  · exact ⟨(Panes.mixedTileCreate_effect given inv cmd t l _ wf wm).valid,
                      Groups.groupsOK_of_sessions (Panes.mixedTileCreate_sessions ..) groups⟩
                · simp only [hSplit, Bool.false_eq_true, ite_false] at ran
                  by_cases hResP : (Panes.textOf (entryName cmd) == "resize-pane") = true
                  · simp only [hResP, ite_true] at ran
                    by_cases hTM : (has cmd 'T' || has cmd 'M') = true
                    · simp only [hTM, ite_true] at ran; cases ran
                    · simp only [hTM, Bool.false_eq_true, ite_false] at ran
                      by_cases hZ : has cmd 'Z' = true
                      · simp only [hZ, ite_true] at ran
                        have hNameRP : Panes.textOf (entryName cmd) = "resize-pane" := beq_iff_eq.mp hResP
                        have hKind : (if ["last-pane", "rotate-window", "resize-window", "next-layout",
                            "previous-layout"].contains (Panes.textOf (entryName cmd)) then Find.FindType.window
                            else .pane) = .pane := by rw [hNameRP]; rfl
                        rw [hKind] at hz
                        have hNoT : has cmd 'T' = false := by cases h : has cmd 'T' <;> simp_all
                        have hNoM : has cmd 'M' = false := by cases h : has cmd 'M' <;> simp_all
                        have hEqStep : step = (if w.zoom.isSome then
                            let changed := Panes.fixWindowStatus given st (Panes.mixedUnzoom w l)
                            { Panes.success (replaceWindow st changed) with
                              events := Panes.viewportEvents given st w changed ++ [bytes "after-resize-pane"] }
                          else if w.panes.length ≤ 1 then Panes.success st ["after-resize-pane"]
                          else
                            let keepFocus := l.modal.any (· != t.pane.getD w.focus.active) ||
                              (l.overZoom.contains w.focus.active && l.root.isFloat w.focus.active)
                            let selected := if keepFocus then Panes.success st else Panes.selectId st t w (t.pane.getD w.focus.active) false
                            let next := (windowById selected.state w.id).getD w
                            let changed := Panes.mixedZoom given selected.state next l (t.pane.getD w.focus.active) st.keptRects
                            { Panes.success (replaceWindow selected.state changed) with
                              events := selected.events ++ Panes.viewportEvents given st next changed ++ [bytes "after-resize-pane"] }) := by
                          cases hZoom : w.zoom.isSome <;> simp only [hZoom, Bool.false_eq_true, ite_true, ite_false, Option.some.injEq] at ran ⊢
                          · by_cases hLe : w.panes.length ≤ 1 <;> simp only [hLe, ite_true, ite_false, Option.some.injEq] at ran ⊢ <;> exact ran.symm
                          · exact ran.symm
                        rw [hEqStep]
                        have hWfZ : Server.WellFormed _ := resizePaneZoom_floating_wellFormed (kept := st.keptRects) given t l _ wf wm fun hUnz hGt => by
                          unfold floatingUnsafeReason at safe; simp only [panes_entryName_eq, panes_has_eq, panes_has_fun_eq, panes_flag_eq] at safe
                          dsimp only [given] at hz
                          simp only [hNameRP, hNoT, hNoM, hZ, hz, hl] at safe
                          have hSafe' : (if (paneIn w (t.pane.getD w.focus.active)).isNone then
                              some "floating target pane outside window" else none) = none := by
                            simpa [hUnz, hGt] using safe
                          cases hIn : paneIn w (t.pane.getD w.focus.active) with
                          | none => simp [hIn] at hSafe'
                          | some p =>
                            exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hIn,
                              by simpa [paneIn] using List.find?_some hIn⟩
                        have hSessZ : step.state.sessions = st.sessions := by
                          rw [hEqStep]
                          split
                          · rfl
                          · split
                            · rfl
                            · dsimp only
                              split
                              · rfl
                              · exact Panes.selectId_sessions ..
                        rw [hEqStep] at hSessZ
                        exact ⟨hWfZ, Groups.groupsOK_of_sessions hSessZ groups⟩
                      · simp only [hZ, Bool.false_eq_true, ite_false] at ran
                        split at ran
                        · injection ran with ran; rw [← ran]
                          exact ⟨(Panes.resizeOverZoomFloating_effect wf wm).wf wf,
                            Groups.groupsOK_of_sessions (Panes.resizeOverZoomFloating_sessions ..) groups⟩
                        · injection ran with ran; rw [← ran]
                          split
                          · exact ⟨(Panes.resizeFloating_effect wf wm).wf wf,
                              Groups.groupsOK_of_sessions (Panes.resizeFloating_sessions ..) groups⟩
                          · exact ⟨resizeMixedTile_wellFormed given cmd l _ wf wm,
                              Groups.groupsOK_of_sessions (Panes.resizeMixedTile_sessions ..) groups⟩
                  · simp only [hResP, Bool.false_eq_true, ite_false] at ran
                    by_cases hMoveFl : (Panes.textOf (entryName cmd) == "move-pane" && !has cmd 'M' &&
                        Panes.floatMoveFlags.any (has cmd)) = true
                    · simp only [hMoveFl, ite_true, Option.some.injEq] at ran; rw [← ran]
                      refine ⟨?_, ?_⟩
                      · apply Panes.withTarget_prop (P := Server.WellFormed) wf
                        intro _; exact (Panes.moveFloating_effect wf wm).wf wf
                      · apply Panes.withTarget_prop (P := Groups.GroupsOK) groups
                        intro _; exact Groups.groupsOK_of_sessions (Panes.moveFloating_sessions ..) groups
                    · simp only [hMoveFl, Bool.false_eq_true, ite_false] at ran
                      by_cases hKill : (Panes.textOf (entryName cmd) == "kill-pane") = true
                      · simp only [hKill, ite_true, Option.some.injEq] at ran; rw [← ran]
                        have hNameK : Panes.textOf (entryName cmd) = "kill-pane" := beq_iff_eq.mp hKill
                        have hKind : (if ["last-pane", "rotate-window", "resize-window", "next-layout",
                            "previous-layout"].contains (Panes.textOf (entryName cmd)) then Find.FindType.window
                            else .pane) = .pane := by rw [hNameK]; rfl
                        rw [hKind] at hz
                        have hSafeK :
                            (if has cmd 'f' && !has cmd 'a' then none
                             else if w.panes.length == 1 && st.sessions.any (·.group.isSome) &&
                                 !given.guardGroupRenumber && !safeAutomaticRenumberBool given st then
                               some "grouped floating kill with renumber collision"
                             else if w.panes.length != 1 && has cmd 'a' &&
                                 (paneIn w (t.pane.getD w.focus.active)).isNone then
                               some "floating target pane outside window"
                             else none) = none := by
                          unfold floatingUnsafeReason at safe; simp only [panes_entryName_eq, panes_has_eq, panes_has_fun_eq, panes_flag_eq] at safe
                          dsimp only [given] at hz ⊢
                          simpa [hNameK, hz, hl] using safe
                        apply killMixed_live_of_guard given inv cmd t _ wf groups wm (dispose := dispose) (contract := contract)
                        · intro hNotBad hOne enabled
                          rcases Bool.or_eq_true_iff.mp enabled with hDisp | hGrp
                          · exact safeDispose hDisp (Or.inl (beq_iff_eq.mp hKill))
                          · have hBadF : (has cmd 'f' && !has cmd 'a') = false := by
                              cases hf : has cmd 'f' <;> cases ha : has cmd 'a' <;> simp_all
                            by_cases guarded : given.guardGroupRenumber = true
                            · exact Or.inr guarded
                            · apply Or.inl
                              apply (safeAutomaticRenumberBool_iff given st).mp
                              cases hRen : safeAutomaticRenumberBool given st with
                              | true => rfl
                              | false => simp [hBadF, hOne, hGrp, hRen,
                                  Bool.eq_false_iff.mpr guarded] at hSafeK
                        · intro hNotBad hMore hA
                          have hBadF : (has cmd 'f' && !has cmd 'a') = false := by
                            cases hf : has cmd 'f' <;> cases ha : has cmd 'a' <;> simp_all
                          have hOneF : (w.panes.length == 1) = false := beq_eq_false_iff_ne.mpr hMore
                          cases hIn : paneIn w (t.pane.getD w.focus.active) with
                          | none => simp [hBadF, hOneF, hMore, hA, hIn] at hSafeK
                          | some _ => rfl
                      · simp only [hKill, Bool.false_eq_true, ite_false] at ran
                        by_cases hRot : (Panes.textOf (entryName cmd) == "rotate-window") = true
                        · simp only [hRot, ite_true, Option.some.injEq] at ran; rw [← ran]
                          exact ⟨rotateMixed_wellFormed given inv cmd l wf wm,
                            Groups.groupsOK_of_sessions (Panes.rotateMixed_sessions ..) groups⟩
                        · simp only [hRot, Bool.false_eq_true, ite_false] at ran
                          by_cases hResW : (Panes.textOf (entryName cmd) == "resize-window") = true
                          · simp only [hResW, ite_true, Option.some.injEq] at ran; rw [← ran]
                            exact ⟨(Panes.resizeMixedWindow_effect wf wm).wf wf,
                              Groups.groupsOK_of_sessions (Panes.resizeMixedWindow_sessions ..) groups⟩
                          · simp only [hResW, Bool.false_eq_true, ite_false] at ran
                            by_cases hSelL : (Panes.textOf (entryName cmd) == "select-layout") = true
                            · simp only [hSelL, ite_true, Option.some.injEq] at ran; rw [← ran]
                              exact ⟨arrangeMixed_wellFormed given inv cmd .select t l wf wm,
                                Groups.groupsOK_of_sessions (Panes.arrangeMixed_sessions ..) groups⟩
                            · simp only [hSelL, Bool.false_eq_true, ite_false] at ran
                              by_cases hNextL : (Panes.textOf (entryName cmd) == "next-layout") = true
                              · simp only [hNextL, ite_true, Option.some.injEq] at ran; rw [← ran]
                                exact ⟨arrangeMixed_wellFormed given inv cmd .next t l wf wm,
                                  Groups.groupsOK_of_sessions (Panes.arrangeMixed_sessions ..) groups⟩
                              · simp only [hNextL, Bool.false_eq_true, ite_false] at ran
                                by_cases hPrevL : (Panes.textOf (entryName cmd) == "previous-layout") = true
                                · simp only [hPrevL, ite_true, Option.some.injEq] at ran; rw [← ran]
                                  exact ⟨arrangeMixed_wellFormed given inv cmd .previous t l wf wm,
                                    Groups.groupsOK_of_sessions (Panes.arrangeMixed_sessions ..) groups⟩
                                · simp only [hPrevL, Bool.false_eq_true, ite_false] at ran
                                  by_cases hSelP : (Panes.textOf (entryName cmd) == "select-pane" ||
                                      Panes.textOf (entryName cmd) == "last-pane") = true
                                  · simp only [hSelP, ite_true, Option.some.injEq] at ran; rw [← ran]
                                    exact ⟨(Panes.floatEditSelect_effect wf).wf wf,
                                      Groups.groupsOK_of_sessions (Panes.floatEditSelect_sessions ..) groups⟩
                                  · simp only [hSelP, Bool.false_eq_true, ite_false] at ran; cases ran

theorem runFloatingUnchecked_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (safe : floatingUnsafeReason g st inv cmd = none)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (safeDispose : dispose.isSome = true →
      (Panes.textOf (entryName cmd) = "kill-pane" ∨
        Panes.textOf (entryName cmd) = "join-pane" ∨ Panes.textOf (entryName cmd) = "move-pane") →
      SafeDispositionRenumber (Panes.floatingTargetGiven g st cmd) st := by simp)
    (ran : Panes.runFloatingUnchecked g st inv cmd dispose = some step) :
    Server.WellFormed step.state ∧ Groups.GroupsOK step.state := by
  unfold Panes.runFloatingUnchecked at ran
  obtain ⟨raw, hTrans, rfl⟩ := Option.map_eq_some_iff.mp ran
  have hRaw := floatTransition_wellFormed wf groups safe (dispose := dispose) (contract := contract) (safeDispose := safeDispose) hTrans
  exact Panes.finishFloating_property (P := fun s => Server.WellFormed s ∧ Groups.GroupsOK s) ⟨wf, groups⟩ hRaw

theorem floatingStep_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (wf : Server.WellFormed full.state)
    (groups : Groups.GroupsOK full.state)
    (ran : floatingStep params full inv cmd = some step) :
    Server.WellFormed step.state ∧ Groups.GroupsOK step.state := by
  unfold floatingStep at ran
  dsimp only at ran
  split at ran
  · cases ran
  · split at ran
    · cases hSafe : floatingUnsafeReason (givenForCommand params full inv cmd) full.state inv cmd with
      | some reason =>
        simp only [hSafe, Option.some.injEq] at ran
        rw [← ran]; exact ⟨wf, groups⟩
      | none =>
        simp only [hSafe] at ran
        exact runFloatingUnchecked_wellFormed wf groups hSafe (ran := ran)
    · cases ran

theorem checkedPaneStep_wellFormed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (wf : Server.WellFormed full.state)
    (groups : Groups.GroupsOK full.state)
    (ran : checkedPaneStep params full inv cmd = some step) :
    Server.WellFormed step.state ∧ Groups.GroupsOK step.state := by
  unfold checkedPaneStep at ran
  cases hf : floatingStep params full inv cmd with
  | none =>
    simp only [hf, Option.orElse] at ran
    exact ⟨jsonLayout_wellFormed wf ran, Groups.groupsOK_of_sessions (jsonLayout_sessions ran) groups⟩
  | some fl =>
    simp only [hf, Option.orElse, Option.some.injEq] at ran
    rw [← ran]
    exact floatingStep_wellFormed wf groups hf

theorem checkedPaneStep_groups_of_safe {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (ok : FullInvariant full)
    (ordinary : ¬ Panes.GroupedExceptional (givenForCommand params full inv cmd) full.state inv cmd)
    (noBreak : ¬ Panes.FloatingBreakSameGroup (givenForCommand params full inv cmd) full.state inv cmd)
    (ran : checkedPaneStep params full inv cmd = some step) :
    Groups.GroupsOK step.state ∧ Groups.Synchronized step.state := by
  unfold checkedPaneStep at ran
  cases hf : floatingStep params full inv cmd with
  | none =>
    simp only [hf, Option.orElse] at ran
    have hSess := jsonLayout_sessions ran
    exact ⟨Groups.groupsOK_of_sessions hSess ok.2.1, Groups.synchronized_of_sessions hSess ok.2.2⟩
  | some fl =>
    simp only [hf, Option.orElse, Option.some.injEq] at ran
    rw [← ran]
    unfold floatingStep at hf
    dsimp only at hf
    split at hf
    · cases hf
    · split at hf
      · cases hSafe : floatingUnsafeReason (givenForCommand params full inv cmd) full.state inv cmd with
        | some reason =>
          simp only [hSafe, Option.some.injEq] at hf
          rw [← hf]; exact ⟨ok.2.1, ok.2.2⟩
        | none =>
          simp only [hSafe] at hf
          exact Panes.runFloatingUnchecked_groups ⟨ok.1.server, ok.2.1, ok.2.2⟩ ordinary noBreak (ran := hf)
      · cases hf

theorem lostClientSession_eq_false_of_sessions {before after : State}
    (wf : Server.WellFormed before) (same : after.sessions = before.sessions) :
    lostClientSession before after = false := by
  apply List.any_eq_false.mpr
  intro client member
  cases session : client.session with
  | none => simp [session]
  | some id =>
    obtain ⟨s, live, key⟩ := wf.clientSessions client member id session
    have found : (sessionById after id).isSome = true := by
      unfold sessionById
      rw [same, List.isSome_find?]
      exact List.any_eq_true.mpr ⟨s, live, by simp [key]⟩
    cases lookup : sessionById after id <;> simp [session, lookup] at found ⊢

theorem jsonLayout_no_client_disposition {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (wf : Server.WellFormed full.state)
    (ran : jsonLayout params full inv cmd = some step) :
    lostClientSession full.state step.state = false :=
  lostClientSession_eq_false_of_sessions wf (jsonLayout_sessions ran)

theorem destroyWindow_client_disposition {g : Given} {st : State} {w : Window}
    (wf : Server.WellFormed st) :
    lostClientSession st (Panes.destroyWindow g st w) = windowDestructionNeedsDisposition st w.id := by
  let transform := Panes.removeWindowSession g st w.id
  have lookup (s : Session) (live : s ∈ st.sessions) :
      (sessionById (Panes.destroyWindow g st w) s.id).isNone = s.links.all (·.window == w.id) := by
    have exists_iff :
        (sessionById (Panes.destroyWindow g st w) s.id).isSome = true ↔
          ∃ l ∈ s.links, l.window ≠ w.id := by
      change (((st.sessions.filterMap transform).map Prod.fst).find? (·.id == s.id)).isSome = true ↔ _
      rw [List.isSome_find?, List.any_eq_true]
      constructor
      · rintro ⟨row, hr, same⟩
        obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hr
        obtain ⟨old, ho, ran⟩ := List.mem_filterMap.mp hp
        obtain ⟨id, _, valid, links⟩ := Panes.removeWindowSession_view (wf.sessionsValid old ho) ran
        have eq : old = s := Panes.same_of_mem_nodup_map wf.sessionIds ho live
          (id.symm.trans (beq_iff_eq.mp same))
        subst old
        obtain ⟨link, hl, _⟩ := valid.currentLink
        rw [links] at hl
        obtain ⟨src, hs, _⟩ := List.mem_map.mp hl
        exact ⟨src, by simpa using (List.mem_filter.mp hs)⟩
      · rintro ⟨link, hl, ne⟩
        obtain ⟨pair, ran⟩ := Panes.removeWindowSession_live (g := g) (st := st) hl ne
        have key := (Panes.removeWindowSession_view (wf.sessionsValid s live) ran).1
        exact ⟨pair.1, List.mem_map_of_mem (List.mem_filterMap.mpr ⟨s, live, ran⟩), by simp [key]⟩
    cases found : sessionById (Panes.destroyWindow g st w) s.id with
    | none =>
      apply Eq.symm
      apply List.all_eq_true.mpr
      intro l live
      by_cases same : l.window = w.id
      · exact beq_iff_eq.mpr same
      · have foundSome := exists_iff.mpr ⟨l, live, same⟩
        simp [found] at foundSome
    | some row =>
      obtain ⟨l, live, ne⟩ := exists_iff.mp (by simp [found])
      cases all : s.links.all (·.window == w.id) with
      | false => rfl
      | true => exact (ne (beq_iff_eq.mp (List.all_eq_true.mp all l live))).elim
  apply Bool.eq_iff_iff.mpr
  simp only [lostClientSession, windowDestructionNeedsDisposition, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨client, hc, lost⟩
    cases attached : client.session with
    | none => simp [attached] at lost
    | some id =>
      obtain ⟨s, hs, key⟩ := wf.clientSessions client hc id attached
      subst id
      have gone : (sessionById (Panes.destroyWindow g st w) s.id).isNone = true := by
        simpa only [attached, Option.any_some] using lost
      exact ⟨s, hs, (lookup s hs).symm.trans gone,
        List.any_eq_true.mpr ⟨client, hc, by simp [attached]⟩⟩
  · rintro ⟨s, hs, all, clients⟩
    obtain ⟨client, hc, attached⟩ := List.any_eq_true.mp clients
    exact ⟨client, hc, by
      simp only [beq_iff_eq] at attached
      simp only [attached, Option.any_some, lookup s hs, all]⟩

theorem lastPaneDisposition_spec {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {required : Bool} (predicted : lastPaneDisposition g st inv cmd = some required) :
    ∃ (target : Find.FindState) (window : Window) (pane : Nat),
      Sessions.entryName cmd = bytes "kill-pane" ∧ st.sessions.any (·.group.isSome) = false ∧
      Panes.zoomFastPath st cmd = true ∧ Sessions.has cmd 'a' = false ∧ Sessions.has cmd 'f' = false ∧
      resolveTarget g st inv (Sessions.flag cmd 't') .pane {} = .found target ∧
      Panes.targetWindow st target = some window ∧ target.pane = some pane ∧
      window.panes.length = 1 ∧ (paneIn window pane).isNone = false ∧
      required = windowDestructionNeedsDisposition st window.id := by
  unfold lastPaneDisposition at predicted
  split at predicted
  · cases predicted
  · rename_i enabled
    have flags :
        Sessions.entryName cmd = bytes "kill-pane" ∧ st.sessions.any (·.group.isSome) = false ∧
        Panes.zoomFastPath st cmd = true ∧ Sessions.has cmd 'a' = false ∧ Sessions.has cmd 'f' = false := by
      simpa only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false',
        and_assoc] using enabled
    split at predicted
    · rename_i target targetFound
      cases hWindow : Panes.targetWindow st target with
      | none => simp [hWindow, Bind.bind, Option.bind] at predicted
      | some window =>
        cases hPane : target.pane with
        | none => simp [hWindow, hPane, Bind.bind, Option.bind] at predicted
        | some pane =>
          simp only [hWindow, hPane, Bind.bind, Option.bind] at predicted
          split at predicted
          · cases predicted
          · rename_i valid
            have valid' : window.panes.length = 1 ∧ (paneIn window pane).isNone = false := by
              simpa only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] using valid
            exact ⟨target, window, pane, flags.1, flags.2.1, flags.2.2.1, flags.2.2.2.1,
              flags.2.2.2.2, targetFound, hWindow, hPane, valid'.1, valid'.2, (Option.some.inj predicted).symm⟩
    · cases predicted

theorem familyNeedsDisposition_eq_lostClientSession {params : Params} {full : Full}
    {inv : Invocation} {cmd : Parse.Cmd} {check : Bool} {raw : Step}
    (wf : Server.WellFormed full.state) (ran : familyStep params full inv cmd check = some raw) :
    familyNeedsDisposition (givenForCommand params full inv cmd) full.state inv cmd raw.state =
      lostClientSession full.state raw.state := by
  let g := givenForCommand params full inv cmd
  change (match lastPaneDisposition g full.state inv cmd with
    | some required => required
    | none => lostClientSession full.state raw.state) = _
  cases chosen : lastPaneDisposition g full.state inv cmd with
  | none => rfl
  | some required =>
    obtain ⟨target, window, pane, name, ungrouped, fast, allFlag, filterFlag, found, targetWindow,
      targetPane, length, present, rfl⟩ := lastPaneDisposition_spec chosen
    have absent : Sessions.command (bytes "kill-pane") = none := by
      apply Option.isNone_iff_eq_none.mp
      decide +kernel
    have group : Sessions.groupCommand (bytes "kill-pane") g full.state inv cmd = none := by
      have different : (bytes "kill-pane" == bytes "new-session") = false := by decide +kernel
      simp only [Sessions.groupCommand, different, ungrouped, Bool.false_eq_true, ite_false,
        Bool.not_false, ite_true]
    have panes : Panes.runWithGroups g full.state inv cmd = some raw := by
      change ((if check then Sessions.runWithGroups g full.state inv cmd
        else runSessionUnchecked g full.state inv cmd).orElse fun _ =>
          Panes.runWithGroups g full.state inv cmd) = some raw at ran
      cases check <;>
        simpa only [ite_true, Bool.false_eq_true, ite_false, Sessions.runWithGroups_eq,
          Sessions.run, runSessionUnchecked, group, name, absent, Option.map_none, Option.orElse] using ran
    have decoded : Panes.textOf (Panes.entryName cmd) = "kill-pane" := by
      rw [← panes_entryName_eq, name]
      decide +kernel
    have rawState : raw.state.sessions = (Panes.destroyWindow g full.state window).sessions := by
      unfold Panes.runWithGroups Panes.groupedExecutor at panes
      simp only [ungrouped, Bool.not_false, ite_true, decoded, Panes.executor, Option.map_some] at panes
      rw [← Option.some.inj panes]
      unfold Panes.paneTransition Panes.paneRunArgs Panes.isZoomToggle Panes.decoratePaneStep
      dsimp only
      simp only [decoded, fast, Bool.true_or, ite_true, show ("kill-pane" == "resize-pane") = false by decide,
        Bool.false_and, Bool.false_eq_true, ite_false]
      have rawKill : (Panes.killPane g full.state inv cmd).status = .ok ∧
          (Panes.killPane g full.state inv cmd).state = Panes.destroyWindow g full.state window := by
        unfold Panes.killPane Panes.withWindow Panes.withTarget
        simp only [← panes_flag_eq, found, targetWindow, targetPane, ← panes_has_eq, allFlag, filterFlag,
          Bool.false_and, Bool.false_eq_true, ite_false, length, beq_self_eq_true, ite_true, present]
        exact ⟨rfl, rfl⟩
      simp only [Panes.finish, rawKill.1]
      exact congrArg State.sessions rawKill.2
    rw [← destroyWindow_client_disposition (g := g) (w := window) wf]
    simp only [lostClientSession, sessionById, rawState]

theorem runJson_eq_publishJson {full : Full} {step : Step} (wf : Server.WellFormed step.state) :
    runJson full step = publishJson full step := by
  cases status : step.status with
  | outside reason => simp only [runJson, publishJson, status]
  | ok | error =>
    simp only [runJson, publishJson, status, @decide_eq_true _ (Sessions.decideState step.state) wf, ite_true]

theorem publishJson_valid {full : Full} {step : Step} (wf : WellFormed full)
    (sound : Server.WellFormed step.state) :
    ValidOutcome (publishJson full step) := by
  intro result h
  cases status : step.status <;> simp only [publishJson, status] at h <;> cases h
  all_goals exact ⟨sound, reconcileEnvironment_matches _ _ _, wf.buffers, trivial⟩

theorem publishJson_fullInvariant {full : Full} {step : Step} (ok : FullInvariant full)
    (sound : Server.WellFormed step.state)
    (grp : Groups.GroupsOK step.state ∧ Groups.Synchronized step.state) :
    ValidFullOutcome (publishJson full step) := by
  intro result h
  have valid := publishJson_valid ok.1 sound result h
  cases status : step.status <;> simp only [publishJson, status] at h <;> cases h
  all_goals exact ⟨valid, grp.1, grp.2⟩

end Tmuxspec.Server.Exec
