import Tmuxspec.Server.PanesGroups
import Tmuxspec.Server.PanesPreserve
import Tmuxspec.Server.GroupsRunThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)
open Tmuxspec.LayoutIds

def GroupStateWF (st : State) : Prop :=
  WellFormed st ∧ Groups.GroupsOK st ∧ Groups.Synchronized st

theorem groupStateWF_of_ungrouped {st : State} (wf : WellFormed st) (un : Ungrouped st) :
    GroupStateWF st :=
  ⟨wf, Groups.allUngrouped_groupsOK un, Groups.allUngrouped_synchronized un⟩

theorem groupStateWF_of_sessions {a b : State} (wf : WellFormed b)
    (groups : Groups.GroupsOK a) (sync : Groups.Synchronized a)
    (same : b.sessions = a.sessions) : GroupStateWF b :=
  ⟨wf, Groups.groupsOK_of_sessions same groups, Groups.synchronized_of_sessions same sync⟩

theorem zoomState_groupStateWF {st : State} {f : Window → Option (List (Nat × Rect))}
    (inv : GroupStateWF st) : GroupStateWF (zoomState st f) :=
  groupStateWF_of_sessions (zoomState_wellFormed inv.1 f) inv.2.1 inv.2.2 rfl

theorem decoratePaneStep_groupStateWF {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (before : GroupStateWF st) (after : GroupStateWF r.state) :
    GroupStateWF (decoratePaneStep g st inv cmd r).state :=
  decoratePaneStep_property before after fun _ => zoomState_groupStateWF after

theorem completePaneStep_groupStateWF {g : Given} {cmd : Command} {r : Step}
    (after : GroupStateWF r.state) : GroupStateWF (completePaneStep g cmd r).state :=
  after

theorem checkSavedLayout_groupStateWF {st : State} {r : Step}
    (before : GroupStateWF st) (after : GroupStateWF r.state) :
    GroupStateWF (checkSavedLayout st r).state := by
  unfold checkSavedLayout
  split
  · exact after
  · exact before

theorem selectId_sessions {st : State} {w : Window} {id : Nat} {clearZoom : Bool}
    (t : Find.FindState) (hook : Bool) :
    (selectId st t w id hook clearZoom).state.sessions = st.sessions := by
  unfold selectId
  split
  · rfl
  · exact activate_sessions st w id

theorem runZoomToggle_groupStateWF {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (before : GroupStateWF st) : GroupStateWF (runZoomToggle g st inv cmd).state := by
  apply withWindow_prop (P := GroupStateWF) before
  intro t w hw
  have wm := targetWindow_mem hw
  split
  · exact zoomState_groupStateWF before
  · split
    · exact before
    · split
      · exact before
      · rename_i id live
        have ok := (Option.filter_eq_some_iff.mp live).2
        have pin : id ∈ w.panes.map Pane.id := by
          cases h : paneIn w id with
          | none => simp [h] at ok
          | some p =>
            have eq : p.id = id := by simpa [paneIn] using List.find?_some h
            exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some h, eq⟩
        have sel := groupStateWF_of_sessions (selectId_wellFormed before.1 wm pin)
          before.2.1 before.2.2 (selectId_sessions t false)
        exact zoomState_groupStateWF sel

theorem inputControl_sessions {st : State} {w : Window} {id : Nat} {cmd : Command} {r : Step}
    (h : inputControl st w cmd id = some r) : r.state.sessions = st.sessions := by
  unfold inputControl at h
  split at h
  · cases h; rfl
  · contradiction

theorem lastSelection_sessions {st : State} (cmd : Command) (t : Find.FindState) (w : Window) :
    (lastSelection st cmd t w).state.sessions = st.sessions := by
  unfold lastSelection
  split
  · rfl
  · rename_i id _
    cases hc : inputControl st w cmd id with
    | none => exact selectId_sessions t false
    | some r => exact inputControl_sessions hc

theorem selectPane_sessions (g : Given) {st : State} (inv : Invocation) (cmd : Command) :
    (selectPane g st inv cmd).state.sessions = st.sessions := by
  apply withWindow_prop (P := fun s => s.sessions = st.sessions) rfl
  intro t w _
  simp only [Id.run, pure]
  split
  · exact lastSelection_sessions cmd t w
  cases hi : t.pane with
  | none => rfl
  | some id =>
    simp only [hi]
    split
    · dsimp only [changeMark]
      repeat' first | rfl | (split <;> try dsimp only)
    let styled := (flag cmd 'P').elim st (assignStyle st id)
    have style : styled.sessions = st.sessions := optionElim_sessions _ _ _ (fun _ => rfl)
    split
    · exact style
    split
    next p _ =>
      split
      · exact style
      · split
        next r h => exact (inputControl_sessions h).trans style
        next =>
          split
          next raw _ =>
            split
            next expanded _ =>
              split <;> exact style
            next => rfl
          next => exact (selectId_sessions t true).trans style
    next => exact style

theorem lastPane_sessions (g : Given) {st : State} (inv : Invocation) (cmd : Command) :
    (lastPane g st inv cmd).state.sessions = st.sessions := by
  apply withWindow_prop (P := fun s => s.sessions = st.sessions) rfl
  intro t w _
  exact lastSelection_sessions cmd t w

theorem rotateWindow_sessions (g : Given) {st : State} (inv : Invocation) (cmd : Command) :
    (rotateWindow g st inv cmd).state.sessions = st.sessions := by
  apply withWindow_prop (P := fun s => s.sessions = st.sessions) rfl
  intro _ _ _
  exact stampFocus_sessions _ _ _

theorem resizeWindow_sessions (g : Given) {st : State} (inv : Invocation) (cmd : Command) :
    (resizeWindow g st inv cmd).state.sessions = st.sessions := by
  apply withWindow_prop (P := fun s => s.sessions = st.sessions) rfl
  intro _ _ _
  simp only [Id.run, Pure.pure]
  repeat' first | rfl | split

theorem resizePane_sessions (g : Given) {st : State} (inv : Invocation) (cmd : Command) :
    (resizePane g st inv cmd).state.sessions = st.sessions := by
  apply withWindow_prop (P := fun s => s.sessions = st.sessions) rfl
  intro t w _
  simp only [Id.run, Pure.pure]
  by_cases hT : has cmd 'T' = true
  · rw [ite_eq_left hT]; rfl
  rw [ite_eq_right hT]
  by_cases hM : has cmd 'M' = true
  · rw [ite_eq_left hM]; rfl
  rw [ite_eq_right hM]
  cases ht : t.pane with
  | none => rfl
  | some id =>
    dsimp only
    by_cases hsb : (scrollbarExtraOption g st w).isNone = true
    · rw [ite_eq_left hsb]; rfl
    rw [ite_eq_right hsb]
    simp only [Bind.bind]
    generalize hLoop : (forIn (paneResizeArguments g st w cmd id)
      _ _ : Id (Option Step × State × Layout)) = loop
    let Invariant := fun (b : Option Step × State × Layout) =>
      (∀ r, b.1 = some r → r.state.sessions = st.sessions) ∧ b.2.1.sessions = st.sessions
    have effect : Invariant loop := by
      rw [← hLoop]
      apply forIn_keeps (P := Invariant)
      · exact ⟨by simp, rfl⟩
      · intro arg _ b hb
        rcases arg with err | c
        · refine ⟨?_, hb.2⟩
          intro r hr
          cases hr
          exact hb.2
        · exact ⟨by simp, rfl⟩
    cases h : loop.1 with
    | none => exact effect.2
    | some r => exact effect.1 r h

theorem listPanes_sessions (g : Given) {st : State} (inv : Invocation) (cmd : Command) :
    (listPanes g st inv cmd).state.sessions = st.sessions := by
  rw [listPanes_state]

theorem displayMessage_sessions (g : Given) {st : State} (inv : Invocation) (cmd : Command) :
    (displayMessage g st inv cmd).state.sessions = st.sessions := by
  unfold displayMessage
  simp only [Id.run, Pure.pure]
  repeat' first | rfl | dsimp only | split

theorem splitWindow_sessions (g : Given) {st : State} (inv : Invocation) (cmd : Command) :
    (splitWindow g st inv cmd).state.sessions = st.sessions := by
  apply withWindow_prop (P := fun s => s.sessions = st.sessions) rfl
  intro t w _
  by_cases stdin : has cmd 'I' = true
  · rw [ite_eq_left stdin]; rfl
  rw [ite_eq_right stdin]
  by_cases wait : has cmd 'W' = true
  · rw [ite_eq_left wait]; rfl
  rw [ite_eq_right wait]
  by_cases env : (splitSpawnRequest g st inv cmd t).isNone = true
  · rw [ite_eq_left env]; rfl
  rw [ite_eq_right env]
  let args := positionals cmd
  let empty := has cmd 'E' || args == [[]]
  by_cases badArgs : (empty && !args.isEmpty && args != [[]]) = true
  · rw [ite_eq_left badArgs]; rfl
  rw [ite_eq_right badArgs]
  by_cases badBorder : ((flag cmd 'B').any (fun v => (splitBorder st st.nextPane v).isNone)) = true
  · rw [ite_eq_left badBorder]; rfl
  rw [ite_eq_right badBorder]
  cases targetOf : t.pane with
  | none => rfl
  | some target =>
    dsimp only
    cases wanted : splitSize g st inv cmd t (splitReference g st w cmd target) with
    | none => rfl
    | some sized =>
      dsimp only
      cases sized with
      | error => rfl
      | ok size =>
        dsimp only
        by_cases noSb : (!scrollbarExtraReady g st w target) = true
        · rw [ite_eq_left noSb]; rfl
        rw [ite_eq_right noSb]
        by_cases noSpace : (!splitHasSpace g st w cmd target) = true
        · rw [ite_eq_left noSpace]; rfl
        rw [ite_eq_right noSpace]
        dsimp only [freshPane]
        let allocation := { w.layout with next := st.nextPane, paneOrder := some w.layout.paneIds }
        cases done : allocation.exec (splitCommand cmd target size) (scrollbarExtra g st w) with
        | undefined => rfl
        | noop => rfl
        | done after =>
          let argv := splitArgv g st t args
          let raw := if empty then ({ id := st.nextPane } : Pane) else paneWithProcess g st.nextPane
          let pane := { raw with
            startCommand := (bytes " ").intercalate (argv.map Parse.escape)
            startPath := splitRequestedPath g st inv cmd t }
          have freshId : pane.id = st.nextPane := by
            dsimp only [pane, raw]
            split <;> rfl
          let before := { w.layout with next := pane.id, paneOrder := some w.layout.paneIds }
          let focus := w.focus.step before (splitCommand cmd target size) (has cmd 'd')
            (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w))
          let rebuilt := withSplitLayout w (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w))
            pane focus cmd target
          cases stamp : stampFocus (freshPane st).2 w rebuilt with
          | mk next changed =>
            have equiv : { w.layout with next := pane.id, paneOrder := some w.layout.paneIds } =
                { w.layout with next := st.nextPane, paneOrder := some w.layout.paneIds } := by
              rw [freshId]
            have stamp' := stamp
            change stampFocus (freshPane st).2 w
              (withSplitLayout w (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w)) pane
                (w.focus.step before (splitCommand cmd target size) (has cmd 'd')
                  (splitGeometry g.deferWindowSizes after (scrollbarExtra g st w))) cmd target) =
                (next, changed) at stamp'
            rw [show before = _ from equiv] at stamp'
            dsimp only [pane, raw, argv, args, empty, freshPane] at stamp'
            dsimp only [Id.run, Pure.pure]
            rw [stamp']
            dsimp only
            have sameSessions : next.sessions = st.sessions := by
              have eq := stampFocus_sessions (freshPane st).2 w rebuilt
              rw [stamp] at eq
              exact eq
            have ready (b : State) (events : List String) (h : b.sessions = st.sessions) :
                (printResult g st inv cmd (paneTarget t st.nextPane)
                  (setCurrent (success b events) (has cmd 'd') (paneTarget t st.nextPane))).state.sessions = st.sessions :=
              printResult_property (P := fun s => s.sessions = st.sessions) rfl
                (by simpa only [setCurrent_state, success] using h)
            repeat' first
              | rfl
              | (apply ready; simpa only [replaceWindow, splitStyles_sessions, sameSessions])
              | split

theorem arrangeLayout_sessions (mode : LayoutSelection) (g : Given) {st : State}
    (inv : Invocation) (cmd : Command) :
    (arrangeLayout mode g st inv cmd).state.sessions = st.sessions := by
  apply withWindow_prop (P := fun s => s.sessions = st.sessions) rfl
  intro _ _ _
  simp only [Id.run, Pure.pure]
  repeat' first
    | rfl
    | exact stampFocus_sessions _ _ _
    | (unfold arrangeJson; dsimp only; split <;> repeat first | rfl | exact stampFocus_sessions _ _ _ | split)
    | split

theorem applySwap_sessions {st : State} (src dst : Window) (a b : Pane) (detached : Bool) :
    (applySwap st src dst a b detached).state.sessions = st.sessions := by
  unfold applySwap
  repeat' first
    | rfl
    | simp (config := { failIfUnchanged := true }) only [success, replaceWindow, displacePaneMark]
    | simp (config := { failIfUnchanged := true }) only [activate_sessions]
    | split

theorem swapPane_sessions (g : Given) {st : State} (inv : Invocation) (cmd : Command) :
    (swapPane g st inv cmd).state.sessions = st.sessions := by
  apply withTarget_prop (P := fun s => s.sessions = st.sessions) rfl
  intro _
  apply withWindow_prop (P := fun s => s.sessions = st.sessions) rfl
  intro _ _ _
  simp only [Pure.pure]
  repeat' first | rfl | exact applySwap_sessions _ _ _ _ _ | split

theorem killOthers_sessions (g : Given) {st : State} (inv : Invocation) (t : Find.FindState)
    (w : Window) (keep : Nat) (filter : Option Bytes) :
    (killOthers g st inv t w keep filter).state.sessions = st.sessions := by
  unfold killOthers
  simp only [Id.run, Bind.bind, Pure.pure]
  generalize hLoop : (forIn w.panes _ _ : Id (Option Step × State × List String)) = loop
  let Invariant := fun (b : Option Step × State × List String) =>
    (∀ r, b.1 = some r → r.state.sessions = st.sessions) ∧ b.2.1.sessions = st.sessions
  have effect : Invariant loop := by
    rw [← hLoop]
    apply forIn_keeps (P := Invariant)
    · exact ⟨by simp, rfl⟩
    · intro p _ b hb
      rcases b with ⟨result, mid, events⟩
      dsimp only [Invariant] at hb
      dsimp only
      have keepGoing : Invariant (none, mid, events) := ⟨by simp, hb.2⟩
      have unchanged : ∀ (r : Step), r.state.sessions = st.sessions → Invariant (some r, mid, events) :=
        fun r hr => ⟨fun _ eq => Option.some.inj eq ▸ hr, hb.2⟩
      have removed (cur : Window) (next : State) (events' : List String)
          (e : killFromWindow mid cur p.id = some (next, events')) :
          Invariant (none, next, events ++ events') :=
        ⟨by simp, (killFromWindow_sessions e).trans hb.2⟩
      by_cases pass : (p.id != keep) = true
      · rw [ite_eq_left pass]
        cases f : filter with
        | none =>
          dsimp only
          rw [ite_eq_left trivial]
          cases e : windowById mid w.id with
          | none => exact unchanged (silentError mid) hb.2
          | some current =>
            dsimp only
            cases he : killFromWindow mid current p.id with
            | none => exact unchanged (outside st "kill layout") rfl
            | some pair =>
              rcases pair with ⟨next, added⟩
              exact removed _ _ _ he
        | some format =>
          dsimp only
          cases e : g.expand mid { inv with client := none } (paneTarget t p.id) format with
          | none => exact unchanged (outside st "kill-pane filter format") rfl
          | some value =>
            dsimp only
            by_cases b : formatTrue value = true
            · rw [ite_eq_left b]
              cases e : windowById mid w.id with
              | none => exact unchanged (silentError mid) hb.2
              | some current =>
                dsimp only
                cases he : killFromWindow mid current p.id with
                | none => exact unchanged (outside st "kill layout") rfl
                | some pair =>
                  rcases pair with ⟨next, added⟩
                  exact removed _ _ _ he
            · rw [ite_eq_right b]
              exact keepGoing
      · rw [ite_eq_right pass]
        exact keepGoing
  cases h : loop.1 with
  | none => exact effect.2
  | some r => exact effect.1 r h

theorem atomicOutside_groupStateWF {st : State} {step : Step} (before : GroupStateWF st)
    (deferred : Sessions.DeferredOutside step) :
    GroupStateWF (Sessions.atomicOutside st step).state := by
  obtain ⟨state, reason, rfl⟩ := deferred
  exact before

theorem killPaneGrouped_preserves (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (before : GroupStateWF st) (safe : Groups.SafeGroupedKill g st)
    (dispose : Option Groups.Dispose := none) (contract : Groups.DisposeContract dispose := by trivial) :
    GroupStateWF (killPaneGrouped dispose g st inv cmd).state := by
  apply withWindow_prop (P := GroupStateWF) before
  intro t w hw
  have wm := targetWindow_mem hw
  split
  · exact before
  · cases tp : t.pane with
    | none => exact before
    | some id =>
      dsimp only
      split
      · exact before
      · rename_i isLive
        have pin : id ∈ w.panes.map Pane.id := by
          cases hP : paneIn w id with
          | none => simp [hP] at isLive
          | some p =>
            have eq : p.id = id := by simpa [paneIn] using List.find?_some hP
            exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hP, eq⟩
        split
        · have lookup : windowById st w.id = some w := find_member_key before.1.windowIds wm
          exact groupStateWF_of_sessions
            (killOthers_effect g inv t (flag cmd 'f') before.1 lookup pin).valid
            before.2.1 before.2.2 (killOthers_sessions g inv t w id (flag cmd 'f'))
        · split
          · have killed := Groups.killWindowId_safe g st w.id true
              (Groups.live_nil before.1 before.2.1) before.2.2 safe (dispose := dispose) (contract := contract)
            cases res : Groups.killWindowId g st w.id true dispose with
            | error failed =>
              rw [res] at killed
              exact atomicOutside_groupStateWF before killed
            | ok pair =>
              rw [res] at killed
              exact ⟨killed.1.1.close, killed.1.2, killed.2.1⟩
          · rename_i more
            cases hk : killFromWindow st w id with
            | none => exact before
            | some res =>
              have rem : (w.panes.map Pane.id).filter (· != id) ≠ [] := by
                apply filter_retains (window_pane_ids_nodup before.1 wm)
                · simpa [beq_iff_eq] using more
                · intro empty
                  have live := (before.1.windowsValid w wm).activePane
                  simp [empty] at live
              exact groupStateWF_of_sessions (killFromWindow_wellFormed before.1 wm rem hk)
                before.2.1 before.2.2 (killFromWindow_sessions hk)

def WindowsSub (a b : State) : Prop :=
  (∀ w ∈ b.windows, w ∈ a.windows) ∧ b.nextPane = a.nextPane

theorem WindowsSub.refl (st : State) : WindowsSub st st := ⟨fun _ h => h, rfl⟩

theorem WindowsSub.trans {a b c : State} (h1 : WindowsSub a b) (h2 : WindowsSub b c) :
    WindowsSub a c :=
  ⟨fun w hw => h1.1 w (h2.1 w hw), h2.2.trans h1.2⟩

theorem releaseWindow_windowsSub (st : State) (wid : Nat) (pin : Option Nat) :
    WindowsSub st (Sessions.releaseWindow st wid pin).1 := by
  unfold Sessions.releaseWindow
  split
  · exact .refl st
  · exact ⟨fun w hw => (List.mem_filter.mp hw).1, rfl⟩

theorem drainLinks_windowsSub (st : State) (sid : Nat) (kept : List Winlink)
    (pin : Option Nat) (ls : List Winlink) :
    WindowsSub st (Groups.drainLinks st sid kept pin ls).1 := by
  induction ls generalizing st with
  | nil => exact .refl st
  | cons l rest ih =>
    unfold Groups.drainLinks
    have h1 := releaseWindow_windowsSub st l.window (if rest.any (·.window == l.window) then some l.window else pin)
    cases eq1 : Sessions.releaseWindow st l.window (if rest.any (·.window == l.window) then some l.window else pin) with
    | mk st1 close =>
      dsimp only
      rw [eq1] at h1 ⊢
      exact h1.trans (ih st1)

theorem selectSlot_windowsSub (st : State) (s : Session) (idx : Nat) :
    WindowsSub st (Groups.selectSlot st s idx).1 := by
  unfold Groups.selectSlot
  cases linkAt s idx with
  | none => exact .refl st
  | some l =>
    dsimp only
    split
    · exact .refl st
    · unfold Sessions.select
      split
      · exact .refl st
      · exact .refl st

theorem rebuildPeer_windowsSub (st : State) (source recipient : Session) (pin : Option Nat) :
    WindowsSub st (Groups.rebuildPeer st source recipient pin).1 := by
  unfold Groups.rebuildPeer
  cases source.links.head? with
  | none => exact .refl st
  | some first =>
    exact drainLinks_windowsSub _ _ _ _ _

theorem syncOne_windowsSub (st : State) (src dst : Nat) (pin : Option Nat) :
    WindowsSub st (Groups.syncOne st src dst pin).1 := by
  unfold Groups.syncOne
  split
  · exact .refl st
  · cases sessionById st src with
    | none => exact .refl st
    | some source =>
      cases sessionById st dst with
      | none => exact .refl st
      | some recipient =>
        dsimp only
        split
        · exact .refl st
        · have h1 : WindowsSub st ((Groups.chooseOldCurrent source recipient).elim (st, []) (Groups.selectSlot st recipient)).1 := by
            cases Groups.chooseOldCurrent source recipient with
            | none => exact .refl st
            | some i => exact selectSlot_windowsSub st recipient i
          cases sessionById ((Groups.chooseOldCurrent source recipient).elim (st, []) (Groups.selectSlot st recipient)).1 src with
          | none => exact h1
          | some s' =>
            cases sessionById ((Groups.chooseOldCurrent source recipient).elim (st, []) (Groups.selectSlot st recipient)).1 dst with
            | none => exact h1
            | some r' => exact h1.trans (rebuildPeer_windowsSub _ s' r' pin)

theorem syncFrom_windowsSub (st : State) (sid : Nat) (pin : Option Nat) :
    WindowsSub st (Groups.syncFrom st sid pin).1 := by
  unfold Groups.syncFrom
  cases sessionById st sid with
  | none => exact .refl st
  | some s =>
    have loop (ps : List Session) (acc : State × List Groups.Event) (h : WindowsSub st acc.1) :
        WindowsSub st (ps.foldl (fun (state, events) peer =>
          let (state, emitted) := Groups.syncOne state sid peer.id pin
          (state, events ++ emitted)) acc).1 := by
      induction ps generalizing acc with
      | nil => exact h
      | cons p rest ih =>
        rw [List.foldl_cons]
        exact ih _ (h.trans (syncOne_windowsSub acc.1 sid p.id pin))
    exact loop _ (st, []) (.refl st)

theorem destroyMember_windowsSub (st : State) (s : Session) (pin : Option Nat) :
    WindowsSub st (Groups.destroyMember st s pin).1 :=
  drainLinks_windowsSub _ _ _ _ _

theorem dispositionFrame_windowsSub {st next : State} {pin : Option Nat}
    (frame : Groups.DispositionFrame pin st next) : WindowsSub st next := by
  induction frame with
  | metadata _ eq _ =>
    rw [eq]
    exact ⟨fun _ mem => mem, rfl⟩
  | prune _ _ => exact destroyMember_windowsSub _ _ pin
  | trans _ _ first last => exact first.trans last

theorem destroyCandidate_windowsSub (pin : Option Nat) (st : State) (victim : Nat) {out : State × List Groups.Event}
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (h : Groups.destroyCandidate pin st victim dispose = .ok out) : WindowsSub st out.1 := by
  unfold Groups.destroyCandidate at h
  cases hs : sessionById st victim with
  | none =>
    simp [hs] at h
    cases h
    exact .refl st
  | some s =>
    simp only [hs] at h
    cases dispose with
    | none =>
      by_cases needed : Sessions.dispositionNeeded st s = true
      · simp only [needed, ite_true] at h
        change Except.error (Sessions.outside st "session group client disposition") = Except.ok out at h
        cases h
      · simp only [needed, ite_false] at h
        change Except.ok (Groups.destroyMember st s pin) = Except.ok out at h
        cases h
        exact destroyMember_windowsSub st s pin
    | some dispose =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst out
      have prepared := dispositionFrame_windowsSub (contract st s.id pin).1
      unfold Groups.completeDisposition
      split
      · exact prepared
      · exact prepared.trans (destroyMember_windowsSub _ _ pin)

theorem destroyGroup_windowsSub (st : State) (s : Session) (pin : Option Nat) {out : State × List Groups.Event}
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    (h : Groups.destroyGroup st s pin dispose = .ok out) : WindowsSub st out.1 := by
  unfold Groups.destroyGroup at h
  have loop (ps : List Session) (acc : State × List Groups.Event) (ha : WindowsSub st acc.1)
      {res : State × List Groups.Event}
      (hl : ps.foldlM (fun (state, events) victim => do
        let (state, despawned) ← Groups.destroyCandidate pin state victim.id dispose
        return (state, events ++ despawned)) acc = .ok res) : WindowsSub st res.1 := by
    induction ps generalizing acc with
    | nil =>
      cases hl
      exact ha
    | cons p rest ih =>
      rw [List.foldlM_cons] at hl
      cases hc : Groups.destroyCandidate pin acc.1 p.id dispose with
      | error e => simp [hc, bind, Except.bind] at hl
      | ok d =>
        simp only [hc, bind, Except.bind, pure, Except.pure] at hl
        exact ih (d.1, acc.2 ++ d.2) (ha.trans (destroyCandidate_windowsSub pin acc.1 p.id (out := d) (dispose := dispose) (contract := contract) hc)) hl
  exact loop _ (st, []) (.refl st) h

theorem detachLink_windowsSub (st : State) (s : Session) (l : Winlink) (pin : Option Nat)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    {out : State × List Groups.Event} (h : Groups.detachLink st s l pin dispose = .ok out) :
    WindowsSub st out.1 := by
  unfold Groups.detachLink at h
  split at h
  · exact destroyGroup_windowsSub st s pin (dispose := dispose) (contract := contract) h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst out
    have hDet : WindowsSub st (Groups.detachedSlot st s l pin).1 := by
      unfold Groups.detachedSlot
      have hBase : WindowsSub st (Sessions.detach st s l pin).1 := by
        unfold Sessions.detach
        split
        · unfold Sessions.destroySession
          have loop (ls : List Winlink) (acc : State × List String) (ha : WindowsSub st acc.1) :
              WindowsSub st (ls.foldl (fun (state, events) link =>
                let linkedLater := ((Sessions.sessionLinkOrder s).dropWhile (·.index != link.index)).drop 1
                let linkPin := if linkedLater.any (·.window == link.window) then some link.window else pin
                let (state, close) := Sessions.releaseWindow state link.window linkPin
                (state, events ++ ["window-unlinked"] ++ close)) acc).1 := by
            induction ls generalizing acc with
            | nil => exact ha
            | cons lk rest ih =>
              rw [List.foldl_cons]
              exact ih _ (ha.trans (releaseWindow_windowsSub acc.1 lk.window _))
          exact loop _ _ (.refl st)
        · dsimp only
          have hSel : WindowsSub st (if s.current == l.index then
              match ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true).filter (· != l.index) with
              | some idx => Sessions.select st s idx
              | none => (st, s, [])
            else (st, s, [])).1 := by
            split
            · cases ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true).filter (· != l.index) with
              | none => exact .refl st
              | some idx => unfold Sessions.select; dsimp only; split <;> exact .refl st
            · exact .refl st
          exact hSel.trans (releaseWindow_windowsSub _ l.window pin)
      cases hD : Sessions.detach st s l pin with
      | mk st1 evs1 =>
        rw [hD] at hBase
        dsimp only
        have clrEq (a : State) (o : Option Winlink) :
            (o.elim a fun current => Groups.clearAlertsOn a current.window).windows = a.windows ∧
            (o.elim a fun current => Groups.clearAlertsOn a current.window).nextPane = a.nextPane := by
          cases o <;> exact ⟨rfl, rfl⟩
        have c := clrEq (Groups.eraseSlotAlerts st1 s.id l.index)
          (if evs1.contains "session-window-changed" then (sessionById st1 s.id).bind fun live => linkAt live live.current else none)
        exact ⟨fun w hw => hBase.1 w (c.1 ▸ hw), c.2.trans hBase.2⟩
    exact hDet.trans (syncFrom_windowsSub _ s.id pin)

theorem renumberOne_windowsSub (g : Given) (st : State) (s : Session) :
    WindowsSub st (Groups.renumberOne g st s) := by
  unfold Groups.renumberOne
  dsimp only
  split
  · exact .refl st
  · have hRen : WindowsSub st (Sessions.renumber g st s) := by
      unfold Sessions.renumber
      dsimp only
      split <;> exact .refl st
    cases sessionById (Sessions.renumber g st s) s.id <;> exact hRen

theorem renumberGroup_windowsSub (g : Given) (st : State) (sid : Nat) :
    WindowsSub st (Groups.renumberGroup g st sid) := by
  unfold Groups.renumberGroup
  cases sessionById st sid with
  | none => exact .refl st
  | some s =>
    dsimp only
    split
    · exact .refl st
    · have loop (ps : List Session) (acc : State) (ha : WindowsSub st acc) :
          WindowsSub st (ps.foldl (Groups.renumberOne g) acc) := by
        induction ps generalizing acc with
        | nil => exact ha
        | cons p rest ih =>
          rw [List.foldl_cons]
          exact ih _ (ha.trans (renumberOne_windowsSub g acc p))
      exact loop _ st (.refl st)

theorem killHosted_windowsSub (wid sid : Nat) (pin : Option Nat) (fuel : Nat) (st : State)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    {out : State × List Groups.Event} (h : Groups.killHosted wid sid pin dispose fuel st = .ok out) :
    WindowsSub st out.1 := by
  induction fuel generalizing st out with
  | zero =>
    cases h
    exact .refl st
  | succ n ih =>
    unfold Groups.killHosted at h
    cases hs : sessionById st sid with
    | none =>
      simp [hs] at h
      cases h
      exact .refl st
    | some s =>
      simp only [hs] at h
      cases hl : s.links.find? (·.window == wid) with
      | none =>
        simp [hl] at h
        cases h
        exact .refl st
      | some link =>
        simp only [hl] at h
        cases hd : Groups.detachLink st s link pin dispose with
        | error e => simp [hd, bind, Except.bind] at h
        | ok d =>
          simp only [hd, bind, Except.bind] at h
          cases hk : Groups.killHosted wid sid pin dispose n d.1 with
          | error e => simp [hk] at h
          | ok later =>
            simp only [hk, pure, Except.pure, Except.ok.injEq] at h
            subst out
            exact (detachLink_windowsSub st s link pin (dispose := dispose) (contract := contract) hd).trans (ih d.1 (out := later) hk)

theorem killWindowId_windowsSub (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (dispose : Option Groups.Dispose := none)
    (contract : Groups.DisposeContract dispose := by trivial)
    {out : State × List Groups.Event} (h : Groups.killWindowId g st wid rekey dispose = .ok out) :
    WindowsSub st out.1 := by
  unfold Groups.killWindowId at h
  have loop (ss : List Session) (acc : State × List Groups.Event) (ha : WindowsSub st acc.1)
      {res : State × List Groups.Event}
      (hl : ss.foldlM (fun acc s => (Groups.killWindowVisit wid acc s dispose).map (Groups.rekeyVisited g rekey)) acc = .ok res) :
      WindowsSub st res.1 := by
    induction ss generalizing acc with
    | nil =>
      cases hl
      exact ha
    | cons s rest ih =>
      rw [List.foldlM_cons] at hl
      cases hv : Groups.killWindowVisit wid acc s dispose with
      | error e => simp [hv, Except.map, bind, Except.bind] at hl
      | ok stage =>
        simp only [hv, Except.map, bind, Except.bind] at hl
        have hVisit : WindowsSub acc.1 stage.1 := by
          unfold Groups.killWindowVisit at hv
          cases hf : sessionById acc.1 s.id with
          | none =>
            simp [hf] at hv
            cases hv
            exact .refl acc.1
          | some live =>
            simp only [hf] at hv
            split at hv
            · cases hv
              exact .refl acc.1
            · cases hk : Groups.killHosted wid live.id (some wid) dispose live.links.length acc.1 with
              | error e => simp [hk, bind, Except.bind] at hv
              | ok k =>
                simp only [hk, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hv
                subst stage
                exact killHosted_windowsSub wid live.id (some wid) live.links.length acc.1 (dispose := dispose) (contract := contract) hk
        have hRekey : WindowsSub stage.1 (Groups.rekeyVisited g rekey stage).1 := by
          unfold Groups.rekeyVisited
          cases rekey with
          | false => exact .refl stage.1
          | true =>
            cases stage.2.2 with
            | none => exact .refl stage.1
            | some sid => exact renumberGroup_windowsSub g stage.1 sid
        exact ih _ ((ha.trans hVisit).trans hRekey) hl
  cases hFold : st.sessions.foldlM (fun acc s => (Groups.killWindowVisit wid acc s dispose).map (Groups.rekeyVisited g rekey)) (st, []) with
  | error e => simp [hFold, bind, Except.bind] at h
  | ok res =>
    simp only [hFold, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst out
    exact (loop st.sessions (st, []) (.refl st) hFold).trans (releaseWindow_windowsSub res.1 wid none)

theorem replace_winlinkMeta_wellFormed {st : State} {s t : Session}
    (wf : WellFormed (replaceSession st s))
    (hid : t.id = s.id) (hname : t.name = s.name) (hlinks : t.links = s.links)
    (hcur : t.current = s.current) (hlast : t.lastWindows = s.lastWindows) :
    WellFormed (replaceSession st t) := by
  have mapEq {α : Type} (f : Session → α) (same : f t = f s) :
      (replaceSession st t).sessions.map f = (replaceSession st s).sessions.map f := by
    simp only [replaceSession, List.map_map, Function.comp_def]
    congr 1
    funext x
    by_cases h : x.id = s.id
    · simp [h, hid, same]
    · have ne : x.id ≠ t.id := fun eq => h (eq.trans hid)
      simp [h, ne]
  have sameIds := mapEq Session.id hid
  have sameNames := mapEq Session.name hname
  have toS (a : Session) (ha : a ∈ (replaceSession st t).sessions) :
      ∃ b ∈ (replaceSession st s).sessions,
        b.id = a.id ∧ b.name = a.name ∧ b.links = a.links ∧
        b.current = a.current ∧ b.lastWindows = a.lastWindows := by
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp ha
    by_cases h : x.id = s.id
    · have ht : t = a := by simpa [hid, h] using eq
      rw [← ht]
      exact ⟨s, List.mem_map.mpr ⟨x, hx, by simp [h]⟩, hid.symm, hname.symm, hlinks.symm, hcur.symm, hlast.symm⟩
    · have ne : x.id ≠ t.id := fun e => h (e.trans hid)
      have hxEq : x = a := by simpa [ne] using eq
      rw [← hxEq]
      exact ⟨x, List.mem_map.mpr ⟨x, hx, by simp [h]⟩, rfl, rfl, rfl, rfl, rfl⟩
  have toT (b : Session) (hb : b ∈ (replaceSession st s).sessions) :
      ∃ a ∈ (replaceSession st t).sessions, a.id = b.id ∧ a.links = b.links := by
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp hb
    by_cases h : x.id = s.id
    · have hs : s = b := by simpa [h] using eq
      rw [← hs]
      exact ⟨t, List.mem_map.mpr ⟨x, hx, by simp [hid, h]⟩, hid, hlinks⟩
    · have ne : x.id ≠ t.id := fun e => h (e.trans hid)
      have hxEq : x = b := by simpa [h] using eq
      rw [← hxEq]
      exact ⟨x, List.mem_map.mpr ⟨x, hx, by simp [ne]⟩, rfl, rfl⟩
  refine ⟨⟨sameIds.symm ▸ wf.sessionIds, wf.windowIds, wf.paneIds, ?_, wf.windowOrder,
      ?_, wf.windowBound, wf.paneBound, ?_, wf.windowsValid⟩,
    ⟨?_, ?_, ?_, ?_⟩,
    ⟨sameIds.symm ▸ wf.optionsMatch.sessions, wf.optionsMatch.windows, wf.optionsMatch.panes⟩⟩
  · have ord : ((replaceSession st t).sessions.map Session.name).Pairwise (· < ·) := by
      rw [sameNames]
      exact List.pairwise_map.mpr wf.sessionOrder
    exact List.pairwise_map.mp ord
  · intro a ha
    obtain ⟨b, hb, bid, _⟩ := toS a ha
    exact bid ▸ wf.sessionBound b hb
  · intro a ha
    obtain ⟨b, hb, _, _, bl, bc, blw⟩ := toS a ha
    have vb := wf.sessionsValid b hb
    exact ⟨bl ▸ vb.linkOrder, bl ▸ bc ▸ vb.currentLink, bl ▸ blw ▸ vb.lastWindows⟩
  · intro a ha l hl
    obtain ⟨b, hb, _, _, bl, _⟩ := toS a ha
    exact wf.linkWindows b hb l (bl.symm ▸ hl)
  · intro w hw
    obtain ⟨b, hb, l, hl, eq⟩ := wf.windowLinks w hw
    obtain ⟨a, ha, _, al⟩ := toT b hb
    exact ⟨a, ha, l, al.symm ▸ hl, eq⟩
  · intro c hc i hi
    obtain ⟨b, hb, bid⟩ := wf.clientSessions c hc i hi
    obtain ⟨a, ha, aid, _⟩ := toT b hb
    exact ⟨a, ha, aid.trans bid⟩
  · intro m hm
    obtain ⟨b, hb, l, hl, w, hw, bid, idx, wid, hp⟩ := wf.markedPane m hm
    obtain ⟨a, ha, aid, al⟩ := toT b hb
    exact ⟨a, ha, l, al.symm ▸ hl, w, hw, aid.trans bid, idx, wid, hp⟩

theorem insertLink_wellFormed {st : State} {dst : Session} {w : Window} {idx : Nat}
    (wf : WellFormed st) (dm : dst ∈ st.sessions) (wm : w ∈ st.windows)
    (free : linkAt dst idx = none) :
    WellFormed (replaceSession st (Sessions.insertLink dst ⟨idx, w.id⟩)) :=
  replace_winlinkMeta_wellFormed
    (attachExistingLink_wellFormed (d := true) wf dm wm rfl free)
    rfl rfl rfl rfl rfl

theorem syncFrom_ungrouped {st : State} {s : Session} (hs : sessionById st s.id = some s)
    (ung : s.group = none) : (Groups.syncFrom st s.id).1 = st := by
  simp [Groups.syncFrom, hs, Groups.peers, ung, Groups.syncOne]

theorem breakExistingGrouped_preserves (g : Given) {original st : State} (inv : Invocation)
    (cmd : Command) {src dst : Session} {sourceIndex index : Nat} {w : Window} {p : Pane}
    (name : Option Bytes) (origWf : GroupStateWF original) (wf : WellFormed st)
    (groups : Groups.GroupsOK st) (syncEx : Groups.SynchronizedExcept st dst.group)
    (dm : dst ∈ st.sessions) (wm : w ∈ st.windows)
    (noDrift : (Sessions.sameGroup src dst = true → Groups.Synchronized st) ∧
      ((linkAt dst index).isSome = true → Groups.Synchronized st))
    (sameGroupInfo : src.id = dst.id → src.group = dst.group)
    (dispose : Option Groups.Dispose := none) (contract : Groups.DisposeContract dispose := by trivial) :
    GroupStateWF (breakExistingGrouped g original st inv cmd src dst sourceIndex index w p name dispose).state := by
  unfold breakExistingGrouped
  simp only [Id.run, Pure.pure]
  by_cases sg : Sessions.sameGroup src dst = true
  · simp only [sg, ite_true, message]
    exact ⟨wf, groups, noDrift.1 sg⟩
  · simp only [sg, Bool.false_eq_true, ite_false]
    cases occ : linkAt dst index with
    | some old =>
      have sync := noDrift.2 (by simp [occ])
      simp only [message]
      exact ⟨wf, groups, sync⟩
    | none =>
      simp only
      cases hSrc : (sessionById st src.id).bind (fun s => linkAt s sourceIndex) with
      | none => exact origWf
      | some oldLink =>
        simp only
        by_cases badWin : (oldLink.window != w.id) = true
        · simp [badWin, silentError, origWf]
        · simp only [badWin, Bool.false_eq_true, ite_false]
          have winEq : oldLink.window = w.id := by simpa using badWin
          let link : Winlink := ⟨index, w.id⟩
          let dst1 := Sessions.insertLink dst link
          let st1 := replaceSession st dst1
          have wf1 : WellFormed st1 := insertLink_wellFormed wf dm wm occ
          have groups1 : Groups.GroupsOK st1 :=
            groups.of_roster_subset fun {x} hx => by
              rwa [Groups.roster_replace_ids (new := dst1) wf.sessionIds dm rfl] at hx
          have syncEx1 : Groups.SynchronizedExcept st1 dst.group :=
            Groups.synchronizedExcept_replace syncEx rfl rfl
          have dst1Mem : dst1 ∈ st1.sessions := replaceSession_member dm rfl
          have dst1Lookup : sessionById st1 dst1.id = some dst1 :=
            find_member_key wf1.sessionIds dst1Mem
          have live1 : Groups.Live st1 := Groups.live_nil wf1 groups1
          have live2 : Groups.Live (Groups.syncFrom st1 dst1.id).1 :=
            Groups.syncFrom_live live1 dst1.id
          have sync2 : Groups.Synchronized (Groups.syncFrom st1 dst1.id).1 :=
            Groups.syncFrom_synchronizes live1.1 dst1Lookup (by simp) syncEx1
          have winSub2 : WindowsSub st (Groups.syncFrom st1 dst1.id).1 :=
            syncFrom_windowsSub st1 dst1.id none
          have srcStay := Groups.syncFrom_source_births (pin := none) live1.1 dst1Lookup (by simp)
          cases hSync : Groups.syncFrom st1 dst1.id with
          | mk st2 synced =>
            rw [hSync] at live2 sync2 winSub2 srcStay
            dsimp only at live2 sync2 winSub2 srcStay ⊢
            let marked := relinkMark st2.marked src.id dst1.id sourceIndex index
            let st3 := relinkPaneMark st2 src.id dst1.id sourceIndex index
            have wf3 : WellFormed st3 := by
              apply (updateMarkFields_preserves st2 marked st3.displacedMark ?_).wf live2.1.close
              intro m hm
              unfold marked relinkMark at hm
              obtain ⟨prev, hprev, trace⟩ := Option.bind_eq_some_iff.mp hm
              by_cases hit : (prev.session == src.id && prev.index == sourceIndex) = true
              · simp only [hit, ite_true] at trace
                by_cases sameId : (src.id == dst1.id) = true
                · simp only [sameId, ite_true] at trace
                  have eqM := Option.some.inj trace
                  subst m
                  have idEq : src.id = dst.id := beq_iff_eq.mp sameId
                  obtain ⟨dst2, dst2Look, dst2Links, _, _⟩ := srcStay
                  have dst2Mem : dst2 ∈ st2.sessions := List.mem_of_find?_eq_some dst2Look
                  have dst2Id : dst2.id = dst1.id := by simpa [sessionById] using List.find?_some dst2Look
                  have hitParts : prev.session = src.id ∧ prev.index = sourceIndex := by simpa using hit
                  obtain ⟨a, ha, q, hq, owner, ho, aid, qi, qwid, hp⟩ := live2.1.close.markedPane prev hprev
                  have aEq : a = dst2 := same_of_mem_nodup_map live2.1.close.sessionIds ha dst2Mem
                    (aid.trans (hitParts.1.trans (idEq.trans dst2Id.symm)))
                  subst a
                  have srcFind : sessionById st src.id = some dst := by
                    rw [idEq]
                    exact find_member_key wf.sessionIds dm
                  have lookOld : linkAt dst sourceIndex = some oldLink := by simpa [srcFind] using hSrc
                  have oldMem := (linkAt_mem_key lookOld).1
                  have oldIdx := (linkAt_mem_key lookOld).2
                  have oldIn2 : oldLink ∈ dst2.links :=
                    dst2Links.symm ▸ (insertOrdered_perm (fun a b : Winlink => a.index < b.index) link dst.links).mem_iff.mpr
                      (List.mem_cons_of_mem _ oldMem)
                  have qEq : q = oldLink := by
                    have v := live2.1.close.sessionsValid dst2 dst2Mem
                    have h1 := linkAt_of_member v hq
                    have h2 := linkAt_of_member v oldIn2
                    rw [qi, hitParts.2, ← oldIdx] at h1
                    rw [h1] at h2
                    exact Option.some.inj h2
                  subst q
                  have linkIn2 : link ∈ dst2.links :=
                    dst2Links.symm ▸ (insertOrdered_perm (fun a b : Winlink => a.index < b.index) link dst.links).mem_iff.mpr
                      (List.mem_cons_self ..)
                  exact ⟨dst2, dst2Mem, link, linkIn2, owner, ho, dst2Id.trans (idEq.symm.trans hitParts.1.symm), rfl,
                    qwid.trans winEq, hp⟩
                · simp only [sameId, Bool.false_eq_true, ite_false] at trace
                  contradiction
              · simp only [hit, Bool.false_eq_true, ite_false] at trace
                have eqM := Option.some.inj trace
                subst m
                exact live2.1.close.markedPane prev hprev
            have live3 : Groups.Live st3 := Groups.live_nil wf3 live2.2
            have sync3 : Groups.Synchronized st3 := sync2
            have selStep :
                let pair := if has cmd 'd' then (st3, []) else
                  match sessionById st3 dst1.id with
                  | some live => Groups.selectSlot st3 live index
                  | none => (st3, [])
                Groups.Live pair.1 ∧ Groups.Synchronized pair.1 ∧ WindowsSub st pair.1 := by
              dsimp only
              split
              · exact ⟨live3, sync3, winSub2⟩
              · cases hLive : sessionById st3 dst1.id with
                | none => exact ⟨live3, sync3, winSub2⟩
                | some live =>
                  exact ⟨Groups.selectSlot_preserves_live live3 (List.mem_of_find?_eq_some hLive) index,
                    Groups.selectSlot_synchronized sync3 (List.mem_of_find?_eq_some hLive) index,
                    winSub2.trans (selectSlot_windowsSub st3 live index)⟩
            cases hSel : (if has cmd 'd' then (st3, []) else
                match sessionById st3 dst1.id with
                | some live => Groups.selectSlot st3 live index
                | none => (st3, [])) with
            | mk st4 selEv =>
              rw [hSel] at selStep
              dsimp only at selStep ⊢
              let st5 := match name with
                | none => st4
                | some nm => setNumber (replaceWindow st4 { w with name := nm }) (.window w.id) "automatic-rename" 0
              have live5 : Groups.Live st5 ∧ Groups.Synchronized st5 := by
                cases name with
                | none => exact ⟨selStep.1, selStep.2.1⟩
                | some nm =>
                  dsimp only [st5]
                  have validW : ({ w with name := nm } : Window).Valid :=
                    { wf.windowsValid w wm with }
                  have renamed : WellFormed (replaceWindow st4 { w with name := nm }) :=
                    (replace_metadata selStep.1.1.close validW
                      (fun old ho hi => by
                        have eq := same_of_mem_nodup_map wf.windowIds (selStep.2.2.1 old ho) wm hi
                        subst old; rfl)
                      (fun old ho hi => by
                        have eq := same_of_mem_nodup_map wf.windowIds (selStep.2.2.1 old ho) wm hi
                        subst old; rfl)).wf selStep.1.1.close
                  have setWf : WellFormed (setNumber (replaceWindow st4 { w with name := nm }) (.window w.id) "automatic-rename" 0) :=
                    (setOption_preserves _ _ _ _).wf renamed
                  exact ⟨Groups.live_nil setWf selStep.1.2, selStep.2.1⟩
              cases hSrcLive : sessionById st5 src.id with
              | none => exact origWf
              | some srcLive =>
                dsimp only
                cases hSrcLink : linkAt srcLive sourceIndex with
                | none => exact origWf
                | some srcLink =>
                  dsimp only
                  have det := Groups.detachLink_spec (pin := none) live5.1 live5.2
                    (List.mem_of_find?_eq_some hSrcLive) (List.mem_of_find?_eq_some hSrcLink) (by simp) (dispose := dispose) (contract := contract)
                  cases hDet : Groups.detachLink st5 srcLive srcLink none dispose with
                  | error failed =>
                    rw [hDet] at det
                    exact atomicOutside_groupStateWF origWf det
                  | ok res =>
                    rw [hDet] at det
                    rcases res with ⟨st6, detached⟩
                    dsimp only at det ⊢
                    have wf6 : GroupStateWF st6 := ⟨det.1.1.close, det.1.2, det.2.1⟩
                    cases sessionById st6 dst1.id with
                    | none => exact origWf
                    | some dstLive =>
                      dsimp only
                      cases dstLive.links.find? (·.window == w.id) with
                      | none => exact origWf
                      | some finalLink =>
                        exact printResult_property origWf wf6

theorem breakNewGrouped_preserves (g : Given) {original st : State} (inv : Invocation)
    (cmd : Command) {dst : Session} {index : Nat} {w : Window} {p : Pane}
    (name : Option Bytes) (origWf : GroupStateWF original) (wf : WellFormed st)
    (groups : Groups.GroupsOK st) (syncEx : Groups.SynchronizedExcept st dst.group)
    (dm : dst ∈ st.sessions) (wm : w ∈ st.windows) (pm : p ∈ w.panes)
    (more : w.panes.length ≠ 1)
    (noDrift : (linkAt dst index).isSome = true → Groups.Synchronized st) :
    GroupStateWF (breakNewGrouped g original st inv cmd dst index w p name).state := by
  unfold breakNewGrouped
  simp only [Id.run, Pure.pure]
  cases occ : linkAt dst index with
  | some q =>
    have sync := noDrift (by simp [occ])
    simp only [message]
    exact ⟨wf, groups, sync⟩
  | none =>
    simp only [Option.isSome, Bool.false_eq_true, ite_false]
    cases removed : removeTiledPane w p.id with
    | none => exact origWf
    | some remaining =>
      simp only
      let allocated := (freshWindow st).2
      let taken := takePane g allocated w p (some remaining)
      let id := st.nextWindow
      let root := Cell.pane p.id w.layout.root.sx w.layout.root.sy
      let layout := { Layout.init w.layout.root.sx w.layout.root.sy with root, next := st.nextPane }
      let new : Window :=
        { id, name := breakName p name, layout, panes := [p], focus := ⟨p.id, []⟩ }
      let l : Winlink := ⟨index, id⟩
      let opts := Options.reparentPane (Options.addWindow st.options id) p.id id
      let canonical := { replaceSession (insertWindow taken new) (attachLink dst l true)
        with options := opts }
      have newValid : new.Valid := by
        refine ⟨?_, ?_, ?_, by simp [new], by simp [new]⟩
        · simp [new, layout, root]
        · simp [new, layout, root, Layout.init, Layout.paneIds, Cell.panes]
        · simp [new, layout, root, Layout.init, Layout.paneIds, Cell.panes]
      have keepsOthers : (w.panes.map Pane.id).filter (· != p.id) ≠ [] := by
        intro all
        have eq := (window_pane_ids_nodup wf wm).erase_eq_filter (a := p.id)
        have perm := List.perm_cons_erase (List.mem_map_of_mem (f := Pane.id) pm)
        rw [eq, all] at perm
        have lengths := perm.length_eq
        simp at lengths
        exact more lengths
      have data : WellFormed taken ∧ paneRegistry taken = (paneRegistry allocated).filter (· != p.id) ∧
          taken.nextPane = allocated.nextPane :=
        takePane_wellFormed (g := g) (freshWindow_wellFormed wf) wm pm (by simp)
          (by intro a eq; cases eq; exact ⟨removed, keepsOthers⟩)
      have noKey : id ∉ st.windows.map Window.id := by
        intro existsId
        obtain ⟨other, hm, equality⟩ := List.mem_map.mp existsId
        have below := wf.windowBound other hm
        rw [equality] at below
        exact (Nat.lt_irrefl id) below
      have otherKeys : taken.windows.map Window.id = st.windows.map Window.id :=
        map_replace_key Window.id Window.id remaining st.windows (fun _ _ h => h)
      have windowMissing : Options.nodeTree st.options (.window id) = none := by
        have h : st.options.windows.find? (fun q => q.1 == id) = none := by
          apply List.find?_eq_none.mpr
          intro q hq
          have keyMem := wf.optionsMatch.windows.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hq)
          have neq : q.1 ≠ id := fun eq => noKey (eq ▸ keyMem)
          simp [neq]
        simp [Options.nodeTree, h]
      have registryAdd := insertOrdered_perm (fun a b : Window => a.id < b.id) new taken.windows
      have linkedKeys : canonical.sessions.map Session.id = st.sessions.map Session.id :=
        map_replace_key Session.id Session.id (attachLink dst l true) st.sessions (fun _ _ e => e)
      have ownersTake : paneOwners taken.windows = (paneOwners st.windows).filter (·.1 != p.id) := by
        change paneOwners (replaceWindow st remaining).windows = _
        exact replaceWindow_filters_owners wf wm (List.mem_map_of_mem pm) (removeTiledPane_key removed)
          (removeTiledPane_ids (wf.windowsValid w wm).paneOrder.symm removed)
      have ownersAdd : (paneOwners canonical.windows).Perm
          ((p.id, id) :: (paneOwners st.windows).filter (·.1 != p.id)) := by
        change (paneOwners (insertWindow taken new).windows).Perm _
        unfold paneOwners at ownersTake ⊢
        rw [← ownersTake]
        simpa only [insertWindow, List.flatMap_cons, new, List.map_cons, List.map_nil,
          List.singleton_append] using registryAdd.flatMap_right (fun u => u.panes.map fun pane => (pane.id, u.id))
      have pKey := wf.optionsMatch.panes.mem_iff.mpr (owner_of_pane wm (List.mem_map_of_mem pm))
      have unique : (st.options.panes.map Options.PaneTree.id).Nodup := by
        simpa only [List.map_map, Function.comp_def] using
          (wf.optionsMatch.panes.map Prod.fst).symm.nodup wf.paneIds
      have trees : OptionsMatch canonical := by
        refine ⟨?_, ?_, ?_⟩
        · rw [linkedKeys]
          simpa [canonical, opts, Options.reparentPane, Options.addWindow, windowMissing] using wf.optionsMatch.sessions
        · have order := (registryAdd.map Window.id)
          simp only [List.map_cons, new, otherKeys] at order
          exact (by simpa [canonical, new, insertWindow, replaceSession, opts, Options.reparentPane, Options.addWindow,
            windowMissing] using (wf.optionsMatch.windows.cons id).trans order.symm)
        · have moved := reparent_key_perm (dst := id) unique pKey
          have panes : ((Options.reparentPane st.options p.id id).panes.map (fun r => (r.id, r.window))).Perm
              ((p.id, id) :: (paneOwners st.windows).filter (·.1 != p.id)) := by
            refine moved.trans ?_
            simpa only [Options.options_free, List.filter_map, Function.comp_def] using
              ((wf.optionsMatch.panes.filter (fun q => q.1 != p.id)).cons (p.id, id))
          exact (by simpa [canonical, opts, Options.addWindow, windowMissing, Options.reparentPane]
            using panes.trans ownersAdd.symm)
      have closed : WellFormed canonical := by
        apply installLinkedWindow_wellFormed (w := new) (s := dst) (l := l) (detached := true)
          data.1 dm occ rfl ?_ (Nat.lt_succ_self _) newValid (by simp [new]) ?_ ?_ trees
        · rw [otherKeys]; exact noKey
        · intro i hi
          have isP : i = p.id := by simpa [new] using hi
          subst i
          exact wf.paneBound _ (List.mem_map_of_mem (f := Prod.fst) (owner_of_pane wm (List.mem_map_of_mem pm)))
        · intro i hi
          have isP : i = p.id := by simpa [new] using hi
          subst i
          rw [data.2.1]
          simp
      let baseWin := { insertWindow taken new with options := opts }
      let windows := if name.isSome then setNumber baseWin (.window id) "automatic-rename" 0 else baseWin
      let dst1 := Sessions.insertLink dst l
      let next0 := replaceSession windows dst1
      have wfBase : WellFormed (replaceSession baseWin dst1) :=
        replace_winlinkMeta_wellFormed (s := attachLink dst l true) (t := dst1) closed rfl rfl rfl rfl rfl
      have wfNext0 : WellFormed next0 := by
        dsimp only [next0, windows]
        by_cases naming : name.isSome = true
        · rw [ite_eq_left naming]
          exact (setOption_preserves (replaceSession baseWin dst1) (.window id)
            (bytes "automatic-rename") (.number 0)).wf wfBase
        · rw [ite_eq_right naming]
          exact wfBase
      have winSess : windows.sessions = st.sessions := by
        dsimp only [windows]
        split <;> rfl
      have groups0 : Groups.GroupsOK next0 := by
        have rEq : Groups.roster next0 = Groups.roster st := by
          have h := Groups.roster_replace_ids (st := windows) (old := dst) (new := dst1)
            (winSess.symm ▸ wf.sessionIds) (winSess.symm ▸ dm) rfl
          simpa only [Groups.roster, winSess] using h
        exact groups.of_roster_subset fun {x} hx => rEq ▸ hx
      have syncEx0 : Groups.SynchronizedExcept next0 dst.group := by
        have baseSyncEx : Groups.SynchronizedExcept windows dst.group :=
          Groups.synchronizedExcept_of_groupLinks_subset syncEx fun a ha =>
            ⟨a, winSess ▸ ha, rfl, rfl⟩
        exact Groups.synchronizedExcept_replace baseSyncEx rfl rfl
      have dst1Mem : dst1 ∈ next0.sessions :=
        List.mem_map.mpr ⟨dst, winSess.symm ▸ dm, by simp [dst1, Sessions.insertLink]⟩
      have dst1Lookup : sessionById next0 dst1.id = some dst1 :=
        find_member_key wfNext0.sessionIds dst1Mem
      have live0 : Groups.Live next0 := Groups.live_nil wfNext0 groups0
      have live1 : Groups.Live (Groups.syncFrom next0 dst1.id).1 :=
        Groups.syncFrom_live live0 dst1.id
      have sync1 : Groups.Synchronized (Groups.syncFrom next0 dst1.id).1 :=
        Groups.syncFrom_synchronizes live0.1 dst1Lookup (by simp) syncEx0
      change GroupStateWF (printResult g original inv cmd _ (setCurrent _ (has cmd 'd') _)).state
      apply printResult_property origWf
      rw [setCurrent_state]
      change GroupStateWF (if has cmd 'd' then ((Groups.syncFrom next0 dst1.id).1, []) else
        match sessionById (Groups.syncFrom next0 dst1.id).1 dst1.id with
        | some live => Groups.selectSlot (Groups.syncFrom next0 dst1.id).1 live index
        | none => ((Groups.syncFrom next0 dst1.id).1, [])).1
      split
      · exact ⟨live1.1.close, live1.2, sync1⟩
      · cases hLive : sessionById (Groups.syncFrom next0 dst1.id).1 dst1.id with
        | none => exact ⟨live1.1.close, live1.2, sync1⟩
        | some live =>
          have l2 := Groups.selectSlot_preserves_live live1 (List.mem_of_find?_eq_some hLive) index
          have s2 := Groups.selectSlot_synchronized sync1 (List.mem_of_find?_eq_some hLive) index
          exact ⟨l2.1.close, l2.2, s2⟩

def BreakSameGroup (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  ∃ source target w src dst,
    resolveTarget g st inv (flag cmd 's') .pane {} = .found source ∧
    resolveTarget g st inv (flag cmd 't') .window { windowIndex := true } = .found target ∧
    targetWindow st source = some w ∧ w.panes.length = 1 ∧
    source.session >>= sessionById st = some src ∧
    target.session >>= sessionById st = some dst ∧
    Sessions.sameGroup src dst = true

theorem breakPaneGrouped_preserves (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (before : GroupStateWF st)
    (safe : ¬ ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ BreakSameGroup g st inv cmd))
    (dispose : Option Groups.Dispose := none) (contract : Groups.DisposeContract dispose := by trivial) :
    GroupStateWF (breakPaneGrouped dispose g st inv cmd).state := by
  unfold breakPaneGrouped withTarget
  split
  · rename_i source sourceFound
    split
    · rename_i target targetFound
      simp only [Id.run, Pure.pure]
      split
      · exact before
      · split
        next w windowFound =>
          split
          next p paneFound =>
            split
            next src srcFound =>
              split
              next dst dstFound =>
                split
                · exact before
                · split
                  next mid dst' old requested indexResult =>
                    have wm := targetWindow_mem windowFound
                    have pm := paneBound_mem paneFound
                    have dm : dst ∈ st.sessions := by
                      cases sid : target.session with
                      | none => simp [sid] at dstFound
                      | some id => exact List.mem_of_find?_eq_some (by simpa [sid, sessionById] using dstFound)
                    have sm : src ∈ st.sessions := by
                      cases sid : source.session with
                      | none => simp [sid] at srcFound
                      | some id => exact List.mem_of_find?_eq_some (by simpa [sid, sessionById] using srcFound)
                    have indexInfo :
                        WellFormed mid ∧ Groups.GroupsOK mid ∧ Groups.SynchronizedExcept mid dst'.group ∧
                        dst' ∈ mid.sessions ∧ dst'.id = dst.id ∧ dst'.group = dst.group ∧
                        mid.windows = st.windows ∧
                        ((mid = st ∧ Groups.Synchronized mid) ∨
                          ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧
                            ∃ i, requested = some i ∧ linkAt dst' i = none)) := by
                      unfold breakIndexGrouped at indexResult
                      by_cases ab : (has cmd 'a' || has cmd 'b') = true
                      · simp only [ab, ite_true] at indexResult
                        cases hShuf : Groups.shuffleLinks st dst
                            ((target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current)
                            (has cmd 'b') with
                        | none =>
                          rw [hShuf] at indexResult
                          cases indexResult
                        | some pack =>
                          rw [hShuf] at indexResult
                          rcases pack with ⟨sMid, sDst, sIdx, sKey⟩
                          simp only [bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at indexResult
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := indexResult
                          have pres := Groups.shuffleLinks_preserves (Groups.live_nil before.1 before.2.1) dm hShuf
                          have mRes := Groups.shuffleLinks_cwd_env (Groups.live_nil before.1 before.2.1) dm hShuf
                          have sx := Groups.shuffleLinks_synchronizedExcept (Groups.live_nil before.1 before.2.1)
                            (before.2.2.except dst.group) dm hShuf
                          have winEq : sMid.windows = st.windows := by
                            unfold Groups.shuffleLinks at hShuf
                            obtain ⟨⟨rSt, rS, rI, rK⟩, hRaw, hEq⟩ := Option.bind_eq_some_iff.mp hShuf
                            have eqSt : replaceSession rSt _ = sMid :=
                              congrArg Prod.fst (Option.some.inj hEq)
                            rw [← eqSt]
                            exact (Sessions.shuffle_spec before.1 dm hRaw).state ▸ rfl
                          refine ⟨pres.1.1.close, pres.1.2, mRes.2.1.symm ▸ sx, pres.2.1, mRes.1, mRes.2.1,
                            winEq, Or.inr ⟨Bool.or_eq_true_iff.mp ab, sIdx, rfl, pres.2.2.1⟩⟩
                      · have abF : (has cmd 'a' || has cmd 'b') = false := Bool.eq_false_iff.mpr ab
                        simp only [abF, Bool.false_eq_true, ite_false, pure, Option.some.injEq, Prod.mk.injEq] at indexResult
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := indexResult
                        exact ⟨before.1, before.2.1, before.2.2.except dst.group, dm, rfl, rfl, rfl,
                          Or.inl ⟨rfl, before.2.2⟩⟩
                    obtain ⟨wfMid, grpMid, sxMid, dm', idEq, grpEq, winEq, branch⟩ := indexInfo
                    let base := Sessions.baseIndex g mid dst'
                    cases hIdx : requested.orElse (fun () => Sessions.vacancy dst' base true) with
                    | none =>
                      rcases branch with ⟨rfl, syncMid⟩ | ⟨_, i, rfl, _⟩
                      · exact ⟨wfMid, grpMid, syncMid⟩
                      · simp [Option.orElse] at hIdx
                    | some idx =>
                      dsimp only
                      have sameGrpInfo : src.id = dst'.id → src.group = dst'.group := fun eq => by
                        have h := same_of_mem_nodup_map before.1.sessionIds sm dm (eq.trans idEq)
                        rw [h, grpEq]
                      split
                      · rename_i isOne
                        have lenOne : w.panes.length = 1 := beq_iff_eq.mp isOne
                        have noDrift : (Sessions.sameGroup src dst' = true → Groups.Synchronized mid) ∧
                            ((linkAt dst' idx).isSome = true → Groups.Synchronized mid) := by
                          rcases branch with ⟨_, syncMid⟩ | ⟨ab, i, rfl, vacant⟩
                          · exact ⟨fun _ => syncMid, fun _ => syncMid⟩
                          · have idxEq : i = idx := Option.some.inj (by simpa [Option.orElse] using hIdx)
                            subst idx
                            refine ⟨fun sg => False.elim (safe ⟨ab, source, target, w, src, dst,
                              sourceFound, targetFound, windowFound, lenOne, srcFound, dstFound,
                              by simpa [Sessions.sameGroup, idEq, grpEq] using sg⟩), fun occ => by simp [vacant] at occ⟩
                        exact breakExistingGrouped_preserves g inv cmd _ before wfMid grpMid sxMid
                          dm' (winEq.symm ▸ wm) noDrift sameGrpInfo (dispose := dispose) (contract := contract)
                      · rename_i notOne
                        have lenNe : w.panes.length ≠ 1 := fun h => notOne (beq_iff_eq.mpr h)
                        have noDrift : (linkAt dst' idx).isSome = true → Groups.Synchronized mid := by
                          rcases branch with ⟨_, syncMid⟩ | ⟨_, i, rfl, vacant⟩
                          · exact fun _ => syncMid
                          · have idxEq : i = idx := Option.some.inj (by simpa [Option.orElse] using hIdx)
                            subst idx
                            intro occ
                            simp [vacant] at occ
                        exact breakNewGrouped_preserves g inv cmd _ before wfMid grpMid sxMid
                          dm' (winEq.symm ▸ wm) pm lenNe noDrift
                  next => exact before
              next => exact before
            next => exact before
          next => exact before
        next => exact before
    · dsimp only [failedTarget]; split <;> exact before
    · exact before
  · dsimp only [failedTarget]; split <;> exact before
  · exact before

theorem selectSlot_safeGroupedKill {g : Given} {st : State} {s : Session} (idx : Nat)
    (before : WellFormed st) (groups : Groups.GroupsOK st)
    (hs : s ∈ st.sessions) (safe : Groups.SafeGroupedKill g st) :
    Groups.SafeGroupedKill g (Groups.selectSlot st s idx).1 := by
  have opts := Groups.selectSlot_options st s idx
  have ret : Sessions.SessionTreesRetained st.options (Groups.selectSlot st s idx).1.options :=
    opts.symm ▸ Sessions.SessionTreesRetained.refl st.options
  have selId (t : Option (Nat × Nat)) : (Sessions.selectIndex s idx t).id = s.id := by
    unfold Sessions.selectIndex; split <;> rfl
  have selGrp (t : Option (Nat × Nat)) : (Sessions.selectIndex s idx t).group = s.group := by
    unfold Sessions.selectIndex; split <;> rfl
  have selLinks (t : Option (Nat × Nat)) : (Sessions.selectIndex s idx t).links = s.links := by
    unfold Sessions.selectIndex; split <;> rfl
  have linkPres : ∀ a ∈ (Groups.selectSlot st s idx).1.sessions,
      ∃ b ∈ st.sessions, a.id = b.id ∧ a.group = b.group ∧ a.links = b.links := by
    intro a ha
    unfold Groups.selectSlot at ha
    cases hL : linkAt s idx with
    | none => simp [hL] at ha; exact ⟨a, ha, rfl, rfl, rfl⟩
    | some l =>
      simp only [hL] at ha
      by_cases eq : (idx == s.current) = true
      · simp [eq] at ha; exact ⟨a, ha, rfl, rfl, rfl⟩
      · simp only [eq, Bool.false_eq_true, ite_false] at ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        unfold Sessions.select at hx
        simp only [eq, Bool.false_eq_true, ite_false] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        dsimp only
        by_cases hyid : (y.id == s.id) = true
        · have hyid' : (y.id == (Sessions.selectIndex s idx (some (st.nextWindow, st.clock + 1))).id) = true := by
            rw [selId]; exact hyid
          rw [ite_eq_left hyid']
          exact ⟨s, hs, selId _, selGrp _, selLinks _⟩
        · have hyid' : (y.id == (Sessions.selectIndex s idx (some (st.nextWindow, st.clock + 1))).id) = false := by
            rw [selId]; exact Bool.eq_false_iff.mpr hyid
          rw [ite_eq_right (by simp [hyid'])]
          exact ⟨y, hy, rfl, rfl, rfl⟩
  rcases safe with off | ⟨dist, sameBase⟩ | guarded
  · exact Or.inl (off.retained ret)
  · refine Or.inr (Or.inl ⟨fun a ha => ?_, Groups.SameGroupBaseIndex.of_retained sameBase ret
      (Groups.selectSlot_preserves_live (Groups.live_nil before groups) hs idx).1.options
      (fun x hx => let ⟨b, hb, hid, hgrp, _⟩ := linkPres x hx; ⟨b, hb, hid.symm, hgrp.symm⟩)⟩)
    obtain ⟨b, hb, _, _, bl⟩ := linkPres a ha
    rw [bl]
    exact dist b hb
  · exact Or.inr (Or.inr guarded)

theorem clearPaneMark_safeGroupedKill {g : Given} {st : State} (pid : Nat)
    (safe : Groups.SafeGroupedKill g st) :
    Groups.SafeGroupedKill g (clearPaneMark st pid) := by
  unfold clearPaneMark
  exact safe

theorem transferPane_nonempty_groups (g : Given) {st : State} (cmd : Command)
    (t : Find.FindState) {src dst : Window} (source : Pane) (target : Nat) (after : Layout)
    (groups : Groups.GroupsOK st) (sync : Groups.Synchronized st)
    (nonempty : src.id = dst.id ∨ src.panes.length ≠ 1) :
    Groups.GroupsOK (transferPane g st cmd t src dst source target after).state ∧
      Groups.Synchronized (transferPane g st cmd t src dst source target after).state := by
  unfold transferPane
  simp only [Id.run, Pure.pure]
  have stepSel (mid : State) (gm : Groups.GroupsOK mid) (sm : Groups.Synchronized mid)
      (s : Session) (hs : s ∈ mid.sessions) (idx : Nat) :
      Groups.GroupsOK (replaceSession mid (selectSessionLink s idx)) ∧
        Groups.Synchronized (replaceSession mid (selectSessionLink s idx)) := by
    have toOld (a : Session) (ha : a ∈ (replaceSession mid (selectSessionLink s idx)).sessions) :
        ∃ b ∈ mid.sessions, a.id = b.id ∧ a.group = b.group ∧ a.groupPosition = b.groupPosition ∧ a.links = b.links := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      by_cases eq : (x.id == (selectSessionLink s idx).id) = true
      · simp only [eq, ite_true]
        exact ⟨s, hs, by unfold selectSessionLink; split <;> rfl,
          by unfold selectSessionLink; split <;> rfl,
          by unfold selectSessionLink; split <;> rfl,
          by unfold selectSessionLink; split <;> rfl⟩
      · simp only [eq, Bool.false_eq_true, ite_false]
        exact ⟨x, hx, rfl, rfl, rfl, rfl⟩
    refine ⟨fun a ha b hb ne gSome same => ?_, fun a ha b hb gSome same => ?_⟩
    · obtain ⟨a', ha', ida, ga, pa, _⟩ := toOld a ha
      obtain ⟨b', hb', idb, gb, pb, _⟩ := toOld b hb
      rw [pa, pb]
      exact gm a' ha' b' hb' (fun e => ne (ida.trans (e.trans idb.symm))) (ga ▸ gSome) (ga.symm.trans (same.trans gb))
    · obtain ⟨a', ha', _, ga, _, la⟩ := toOld a ha
      obtain ⟨b', hb', _, gb, _, lb⟩ := toOld b hb
      rw [la, lb]
      exact sm a' ha' b' hb' (ga ▸ gSome) (ga.symm.trans (same.trans gb))
  generalize hLayOpt : (if (src.id == dst.id) = true then
      match { after with paneOrder := some (Layout.insertPane target source.id (has cmd 'b')
          (dst.layout.paneIds.filter (· != source.id))) }.exec (.kill source.id) with
      | .done closed =>
        some { closed with
          root := closed.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i)
          paneOrder := some (Layout.insertPane target source.id (has cmd 'b')
            (dst.layout.paneIds.filter (· != source.id))) }
      | _ => none
    else
      some { after with
        paneOrder := some (Layout.insertPane target source.id (has cmd 'b')
          (dst.layout.paneIds.filter (· != source.id)))
        root := after.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i) }) = layOpt
  cases layOpt with
  | none => exact ⟨groups, sync⟩
  | some layout =>
    dsimp only
    let afterLayout := { layout with next := dst.layout.next }
    let updated := transferLayoutPane dst (manualRefit g st dst afterLayout) source target (has cmd 'b')
    generalize hrem : (if src.id == dst.id || src.panes.length == 1 then none else removeTiledPane src source.id) = rest
    by_cases hFail : (!(src.id == dst.id) && rest.isNone && src.panes.length != 1) = true
    · rw [ite_eq_left hFail]
      exact ⟨groups, sync⟩
    · rw [ite_eq_right hFail]
      have finishPair (remOpt : Option Window) (hNone : remOpt = none → src.id = dst.id) :
          let pair := if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id
          let base := replaceWindow (if src.id == dst.id then pair.1 else clearPaneMark pair.1 source.id) pair.2
          let core := if src.id == dst.id then base else
            match remOpt with
            | none => destroyWindow g base { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
            | some w => replaceWindow base w
          let fin := { core with options := Options.reparentPane core.options source.id dst.id }
          Groups.GroupsOK fin ∧ Groups.Synchronized fin := by
        generalize pairEq : (if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id) = pair
        rcases pair with ⟨mid0, changed⟩
        dsimp only
        have pSess : mid0.sessions = st.sessions := by
          have h1 : (if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id).1.sessions = st.sessions := by
            split
            · rfl
            · exact activate_sessions _ _ _
          simpa only [pairEq] using h1
        let base := replaceWindow (if src.id == dst.id then mid0 else clearPaneMark mid0 source.id) changed
        have bSess : base.sessions = st.sessions := by
          dsimp only [base, replaceWindow]
          split <;> exact pSess
        have movedSess : (if src.id == dst.id then base else
            match remOpt with
            | none => destroyWindow g base { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
            | some w => replaceWindow base w).sessions = st.sessions := by
          by_cases hSame : (src.id == dst.id) = true
          · simp only [hSame, ite_true]; exact bSess
          · simp only [hSame, Bool.false_eq_true, ite_false]
            cases remOpt with
            | none => exact False.elim (hSame (beq_iff_eq.mpr (hNone rfl)))
            | some w => exact bSess
        exact ⟨Groups.groupsOK_of_sessions movedSess groups, Groups.synchronized_of_sessions movedSess sync⟩
      cases rest with
      | none =>
        have sameId : src.id = dst.id := by
          rcases nonempty with same | neOne
          · exact same
          · by_cases hSame : src.id = dst.id
            · exact hSame
            · have hSameF : (src.id == dst.id) = false := beq_eq_false_iff_ne.mpr hSame
              have hNe : (src.panes.length != 1) = true := bne_iff_ne.mpr neOne
              exact False.elim (hFail (by simp [hSameF, hNe]))
        have finishedGood := finishPair none (fun _ => sameId)
        simp only [Option.map_none]
        split
        · split
          next s hs =>
            split
            · refine stepSel _ finishedGood.1 finishedGood.2 s ?_ _
              cases ts : t.session with
              | none => simp [ts] at hs
              | some sid => exact List.mem_of_find?_eq_some (by simpa [ts, sessionById] using hs)
            · exact finishedGood
          next => exact finishedGood
        · exact finishedGood
      | some old =>
        by_cases hsb : (scrollbarExtraOption g st old).isNone = true
        · simp only [hsb, ite_true, outside]
          exact ⟨groups, sync⟩
        · have finishedGood := finishPair (some { old with layout := manualRefit g st old old.layout }) (by simp)
          simp only [hsb, Bool.false_eq_true, ite_false, Option.map_some]
          split
          · split
            next s hs =>
              split
              · refine stepSel _ finishedGood.1 finishedGood.2 s ?_ _
                cases ts : t.session with
                | none => simp [ts] at hs
                | some sid => exact List.mem_of_find?_eq_some (by simpa [ts, sessionById] using hs)
              · exact finishedGood
            next => exact finishedGood
          · exact finishedGood

theorem replaceWindow_addPane_wellFormed {st : State} {dst new : Window} {p : Pane}
    {saved : Options.PaneTree}
    (wf : WellFormed st) (dm : dst ∈ st.windows)
    (key : new.id = dst.id) (valid : new.Valid)
    (added : (new.panes.map Pane.id).Perm (p.id :: dst.panes.map Pane.id))
    (fresh : p.id ∉ paneRegistry st) (pBound : p.id < st.nextPane)
    (savedId : saved.id = p.id) :
    let out := replaceWindow st new
    WellFormed { out with options := { out.options with panes := { saved with window := dst.id } :: out.options.panes } } := by
  let out := replaceWindow st new
  let res : State := { out with options := { out.options with panes := { saved with window := dst.id } :: out.options.panes } }
  have winIds : out.windows.map Window.id = st.windows.map Window.id :=
    map_replace_key Window.id Window.id new st.windows (fun _ _ h => h)
  have newMem : new ∈ out.windows := List.mem_map.mpr ⟨dst, dm, by simp [key]⟩
  have ownersPerm : (paneOwners out.windows).Perm ((p.id, dst.id) :: paneOwners st.windows) := by
    have mapReplace (ws : List Window) (nd : (ws.map Window.id).Nodup) (hm : dst ∈ ws) :
        ((ws.map fun w => if w.id == new.id then new else w).flatMap fun u => u.panes.map fun pane => (pane.id, u.id)).Perm
          ((p.id, dst.id) :: (ws.flatMap fun u => u.panes.map fun pane => (pane.id, u.id))) := by
      induction ws with
      | nil => cases hm
      | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at nd
        rcases List.mem_cons.mp hm with rfl | htl
        · have unchanged : tl.map (fun w => if w.id == new.id then new else w) = tl := by
            have go (xs : List Window) (absent : dst.id ∉ xs.map Window.id) :
                xs.map (fun w => if w.id == new.id then new else w) = xs := by
              induction xs with
              | nil => rfl
              | cons u us ihu =>
                simp only [List.map_cons, List.mem_cons, not_or] at absent
                have ne : (u.id == new.id) = false := beq_eq_false_iff_ne.mpr fun eq =>
                  absent.1 (eq.trans key).symm
                simp only [List.map_cons, ne, Bool.false_eq_true, ite_false, ihu absent.2]
            exact go tl nd.1
          simp only [List.map_cons, unchanged, List.flatMap_cons]
          have hit : (dst.id == new.id) = true := beq_iff_eq.mpr key.symm
          rw [ite_eq_left hit]
          have pNew : (new.panes.map fun pane => (pane.id, new.id)).Perm
              ((p.id, dst.id) :: dst.panes.map fun pane => (pane.id, dst.id)) := by
            have m := added.map (fun id => (id, dst.id))
            simpa only [key, List.map_map, Function.comp_def, List.map_cons] using m
          exact (pNew.append_right _).trans (by simp only [List.cons_append]; exact .refl _)
        · have ne : (hd.id == new.id) = false := beq_eq_false_iff_ne.mpr fun eq =>
            nd.1 (List.mem_map.mpr ⟨dst, htl, (eq.trans key).symm⟩)
          simp only [List.map_cons, ne, Bool.false_eq_true, ite_false, List.flatMap_cons]
          exact ((ih nd.2 htl).append_left _).trans List.perm_middle
    exact mapReplace st.windows wf.windowIds dm
  have paneIdsPerm : (paneOwners out.windows).map Prod.fst |>.Perm (p.id :: paneRegistry st) :=
    ownersPerm.map Prod.fst
  have paneNodup : ((paneOwners out.windows).map Prod.fst).Nodup :=
    paneIdsPerm.symm.nodup (List.nodup_cons.mpr ⟨fresh, wf.paneIds⟩)
  have winOrd : out.windows.Pairwise (fun a b => a.id < b.id) := by
    have := List.pairwise_map.mpr wf.windowOrder
    rw [← winIds] at this
    exact List.pairwise_map.mp this
  refine ⟨⟨wf.sessionIds, winIds.symm ▸ wf.windowIds, paneNodup, wf.sessionOrder, winOrd,
      wf.sessionBound, ?_, ?_, wf.sessionsValid, ?_⟩,
    ⟨?_, ?_, wf.clientSessions, ?_⟩,
    ⟨wf.optionsMatch.sessions, winIds.symm ▸ wf.optionsMatch.windows, ?_⟩⟩
  · intro w hw
    have idIn : w.id ∈ st.windows.map Window.id := winIds ▸ List.mem_map_of_mem hw
    obtain ⟨old, ho, eq⟩ := List.mem_map.mp idIn
    exact eq ▸ wf.windowBound old ho
  · intro pid hpid
    rcases List.mem_cons.mp (paneIdsPerm.mem_iff.mp hpid) with rfl | old
    · exact pBound
    · exact wf.paneBound pid old
  · intro w hw
    rcases mem_replace (key := Window.id) hw with rfl | old
    · exact valid
    · exact wf.windowsValid w old
  · intro s hs l hl
    obtain ⟨w, hw, wid⟩ := wf.linkWindows s hs l hl
    have idIn : w.id ∈ out.windows.map Window.id := winIds.symm ▸ List.mem_map_of_mem hw
    obtain ⟨u, hu, uid⟩ := List.mem_map.mp idIn
    exact ⟨u, hu, uid.trans wid⟩
  · intro w hw
    have idIn : w.id ∈ st.windows.map Window.id := winIds ▸ List.mem_map_of_mem hw
    obtain ⟨old, ho, eq⟩ := List.mem_map.mp idIn
    obtain ⟨s, hs, l, hl, linkEq⟩ := wf.windowLinks old ho
    exact ⟨s, hs, l, hl, linkEq.trans eq⟩
  · intro m hm
    obtain ⟨s, hs, l, hl, old, ho, sid, idx, wid, hpm⟩ := wf.markedPane m hm
    by_cases eq : old.id = new.id
    · have same := same_of_mem_nodup_map wf.windowIds ho dm (eq.trans key)
      subst old
      refine ⟨s, hs, l, hl, new, newMem, sid, idx, key.trans wid, ?_⟩
      exact added.mem_iff.mpr (List.mem_cons_of_mem _ hpm)
    · have kept : old ∈ out.windows := List.mem_map.mpr ⟨old, ho, by simp [eq]⟩
      exact ⟨s, hs, l, hl, old, kept, sid, idx, wid, hpm⟩
  · change ((( { saved with window := dst.id } :: st.options.panes).map fun r => (r.id, r.window))).Perm (paneOwners out.windows)
    simp only [List.map_cons, savedId]
    exact (wf.optionsMatch.panes.cons (p.id, dst.id)).trans ownersPerm.symm

theorem transferPaneGrouped_preserves (g : Given) {st : State} (cmd : Command)
    (t : Find.FindState) {src dst : Window} {source : Pane} {target : Nat}
    {size : Option Size} {after : Layout} {extra : Nat}
    (before : GroupStateWF st) (safe : Groups.SafeGroupedKill g st)
    (sm : src ∈ st.windows) (dm : dst ∈ st.windows) (pm : source ∈ src.panes)
    (done : ({ dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds } : Layout).exec
      (splitCommand cmd target size) extra = .done after)
    (dispose : Option Groups.Dispose := none) (contract : Groups.DisposeContract dispose := by trivial) :
    GroupStateWF (transferPaneGrouped g st cmd t src dst source target after dispose).state := by
  unfold transferPaneGrouped
  simp only [Id.run, Pure.pure]
  by_cases plain : (src.id == dst.id || src.panes.length != 1) = true
  · simp only [plain, ite_true]
    have hNonempty : src.id = dst.id ∨ src.panes.length ≠ 1 := by simpa using plain
    have wfOut : WellFormed (transferPane g st cmd t src dst source target after).state := by
      rcases hNonempty with same | neOne
      · have eq := same_of_mem_nodup_map before.1.windowIds sm dm same
        subst dst
        exact transferWithin_wellFormed g cmd t before.1 sm pm done
      · by_cases hEq : src.id = dst.id
        · have eq := same_of_mem_nodup_map before.1.windowIds sm dm hEq
          subst dst
          exact transferWithin_wellFormed g cmd t before.1 sm pm done
        · exact transferAcross_wellFormed g cmd t before.1 sm dm pm hEq done
    have grpOut := transferPane_nonempty_groups g cmd t source target after before.2.1 before.2.2 hNonempty
    exact ⟨wfOut, grpOut.1, grpOut.2⟩
  · simp only [plain, Bool.false_eq_true, ite_false]
    have different : src.id ≠ dst.id := by
      intro h; exact plain (by simp [h])
    let base := clearPaneMark st source.id
    have wfBase : WellFormed base :=
      (clearPaneMark_preserves st source.id).wf before.1
    have baseSafe : Groups.SafeGroupedKill g base := clearPaneMark_safeGroupedKill source.id safe
    have selProp :
        let triple := if has cmd 'd' then (base, [], none) else
          match t.session >>= sessionById base with
          | none => (base, [], none)
          | some s =>
            match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
                (fun () => s.links.find? (·.window == dst.id)) with
            | none => (base, [], none)
            | some l =>
              let (next, evs) := Groups.selectSlot base s l.index
              (next, evs, some s.id)
        GroupStateWF triple.1 ∧ Groups.SafeGroupedKill g triple.1 ∧ WindowsSub st triple.1 := by
      dsimp only
      split
      · exact ⟨⟨wfBase, before.2.1, before.2.2⟩, baseSafe, .refl st⟩
      · cases hS : t.session >>= sessionById base with
        | none => exact ⟨⟨wfBase, before.2.1, before.2.2⟩, baseSafe, .refl st⟩
        | some s =>
          dsimp only
          have sMem : s ∈ base.sessions := by
            cases ts : t.session with
            | none => simp [ts] at hS
            | some sid => exact List.mem_of_find?_eq_some (by simpa [ts, sessionById] using hS)
          cases ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => exact ⟨⟨wfBase, before.2.1, before.2.2⟩, baseSafe, .refl st⟩
          | some l =>
            have live := Groups.selectSlot_preserves_live (Groups.live_nil wfBase before.2.1) sMem l.index
            have sync := Groups.selectSlot_synchronized (st := base) before.2.2 sMem l.index
            have sf := selectSlot_safeGroupedKill l.index wfBase before.2.1 sMem baseSafe
            exact ⟨⟨live.1.close, live.2, sync⟩, sf, selectSlot_windowsSub base s l.index⟩
    cases hSel : (if has cmd 'd' then (base, [], none) else
        match t.session >>= sessionById base with
        | none => (base, [], none)
        | some s =>
          match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => (base, [], none)
          | some l =>
            let (next, evs) := Groups.selectSlot base s l.index
            (next, evs, some s.id)) with
    | mk selected rest =>
      rcases rest with ⟨selectEvs, targetSid⟩
      rw [hSel] at selProp
      dsimp only at selProp ⊢
      have killedSpec := Groups.killWindowId_safe g selected src.id true
        (Groups.live_nil selProp.1.1 selProp.1.2.1) selProp.1.2.2 selProp.2.1 (dispose := dispose) (contract := contract)
      cases hKill : Groups.killWindowId g selected src.id true dispose with
      | error failed =>
        rw [hKill] at killedSpec
        exact atomicOutside_groupStateWF before killedSpec
      | ok res =>
        rw [hKill] at killedSpec
        rcases res with ⟨killed, killEvs⟩
        dsimp only at killedSpec ⊢
        have wfKilled : WellFormed killed := killedSpec.1.1.close
        have winSub := selProp.2.2.trans (killWindowId_windowsSub g selected src.id true (dispose := dispose) (contract := contract) hKill)
        cases hSrcAlive : windowById killed src.id with
        | some _ => simp [silentError, before]
        | none =>
          simp only [Option.isSome, Bool.false_eq_true, ite_false]
          cases hDstLive : windowById killed dst.id with
          | none => exact before
          | some liveDst =>
            dsimp only
            cases hSaved : st.options.panes.find? (·.id == source.id) with
            | none => exact before
            | some saved =>
              dsimp only
              have liveDstMem : liveDst ∈ killed.windows := List.mem_of_find?_eq_some hDstLive
              have liveDstId : liveDst.id = dst.id := by
                simpa [windowById] using List.find?_some hDstLive
              have dstEq : liveDst = dst :=
                same_of_mem_nodup_map before.1.windowIds (winSub.1 liveDst liveDstMem) dm liveDstId
              subst liveDst
              have savedId : saved.id = source.id := by
                simpa using List.find?_some hSaved
              have pFresh : source.id ∉ paneRegistry killed := by
                intro mem
                obtain ⟨pair, hpair, hpEq⟩ := List.mem_map.mp mem
                obtain ⟨u, hu, huP⟩ := List.mem_flatMap.mp hpair
                obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp huP
                have qId : q.id = source.id := (congrArg Prod.fst hqEq).trans hpEq
                have uInSt : u ∈ st.windows := winSub.1 u hu
                have uEq : u = src := paneWindow_unique before.1 uInSt sm
                  (List.mem_map.mpr ⟨q, hq, qId⟩) (List.mem_map_of_mem pm)
                subst u
                have absent := List.find?_eq_none.mp hSrcAlive src hu
                simp at absent
              have pBound : source.id < killed.nextPane :=
                winSub.2.symm ▸ before.1.paneBound source.id
                  (List.mem_map_of_mem (f := Prod.fst) (owner_of_pane sm (List.mem_map_of_mem pm)))
              let order := Layout.insertPane target source.id (has cmd 'b') (dst.layout.paneIds.filter (· != source.id))
              let layout : Layout :=
                { after with
                  paneOrder := some order
                  root := after.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i)
                  next := dst.layout.next }
              let updated := transferLayoutPane dst (manualRefit g killed dst layout) source target (has cmd 'b')
              have notHere : source.id ∉ dst.panes.map Pane.id := fun hit =>
                different (congrArg Window.id (paneWindow_unique before.1 sm dm (List.mem_map_of_mem pm) hit))
              have orderPerm : order.Perm (source.id :: (dst.panes.map Pane.id).filter (· != source.id)) := by
                rw [(before.1.windowsValid dst dm).paneOrder]
                exact insertPane_ids _ _ _ _
              have cells : order.Perm (manualRefit g killed dst layout).root.paneIds := by
                rw [manualRefit_ids]
                exact orderPerm.trans (moveDestination_cells before.1 dm done
                  (cut := after) (pane := source.id) (by simp [notHere])).symm
              have baseValid : updated.Valid := moveDestination_valid (before.1.windowsValid dst dm)
                (by simpa [layout, manualRefit_paneOrder, Layout.paneIds] using orderPerm)
                (by simpa [layout, manualRefit_paneOrder, Layout.paneIds] using cells)
              have listed : (updated.panes.map Pane.id).Perm (source.id :: dst.panes.map Pane.id) := by
                rw [baseValid.paneOrder]
                have lo : updated.layout.paneIds = order := by
                  change updated.panes.map Pane.id = order
                  simp only [updated, transferLayoutPane_ids, (before.1.windowsValid dst dm).paneOrder, order]
                rw [lo]
                simpa [filter_keep_other notHere] using orderPerm
              have included := listed.mem_iff.mpr (List.mem_cons_self ..)
              generalize hPair : (if transferKeepsFocus cmd dst source.id then (killed, updated) else activate killed updated source.id) = pair
              rcases pair with ⟨mid, new⟩
              have validNew : new.Valid := by
                rw [← show (mid, new).2 = new from rfl, ← hPair]
                split
                · exact baseValid
                · exact activate_valid baseValid included
              have newId : new.id = dst.id := by
                rw [← show (mid, new).2 = new from rfl, ← hPair]
                split
                · rfl
                · exact activate_id _ _ _
              have newOrder : new.panes.map Pane.id = updated.panes.map Pane.id := by
                rw [← show (mid, new).2 = new from rfl, ← hPair]
                split
                · rfl
                · exact activate_ids _ _ _
              have wfMid : WellFormed mid := by
                rw [← show (mid, new).1 = mid from rfl, ← hPair]
                split
                · exact wfKilled
                · exact activate_wf _ _ wfKilled
              have midWin : mid.windows = killed.windows := by
                rw [← show (mid, new).1 = mid from rfl, ← hPair]
                split
                · rfl
                · exact activate_windows _ _ _
              have midNext : mid.nextPane = killed.nextPane := by
                rw [← show (mid, new).1 = mid from rfl, ← hPair]
                split
                · rfl
                · unfold activate
                  split <;> rfl
              have midSess : mid.sessions = killed.sessions := by
                rw [← show (mid, new).1 = mid from rfl, ← hPair]
                split
                · rfl
                · exact activate_sessions _ _ _
              have wfOut := replaceWindow_addPane_wellFormed wfMid (midWin.symm ▸ liveDstMem)
                newId validNew (newOrder.symm ▸ listed)
                (by simpa [paneRegistry, midWin] using pFresh) (midNext.symm ▸ pBound) savedId
              exact groupStateWF_of_sessions wfOut killedSpec.1.2 killedSpec.2.1 midSess

theorem joinOrMoveGrouped_preserves (move : Bool) (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (before : GroupStateWF st) (safe : Groups.SafeGroupedKill g st)
    (dispose : Option Groups.Dispose := none) (contract : Groups.DisposeContract dispose := by trivial) :
    GroupStateWF (joinOrMoveGrouped move dispose g st inv cmd).state := by
  apply withTarget_prop (P := GroupStateWF) before
  intro s
  apply withWindow_prop (P := GroupStateWF) before
  intro t dst hwDst
  simp only [Id.run, Pure.pure]
  repeat' first | exact before | split
  rename_i src hSrc _ source hSource _ _ _ _ _ _ _ _ _ _ _ after hExec
  exact transferPaneGrouped_preserves g cmd t before safe
    (targetWindow_mem hSrc) (targetWindow_mem hwDst) (paneBound_mem hSource) hExec (dispose := dispose) (contract := contract)

def GroupedExceptionalRaw (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  Exceptional_raw g st inv cmd ∨
  (st.sessions.any (·.group.isSome) = true ∧
    (((textOf (entryName cmd) = "kill-pane" ∨ textOf (entryName cmd) = "join-pane" ∨
        textOf (entryName cmd) = "move-pane") ∧ ¬ Groups.SafeGroupedKill g st) ∨
     (textOf (entryName cmd) = "break-pane" ∧ (has cmd 'a' = true ∨ has cmd 'b' = true) ∧
       BreakSameGroup g st inv cmd)))

def GroupedExceptional (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  let (given, args) := paneRunArgs g st inv cmd
  GroupedExceptionalRaw given st inv args

theorem groupedExecutor_preserves {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {exec : Executor} (before : GroupStateWF st) (counts : PaneCountsFit st)
    (chosen : groupedExecutor st (textOf (entryName cmd)) = some exec)
    (ordinary : ¬ GroupedExceptionalRaw g st inv cmd) :
    GroupStateWF (exec g st inv cmd).state := by
  unfold groupedExecutor at chosen
  by_cases hasGrp : st.sessions.any (·.group.isSome) = true
  · simp only [hasGrp, Bool.not_true, Bool.false_eq_true, ite_false] at chosen
    have notExc : ¬ Exceptional_raw g st inv cmd := fun e => ordinary (Or.inl e)
    by_cases hKill : textOf (entryName cmd) = "kill-pane"
    · rw [hKill] at chosen
      cases chosen
      have safe : Groups.SafeGroupedKill g st := Classical.byContradiction fun bad =>
        ordinary (Or.inr ⟨hasGrp, Or.inl ⟨Or.inl hKill, bad⟩⟩)
      exact killPaneGrouped_preserves g inv cmd before safe
    · by_cases hBreak : textOf (entryName cmd) = "break-pane"
      · rw [hBreak] at chosen
        cases chosen
        have safe : ¬ ((has cmd 'a' = true ∨ has cmd 'b' = true) ∧ BreakSameGroup g st inv cmd) :=
          fun bad => ordinary (Or.inr ⟨hasGrp, Or.inr ⟨hBreak, bad.1, bad.2⟩⟩)
        exact breakPaneGrouped_preserves g inv cmd before safe
      · by_cases hJoin : textOf (entryName cmd) = "join-pane"
        · rw [hJoin] at chosen
          cases chosen
          have safe : Groups.SafeGroupedKill g st := Classical.byContradiction fun bad =>
            ordinary (Or.inr ⟨hasGrp, Or.inl ⟨Or.inr (Or.inl hJoin), bad⟩⟩)
          exact joinOrMoveGrouped_preserves false g inv cmd before safe
        · by_cases hMove : textOf (entryName cmd) = "move-pane"
          · rw [hMove] at chosen
            cases chosen
            have safe : Groups.SafeGroupedKill g st := Classical.byContradiction fun bad =>
              ordinary (Or.inr ⟨hasGrp, Or.inl ⟨Or.inr (Or.inr hMove), bad⟩⟩)
            exact joinOrMoveGrouped_preserves true g inv cmd before safe
          · have fallback : executor (textOf (entryName cmd)) = some exec := by
              split at chosen
              · exact (hKill ‹_›).elim
              · exact (hBreak ‹_›).elim
              · exact (hJoin ‹_›).elim
              · exact (hMove ‹_›).elim
              · exact chosen
            have noOver := paneCountsFit_no_tiledOverflow (g := g) (inv := inv) (cmd := cmd) before.1 counts
            rcases executorName_cases fallback with kept | splitW | killP | arrange | breakP | swapP | joinP | moveP
            · have wfAfter : WellFormed (exec g st inv cmd).state := by
                unfold KeepsPanesCommand MetadataCommand at kept
                rcases kept with (h | h | h | h | h | h | h | h) | h | h | h
                all_goals
                  simp only [h, executor] at fallback
                  cases fallback
                · exact (selectPane_preserves g inv cmd before.1).wf before.1
                · exact (lastPane_preserves g inv cmd before.1).wf before.1
                · rw [listPanes_state]; exact before.1
                · rw [displayMessage_state]; exact before.1
                · exact before.1
                · exact before.1
                · exact before.1
                · exact (resizePane_preserves g inv cmd before.1).wf before.1
                · exact (resizeWindow_preserves g inv cmd before.1).wf before.1
                · exact (rotateWindow_preserves g inv cmd before.1).wf before.1
              have sessEq : (exec g st inv cmd).state.sessions = st.sessions := by
                unfold KeepsPanesCommand MetadataCommand at kept
                rcases kept with (h | h | h | h | h | h | h | h) | h | h | h
                all_goals
                  simp only [h, executor] at fallback
                  cases fallback
                · exact selectPane_sessions g inv cmd
                · exact lastPane_sessions g inv cmd
                · exact listPanes_sessions g inv cmd
                · exact displayMessage_sessions g inv cmd
                · rfl
                · rfl
                · rfl
                · exact resizePane_sessions g inv cmd
                · exact resizeWindow_sessions g inv cmd
                · exact rotateWindow_sessions g inv cmd
              exact groupStateWF_of_sessions wfAfter before.2.1 before.2.2 sessEq
            · simp only [splitW, executor] at fallback
              injection fallback with fallback
              subst exec
              exact groupStateWF_of_sessions (splitWindow_effect g inv cmd before.1).valid
                before.2.1 before.2.2 (splitWindow_sessions g inv cmd)
            · exact (hKill killP).elim
            · unfold LayoutCommand at arrange
              rcases arrange with h | h | h
              all_goals
                simp only [h, executor] at fallback
                injection fallback with fallback
                subst exec
              · exact groupStateWF_of_sessions
                  ((layoutSelection_wellFormed .select g inv cmd before.1).mpr fun over =>
                    noOver (Or.inl ⟨h, over⟩))
                  before.2.1 before.2.2 (arrangeLayout_sessions .select g inv cmd)
              · exact groupStateWF_of_sessions
                  ((layoutSelection_wellFormed .next g inv cmd before.1).mpr fun over =>
                    noOver (Or.inr (Or.inl ⟨h, over⟩)))
                  before.2.1 before.2.2 (arrangeLayout_sessions .next g inv cmd)
              · exact groupStateWF_of_sessions
                  ((layoutSelection_wellFormed .previous g inv cmd before.1).mpr fun over =>
                    noOver (Or.inr (Or.inr ⟨h, over⟩)))
                  before.2.1 before.2.2 (arrangeLayout_sessions .previous g inv cmd)
            · exact (hBreak breakP).elim
            · simp only [swapP, executor] at fallback
              injection fallback with fallback
              subst exec
              exact groupStateWF_of_sessions (swapPane_wellFormed before.1)
                before.2.1 before.2.2 (swapPane_sessions g inv cmd)
            · exact (hJoin joinP).elim
            · exact (hMove moveP).elim
  · have noGrp : st.sessions.any (·.group.isSome) = false := Bool.eq_false_iff.mpr hasGrp
    simp only [noGrp, Bool.not_false, ite_true] at chosen
    have un : Ungrouped st := by
      intro s hs
      cases hsg : s.group with
      | none => rfl
      | some gn => exact (hasGrp (List.any_eq_true.mpr ⟨s, hs, by simp [hsg]⟩)).elim
    have unAfter := executor_ungrouped chosen g inv cmd un
    have noOver := paneCountsFit_no_tiledOverflow (g := g) (inv := inv) (cmd := cmd) before.1 counts
    have wfRaw : WellFormed (exec g st inv cmd).state := by
      rcases executorName_cases chosen with kept | splitW | killP | arrange | breakP | swapP | joinP | moveP
      · unfold KeepsPanesCommand MetadataCommand at kept
        rcases kept with (h | h | h | h | h | h | h | h) | h | h | h
        all_goals
          simp only [h, executor] at chosen
          cases chosen
        · exact (selectPane_preserves g inv cmd before.1).wf before.1
        · exact (lastPane_preserves g inv cmd before.1).wf before.1
        · rw [listPanes_state]; exact before.1
        · rw [displayMessage_state]; exact before.1
        · exact before.1
        · exact before.1
        · exact before.1
        · exact (resizePane_preserves g inv cmd before.1).wf before.1
        · exact (resizeWindow_preserves g inv cmd before.1).wf before.1
        · exact (rotateWindow_preserves g inv cmd before.1).wf before.1
      · simp only [splitW, executor] at chosen
        injection chosen with chosen
        subst exec
        exact (splitWindow_effect g inv cmd before.1).valid
      · simp only [killP, executor] at chosen
        injection chosen with chosen
        subst exec
        exact killPane_wellFormed before.1
      · unfold LayoutCommand at arrange
        rcases arrange with h | h | h
        all_goals
          simp only [h, executor] at chosen
          injection chosen with chosen
          subst exec
        · exact (layoutSelection_wellFormed .select g inv cmd before.1).mpr fun over =>
            noOver (Or.inl ⟨h, over⟩)
        · exact (layoutSelection_wellFormed .next g inv cmd before.1).mpr fun over =>
            noOver (Or.inr (Or.inl ⟨h, over⟩))
        · exact (layoutSelection_wellFormed .previous g inv cmd before.1).mpr fun over =>
            noOver (Or.inr (Or.inr ⟨h, over⟩))
      · simp only [breakP, executor] at chosen
        injection chosen with chosen
        subst exec
        exact breakPane_wellFormed g inv cmd before.1 un
      · simp only [swapP, executor] at chosen
        injection chosen with chosen
        subst exec
        exact swapPane_wellFormed before.1
      · simp only [joinP, executor] at chosen
        injection chosen with chosen
        subst exec
        exact joinOrMove_wellFormed false g inv cmd before.1
      · simp only [moveP, executor] at chosen
        injection chosen with chosen
        subst exec
        exact joinOrMove_wellFormed true g inv cmd before.1
    exact groupStateWF_of_ungrouped wfRaw unAfter

theorem withoutFlags_entryName (cmd : Command) (keys : List UInt8) :
    entryName (withoutFlags cmd keys) = entryName cmd := by
  cases cmd
  rfl

theorem paneRunArgs_entryName (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    entryName (paneRunArgs g st inv cmd).2 = entryName cmd := by
  unfold paneRunArgs
  split
  · rfl
  · split
    · rfl
    · unfold zoomArguments
      split
      · exact withoutFlags_entryName cmd _
      · rfl

theorem runWithGroupsUnchecked_preserves {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} (before : GroupStateWF st) (counts : PaneCountsFit st)
    (ran : runWithGroupsUnchecked g st inv cmd = some step)
    (ordinary : ¬ GroupedExceptional g st inv cmd) :
    GroupStateWF step.state := by
  unfold runWithGroupsUnchecked at ran
  obtain ⟨exec, chosen, rfl⟩ := Option.map_eq_some_iff.mp ran
  unfold paneTransition
  split
  · exact finish_property before (runZoomToggle_groupStateWF before)
  · have nameEq := paneRunArgs_entryName g st inv cmd
    have execGood := groupedExecutor_preserves (g := (paneRunArgs g st inv cmd).1)
      (cmd := (paneRunArgs g st inv cmd).2) before counts (by rwa [nameEq]) ordinary
    exact completePaneStep_groupStateWF (decoratePaneStep_groupStateWF before (finish_property before execGood))

theorem runWithGroups_preserves {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} (before : GroupStateWF st) (counts : PaneCountsFit st)
    (ran : runWithGroups g st inv cmd = some step)
    (ordinary : ¬ GroupedExceptional g st inv cmd) :
    GroupStateWF step.state := by
  exact runWithGroupsUnchecked_preserves before counts ran ordinary

theorem runWithGroups_or_exceptional {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} (before : GroupStateWF st) (counts : PaneCountsFit st)
    (ran : runWithGroups g st inv cmd = some step) :
    GroupStateWF step.state ∨ GroupedExceptional g st inv cmd := by
  by_cases exc : GroupedExceptional g st inv cmd
  · exact Or.inr exc
  · exact Or.inl (runWithGroups_preserves before counts ran exc)

theorem groupedExecutor_ungrouped {st : State} (un : Ungrouped st) (name : String) :
    groupedExecutor st name = executor name := by
  have noGrp : st.sessions.any (·.group.isSome) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨s, hs, g⟩ := List.any_eq_true.mp h
    simp [un s hs] at g
  simp [groupedExecutor, noGrp]

theorem runWithGroups_ungrouped {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (un : Ungrouped st) : runWithGroups g st inv cmd = run g st inv cmd := by
  simp [runWithGroups, run, groupedExecutor_ungrouped un]

theorem runWithGroupsUnchecked_ungrouped {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (un : Ungrouped st) : runWithGroupsUnchecked g st inv cmd = runUnchecked g st inv cmd := by
  simp [runWithGroupsUnchecked, runUnchecked, groupedExecutor_ungrouped un]

theorem groupedExceptional_ungrouped {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (un : Ungrouped st) : GroupedExceptional g st inv cmd ↔ Exceptional g st inv cmd := by
  have noGrp : st.sessions.any (·.group.isSome) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨s, hs, g⟩ := List.any_eq_true.mp h
    simp [un s hs] at g
  simp [GroupedExceptional, GroupedExceptionalRaw, Exceptional, noGrp]

end Tmuxspec.Server.Panes
