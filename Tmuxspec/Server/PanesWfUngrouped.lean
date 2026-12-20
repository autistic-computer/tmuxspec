import Tmuxspec.Server.PanesWfSplit

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxHeartbeats 800000

def Ungrouped (st : State) : Prop :=
  ∀ s ∈ st.sessions, s.group = none

theorem withTarget_prop {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {key : Char} {type : Find.FindType} {flags : Find.Flags} {next : Find.FindState → Step}
    {P : State → Prop} (before : P st) (found : ∀ t, P (next t).state) :
    P (withTarget g st inv cmd key type flags next).state := by
  unfold withTarget
  split
  · exact found _
  · unfold failedTarget
    split <;> exact before
  · exact before

theorem finish_property {P : State → Prop} {st : State} {name : String} {r : Step}
    (before : P st) (after : P r.state) : P (finish st name r).state := by
  unfold finish
  split
  · exact before
  · split
    · exact after
    · exact before
  · exact after

theorem replaceSession_ungrouped {st : State} {s : Session}
    (before : Ungrouped st) (sGroup : s.group = none) : Ungrouped (replaceSession st s) := by
  intro next hn
  obtain ⟨old, hm, eq⟩ := List.mem_map.mp hn
  subst next
  split
  · exact sGroup
  · exact before old hm

theorem dropLinksOnce_group {s next : Session} {keep : Winlink → Bool}
    (h : dropLinksOnce s keep = some next) : next.group = s.group := by
  cases e : (s.links.filter keep).head? with
  | none => simp [dropLinksOnce, e] at h
  | some first =>
    have eq := Option.some.inj (show some _ = some next by simpa [dropLinksOnce, e] using h)
    rw [← eq]

theorem dropListedLinks_group {removed : List Winlink} {s next : Session}
    (eq : dropListedLinks removed s = some next) : next.group = s.group := by
  induction removed generalizing s with
  | nil => cases eq; rfl
  | cons l rest ih =>
    cases step : dropLinksOnce s (· != l) with
    | none => simp [dropListedLinks, step] at eq
    | some mid =>
      exact (ih (by simpa [dropListedLinks, step] using eq)).trans (dropLinksOnce_group step)

theorem dropLinks_group {s next : Session} {keep : Winlink → Bool}
    (eq : dropLinks s keep = some next) : next.group = s.group :=
  dropListedLinks_group eq

theorem renumberLinks_group (g : Given) (st : State) (s : Session) :
    (renumberLinks g st s).1.group = s.group := by
  dsimp only [renumberLinks]
  split <;> rfl

theorem destroyWindow_ungrouped (g : Given) (st : State) (w : Window)
    (before : Ungrouped st) : Ungrouped (destroyWindow g st w) := by
  intro next hn
  obtain ⟨pair, hp, eq⟩ := List.mem_map.mp hn
  subst next
  obtain ⟨old, ho, h⟩ := List.mem_filterMap.mp hp
  split at h
  · rename_i yes
    cases e : dropLinks old (·.window != w.id) with
    | none => simp [e] at h
    | some kept =>
      simp only [e, Option.map_some, Option.some.injEq] at h
      rw [← h, renumberLinks_group, dropLinks_group e]
      exact before old ho
  · cases h
    exact before old ho

theorem synchronizeGroup_ungrouped {st : State} {s : Session}
    (before : Ungrouped st) (group : s.group = none) : Ungrouped (synchronizeGroup st s) := by
  rw [synchronizeGroup, group]
  exact replaceSession_ungrouped before group

theorem detachLink_ungrouped {st : State} {s : Session} {index : Nat}
    (before : Ungrouped st) (group : s.group = none) : Ungrouped (detachLink st s index) := by
  unfold detachLink
  split
  · rename_i kept h
    exact synchronizeGroup_ungrouped before ((dropLinks_group h).trans group)
  · intro next hn
    exact before next (List.mem_filter.mp hn).1

theorem activate_sessions (st : State) (w : Window) (id : Nat) :
    (activate st w id).1.sessions = st.sessions := by
  unfold activate
  split <;> rfl

theorem stampFocus_sessions (st : State) (a b : Window) :
    (stampFocus st a b).1.sessions = st.sessions := by
  unfold stampFocus
  split <;> rfl

theorem printResult_ungrouped (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (r : Step) (before : Ungrouped st) (after : Ungrouped r.state) :
    Ungrouped (printResult g st inv cmd t r).state := by
  unfold printResult
  repeat' first | exact before | exact after | split

theorem optionElim_sessions (st : State) (v : Option α) (f : α → State)
    (h : ∀ a, (f a).sessions = st.sessions) : (v.elim st f).sessions = st.sessions := by
  cases v with
  | none => rfl
  | some a => exact h a

theorem splitStyles_sessions (st : State) (cmd : Command) (id : Nat) :
    (splitStyleOptions st cmd id).sessions = st.sessions := by
  have border {st : State} (v : Bytes) :
      ((splitBorder st id v).getD st).sessions = st.sessions := by
    dsimp only [splitBorder]
    split <;> rfl
  let s1 := (flag cmd 's').elim st (assignStyle st id)
  let s2 := (flag cmd 'S').elim s1 (setString s1 (.pane id) "pane-active-border-style")
  let s3 := (flag cmd 'R').elim s2 (setString s2 (.pane id) "pane-border-style")
  let s4 := (flag cmd 'B').elim s3 (fun v => (splitBorder s3 id v).getD s3)
  let s5 := if has cmd 'k' || has cmd 'm' then setNumber s4 (.pane id) "remain-on-exit" 3 else s4
  change ((flag cmd 'm').elim s5 (setString s5 (.pane id) "remain-on-exit-format")).sessions = st.sessions
  have ef : (∀ v, (setString s5 (.pane id) "remain-on-exit-format" v).sessions = s5.sessions) := fun _ => rfl
  rw [optionElim_sessions s5 _ _ ef]
  have sum : s5.sessions = s4.sessions := by dsimp only [s5]; split <;> rfl
  rw [sum, show s4.sessions = s3.sessions from optionElim_sessions s3 _ _ border]
  rw [show s3.sessions = s2.sessions from optionElim_sessions s2 _ _ (fun _ => rfl)]
  rw [show s2.sessions = s1.sessions from optionElim_sessions s1 _ _ (fun _ => rfl)]
  exact optionElim_sessions st _ _ (fun _ => rfl)

theorem splitWindow_ungrouped (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (unchanged : Ungrouped st) : Ungrouped (splitWindow g st inv cmd).state := by
  apply withWindow_prop unchanged _
  intro t w hw
  by_cases stdin : has cmd 'I' = true
  · rw [ite_eq_left stdin]
    exact unchanged
  rw [ite_eq_right stdin]
  by_cases wait : has cmd 'W' = true
  · rw [ite_eq_left wait]
    exact unchanged
  rw [ite_eq_right wait]
  by_cases env : (splitSpawnRequest g st inv cmd t).isNone = true
  · rw [ite_eq_left env]
    exact unchanged
  rw [ite_eq_right env]
  let args := positionals cmd
  let empty := has cmd 'E' || args == [[]]
  by_cases badArgs : (empty && !args.isEmpty && args != [[]]) = true
  · rw [ite_eq_left badArgs]
    exact unchanged
  rw [ite_eq_right badArgs]
  by_cases badBorder : ((flag cmd 'B').any (fun v => (splitBorder st st.nextPane v).isNone)) = true
  · rw [ite_eq_left badBorder]
    exact unchanged
  rw [ite_eq_right badBorder]
  cases targetOf : t.pane with
  | none => exact unchanged
  | some target =>
    dsimp only
    cases wanted : splitSize g st inv cmd t (splitReference g st w cmd target) with
    | none => exact unchanged
    | some sized =>
      dsimp only
      cases sized with
      | error => exact unchanged
      | ok size =>
        dsimp only
        by_cases noSb : (!scrollbarExtraReady g st w target) = true
        · rw [ite_eq_left noSb]
          exact unchanged
        rw [ite_eq_right noSb]
        by_cases noSpace : (!splitHasSpace g st w cmd target) = true
        · rw [ite_eq_left noSpace]
          exact unchanged
        rw [ite_eq_right noSpace]
        dsimp only [freshPane]
        let allocation := { w.layout with next := st.nextPane, paneOrder := some w.layout.paneIds }
        cases done : allocation.exec (splitCommand cmd target size) (scrollbarExtra g st w) with
        | undefined => exact unchanged
        | noop => exact unchanged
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
              have ready (b : State) (events : List String) (h : Ungrouped b) :
                  Ungrouped (printResult g st inv cmd (paneTarget t st.nextPane)
                    (setCurrent (success b events) (has cmd 'd') (paneTarget t st.nextPane))).state :=
                printResult_ungrouped _ _ _ _ _ unchanged (by simpa only [setCurrent_state, success] using h)
              repeat' first
                | exact unchanged
                | (apply ready; simpa only [Ungrouped, replaceWindow, splitStyles_sessions,
                      sameSessions] using unchanged)
                | split

theorem selectId_ungrouped {st : State} {w : Window} {id : Nat} {clearZoom : Bool}
    (t : Find.FindState) (hook : Bool) (before : Ungrouped st) :
    Ungrouped (selectId st t w id hook clearZoom).state := by
  unfold selectId
  split
  · exact before
  · simpa only [Ungrouped, success, replaceWindow, activate_sessions] using before

theorem inputControl_ungrouped {st : State} {w : Window} {id : Nat} {cmd : Command}
    {r : Step} (before : Ungrouped st) (h : inputControl st w cmd id = some r) :
    Ungrouped r.state := by
  unfold inputControl at h
  split at h
  · cases h
    exact before
  · contradiction

theorem lastSelection_ungrouped {st : State} (cmd : Command) (t : Find.FindState) (w : Window)
    (before : Ungrouped st) : Ungrouped (lastSelection st cmd t w).state := by
  unfold lastSelection
  split
  · exact before
  · rename_i id _
    cases hc : inputControl st w cmd id with
    | none => exact selectId_ungrouped t false before
    | some r => exact inputControl_ungrouped before hc

theorem selectPane_ungrouped (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (before : Ungrouped st) : Ungrouped (selectPane g st inv cmd).state := by
  apply withWindow_prop before
  intro t w hw
  simp only [Id.run, pure]
  split
  · exact lastSelection_ungrouped cmd t w before
  cases hi : t.pane with
  | none => exact before
  | some id =>
    simp only [hi]
    split
    · dsimp only [changeMark]
      repeat' first | exact before | (split <;> try dsimp only)
    let styled := (flag cmd 'P').elim st (assignStyle st id)
    have style : Ungrouped styled := by
      unfold Ungrouped
      rw [show styled.sessions = st.sessions from optionElim_sessions _ _ _ (fun _ => rfl)]
      exact before
    split
    · exact style
    split
    next p _ =>
      split
      · exact style
      · split
        next r hi => exact inputControl_ungrouped style hi
        next =>
          split
          next raw _ =>
            split
            next expanded _ =>
              split <;> exact style
            next => exact before
          next => exact selectId_ungrouped t true style
    next => exact style

theorem killFromWindow_sessions {st : State} {w : Window} {id : Nat} {r : State × List String}
    (h : killFromWindow st w id = some r) : r.1.sessions = st.sessions := by
  unfold killFromWindow at h
  cases e : removeTiledPane w id <;> simp [e] at h
  cases h
  rfl

theorem killOthers_ungrouped (g : Given) {st : State} (inv : Invocation) (t : Find.FindState)
    (w : Window) (keep : Nat) (filter : Option Bytes) (before : Ungrouped st) :
    Ungrouped (killOthers g st inv t w keep filter).state := by
  unfold killOthers
  simp only [Id.run, Bind.bind, Pure.pure, Id.instMonad]
  generalize hLoop : (forIn w.panes _ _ : Id (Option Step × State × List String)) = loop
  let Invariant := fun (b : Option Step × State × List String) =>
    (∀ r, b.1 = some r → Ungrouped r.state) ∧ Ungrouped b.2.1
  have effect : Invariant loop := by
    rw [← hLoop]
    apply forIn_keeps (P := Invariant)
    · exact ⟨by simp, before⟩
    · intro p hp b hb
      rcases b with ⟨result, mid, events⟩
      dsimp only [Invariant] at hb
      dsimp only
      have keepGoing : Invariant (none, mid, events) := ⟨by simp, hb.2⟩
      have unchanged : ∀ (r : Step), Ungrouped r.state → Invariant (some r, mid, events) :=
        fun r hr => ⟨fun _ eq => Option.some.inj eq ▸ hr, hb.2⟩
      have removed (w : Window) (next : State) (events' : List String)
          (e : killFromWindow mid w p.id = some (next, events')) :
          Invariant (none, next, events ++ events') :=
        ⟨by simp, by
          unfold Ungrouped
          rw [show next.sessions = mid.sessions from killFromWindow_sessions e]
          exact hb.2⟩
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
            | none => exact unchanged (outside st "kill layout") before
            | some pair =>
              rcases pair with ⟨next, added⟩
              exact removed _ _ _ he
        | some format =>
          dsimp only
          cases e : g.expand mid { inv with client := none } (paneTarget t p.id) format with
          | none => exact unchanged (outside st "kill-pane filter format") before
          | some value =>
            dsimp only
            by_cases b : formatTrue value = true
            · rw [ite_eq_left b]
              cases e : windowById mid w.id with
              | none => exact unchanged (silentError mid) hb.2
              | some current =>
                dsimp only
                cases he : killFromWindow mid current p.id with
                | none => exact unchanged (outside st "kill layout") before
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

theorem killPane_ungrouped (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (before : Ungrouped st) : Ungrouped (killPane g st inv cmd).state := by
  apply withWindow_prop before
  intro t w hw
  repeat' first
    | exact before
    | exact killOthers_ungrouped g inv t w _ _ before
    | exact destroyWindow_ungrouped g st w before
    | split
  rename_i next added h
  have eq : next.sessions = st.sessions := killFromWindow_sessions h
  change Ungrouped next
  simpa only [Ungrouped, eq] using before

theorem applySwap_ungrouped {st : State} (src dst : Window) (a b : Pane) (detached : Bool)
    (before : Ungrouped st) : Ungrouped (applySwap st src dst a b detached).state := by
  unfold applySwap
  repeat' first
    | exact before
    | simp (config := { failIfUnchanged := true }) only [Ungrouped, success, replaceWindow, displacePaneMark]
    | simp (config := { failIfUnchanged := true }) only [activate_sessions]
    | split

theorem swapPane_ungrouped (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (before : Ungrouped st) : Ungrouped (swapPane g st inv cmd).state := by
  apply withTarget_prop before
  intro src
  apply withWindow_prop before
  intro t dst hw
  dsimp only
  split
  · exact before
  · generalize e : (do
      let to ← t.pane >>= paneIn dst
      let fromWindow ← targetWindow st src
      let origin ← src.pane >>= paneIn fromWindow
      if has cmd 'D' || has cmd 'U' then
        let other ← paneIn dst (adjacentId dst.layout.paneIds to.id (has cmd 'D'))
        return (dst, other, to)
      else return (fromWindow, origin, to) : Option (Window × Pane × Pane)) = found
    cases found with
    | none => exact before
    | some triple =>
      rcases triple with ⟨w, a, b⟩
      exact applySwap_ungrouped w dst a b _ before

theorem arrangeLayout_ungrouped (mode : LayoutSelection) (g : Given) {st : State}
    (inv : Invocation) (cmd : Command) (before : Ungrouped st) :
    Ungrouped (arrangeLayout mode g st inv cmd).state := by
  apply withWindow_prop before
  intro t w hw
  simp only [Id.run, pure, Id.instMonad]
  have json (l : Layout) (raw hook : String) (border : Option Bool) (extra : Nat → Option Nat) :
      Ungrouped (arrangeJson st (saveLayoutFor g st inv w) w l raw hook border extra).state := by
    unfold arrangeJson
    split
    · split
      · exact before
      · simpa only [success, Ungrouped, replaceWindow, stampFocus_sessions, saveLayoutFor, saveLayout, setOption] using before
    · exact before
    · exact before
    · exact before
  repeat' first | exact before | exact json _ _ _ _ _ | split

theorem breakIndex_ungrouped {st : State} {s : Session} {src dst : Find.FindState}
    {cmd : Command} {mid : State} {next : Session} {old : Nat} {index : Int}
    (before : Ungrouped st) (sGroup : s.group = none)
    (h : breakIndex st s src dst cmd = some (mid, next, old, index)) :
    Ungrouped mid ∧ next.group = none := by
  dsimp only [breakIndex, Pure.pure] at h
  by_cases shift : (has cmd 'a' || has cmd 'b') = true
  · rw [ite_eq_left shift] at h
    let anchor := (dst.link.map Find.LinkRef.index).getD s.current
    let i := if has cmd 'b' then anchor else anchor + 1
    let free := firstFree s.links i
    by_cases big : Int.ofNat anchor >= intMax || Int.ofNat free >= intMax
    · have e : (decide (Int.ofNat anchor >= intMax) || decide (Int.ofNat free >= intMax)) = true := big
      rw [ite_eq_left e] at h
      contradiction
    · have e : ¬ (decide (Int.ofNat anchor >= intMax) || decide (Int.ofNat free >= intMax)) = true := big
      rw [ite_eq_right e] at h
      cases h
      exact ⟨replaceSession_ungrouped before sGroup, sGroup⟩
  · rw [ite_eq_right shift] at h
    cases h
    exact ⟨before, sGroup⟩

theorem attachLink_group (s : Session) (l : Winlink) (detached : Bool) :
    (attachLink s l detached).group = s.group := by
  dsimp only [attachLink, selectSessionLink]
  split
  · rfl
  · split <;> rfl

theorem sessionById_group {st : State} {id : Nat} {s : Session} (before : Ungrouped st)
    (h : sessionById st id = some s) : s.group = none :=
  before s (List.mem_of_find?_eq_some h)

theorem breakNew_ungrouped (g : Given) {st original : State} (inv : Invocation) (cmd : Command)
    (dst : Session) (index : Nat) (w : Window) (p : Pane) (name : Option Bytes)
    (start : Ungrouped original) (before : Ungrouped st) (group : dst.group = none) :
    Ungrouped (breakNew g original st inv cmd dst index w p name).state := by
  unfold breakNew
  simp only [Id.run, pure, Id.instMonad]
  repeat' first | exact before | exact start | split
  all_goals
    apply printResult_ungrouped _ _ _ _ _ start
    rw [setCurrent_state]
    apply synchronizeGroup_ungrouped
    · exact before
    · exact (attachLink_group _ _ _).trans group

theorem breakExisting_ungrouped (g : Given) {original st : State} (inv : Invocation) (cmd : Command)
    (src dst : Session) (sourceIndex index : Nat) (w : Window) (p : Pane) (name : Option Bytes)
    (start : Ungrouped original) (before : Ungrouped st) (srcGroup : src.group = none)
    (dstGroup : dst.group = none) :
    Ungrouped (breakExisting g original st inv cmd src dst sourceIndex index w p name).state := by
  have synced : Ungrouped (synchronizeGroup st (attachLink dst ⟨index, w.id⟩ (has cmd 'd'))) :=
    synchronizeGroup_ungrouped before ((attachLink_group _ _ _).trans dstGroup)
  have detached (mid : State) (h : Ungrouped mid) :
      Ungrouped (detachLink mid ((sessionById mid src.id).getD src) sourceIndex) := by
    apply detachLink_ungrouped h
    cases eq : sessionById mid src.id with
    | none => exact srcGroup
    | some s => exact sessionById_group h eq
  unfold breakExisting
  simp only [Id.run, pure, Id.instMonad]
  repeat' first
    | exact before
    | (apply detached; exact synced)
    | split
  all_goals
    apply printResult_ungrouped _ _ _ _ _ start
    apply detached
    exact synced

theorem sessionBind_group {st : State} {id : Option Nat} {s : Session} (before : Ungrouped st)
    (h : id >>= sessionById st = some s) : s.group = none := by
  cases id with
  | none => contradiction
  | some i => exact sessionById_group before h

theorem breakPane_ungrouped (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (before : Ungrouped st) : Ungrouped (breakPane g st inv cmd).state := by
  apply withTarget_prop before
  intro src
  apply withTarget_prop before
  intro dst
  simp only [Id.run, Pure.pure]
  split
  · exact before
  split
  next w hw =>
    split
    next p hp =>
      split
      next source hs =>
        split
        next target ht =>
          split
          · exact before
          · split
            next mid dst' old i indexEq =>
              have srcGroup := sessionBind_group before hs
              have dstGroup := sessionBind_group before ht
              obtain ⟨midUngrouped, nextGroup⟩ := breakIndex_ungrouped before dstGroup indexEq
              split
              · exact breakExisting_ungrouped _ _ _ _ _ _ _ _ _ _ before midUngrouped srcGroup nextGroup
              · exact breakNew_ungrouped _ _ _ _ _ _ _ _ before midUngrouped nextGroup
            next => exact before
        next => exact before
      next => exact before
    next => exact before
  next => exact before

theorem selectSessionLink_group (s : Session) (index : Nat) :
    (selectSessionLink s index).group = s.group := by
  unfold selectSessionLink
  split <;> rfl

theorem transferPane_ungrouped (g : Given) {st : State} (cmd : Command) (t : Find.FindState)
    (src dst : Window) (source : Pane) (target : Nat) (after : Layout)
    (before : Ungrouped st) :
    Ungrouped (transferPane g st cmd t src dst source target after).state := by
  dsimp only [transferPane, Id.run, Pure.pure]
  generalize he : (if (src.id == dst.id) = true then
      match ({ after with paneOrder := some (Layout.insertPane target source.id (has cmd 'b')
        (dst.layout.paneIds.filter (· != source.id))) } : Layout).exec (.kill source.id) with
      | .done closed => some { closed with
          root := closed.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i)
          paneOrder := some (Layout.insertPane target source.id (has cmd 'b') (dst.layout.paneIds.filter (· != source.id))) }
      | _ => none
      else some { after with
        root := after.root.mapPaneIds (fun i => if i == st.nextPane then source.id else i)
        paneOrder := some (Layout.insertPane target source.id (has cmd 'b') (dst.layout.paneIds.filter (· != source.id))) }) = result
  cases result with
  | none => exact before
  | some layout =>
    dsimp only
    let afterLayout := { layout with next := dst.layout.next }
    let updated := transferLayoutPane dst (manualRefit g st dst afterLayout) source target (has cmd 'b')
    have same (w : Window) : Ungrouped (activate st w source.id).1 := by
      simpa only [Ungrouped, activate_sessions] using before
    let remaining := if src.id == dst.id || src.panes.length == 1 then none else removeTiledPane src source.id
    have first : Ungrouped (if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id).1 := by
      split
      · exact before
      · exact same updated
    generalize hrem : (if src.id == dst.id || src.panes.length == 1 then none else removeTiledPane src source.id) = rest
    by_cases failure : (!(src.id == dst.id) && rest.isNone && src.panes.length != 1) = true
    · rw [ite_eq_left failure]
      exact before
    · rw [ite_eq_right failure]
      have finishPair (rem : Option Window) :
          let pair := if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id
          let base := replaceWindow (if src.id == dst.id then pair.1 else clearPaneMark pair.1 source.id) pair.2
          let core := if src.id == dst.id then base else
            match rem with
            | none => destroyWindow g base { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
            | some w => replaceWindow base w
          Ungrouped { core with options := Options.reparentPane core.options source.id dst.id } := by
        generalize pairEq : (if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id) = pair
        rcases pair with ⟨mid, changed⟩
        rw [pairEq] at first
        dsimp only
        let base := replaceWindow (if src.id == dst.id then mid else clearPaneMark mid source.id) changed
        have wbase : Ungrouped base := by
          dsimp only [base, replaceWindow]
          split <;> exact first
        change Ungrouped (if src.id == dst.id then base else
          match rem with
          | none => destroyWindow g base { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
          | some w => replaceWindow base w)
        split
        · exact wbase
        · cases rem with
          | none => exact destroyWindow_ungrouped _ _ _ wbase
          | some w => exact wbase
      cases rest with
      | none =>
        have finishedGood := finishPair none
        simp only [Option.map_none]
        split
        · split
          next s hs =>
            split
            · apply replaceSession_ungrouped finishedGood
              rw [selectSessionLink_group]
              exact sessionBind_group finishedGood hs
            · exact finishedGood
          next => exact finishedGood
        · exact finishedGood
      | some old =>
        by_cases hsb : (scrollbarExtraOption g st old).isNone = true
        · simp [hsb, outside, before]
        · have finishedGood := finishPair (some { old with layout := manualRefit g st old old.layout })
          simp only [hsb, Bool.false_eq_true, ite_false, Option.map_some]
          split
          · split
            next s hs =>
              split
              · apply replaceSession_ungrouped finishedGood
                rw [selectSessionLink_group]
                exact sessionBind_group finishedGood hs
              · exact finishedGood
            next => exact finishedGood
          · exact finishedGood

theorem joinOrMove_ungrouped (move : Bool) (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (before : Ungrouped st) :
    Ungrouped (joinOrMove move g st inv cmd).state := by
  apply withTarget_prop before
  intro src
  apply withWindow_prop before
  intro t w hw
  simp only [Id.run, Pure.pure, Id.instMonad]
  repeat' first | exact before | exact transferPane_ungrouped _ _ _ _ _ _ _ _ before | split

theorem rotateWindow_ungrouped (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (before : Ungrouped st) : Ungrouped (rotateWindow g st inv cmd).state := by
  apply withWindow_prop before
  intro t w hw
  simpa only [success, Ungrouped, replaceWindow, stampFocus_sessions] using before

theorem resizeWindow_ungrouped (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (before : Ungrouped st) : Ungrouped (resizeWindow g st inv cmd).state := by
  apply withWindow_prop before
  intro t w hw
  simp only [Id.run, Pure.pure, Id.instMonad]
  repeat' first | exact before | split

theorem resizePane_ungrouped (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (before : Ungrouped st) : Ungrouped (resizePane g st inv cmd).state := by
  apply withWindow_prop before
  intro t w hw
  simp only [Id.run, Pure.pure, Id.instMonad]
  repeat' first | exact before | split
  rename_i id _ _
  simp only [Bind.bind, Id.instMonad]
  generalize hLoop : (forIn (paneResizeArguments g st w cmd id)
    _ _ : Id (Option Step × State × Layout)) = loop
  let Invariant := fun (b : Option Step × State × Layout) =>
    (∀ r, b.1 = some r → Ungrouped r.state) ∧ Ungrouped b.2.1
  have effect : Invariant loop := by
    rw [← hLoop]
    apply forIn_keeps (P := Invariant)
    · exact ⟨by simp, before⟩
    · intro arg hm b hb
      rcases arg with err | c
      · refine ⟨?_, hb.2⟩
        intro r hr
        cases hr
        exact hb.2
      · exact ⟨by simp, before⟩
  cases h : loop.1 with
  | none => exact effect.2
  | some r => exact effect.1 r h

theorem lastPane_ungrouped (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (before : Ungrouped st) : Ungrouped (lastPane g st inv cmd).state := by
  apply withWindow_prop before
  intro t w hw
  exact lastSelection_ungrouped cmd t w before

theorem executor_ungrouped {name : String} {exec : Executor} (h : executor name = some exec)
    (g : Given) {st : State} (inv : Invocation) (cmd : Command) (before : Ungrouped st) :
    Ungrouped (exec g st inv cmd).state := by
  unfold executor at h
  repeat' split at h
  all_goals try contradiction
  all_goals cases h
  · exact splitWindow_ungrouped g inv cmd before
  · exact killPane_ungrouped g inv cmd before
  · exact selectPane_ungrouped g inv cmd before
  · exact lastPane_ungrouped g inv cmd before
  · exact swapPane_ungrouped g inv cmd before
  · exact rotateWindow_ungrouped g inv cmd before
  · exact resizePane_ungrouped g inv cmd before
  · exact resizeWindow_ungrouped g inv cmd before
  · exact arrangeLayout_ungrouped .select g inv cmd before
  · exact arrangeLayout_ungrouped .next g inv cmd before
  · exact arrangeLayout_ungrouped .previous g inv cmd before
  · exact breakPane_ungrouped g inv cmd before
  · exact joinOrMove_ungrouped false g inv cmd before
  · exact joinOrMove_ungrouped true g inv cmd before
  · rw [listPanes_state]; exact before
  · rw [displayMessage_state]; exact before
  all_goals exact before

theorem run_ungrouped_raw {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (before : Ungrouped st) (step : runPlain g st inv cmd = some r) : Ungrouped r.state := by
  obtain ⟨exec, h, rfl⟩ := run_finish step
  exact finish_property before (executor_ungrouped h g inv cmd before)

end Tmuxspec.Server.Panes
