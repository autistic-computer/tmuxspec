import Tmuxspec.Server.PanesFloatingZoomThm
import Tmuxspec.Server.PanesGroupsThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds
open Tmuxspec.Parse (bytes)

theorem windowById_key {st : State} {id : Nat} {w : Window}
    (h : windowById st id = some w) : w.id = id := by
  have hs := List.find?_some (p := fun x : Window => x.id == id) h
  exact beq_iff_eq.mp hs

theorem paneIn_id {w : Window} {id : Nat} {p : Pane}
    (h : paneIn w id = some p) : p.id = id := by
  have hs := List.find?_some (p := fun x : Pane => x.id == id) h
  exact beq_iff_eq.mp hs

theorem runFloating_splitWindow_invariants {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "split-window")
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (data : w.floating = some l) (live : w ∈ st.windows)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) (noFull : has cmd 'f' = false)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let given := floatingTargetGiven g st cmd
  let id := t.pane.getD w.focus.active
  let action : Step :=
    if l.root.isFloat id then floatCreate given st inv cmd t w id true
    else mixedTileCreate given st inv cmd t w l id
  have dispatch : floatTransition g st inv cmd = some action := by
    simp [floatTransition, name, target, data, given, id, action]
  unfold runFloatingUnchecked at ran
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property
    (P := fun s => WellFormed s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s)
    ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  have beforeZoomG : ZoomOKState given st := fun u hu => zoomOK_options_frame rfl rfl (beforeZoom u hu)
  unfold action
  split
  · have h := floatCreate_invariants given inv cmd t id true wf beforeFl beforeZoomG beforeTiled live
    exact ⟨h.1.valid, h.2.1, fun u hu => zoomOK_options_frame rfl rfl (h.2.2.1 u hu), h.2.2.2⟩
  · have h := mixedTileCreate_invariants given inv cmd t id wf beforeFl beforeZoomG beforeTiled live data noFull
    exact ⟨h.1.valid, h.2.1, fun u hu => zoomOK_options_frame rfl rfl (h.2.2.1 u hu), h.2.2.2⟩

theorem find_filter_window_ne {xs : List (Nat × Options.Tree)} {a b : Nat} (hne : b ≠ a) :
    (xs.filter fun pair => pair.1 != a).find? (fun pair => pair.1 == b) =
      xs.find? (fun pair => pair.1 == b) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    by_cases h1 : p.1 = a
    · have hb1 : (p.1 != a) = false := by simp [h1]
      have hne2 : p.1 ≠ b := fun h => hne (h.symm.trans h1)
      have hb2 : (p.1 == b) = false := beq_eq_false_iff_ne.mpr hne2
      simp only [hb1, Bool.false_eq_true, ite_false, List.find?_cons, hb2, ih]
    · have hb1 : (p.1 != a) = true := bne_iff_ne.mpr h1
      simp only [hb1, ite_true, List.find?_cons]
      cases (p.1 == b) <;> simp only [ih]

theorem paneStatus_freeWindow_other (ctx : Formats.Context) (st : State) (w : Window)
    (wid : Nat) (hne : w.id ≠ wid) :
    Formats.paneStatus ctx { st with options := Options.options_free st.options (.window wid) } w =
      Formats.paneStatus ctx st w := by
  apply paneStatus_windowTree_eq
  · exact find_filter_window_ne hne
  · rfl

theorem paneStatus_foldl_freePane (ctx : Formats.Context) (st : State) (w : Window) (ps : List Nat) :
    Formats.paneStatus ctx
        { st with options := ps.foldl (fun o p => Options.options_free o (.pane p)) st.options } w =
      Formats.paneStatus ctx st w := by
  induction ps generalizing st with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    have h1 := ih { st with options := Options.options_free st.options (.pane p) }
    have h2 := paneStatus_freePane ctx st w p
    exact h1.trans h2

theorem destroyWindow_windows_sub (g : Given) (st : State) (w : Window) :
    ∀ u ∈ (destroyWindow g st w).windows, u ∈ st.windows ∧ u.id ≠ w.id := by
  intro u hu
  simp only [destroyWindow, reconcileLinks, removeWindow, List.mem_filter, bne_iff_ne] at hu
  exact hu

theorem destroyWindow_paneStatus (ctx : Formats.Context) (g : Given) (st : State) (w u : Window)
    (hne : u.id ≠ w.id) :
    Formats.paneStatus ctx (destroyWindow g st w) u = Formats.paneStatus ctx st u := by
  let opts0 := Options.options_free st.options (.window w.id)
  let opts := (w.panes.map Pane.id).foldl (fun o p => Options.options_free o (.pane p)) opts0
  have h1 : Formats.paneStatus ctx { st with options := opts } u =
      Formats.paneStatus ctx { st with options := opts0 } u :=
    paneStatus_foldl_freePane ctx { st with options := opts0 } u (w.panes.map Pane.id)
  have h2 : Formats.paneStatus ctx { st with options := opts0 } u = Formats.paneStatus ctx st u :=
    paneStatus_freeWindow_other ctx st u w.id hne
  have h3 : Formats.paneStatus ctx (destroyWindow g st w) u =
      Formats.paneStatus ctx { st with options := opts } u := by
    apply paneStatus_windowTree_eq <;> rfl
  exact h3.trans (h1.trans h2)

theorem destroyWindow_invariants (g h : Given) {st : State} {w : Window} {p : Pane}
    (wf : WellFormed st) (live : w ∈ st.windows) (solo : w.panes = [p])
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    WellFormed (destroyWindow h st w) ∧ FloatingOKState (destroyWindow h st w) ∧
      ZoomOKState g (destroyWindow h st w) ∧ AllTiled (destroyWindow h st w) := by
  refine ⟨destroySingleton_wellFormed wf live solo, ?_, ?_, ?_⟩
  · intro u hu
    exact beforeFl u (destroyWindow_windows_sub h st w u hu).1
  · intro u hu
    have ⟨hmem, hne⟩ := destroyWindow_windows_sub h st w u hu
    exact zoomOK_paneStatus_frame (destroyWindow_paneStatus (zoomContext g) h st w u hne).symm
      (beforeZoom u hmem)
  · intro u hu
    exact beforeTiled u (destroyWindow_windows_sub h st w u hu).1

theorem killOthers_singleton_state (g : Given) (st : State) (inv : Invocation)
    (t : Find.FindState) (w : Window) (p : Pane) (filter : Option Bytes)
    (solo : w.panes = [p]) :
    (killOthers g st inv t w p.id filter).state = st := by
  unfold killOthers
  rw [solo]
  simp [ForIn.forIn, List.forIn'_cons, List.forIn'_nil, success]

theorem killPane_singleton_invariants (g h : Given) {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window}
    (target : zoomTarget h st inv cmd 't' .pane = some (t, w))
    (solo : w.panes.length = 1) (live : w ∈ st.windows)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) :
    WellFormed (killPane h st inv cmd).state ∧ FloatingOKState (killPane h st inv cmd).state ∧
      ZoomOKState g (killPane h st inv cmd).state ∧ AllTiled (killPane h st inv cmd).state := by
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp solo
  unfold zoomTarget targetWindow at target
  cases hres : resolveTarget h st inv (flag cmd 't') .pane {} with
  | failed _ _ _ => simp [hres] at target
  | fatal => simp [hres] at target
  | found s =>
    simp only [hres, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      Prod.mk.injEq] at target
    obtain ⟨w', hw', htEq, hwEq⟩ := target
    subst htEq
    subst hwEq
    unfold killPane withWindow withTarget
    simp only [hres]
    rw [show targetWindow st s = some w' from Option.bind_eq_some_iff.mpr hw']
    dsimp only
    by_cases hfa : (has cmd 'f' && !has cmd 'a') = true
    · simp [hfa, message]; exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
    · simp only [hfa, Bool.false_eq_true, ite_false]
      cases ht : s.pane with
      | none => simp [message]; exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
      | some id =>
        dsimp only
        cases hpi : paneIn w' id with
        | none => simp [silentError]; exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
        | some q =>
          have hqMem : q ∈ w'.panes := paneIn_mem hpi
          have hqId : q.id = id := paneIn_id hpi
          rw [hp, List.mem_singleton] at hqMem
          have hidEq : id = p.id := hqId.symm.trans (congrArg Pane.id hqMem)
          subst hidEq
          simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
          cases ha : has cmd 'a' with
          | true =>
            simp only [ite_true]
            rw [killOthers_singleton_state h st inv s w' p (flag cmd 'f') hp]
            exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false, hp, List.length_singleton, beq_self_eq_true,
              ite_true, success]
            exact destroyWindow_invariants g h wf live hp beforeFl beforeZoom beforeTiled

def WindowsOptsSub (a b : State) : Prop :=
  (∀ w ∈ b.windows, w ∈ a.windows) ∧
  b.nextPane = a.nextPane ∧
  b.options.globalWindow = a.options.globalWindow ∧
  (∀ w ∈ b.windows,
    b.options.windows.find? (fun pair => pair.1 == w.id) =
      a.options.windows.find? (fun pair => pair.1 == w.id))

theorem WindowsOptsSub.refl (st : State) : WindowsOptsSub st st :=
  ⟨fun _ h => h, rfl, rfl, fun _ _ => rfl⟩

theorem WindowsOptsSub.trans {a b c : State} (h1 : WindowsOptsSub a b) (h2 : WindowsOptsSub b c) :
    WindowsOptsSub a c :=
  ⟨fun w hw => h1.1 w (h2.1 w hw), h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    fun w hw => (h2.2.2.2 w hw).trans (h1.2.2.2 w (h2.1 w hw))⟩

theorem WindowsOptsSub.invariants {g : Given} {a b : State} (h : WindowsOptsSub a b)
    (beforeFl : FloatingOKState a) (beforeZoom : ZoomOKState g a) (beforeTiled : AllTiled a) :
    FloatingOKState b ∧ ZoomOKState g b ∧ AllTiled b := by
  refine ⟨fun u hu => beforeFl u (h.1 u hu), ?_, fun u hu => beforeTiled u (h.1 u hu)⟩
  intro u hu
  have hps : Formats.paneStatus (zoomContext g) b u = Formats.paneStatus (zoomContext g) a u :=
    paneStatus_windowTree_eq (zoomContext g) (h.2.2.2 u hu) h.2.2.1
  exact zoomOK_paneStatus_frame hps.symm (beforeZoom u (h.1 u hu))

theorem foldl_freePane_windows_global (ps : List Pane) (opts : Options.World) :
    (ps.foldl (fun o p => Options.options_free o (.pane p.id)) opts).windows = opts.windows ∧
      (ps.foldl (fun o p => Options.options_free o (.pane p.id)) opts).globalWindow = opts.globalWindow := by
  induction ps generalizing opts with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih => exact ih (Options.options_free opts (.pane p.id))

theorem releaseWindow_windowsOptsSub (st : State) (wid : Nat) (pin : Option Nat) :
    WindowsOptsSub st (Sessions.releaseWindow st wid pin).1 := by
  unfold Sessions.releaseWindow
  split
  · exact .refl st
  · unfold Sessions.dropWindow
    have hoptEq :
        ((windowById st wid).elim (Options.options_free st.options (.window wid))
          (fun w => w.panes.foldl (fun opts p => Options.options_free opts (.pane p.id))
            (Options.options_free st.options (.window wid)))).windows =
        st.options.windows.filter (fun pair => pair.1 != wid) ∧
        ((windowById st wid).elim (Options.options_free st.options (.window wid))
          (fun w => w.panes.foldl (fun opts p => Options.options_free opts (.pane p.id))
            (Options.options_free st.options (.window wid)))).globalWindow =
        st.options.globalWindow := by
      cases windowById st wid with
      | none => exact ⟨rfl, rfl⟩
      | some w => exact foldl_freePane_windows_global w.panes (Options.options_free st.options (.window wid))
    refine ⟨fun w hw => (List.mem_filter.mp hw).1, rfl, hoptEq.2, ?_⟩
    intro w hw
    have hne : w.id ≠ wid := bne_iff_ne.mp (List.mem_filter.mp hw).2
    rw [hoptEq.1]
    exact find_filter_window_ne hne

theorem drainLinks_windowsOptsSub (st : State) (sid : Nat) (kept : List Winlink)
    (pin : Option Nat) (ls : List Winlink) :
    WindowsOptsSub st (Groups.drainLinks st sid kept pin ls).1 := by
  induction ls generalizing st with
  | nil => exact .refl st
  | cons l rest ih =>
    unfold Groups.drainLinks
    have h1 := releaseWindow_windowsOptsSub st l.window
      (if rest.any (·.window == l.window) then some l.window else pin)
    cases eq1 : Sessions.releaseWindow st l.window
        (if rest.any (·.window == l.window) then some l.window else pin) with
    | mk st1 close =>
      dsimp only
      rw [eq1] at h1 ⊢
      exact h1.trans (ih st1)

theorem selectSlot_windowsOptsSub (st : State) (s : Session) (idx : Nat) :
    WindowsOptsSub st (Groups.selectSlot st s idx).1 := by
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

theorem rebuildPeer_windowsOptsSub (st : State) (source recipient : Session) (pin : Option Nat) :
    WindowsOptsSub st (Groups.rebuildPeer st source recipient pin).1 := by
  unfold Groups.rebuildPeer
  cases source.links.head? with
  | none => exact .refl st
  | some first => exact drainLinks_windowsOptsSub _ _ _ _ _

theorem syncOne_windowsOptsSub (st : State) (src dst : Nat) (pin : Option Nat) :
    WindowsOptsSub st (Groups.syncOne st src dst pin).1 := by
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
        · have h1 : WindowsOptsSub st
              ((Groups.chooseOldCurrent source recipient).elim (st, []) (Groups.selectSlot st recipient)).1 := by
            cases Groups.chooseOldCurrent source recipient with
            | none => exact .refl st
            | some i => exact selectSlot_windowsOptsSub st recipient i
          cases sessionById ((Groups.chooseOldCurrent source recipient).elim (st, []) (Groups.selectSlot st recipient)).1 src with
          | none => exact h1
          | some s' =>
            cases sessionById ((Groups.chooseOldCurrent source recipient).elim (st, []) (Groups.selectSlot st recipient)).1 dst with
            | none => exact h1
            | some r' => exact h1.trans (rebuildPeer_windowsOptsSub _ s' r' pin)

theorem syncFrom_windowsOptsSub (st : State) (sid : Nat) (pin : Option Nat) :
    WindowsOptsSub st (Groups.syncFrom st sid pin).1 := by
  unfold Groups.syncFrom
  cases sessionById st sid with
  | none => exact .refl st
  | some s =>
    have loop (ps : List Session) (acc : State × List Groups.Event) (h : WindowsOptsSub st acc.1) :
        WindowsOptsSub st (ps.foldl (fun (state, events) peer =>
          let (state, emitted) := Groups.syncOne state sid peer.id pin
          (state, events ++ emitted)) acc).1 := by
      induction ps generalizing acc with
      | nil => exact h
      | cons p rest ih =>
        rw [List.foldl_cons]
        exact ih _ (h.trans (syncOne_windowsOptsSub acc.1 sid p.id pin))
    exact loop _ (st, []) (.refl st)

theorem destroyMember_windowsOptsSub (st : State) (s : Session) (pin : Option Nat) :
    WindowsOptsSub st (Groups.destroyMember st s pin).1 :=
  drainLinks_windowsOptsSub _ _ _ _ _

theorem destroyCandidate_windowsOptsSub (pin : Option Nat) (st : State) (victim : Nat)
    {out : State × List Groups.Event} (h : Groups.destroyCandidate pin st victim = .ok out) :
    WindowsOptsSub st out.1 := by
  unfold Groups.destroyCandidate at h
  cases hs : sessionById st victim with
  | none => simp [hs] at h; cases h; exact .refl st
  | some s =>
    simp only [hs] at h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst out
      exact destroyMember_windowsOptsSub st s pin

theorem destroyGroup_windowsOptsSub (st : State) (s : Session) (pin : Option Nat)
    {out : State × List Groups.Event} (h : Groups.destroyGroup st s pin = .ok out) :
    WindowsOptsSub st out.1 := by
  unfold Groups.destroyGroup at h
  have loop (ps : List Session) (acc : State × List Groups.Event) (ha : WindowsOptsSub st acc.1)
      {res : State × List Groups.Event}
      (hl : ps.foldlM (fun (state, events) victim => do
        let (state, despawned) ← Groups.destroyCandidate pin state victim.id
        return (state, events ++ despawned)) acc = .ok res) : WindowsOptsSub st res.1 := by
    induction ps generalizing acc with
    | nil => cases hl; exact ha
    | cons p rest ih =>
      rw [List.foldlM_cons] at hl
      cases hc : Groups.destroyCandidate pin acc.1 p.id with
      | error e => simp [hc, bind, Except.bind] at hl
      | ok d =>
        simp only [hc, bind, Except.bind, pure, Except.pure] at hl
        exact ih (d.1, acc.2 ++ d.2)
          (ha.trans (destroyCandidate_windowsOptsSub pin acc.1 p.id (out := d) hc)) hl
  exact loop _ (st, []) (.refl st) h

theorem detachLink_windowsOptsSub (st : State) (s : Session) (l : Winlink) (pin : Option Nat)
    {out : State × List Groups.Event} (h : Groups.detachLink st s l pin = .ok out) :
    WindowsOptsSub st out.1 := by
  unfold Groups.detachLink at h
  split at h
  · exact destroyGroup_windowsOptsSub st s pin h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst out
    have hDet : WindowsOptsSub st (Groups.detachedSlot st s l pin).1 := by
      unfold Groups.detachedSlot
      have hBase : WindowsOptsSub st (Sessions.detach st s l pin).1 := by
        unfold Sessions.detach
        split
        · unfold Sessions.destroySession
          have loop (ls : List Winlink) (acc : State × List String) (ha : WindowsOptsSub st acc.1) :
              WindowsOptsSub st (ls.foldl (fun (state, events) link =>
                let linkedLater := ((Sessions.sessionLinkOrder s).dropWhile (·.index != link.index)).drop 1
                let linkPin := if linkedLater.any (·.window == link.window) then some link.window else pin
                let (state, close) := Sessions.releaseWindow state link.window linkPin
                (state, events ++ ["window-unlinked"] ++ close)) acc).1 := by
            induction ls generalizing acc with
            | nil => exact ha
            | cons lk rest ih =>
              rw [List.foldl_cons]
              exact ih _ (ha.trans (releaseWindow_windowsOptsSub acc.1 lk.window _))
          exact loop _ _ (.refl st)
        · dsimp only
          have hSel : WindowsOptsSub st (if s.current == l.index then
              match ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true).filter (· != l.index) with
              | some idx => Sessions.select st s idx
              | none => (st, s, [])
            else (st, s, [])).1 := by
            split
            · cases ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true).filter (· != l.index) with
              | none => exact .refl st
              | some idx => unfold Sessions.select; dsimp only; split <;> exact .refl st
            · exact .refl st
          exact hSel.trans (releaseWindow_windowsOptsSub _ l.window pin)
      cases hD : Sessions.detach st s l pin with
      | mk st1 evs1 =>
        rw [hD] at hBase
        dsimp only
        have clrEq (a : State) (o : Option Winlink) :
            WindowsOptsSub a (o.elim a fun current => Groups.clearAlertsOn a current.window) := by
          cases o <;> exact .refl a
        exact hBase.trans (clrEq _ _)
    cases hDS : Groups.detachedSlot st s l pin with
    | mk st1 evs1 =>
      rw [hDS] at hDet
      dsimp only
      exact hDet.trans (syncFrom_windowsOptsSub st1 s.id pin)

theorem renumberOne_windowsOptsSub (g : Given) (st : State) (s : Session) :
    WindowsOptsSub st (Groups.renumberOne g st s) := by
  unfold Groups.renumberOne
  dsimp only
  split
  · exact .refl st
  · have hRen : WindowsOptsSub st (Sessions.renumber g st s) := by
      unfold Sessions.renumber; dsimp only; split <;> exact .refl st
    cases sessionById (Sessions.renumber g st s) s.id with
    | none => exact hRen
    | some _ => exact hRen

theorem renumberGroup_windowsOptsSub (g : Given) (st : State) (sid : Nat) :
    WindowsOptsSub st (Groups.renumberGroup g st sid) := by
  unfold Groups.renumberGroup
  cases sessionById st sid with
  | none => exact .refl st
  | some s =>
    dsimp only
    split
    · exact .refl st
    · have loop (ps : List Session) (acc : State) (ha : WindowsOptsSub st acc) :
          WindowsOptsSub st (ps.foldl (Groups.renumberOne g) acc) := by
        induction ps generalizing acc with
        | nil => exact ha
        | cons p rest ih =>
          rw [List.foldl_cons]
          exact ih _ (ha.trans (renumberOne_windowsOptsSub g acc p))
      exact loop _ st (.refl st)

theorem killHosted_windowsOptsSub (wid sid : Nat) (pin : Option Nat) (n : Nat) (st : State)
    {out : State × List Groups.Event} (h : Groups.killHosted wid sid pin none n st = .ok out) :
    WindowsOptsSub st out.1 := by
  induction n generalizing st out with
  | zero =>
    unfold Groups.killHosted at h
    cases h
    exact .refl st
  | succ n ih =>
    unfold Groups.killHosted at h
    cases hs : sessionById st sid with
    | none => simp [hs] at h; cases h; exact .refl st
    | some s =>
      simp only [hs] at h
      cases hl : s.links.find? (·.window == wid) with
      | none => simp [hl] at h; cases h; exact .refl st
      | some link =>
        simp only [hl] at h
        cases hd : Groups.detachLink st s link pin with
        | error e => simp [hd, bind, Except.bind] at h
        | ok d =>
          simp only [hd, bind, Except.bind] at h
          cases hk : Groups.killHosted wid sid pin none n d.1 with
          | error e => simp [hk] at h
          | ok later =>
            simp only [hk, pure, Except.pure, Except.ok.injEq] at h
            subst out
            exact (detachLink_windowsOptsSub st s link pin hd).trans (ih d.1 (out := later) hk)

theorem killWindowId_windowsOptsSub (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    {out : State × List Groups.Event} (h : Groups.killWindowId g st wid rekey = .ok out) :
    WindowsOptsSub st out.1 := by
  unfold Groups.killWindowId at h
  have loop (ss : List Session) (acc : State × List Groups.Event) (ha : WindowsOptsSub st acc.1)
      {res : State × List Groups.Event}
      (hl : ss.foldlM (fun acc s => (Groups.killWindowVisit wid acc s).map (Groups.rekeyVisited g rekey)) acc = .ok res) :
      WindowsOptsSub st res.1 := by
    induction ss generalizing acc with
    | nil => cases hl; exact ha
    | cons s rest ih =>
      rw [List.foldlM_cons] at hl
      cases hv : Groups.killWindowVisit wid acc s with
      | error e => simp [hv, Except.map, bind, Except.bind] at hl
      | ok stage =>
        simp only [hv, Except.map, bind, Except.bind] at hl
        have hVisit : WindowsOptsSub acc.1 stage.1 := by
          unfold Groups.killWindowVisit at hv
          cases hf : sessionById acc.1 s.id with
          | none => simp [hf] at hv; cases hv; exact .refl acc.1
          | some live =>
            simp only [hf] at hv
            split at hv
            · cases hv; exact .refl acc.1
            · cases hk : Groups.killHosted wid live.id (some wid) none live.links.length acc.1 with
              | error e => simp [hk, bind, Except.bind] at hv
              | ok k =>
                simp only [hk, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hv
                subst stage
                exact killHosted_windowsOptsSub wid live.id (some wid) live.links.length acc.1 hk
        have hRekey : WindowsOptsSub stage.1 (Groups.rekeyVisited g rekey stage).1 := by
          unfold Groups.rekeyVisited
          cases rekey with
          | false => exact .refl stage.1
          | true =>
            cases stage.2.2 with
            | none => exact .refl stage.1
            | some sid => exact renumberGroup_windowsOptsSub g stage.1 sid
        exact ih _ ((ha.trans hVisit).trans hRekey) hl
  cases hFold : st.sessions.foldlM (fun acc s => (Groups.killWindowVisit wid acc s).map (Groups.rekeyVisited g rekey)) (st, []) with
  | error e => simp [hFold, bind, Except.bind] at h
  | ok res =>
    simp only [hFold, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst out
    exact (loop st.sessions (st, []) (.refl st) hFold).trans (releaseWindow_windowsOptsSub res.1 wid none)

theorem killPaneGrouped_singleton_invariants (g h : Given) {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window}
    (target : zoomTarget h st inv cmd 't' .pane = some (t, w))
    (solo : w.panes.length = 1)
    (wf : WellFormed st) (hgok : Groups.GroupsOK st) (hsync : Groups.Synchronized st)
    (hsafe : Groups.SafeGroupedKill h st)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) :
    WellFormed (killPaneGrouped none h st inv cmd).state ∧
      FloatingOKState (killPaneGrouped none h st inv cmd).state ∧
      ZoomOKState g (killPaneGrouped none h st inv cmd).state ∧
      AllTiled (killPaneGrouped none h st inv cmd).state := by
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp solo
  unfold zoomTarget targetWindow at target
  cases hres : resolveTarget h st inv (flag cmd 't') .pane {} with
  | failed _ _ _ => simp [hres] at target
  | fatal => simp [hres] at target
  | found s =>
    simp only [hres, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      Prod.mk.injEq] at target
    obtain ⟨w', hw', htEq, hwEq⟩ := target
    subst htEq
    subst hwEq
    unfold killPaneGrouped withWindow withTarget
    simp only [hres]
    rw [show targetWindow st s = some w' from Option.bind_eq_some_iff.mpr hw']
    dsimp only
    by_cases hfa : (has cmd 'f' && !has cmd 'a') = true
    · simp [hfa, message]; exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
    · simp only [hfa, Bool.false_eq_true, ite_false]
      cases ht : s.pane with
      | none => simp [message]; exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
      | some id =>
        dsimp only
        cases hpi : paneIn w' id with
        | none => simp [silentError]; exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
        | some q =>
          have hqMem : q ∈ w'.panes := paneIn_mem hpi
          have hqId : q.id = id := paneIn_id hpi
          rw [hp, List.mem_singleton] at hqMem
          have hidEq : id = p.id := hqId.symm.trans (congrArg Pane.id hqMem)
          subst hidEq
          simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
          cases ha : has cmd 'a' with
          | true =>
            simp only [ite_true]
            rw [killOthers_singleton_state h st inv s w' p (flag cmd 'f') hp]
            exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false, hp, List.length_singleton, beq_self_eq_true,
              ite_true]
            have killed := Groups.killWindowId_safe h st w'.id true
              (Groups.live_nil wf hgok) hsync hsafe
            cases res : Groups.killWindowId h st w'.id true with
            | error failed =>
              rw [res] at killed
              obtain ⟨_, _, rfl⟩ := killed
              exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
            | ok pair =>
              rw [res] at killed
              have hsub := killWindowId_windowsOptsSub h st w'.id true res
              have ⟨hfl, hzm, htl⟩ := hsub.invariants beforeFl beforeZoom beforeTiled
              exact ⟨killed.1.1.close, hfl, hzm, htl⟩

theorem killPaneForGroups_singleton_invariants (g h : Given) {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window}
    (target : zoomTarget h st inv cmd 't' .pane = some (t, w))
    (solo : w.panes.length = 1) (live : w ∈ st.windows)
    (wf : WellFormed st)
    (grouped : st.sessions.any (·.group.isSome) = true →
      Groups.GroupsOK st ∧ Groups.Synchronized st ∧ Groups.SafeGroupedKill h st)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) :
    WellFormed (killPaneForGroups none h st inv cmd).state ∧
      FloatingOKState (killPaneForGroups none h st inv cmd).state ∧
      ZoomOKState g (killPaneForGroups none h st inv cmd).state ∧
      AllTiled (killPaneForGroups none h st inv cmd).state := by
  unfold killPaneForGroups
  by_cases hG : st.sessions.any (·.group.isSome) = true
  · simp only [hG, ite_true]
    obtain ⟨hgok, hsync, hsafe⟩ := grouped hG
    exact killPaneGrouped_singleton_invariants g h target solo wf hgok hsync hsafe
      beforeFl beforeZoom beforeTiled
  · simp only [hG, Bool.false_eq_true, ite_false]
    exact killPane_singleton_invariants g h target solo live wf beforeFl beforeZoom beforeTiled

theorem removeFloatMetadata_spec {l l' : Floating.Layout} {ids : List Nat} {id : Nat}
    (hrem : removeFloatMetadata l id = some l')
    (hown : l.root.owned.Perm ids) (hnd : l.root.owned.Nodup)
    (hstack : l.zOrder.Perm ids) (hbd : l.root.Bounded)
    (htiled : ∀ c, l.root.tiles = some c → WF c) (hfits : l.root.geometryFits = true)
    (hdims : 1 ≤ l.width ∧ 1 ≤ l.height) :
    l'.root.owned.Perm (ids.filter (· != id)) ∧
      l'.root.owned.Nodup ∧
      l'.zOrder.Perm (ids.filter (· != id)) ∧
      l'.root.Bounded ∧
      (∀ c, l'.root.tiles = some c → WF c) ∧
      l'.root.geometryFits = true ∧
      l'.live = none ∧
      (1 ≤ l'.width ∧ 1 ≤ l'.height) := by
  unfold removeFloatMetadata at hrem
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hrem
  obtain ⟨root', hclose, rfl⟩ := hrem
  have hpos := Floating.Tree.wf_tiles_pos l.root htiled
  have hcls := Floating.Tree.close_spec hclose hfits hpos hbd hnd
  have hidsNd : ids.Nodup := hown.nodup_iff.mp hnd
  have herase : ids.erase id = ids.filter (· != id) := hidsNd.erase_eq_filter (a := id)
  have hownPerm : root'.owned.Perm (ids.filter (· != id)) := by
    rw [hcls.1, ← hnd.erase_eq_filter (a := id), ← herase]
    exact hown.erase id
  have hstackPerm : (l.zOrder.erase id).Perm (ids.filter (· != id)) := by
    rw [← herase]
    exact hstack.erase id
  refine ⟨hownPerm, hcls.2.2.1, hstackPerm, hcls.2.2.2.2.2.1,
    hcls.2.2.2.2.2.2.1, hcls.2.2.2.1, rfl, hdims⟩

theorem removeTiledPane_spec {w after : Window} {id : Nat}
    (hv : w.Valid) (hnd : (w.panes.map Pane.id).Nodup) (hwf : WF w.layout.root)
    (hrem : (w.panes.map Pane.id).filter (· != id) ≠ [])
    (h : removeTiledPane w id = some after) :
    after.id = w.id ∧ after.Valid ∧
      after.panes.map Pane.id = (w.panes.map Pane.id).filter (· != id) ∧
      WF after.layout.root := by
  have hvA := (removeTiledPane_valid hv hnd hrem h).1
  unfold removeTiledPane at h
  cases hkx : w.layout.exec (.kill id) with
  | noop => simp [hkx] at h
  | undefined => simp [hkx] at h
  | done lo =>
    simp only [hkx, Option.some.injEq] at h
    subst after
    unfold Layout.exec Layout.ofOption at hkx
    cases hcell : Tmuxspec.kill id w.layout.root with
    | none => simp [hcell] at hkx
    | some r =>
      simp only [hcell, Option.map_some] at hkx
      injection hkx with hlo
      subst hlo
      have hids : (withRemovedLayout w { w.layout with root := r, paneOrder := some (w.layout.paneIds.filter (· != id)) }
          id (w.focus.step w.layout (.kill id) false
            { w.layout with root := r, paneOrder := some (w.layout.paneIds.filter (· != id)) })).panes.map Pane.id =
          (w.panes.map Pane.id).filter (· != id) := by
        exact (List.filter_map (f := Pane.id) (p := (· != id)) (l := w.panes)).symm
      exact ⟨rfl, hvA, hids, (kill_spec w.layout.root hwf r hcell).1⟩

theorem removeFromMixed_invariants {g : Given} {st next : State} {w : Window}
    {l : Floating.Layout} {id : Nat} {status : Int} {events : List String}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st)
    (hrem : (w.panes.map Pane.id).filter (· != id) ≠ [])
    (hstep : removeFromMixed st w l id status = some (next, events)) :
    WellFormed next ∧ FloatingOKState next ∧ ZoomOKState g next ∧ AllTiled next ∧
      ∃ w' l', windowById next w.id = some w' ∧ w' ∈ next.windows ∧
        w'.floating = some l' ∧
        w'.panes.map Pane.id = (w.panes.map Pane.id).filter (· != id) ∧
        w'.zoom = none := by
  unfold removeFromMixed at hstep
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hstep
  obtain ⟨l', hl', ⟨st1, ev1⟩, hkill, changed, hfind1, rfl, _⟩ := hstep
  have hwf1 : WellFormed st1 := killFromWindow_wellFormed wf live hrem hkill
  have hchangedMem : changed ∈ st1.windows := List.mem_of_find?_eq_some hfind1
  have hflW := beforeFl w live
  let base := (mixedUnzoom w l).floating.getD l
  have hbaseProps := mixedUnzoom_floating_props data hflW
  have hownW : base.root.owned.Perm (w.panes.map Pane.id) := by
    rw [Floating.Tree.owned_eq_classes, hbaseProps.2.1]; exact hflW.members l data
  have hndRoot : base.root.owned.Nodup := by
    rw [Floating.Tree.owned_eq_classes, hbaseProps.2.1]; exact hflW.unique l data
  have hl'Spec := removeFloatMetadata_spec hl' hownW hndRoot
    (hbaseProps.2.2.2.2.2.2.1.trans (hflW.stack l data))
    hbaseProps.2.2.2.2.1 (fun c hc => hflW.tiled l data c (hbaseProps.2.2.1 ▸ hc))
    hbaseProps.2.2.2.1
    (by rw [hbaseProps.2.2.2.2.2.2.2.1, hbaseProps.2.2.2.2.2.2.2.2]; exact hflW.dimensions l data)
  unfold killFromWindow at hkill
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hkill
  obtain ⟨after, hremove, hst1Eq, _⟩ := hkill
  subst st1
  have ⟨hafterId, _, hafterIds, hafterWf⟩ :=
    removeTiledPane_spec (wf.windowsValid w live) (windowPaneIds_unique wf live)
      (beforeTiled w live) hrem hremove
  have hafterIn : after ∈ (replaceWindow (clearPaneMark st id) after).windows :=
    List.mem_map.mpr ⟨w, live, by simp [hafterId]⟩
  have hchangedEq : changed = after :=
    same_of_mem_nodup_map hwf1.windowIds hchangedMem hafterIn
      ((windowById_key hfind1).trans hafterId.symm)
  subst changed
  let adj : Window := if l.modal == some id then
      match l.modalLast with
      | some old =>
        if (paneIn after old).isSome then
          { after with focus := ⟨old, after.focus.last.erase old⟩ }
        else after
      | none => after
    else after
  have hadjId : adj.id = after.id := by
    dsimp only [adj]
    split
    · cases hml : l.modalLast with
      | none => rfl
      | some old =>
        simp only [hml]
        cases (paneIn after old).isSome <;> rfl
    · rfl
  have hadjPanes : adj.panes = after.panes := by
    dsimp only [adj]
    split
    · cases hml : l.modalLast with
      | none => rfl
      | some old =>
        simp only [hml]
        cases (paneIn after old).isSome <;> rfl
    · rfl
  have hadjLayout : adj.layout = after.layout := by
    dsimp only [adj]
    split
    · cases hml : l.modalLast with
      | none => rfl
      | some old =>
        simp only [hml]
        cases (paneIn after old).isSome <;> rfl
    · rfl
  have hadjValid : adj.Valid := by
    have hv := hwf1.windowsValid after hchangedMem
    dsimp only [adj]
    split
    · cases hml : l.modalLast with
      | none => simpa [hml] using hv
      | some old =>
        simp only [hml]
        cases hpi : paneIn after old with
        | none => simpa [hpi] using hv
        | some p =>
          simp only [hpi, Option.isSome_some, ite_true]
          have hpMem : old ∈ after.panes.map Pane.id :=
            List.mem_map.mpr ⟨p, paneIn_mem hpi, paneIn_id hpi⟩
          have hlastNd : (after.focus.last.erase old).Nodup := hv.lastPanes.1.erase old
          have hlastSub : ∀ u ∈ after.focus.last.erase old, u ∈ after.panes.map Pane.id :=
            fun u hu => hv.lastPanes.2 u (List.mem_of_mem_erase hu)
          exact { hv with
            activePane := hpMem
            lastPanes := ⟨hlastNd, hlastSub⟩ }
    · exact hv
  let finalWin : Window := { unzoom adj with floating := some (l'.fixStatus status) }
  have hfinId : finalWin.id = after.id := hadjId
  have hfinValid : finalWin.Valid := { hadjValid with }
  have hfinIds : finalWin.panes.map Pane.id = after.panes.map Pane.id :=
    congrArg (List.map Pane.id) hadjPanes
  have hfinLayout : finalWin.layout.root = after.layout.root := congrArg Layout.root hadjLayout
  have hpres := replace_metadata_of_mem hwf1 hchangedMem hfinId hfinValid hfinIds hfinLayout.symm
  let stFin : State := replaceWindow
    { replaceWindow (clearPaneMark st id) after with
      options := Options.options_free (replaceWindow (clearPaneMark st id) after).options (.pane id) }
    finalWin
  have hwfFin : WellFormed stFin := hpres.wf hwf1
  have hflFinW : FloatingOK finalWin := by
    constructor <;> intro stored hst <;>
      simp only [finalWin, Option.some.injEq] at hst <;> subst stored
    · rw [← Floating.Tree.owned_eq_classes, hfinIds, hafterIds]
      exact hl'Spec.1
    · rw [← Floating.Tree.owned_eq_classes]
      exact hl'Spec.2.1
    · rw [hfinIds, hafterIds]
      exact hl'Spec.2.2.1
    · exact hl'Spec.2.2.2.1
    · intro tree hlive
      simp [Floating.Layout.fixStatus, hl'Spec.2.2.2.2.2.2.1] at hlive
    · exact hl'Spec.2.2.2.2.1
    · exact hl'Spec.2.2.2.2.2.1
    · exact hl'Spec.2.2.2.2.2.2.2
  have hflFin : FloatingOKState stFin := by
    intro u hu
    obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
    change (if old.id == finalWin.id then finalWin else old) = u at eq
    split at eq
    · exact eq ▸ hflFinW
    · subst eq
      rename_i hneWin
      simp only [replaceWindow, clearPaneMark, List.mem_map] at oldMem
      obtain ⟨orig, origMem, eq2⟩ := oldMem
      split at eq2
      · subst eq2
        exact absurd (by simp [hfinId]) hneWin
      · subst eq2
        exact beforeFl orig origMem
  have hzmFin : ZoomOKState g stFin := by
    intro u hu
    obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
    change (if old.id == finalWin.id then finalWin else old) = u at eq
    split at eq
    · subst eq
      intro cache hit
      simp [finalWin, unzoom] at hit
    · subst eq
      rename_i hneWin
      simp only [replaceWindow, clearPaneMark, List.mem_map] at oldMem
      obtain ⟨orig, origMem, eq2⟩ := oldMem
      split at eq2
      · subst eq2
        exact absurd (by simp [hfinId]) hneWin
      · subst eq2
        have hps : Formats.paneStatus (zoomContext g) stFin orig =
            Formats.paneStatus (zoomContext g) st orig := by
          have h1 : Formats.paneStatus (zoomContext g) stFin orig =
              Formats.paneStatus (zoomContext g) { st with options := Options.options_free st.options (.pane id) } orig := by
            apply paneStatus_windowTree_eq <;> rfl
          exact h1.trans (paneStatus_freePane (zoomContext g) st orig id)
        exact zoomOK_paneStatus_frame hps.symm (beforeZoom orig origMem)
  have htiled1 : AllTiled
      { replaceWindow (clearPaneMark st id) after with
        options := Options.options_free (replaceWindow (clearPaneMark st id) after).options (.pane id) } := by
    intro u hu
    simp only [replaceWindow, clearPaneMark, List.mem_map] at hu
    obtain ⟨orig, origMem, eq⟩ := hu
    split at eq
    · exact eq ▸ hafterWf
    · exact eq ▸ beforeTiled orig origMem
  have htiledFin : AllTiled stFin := hpres.geometry.allTiled htiled1
  have hfinIn : finalWin ∈ stFin.windows :=
    List.mem_map.mpr ⟨after, hchangedMem, by simp [hfinId]⟩
  have hfinFind : windowById stFin w.id = some finalWin := by
    rw [← hafterId, ← hfinId]
    exact windowById_of_mem hwfFin hfinIn
  exact ⟨hwfFin, hflFin, hzmFin, htiledFin, finalWin, l'.fixStatus status, hfinFind, hfinIn, rfl,
    hfinIds.trans hafterIds, rfl⟩

def killMixedLoop (h : Given) (orig : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (wid : Nat) (acc : State × List String) :
    List Pane → Except Step (State × List String)
  | [] => .ok acc
  | p :: rest =>
    match (if let some format := flag cmd 'f' then
        match h.expand acc.1 { inv with client := none } (paneTarget t p.id) format with
        | some value => Except.ok (formatTrue value)
        | none => Except.error (outside orig "kill-pane filter format")
      else Except.ok true) with
    | .error s => .error s
    | .ok false => killMixedLoop h orig inv cmd t wid acc rest
    | .ok true =>
      match windowById acc.1 wid with
      | none => .error (silentError orig)
      | some old =>
        match old.floating with
        | none => .error (silentError orig)
        | some layout =>
          match removeFromMixed acc.1 old layout p.id
              (Formats.paneStatus (zoomContext h) acc.1 old) with
          | none => .error (outside orig "kill mixed layout")
          | some (updated, notes) =>
            killMixedLoop h orig inv cmd t wid (updated, acc.2 ++ notes) rest

def KillTargetOK (st : State) (wid : Nat) (targets : List Pane) (keep : Option Nat) : Prop :=
  ∃ w l, windowById st wid = some w ∧ w ∈ st.windows ∧ w.floating = some l ∧
    (∀ p ∈ targets, p.id ∈ w.panes.map Pane.id) ∧
    (match keep with
     | some k => k ∈ w.panes.map Pane.id ∧ ∀ p ∈ targets, p.id ≠ k
     | none => targets.length < w.panes.length)

theorem killMixedLoop_invariants {g h : Given} {orig st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {wid : Nat} (evs : List String)
    (targets : List Pane) (keep : Option Nat)
    (horig : WellFormed orig ∧ FloatingOKState orig ∧ ZoomOKState g orig ∧ AllTiled orig)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st)
    (hwin : KillTargetOK st wid targets keep)
    (hndT : (targets.map Pane.id).Nodup) :
    match killMixedLoop h orig inv cmd t wid (st, evs) targets with
    | .error step => WellFormed step.state ∧ FloatingOKState step.state ∧
        ZoomOKState g step.state ∧ AllTiled step.state
    | .ok (out, _) => WellFormed out ∧ FloatingOKState out ∧
        ZoomOKState g out ∧ AllTiled out := by
  induction targets generalizing st evs with
  | nil => exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hndT
    obtain ⟨w, l, hfind, hmem, hfl, hsub, hkeep⟩ := hwin
    have hwinSkip : KillTargetOK st wid rest keep := by
      refine ⟨w, l, hfind, hmem, hfl, fun q hq => hsub q (List.mem_cons_of_mem _ hq), ?_⟩
      cases keep with
      | some k => exact ⟨hkeep.1, fun q hq => hkeep.2 q (List.mem_cons_of_mem _ hq)⟩
      | none => simp only [List.length_cons] at hkeep; omega
    have hstepTrue :
        match (match windowById st wid with
          | none => Except.error (silentError orig)
          | some old =>
            match old.floating with
            | none => Except.error (silentError orig)
            | some layout =>
              match removeFromMixed st old layout p.id
                  (Formats.paneStatus (zoomContext h) st old) with
              | none => Except.error (outside orig "kill mixed layout")
              | some (updated, notes) =>
                killMixedLoop h orig inv cmd t wid (updated, evs ++ notes) rest) with
        | .error step => WellFormed step.state ∧ FloatingOKState step.state ∧
            ZoomOKState g step.state ∧ AllTiled step.state
        | .ok (out, _) => WellFormed out ∧ FloatingOKState out ∧
            ZoomOKState g out ∧ AllTiled out := by
      simp only [hfind, hfl]
      have hpMem : p.id ∈ w.panes.map Pane.id := hsub p (by simp)
      have hrem : (w.panes.map Pane.id).filter (· != p.id) ≠ [] := by
        cases keep with
        | some k =>
          intro he
          have hkne : k ≠ p.id := (hkeep.2 p (by simp)).symm
          have hkin : k ∈ (w.panes.map Pane.id).filter (· != p.id) :=
            List.mem_filter.mpr ⟨hkeep.1, bne_iff_ne.mpr hkne⟩
          rw [he] at hkin; cases hkin
        | none =>
          intro he
          have hndW := windowPaneIds_unique wf hmem
          have hperm := List.perm_cons_erase hpMem
          rw [hndW.erase_eq_filter, he] at hperm
          have hlen := hperm.length_eq
          simp only [List.length_cons, List.length_map, List.length_nil] at hlen hkeep
          omega
      cases hrm : removeFromMixed st w l p.id (Formats.paneStatus (zoomContext h) st w) with
      | none => exact horig
      | some pair =>
        obtain ⟨updated, notes⟩ := pair
        have hstep := removeFromMixed_invariants wf hmem hfl beforeFl beforeZoom beforeTiled
          hrem hrm
        obtain ⟨hwfU, hflU, hzmU, htiledU, w', l', hfindU, hmemU, hflW', hidsU, _⟩ := hstep
        have hwidEq : w.id = wid := windowById_key hfind
        rw [hwidEq] at hfindU
        have hwin' : KillTargetOK updated wid rest keep := by
          refine ⟨w', l', hfindU, hmemU, hflW', ?_, ?_⟩
          · intro q hq
            rw [hidsU]
            have hqne : q.id ≠ p.id := fun heq =>
              hndT.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
            exact List.mem_filter.mpr ⟨hsub q (List.mem_cons_of_mem _ hq), bne_iff_ne.mpr hqne⟩
          · cases keep with
            | some k =>
              refine ⟨?_, fun q hq => hkeep.2 q (List.mem_cons_of_mem _ hq)⟩
              rw [hidsU]
              exact List.mem_filter.mpr ⟨hkeep.1, bne_iff_ne.mpr (hkeep.2 p (by simp)).symm⟩
            | none =>
              have hndW := windowPaneIds_unique wf hmem
              have hperm := List.perm_cons_erase hpMem
              rw [hndW.erase_eq_filter] at hperm
              have hlen := hperm.length_eq
              have hlen' : w'.panes.length = ((w.panes.map Pane.id).filter (· != p.id)).length := by
                rw [← hidsU, List.length_map]
              simp only [List.length_cons, List.length_map] at hlen hkeep
              omega
        exact ih (evs ++ notes) hwfU hflU hzmU htiledU hwin' hndT.2
    unfold killMixedLoop
    cases hf : flag cmd 'f' with
    | none => simpa [hf] using hstepTrue
    | some fmt =>
      cases hexp : h.expand st { inv with client := none } (paneTarget t p.id) fmt with
      | none => simp only [hf, hexp]; exact horig
      | some val =>
        cases hpass : formatTrue val with
        | false =>
          simp only [hf, hexp, hpass]
          exact ih evs wf beforeFl beforeZoom beforeTiled hwinSkip hndT.2
        | true => simpa [hf, hexp, hpass] using hstepTrue

theorem replaceWindow_self_of_mem {st : State} {w : Window}
    (wf : WellFormed st) (live : w ∈ st.windows) :
    replaceWindow st w = st := by
  cases st with
  | mk ss ws cs o m ns nw np nap foz =>
    simp only [replaceWindow]
    congr 1
    have hnd := wf.windowIds
    dsimp only at hnd live
    have hmapSelf (xs : List Window) (hndX : (xs.map Window.id).Nodup) (hmem : w ∈ xs) :
        xs.map (fun u => if u.id == w.id then w else u) = xs := by
      induction xs with
      | nil => cases hmem
      | cons x rest ih =>
        simp only [List.map_cons, List.nodup_cons] at hndX
        simp only [List.map_cons]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · simp only [beq_self_eq_true, ite_true]
          congr 1
          have hrestId (ys : List Window) (hnot : w.id ∉ ys.map Window.id) :
              ys.map (fun u => if u.id == w.id then w else u) = ys := by
            induction ys with
            | nil => rfl
            | cons y zs ihy =>
              simp only [List.map_cons, List.mem_cons, not_or] at hnot
              have hbf : (y.id == w.id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hnot.1)
              simp only [List.map_cons, hbf, Bool.false_eq_true, ite_false, ihy hnot.2]
          exact hrestId rest hndX.1
        · have hne : x.id ≠ w.id := fun heq => hndX.1 (heq ▸ List.mem_map.mpr ⟨w, hrest, rfl⟩)
          have hbf : (x.id == w.id) = false := beq_eq_false_iff_ne.mpr hne
          simp only [hbf, Bool.false_eq_true, ite_false, ih hndX.2 hrest]
    exact hmapSelf ws hnd live

theorem mixedZoom_state_replace_invariants {g h : Given} {st : State} {w : Window}
    {l : Floating.Layout} {id : Nat}
    (hg : zoomContext h = zoomContext g)
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    let out := replaceWindow st (mixedZoom h st w l id)
    WellFormed out ∧ FloatingOKState out ∧ ZoomOKState g out ∧ AllTiled out := by
  by_cases hle : w.panes.length ≤ 1
  · have hsame : mixedZoom h st w l id = w := by simp [mixedZoom, hle]
    simp only [hsame, replaceWindow_self_of_mem wf live]
    exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  · have hmany : 1 < w.panes.length := by omega
    have hzm := mixedZoom_window_invariants (g := h) (id := id) (kept := []) wf live data
      (beforeFl w live) (beforeTiled w live) hmany
    have hpres := replace_metadata_of_mem wf live (mixedZoom_id h st w l id (kept := []))
      (mixedZoom_valid h st w l id (kept := []) (wf.windowsValid w live))
      (congrArg (List.map Pane.id) (mixedZoom_ids h st w l id (kept := [])))
      (congrArg Layout.root (mixedZoom_layout h st w l id (kept := []))).symm
    refine ⟨hpres.wf wf, ?_, ?_, hpres.geometry.allTiled beforeTiled⟩
    · intro u hu
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
      change (if old.id == (mixedZoom h st w l id).id then mixedZoom h st w l id else old) = u at eq
      split at eq
      · exact eq ▸ hzm.1
      · exact eq ▸ beforeFl old oldMem
    · intro u hu
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
      change (if old.id == (mixedZoom h st w l id).id then mixedZoom h st w l id else old) = u at eq
      split at eq
      · exact eq ▸ zoomOK_options_frame hg rfl hzm.2
      · exact eq ▸ zoomOK_options_frame rfl rfl (beforeZoom old oldMem)

theorem killMixed_invariants {g h : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (hg : zoomContext h = zoomContext g)
    (target : zoomTarget h st inv cmd 't' .pane = some (t, w))
    (data : w.floating = some l) (live : w ∈ st.windows)
    (inWin : id ∈ w.panes.map Pane.id)
    (wf : WellFormed st)
    (grouped : st.sessions.any (·.group.isSome) = true →
      Groups.GroupsOK st ∧ Groups.Synchronized st ∧ Groups.SafeGroupedKill h st)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) :
    WellFormed (killMixed h st inv cmd t w id).state ∧
      FloatingOKState (killMixed h st inv cmd t w id).state ∧
      ZoomOKState g (killMixed h st inv cmd t w id).state ∧
      AllTiled (killMixed h st inv cmd t w id).state := by
  unfold killMixed
  simp only [Id.run, Pure.pure]
  by_cases hfa : (has cmd 'f' && !has cmd 'a') = true
  · simp [hfa, message]; exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  · simp only [hfa, Bool.false_eq_true, ite_false]
    by_cases hlen : w.panes.length = 1
    · simp only [hlen, beq_self_eq_true, ite_true]
      exact killPaneForGroups_singleton_invariants g h target hlen live wf grouped beforeFl beforeZoom beforeTiled
    · have hbf : (w.panes.length == 1) = false := beq_eq_false_iff_ne.mpr hlen
      simp only [hbf, Bool.false_eq_true, ite_false]
      have hposLen : 1 < w.panes.length := by
        obtain ⟨p, hp, _⟩ := List.mem_map.mp inWin
        have := List.length_pos_of_mem hp
        omega
      let targets := if has cmd 'a' then w.panes.filter (·.id != id) else w.panes.filter (·.id == id)
      let keep : Option Nat := if has cmd 'a' then some id else none
      have hndW := windowPaneIds_unique wf live
      have hndT : (targets.map Pane.id).Nodup := by
        have hmapFilt (pred : Nat → Bool) :
            (w.panes.filter (fun p => pred p.id)).map Pane.id =
              (w.panes.map Pane.id).filter pred := by
          induction w.panes with
          | nil => rfl
          | cons q qs ih =>
            simp only [List.filter_cons, List.map_cons]
            cases pred q.id <;> simp [ih]
        dsimp only [targets]
        split
        · rw [hmapFilt (· != id)]; exact hndW.filter _
        · rw [hmapFilt (· == id)]; exact hndW.filter _
      let initial := killMixedStart h st cmd w.id
      have startOK : WellFormed initial ∧ FloatingOKState initial ∧ ZoomOKState g initial ∧ AllTiled initial := by
        unfold initial killMixedStart
        split
        · exact unzoomMixedAt_invariants h w.id wf beforeFl beforeZoom beforeTiled
        · exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
      have hwin : KillTargetOK initial w.id targets keep := by
        obtain ⟨plain, layout, found, stored, panes⟩ := killMixedStart_lookup h wf live data cmd
        refine ⟨plain, layout, found, List.mem_of_find?_eq_some found, stored, ?_, ?_⟩
        all_goals rw [panes]
        · intro p hp
          dsimp only [targets] at hp
          split at hp
          · exact List.mem_map_of_mem (List.mem_filter.mp hp).1
          · exact List.mem_map_of_mem (List.mem_filter.mp hp).1
        · dsimp only [keep, targets]
          cases ha : has cmd 'a' with
          | true =>
            simp only [ite_true]
            exact ⟨inWin, fun p hp => bne_iff_ne.mp (List.mem_filter.mp hp).2⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have hle1 : (w.panes.filter (·.id == id)).length ≤ 1 := by
              have hmap : ((w.panes.filter (·.id == id)).map Pane.id).length =
                  (w.panes.filter (·.id == id)).length := List.length_map ..
              rw [← hmap]
              have hsub : ∀ x ∈ (w.panes.filter (·.id == id)).map Pane.id, x = id := by
                intro x hx
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
                exact beq_iff_eq.mp (List.mem_filter.mp hq).2
              have hndF : ((w.panes.filter (·.id == id)).map Pane.id).Nodup := by
                simpa [targets, ha] using hndT
              cases hl : (w.panes.filter (·.id == id)).map Pane.id with
              | nil => simp
              | cons a as =>
                cases as with
                | nil => simp
                | cons b bs =>
                  rw [hl, List.nodup_cons] at hndF
                  have haEq : a = id := hsub a (by rw [hl]; simp)
                  have hbEq : b = id := hsub b (by rw [hl]; simp)
                  exact absurd (by rw [haEq, ← hbEq]; simp) hndF.1
            omega
      have hloop := killMixedLoop_invariants (g := g) (h := h) (orig := st) (inv := inv)
        (cmd := cmd) (t := t) (wid := w.id) [] targets keep
        ⟨wf, beforeFl, beforeZoom, beforeTiled⟩ startOK.1 startOK.2.1 startOK.2.2.1 startOK.2.2.2 hwin hndT
      let finish := fun (out : State) (events : List String) =>
        let before := w.floating.bind (·.live)
        let pushFlag := has cmd 'a' == false && w.floating.any (·.overZoom.contains id)
        let (final, rezoomed) := if pushFlag && w.zoom.isSome then
          match windowById out w.id with
          | some changed =>
            match changed.floating with
            | some l =>
              let zoomed := mixedZoom h out changed l (popZoomTarget changed l (before.map Prod.fst))
              (replaceWindow out zoomed, zoomed.zoom.isSome)
            | none => (out, false)
          | none => (out, false)
          else (out, false)
        let popEvents := if rezoomed then ["window-zoomed", "window-layout-changed"] else []
        let result := success final (events ++ popEvents ++ ["after-kill-pane"])
        { result with events := leaveZoomEvents h st w ++ result.events }
      have hfoldRel : ∀ (ps : List Pane) (acc : State × List String),
          (do
            let mut next := acc.1
            let mut events := acc.2
            for p in ps do
              let passes ← if let some format := flag cmd 'f' then
                match h.expand next { inv with client := none } (paneTarget t p.id) format with
                | some value => pure (formatTrue value)
                | none => return outside st "kill-pane filter format"
                else pure true
              if passes then
                let some old := windowById next w.id | return silentError st
                let some layout := old.floating | return silentError st
                let some (updated, notes) := removeFromMixed next old layout p.id
                  (Formats.paneStatus (zoomContext h) next old)
                  | return outside st "kill mixed layout"
                next := updated
                events := events ++ notes
            return finish next events : Id Step) =
          match killMixedLoop h st inv cmd t w.id acc ps with
          | .error step => step
          | .ok (next, events) => finish next events := by
        intro ps acc
        induction ps generalizing acc with
        | nil => rfl
        | cons p rest ihr =>
          rcases acc with ⟨cur, evs⟩
          simp only [ForIn.forIn, List.forIn'_cons, Bind.bind, Pure.pure, killMixedLoop] at ihr ⊢
          cases hf : flag cmd 'f' with
          | some fmt =>
            simp only [hf] at ihr ⊢
            cases hexp : h.expand cur { inv with client := none } (paneTarget t p.id) fmt with
            | none => simp only [hexp]
            | some val =>
              simp only [hexp]
              cases hpass : formatTrue val with
              | false =>
                simp only [hpass, Bool.false_eq_true, ite_false]
                exact ihr (cur, evs)
              | true =>
                simp only [hpass, ite_true]
                cases hfw : windowById cur w.id with
                | none => simp only [hfw]
                | some old =>
                  simp only [hfw]
                  cases hflO : old.floating with
                  | none => simp only [hflO]
                  | some lay =>
                    simp only [hflO]
                    cases hrm : removeFromMixed cur old lay p.id
                        (Formats.paneStatus (zoomContext h) cur old) with
                    | none => simp only [hrm]
                    | some pair =>
                      simp only [hrm]
                      exact ihr (pair.1, evs ++ pair.2)
          | none =>
            simp only [hf, ite_true] at ihr ⊢
            cases hfw : windowById cur w.id with
            | none => simp only [hfw]
            | some old =>
              simp only [hfw]
              cases hflO : old.floating with
              | none => simp only [hflO]
              | some lay =>
                simp only [hflO]
                cases hrm : removeFromMixed cur old lay p.id
                    (Formats.paneStatus (zoomContext h) cur old) with
                | none => simp only [hrm]
                | some pair =>
                  simp only [hrm]
                  exact ihr (pair.1, evs ++ pair.2)
      have hEq := congrArg Step.state (hfoldRel targets (initial, []))
      suffices hres :
          WellFormed (match killMixedLoop h st inv cmd t w.id (initial, []) targets with
            | .error step => step
            | .ok (out, events) => finish out events).state ∧
          FloatingOKState (match killMixedLoop h st inv cmd t w.id (initial, []) targets with
            | .error step => step
            | .ok (out, events) => finish out events).state ∧
          ZoomOKState g (match killMixedLoop h st inv cmd t w.id (initial, []) targets with
            | .error step => step
            | .ok (out, events) => finish out events).state ∧
          AllTiled (match killMixedLoop h st inv cmd t w.id (initial, []) targets with
            | .error step => step
            | .ok (out, events) => finish out events).state by
        exact hEq.symm ▸ hres
      cases hrun : killMixedLoop h st inv cmd t w.id (initial, []) targets with
      | error step =>
        rw [hrun] at hloop
        exact hloop
      | ok pair =>
        obtain ⟨out, evs⟩ := pair
        rw [hrun] at hloop
        dsimp only [finish, success]
        split
        · cases hfw : windowById out w.id with
          | none => exact hloop
          | some changed =>
            dsimp only
            cases hflC : changed.floating with
            | none => exact hloop
            | some lC =>
              exact mixedZoom_state_replace_invariants hg hloop.1 (List.mem_of_find?_eq_some hfw)
                hflC hloop.2.1 hloop.2.2.1 hloop.2.2.2
        · exact hloop

theorem runFloating_kill_invariants {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "kill-pane")
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (data : w.floating = some l) (live : w ∈ st.windows)
    (inWindow : ∀ p, t.pane = some p → p ∈ w.panes.map Pane.id)
    (wf : WellFormed st)
    (grouped : st.sessions.any (·.group.isSome) = true →
      Groups.GroupsOK st ∧ Groups.Synchronized st ∧ Groups.SafeGroupedKill g st)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let given := floatingTargetGiven g st cmd
  let id := t.pane.getD w.focus.active
  have hidMem : id ∈ w.panes.map Pane.id := by
    cases hp : t.pane with
    | none => simpa [id, hp] using (wf.windowsValid w live).activePane
    | some p => simpa [id, hp] using inWindow p hp
  have dispatch : floatTransition g st inv cmd = some (killMixed given st inv cmd t w id) := by
    simp [floatTransition, name, target, data, given, id]
  unfold runFloatingUnchecked at ran
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property
    (P := fun s => WellFormed s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s)
    ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  exact killMixed_invariants rfl target data live hidMem wf grouped beforeFl beforeZoom beforeTiled

theorem flag_withoutFlags_ne (cmd : Command) (keys : List UInt8) (c : Char)
    (hnot : Parse.Args.ascii c ∉ keys) :
    flag (withoutFlags cmd keys) c = flag cmd c := by
  cases cmd with
  | mk index line group flags args =>
    unfold flag flagUse withoutFlags
    dsimp only
    congr 1
    have hnotIn : keys.contains (Parse.Args.ascii c) = false := by
      cases hc : keys.contains (Parse.Args.ascii c) with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) hnot
    induction flags with
    | nil => rfl
    | cons pair rest ih =>
      simp only [List.filter_cons]
      by_cases h1 : pair.1 = Parse.Args.ascii c
      · simp only [h1, hnotIn, Bool.not_false, ite_true, List.find?_cons, beq_self_eq_true]
      · have hne : (pair.1 == Parse.Args.ascii c) = false := beq_eq_false_iff_ne.mpr h1
        cases keys.contains pair.1 with
        | true => simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.find?_cons, hne, ih]
        | false => simp only [Bool.not_false, ite_true, List.find?_cons, hne, ih]

theorem breakIndex_windows_options {st st' : State} {s s' : Session} {source target : Find.FindState}
    {cmd : Command} {old : Nat} {req : Int}
    (h : breakIndex st s source target cmd = some (st', s', old, req)) :
    st'.windows = st.windows ∧ st'.options = st.options ∧ st'.nextWindow = st.nextWindow := by
  unfold breakIndex at h
  by_cases hab : (has cmd 'a' || has cmd 'b') = true
  · simp only [hab, ite_true] at h
    let anchor := (target.link.map Find.LinkRef.index).getD s.current
    let index := if has cmd 'b' then anchor else anchor + 1
    let free := firstFree s.links index
    by_cases hge : (Int.ofNat anchor ≥ intMax || Int.ofNat free ≥ intMax) = true
    · simp only [anchor, index, free, hge, ite_true] at h
      cases h
    · simp only [anchor, index, free, hge, Bool.false_eq_true, ite_false, Pure.pure,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _, _⟩ := h
      exact ⟨rfl, rfl, rfl⟩
  · simp only [hab, Bool.false_eq_true, ite_false, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _, _⟩ := h
    exact ⟨rfl, rfl, rfl⟩

theorem breakExisting_invariants (g h : Given) (original st : State) (inv : Invocation)
    (cmd : Command) (src dst : Session) (sourceIndex index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes)
    (noP : has cmd 'P' = false)
    (flSt : FloatingOKState st) (zmSt : ZoomOKState g st) (tiledSt : AllTiled st)
    (solo : w.panes.length = 1) (live : w ∈ st.windows) :
    let out := (breakExisting h original st inv cmd src dst sourceIndex index w p name).state
    FloatingOKState out ∧ ZoomOKState g out ∧ AllTiled out := by
  have hcleanSt : FloatingOKState st ∧ ZoomOKState g st ∧ AllTiled st := ⟨flSt, zmSt, tiledSt⟩
  unfold breakExisting
  simp only [Id.run, Pure.pure, printResult, noP, Bool.false_eq_true, ite_false]
  split
  · exact hcleanSt
  split
  · exact hcleanSt
  cases hlnk : (sessionById st src.id).bind (fun s => linkAt s sourceIndex) with
  | none => simp only [silentError]; exact hcleanSt
  | some link =>
    dsimp only
    split
    · exact hcleanSt
    have hst1 : ∀ (s1 : State), s1.windows = st.windows → s1.options = st.options →
        FloatingOKState s1 ∧ ZoomOKState g s1 ∧ AllTiled s1 := by
      intro s1 hw ho
      refine ⟨by intro u hu; rw [hw] at hu; exact flSt u hu,
        by intro u hu; rw [hw] at hu; exact zoomOK_options_frame rfl ho.symm (zmSt u hu),
        by intro u hu; rw [hw] at hu; exact tiledSt u hu⟩
    have hsyncWin (s : State) (d : Session) : (synchronizeGroup s d).windows = s.windows := by
      unfold synchronizeGroup; cases hdg : d.group <;> simp [replaceSession, reconcileLinks]
    have hsyncPs (s : State) (d : Session) (u : Window) :
        Formats.paneStatus (zoomContext g) (synchronizeGroup s d) u =
          Formats.paneStatus (zoomContext g) s u := by
      apply paneStatus_windowTree_eq <;>
        (unfold synchronizeGroup; cases hdg : d.group <;> simp [replaceSession, reconcileLinks])
    let dstAtt := attachLink dst ⟨index, w.id⟩ (has cmd 'd')
    let stA := relinkPaneMark (synchronizeGroup st dstAtt) src.id dstAtt.id sourceIndex index
    have hstAWin : stA.windows = st.windows := hsyncWin st dstAtt
    have hstAPs (u : Window) :
        Formats.paneStatus (zoomContext g) stA u = Formats.paneStatus (zoomContext g) st u :=
      (paneStatus_windowTree_eq (ctx := zoomContext g) rfl rfl).trans (hsyncPs st dstAtt u)
    let stB := match name with
      | none => stA
      | some nm => setNumber (replaceWindow stA { w with name := nm }) (.window w.id) "automatic-rename" 0
    have hstBInv : FloatingOKState stB ∧ ZoomOKState g stB ∧ AllTiled stB := by
      cases name with
      | none =>
        refine ⟨by intro u hu; rw [hstAWin] at hu; exact flSt u hu,
          by intro u hu; rw [hstAWin] at hu; exact zoomOK_paneStatus_frame (hstAPs u).symm (zmSt u hu),
          by intro u hu; rw [hstAWin] at hu; exact tiledSt u hu⟩
      | some nm =>
        dsimp only [stB]
        refine ⟨?_, ?_, ?_⟩
        · intro u hu
          simp only [setNumber, setOption, replaceWindow, hstAWin, List.mem_map] at hu
          obtain ⟨orig, origMem, eq⟩ := hu
          split at eq
          · subst eq
            exact (flSt w live).sameData rfl rfl
          · exact eq ▸ flSt orig origMem
        · intro u hu
          simp only [setNumber, setOption, replaceWindow, hstAWin, List.mem_map] at hu
          obtain ⟨orig, origMem, eq⟩ := hu
          split at eq
          · subst eq
            intro cache hit
            have hzmW := zmSt w live cache hit
            have hmany := hzmW.2.1
            omega
          · subst eq
            rename_i hne
            have hne' : orig.id ≠ w.id := by simpa [beq_iff_eq] using hne
            have hps : Formats.paneStatus (zoomContext g)
                (setNumber (replaceWindow stA { w with name := nm }) (.window w.id) "automatic-rename" 0) orig =
                Formats.paneStatus (zoomContext g) st orig := by
              have h1 := paneStatus_setWindowOption_other (zoomContext g) (replaceWindow stA { w with name := nm })
                orig w.id (bytes "automatic-rename") (.number 0) hne'
              have h2 : Formats.paneStatus (zoomContext g) (replaceWindow stA { w with name := nm }) orig =
                  Formats.paneStatus (zoomContext g) stA orig := by
                apply paneStatus_windowTree_eq <;> rfl
              exact h1.trans (h2.trans (hstAPs orig))
            exact zoomOK_paneStatus_frame hps.symm (zmSt orig origMem)
        · intro u hu
          simp only [setNumber, setOption, replaceWindow, hstAWin, List.mem_map] at hu
          obtain ⟨orig, origMem, eq⟩ := hu
          split at eq
          · exact eq ▸ tiledSt w live
          · exact eq ▸ tiledSt orig origMem
    let stC := detachLink stB ((sessionById stB src.id).getD src) sourceIndex
    have hstCWin : stC.windows = stB.windows := by
      unfold stC detachLink
      cases hdl : dropLinks ((sessionById stB src.id).getD src) (·.index != sourceIndex) with
      | none => simp [reconcileLinks]
      | some nx => exact hsyncWin stB nx
    have hstCPs (u : Window) :
        Formats.paneStatus (zoomContext g) stC u = Formats.paneStatus (zoomContext g) stB u := by
      unfold stC detachLink
      cases hdl : dropLinks ((sessionById stB src.id).getD src) (·.index != sourceIndex) with
      | none =>
        apply paneStatus_windowTree_eq <;> simp [reconcileLinks]
      | some nx => exact hsyncPs stB nx u
    have hstCInv : FloatingOKState stC ∧ ZoomOKState g stC ∧ AllTiled stC :=
      ⟨by intro u hu; rw [hstCWin] at hu; exact hstBInv.1 u hu,
       by intro u hu; rw [hstCWin] at hu; exact zoomOK_paneStatus_frame (hstCPs u).symm (hstBInv.2.1 u hu),
       by intro u hu; rw [hstCWin] at hu; exact hstBInv.2.2 u hu⟩
    split
    · split
      · exact hstCInv
      · exact hstCInv
    · exact hstCInv

theorem breakNew_spec (g h : Given) (original st : State) (inv : Invocation)
    (cmd : Command) (dst : Session) (index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes)
    (noP : has cmd 'P' = false)
    (wf : WellFormed st) (flSt : FloatingOKState st) (zmSt : ZoomOKState g st)
    (tiledSt : AllTiled st) (live : w ∈ st.windows) (pm : p ∈ w.panes)
    (more : w.panes.length ≠ 1) :
    let res := breakNew h original st inv cmd dst index w p name
    (res.status ≠ .ok → res.state = st ∨ res.state = original) ∧
    (res.status = .ok →
      ∃ remaining created,
        windowById res.state w.id = some remaining ∧
        windowById res.state st.nextWindow = some created ∧
        remaining ∈ res.state.windows ∧ created ∈ res.state.windows ∧
        remaining.id = w.id ∧ created.id = st.nextWindow ∧
        remaining.panes.map Pane.id = (w.panes.map Pane.id).filter (· != p.id) ∧
        created.panes = [p] ∧ created.floating = none ∧ created.zoom = none ∧
        (∀ u ∈ res.state.windows, u ≠ remaining → u ≠ created →
          u ∈ st.windows ∧ FloatingOK u ∧ ZoomOK g res.state u ∧ WF u.layout.root) ∧
        WF remaining.layout.root) := by
  unfold breakNew
  simp only [Id.run, Pure.pure, printResult, noP, Bool.false_eq_true, ite_false, freshWindow]
  cases hocc : (linkAt dst index).isSome with
  | true =>
    simp only [ite_true, message]
    exact ⟨fun _ => Or.inl trivial, fun h => by cases h⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hrem : removeTiledPane w p.id with
    | none =>
      simp only [outside]
      exact ⟨fun _ => Or.inr trivial, fun h => by cases h⟩
    | some remaining =>
      let nid := st.nextWindow
      let layout := { Layout.init w.layout.root.sx w.layout.root.sy with
        root := .pane p.id w.layout.root.sx w.layout.root.sy,
        next := st.nextPane }
      let created : Window :=
        { id := nid, name := breakName p name, layout, panes := [p], focus := ⟨p.id, []⟩ }
      let stMid := insertWindow (replaceWindow (clearPaneMark { st with nextWindow := st.nextWindow + 1 } p.id) remaining) created
      let opts1 := Options.reparentPane (Options.addWindow stMid.options nid) p.id nid
      let stOpt := if name.isSome then
          setNumber { stMid with options := opts1 } (.window nid) "automatic-rename" 0
        else { stMid with options := opts1 }
      let stOut := synchronizeGroup stOpt (attachLink dst ⟨index, nid⟩ (has cmd 'd'))
      have hsetStatus : ∀ (ev : List String) (cur : Find.FindState),
          (setCurrent (success stOut ev) (has cmd 'd') cur).status = .ok := by
        intro ev cur; unfold setCurrent; cases has cmd 'd' <;> rfl
      have hsetState : ∀ (ev : List String) (cur : Find.FindState),
          (setCurrent (success stOut ev) (has cmd 'd') cur).state = stOut := by
        intro ev cur; unfold setCurrent; cases has cmd 'd' <;> rfl
      constructor
      · intro hne
        dsimp only at hne
        exact absurd (hsetStatus _ _) hne
      · intro _
        dsimp only
        rw [hsetState]
        have hndW := windowPaneIds_unique wf live
        have hnonempty : (w.panes.map Pane.id).filter (· != p.id) ≠ [] := by
          intro he
          have hperm := List.perm_cons_erase (List.mem_map_of_mem (f := Pane.id) pm)
          rw [hndW.erase_eq_filter, he] at hperm
          have hlen := hperm.length_eq
          simp at hlen
          exact more hlen
        have ⟨hremId, _, hremIds, hremWf⟩ :=
          removeTiledPane_spec (wf.windowsValid w live) hndW (tiledSt w live) hnonempty hrem
        have hwinList : stOut.windows =
            insertOrdered (fun a b : Window => a.id < b.id) created
              (st.windows.map fun u => if u.id == remaining.id then remaining else u) := by
          have hs (s : State) (d : Session) : (synchronizeGroup s d).windows = s.windows := by
            unfold synchronizeGroup; cases d.group <;> rfl
          dsimp only [stOut, stOpt]
          rw [hs]
          cases name <;> rfl
        have hmemIns (xs : List Window) (c : Window) (u : Window) :
            u ∈ insertOrdered (fun a b : Window => a.id < b.id) c xs ↔ u = c ∨ u ∈ xs := by
          induction xs with
          | nil => simp [insertOrdered]
          | cons y ys ih =>
            simp only [insertOrdered]
            split
            · simp [or_left_comm, or_comm]
            · simp only [List.mem_cons, ih]
              constructor
              · intro h; rcases h with rfl | (rfl | h)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr h)
              · intro h; rcases h with rfl | (rfl | h)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr h)
        have hremIn : remaining ∈ stOut.windows := by
          rw [hwinList, hmemIns]
          exact Or.inr (List.mem_map.mpr ⟨w, live, by simp [hremId]⟩)
        have hcreIn : created ∈ stOut.windows := by
          rw [hwinList, hmemIns]
          exact Or.inl rfl
        have hndOut : (stOut.windows.map Window.id).Nodup := by
          rw [hwinList]
          have hpermIns : (insertOrdered (fun a b : Window => a.id < b.id) created
              (st.windows.map fun u => if u.id == remaining.id then remaining else u)).Perm
              (created :: st.windows.map fun u => if u.id == remaining.id then remaining else u) :=
            insertOrdered_perm ..
          have hidsMap : (st.windows.map fun u => if u.id == remaining.id then remaining else u).map Window.id =
              st.windows.map Window.id := by
            rw [List.map_map]
            apply List.map_congr_left
            intro u _
            dsimp only [Function.comp_def]
            split
            · next h => exact (beq_iff_eq.mp h).symm
            · rfl
          have hfresh : created.id ∉ st.windows.map Window.id := by
            intro hmem
            obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            have hlt := wf.windowBound u hu
            change u.id = st.nextWindow at heq
            omega
          exact (hpermIns.map Window.id).nodup_iff.mpr
            (List.nodup_cons.mpr ⟨by rw [hidsMap]; exact hfresh, by rw [hidsMap]; exact wf.windowIds⟩)
        have hfindRem : windowById stOut w.id = some remaining := by
          rw [← hremId]; exact findWindow_of_mem hndOut hremIn
        have hfindCre : windowById stOut st.nextWindow = some created :=
          findWindow_of_mem hndOut hcreIn
        refine ⟨remaining, created, hfindRem, hfindCre, hremIn, hcreIn, hremId, rfl,
          hremIds, rfl, rfl, rfl, ?_, hremWf⟩
        intro u hu hneR hneC
        rw [hwinList, hmemIns] at hu
        rcases hu with rfl | hmap
        · exact absurd rfl hneC
        · obtain ⟨orig, origMem, eq⟩ := List.mem_map.mp hmap
          split at eq
          · exact absurd eq.symm hneR
          · subst eq
            have hneCre : orig.id ≠ nid := Nat.ne_of_lt (wf.windowBound orig origMem)
            have hps : Formats.paneStatus (zoomContext g) stOut orig =
                Formats.paneStatus (zoomContext g) st orig := by
              have hsync : Formats.paneStatus (zoomContext g) stOut orig =
                  Formats.paneStatus (zoomContext g) stOpt orig := by
                apply paneStatus_windowTree_eq <;>
                  (dsimp only [stOut]; unfold synchronizeGroup; cases (attachLink dst ⟨index, nid⟩ (has cmd 'd')).group <;> rfl)
              rw [hsync]
              have hname : Formats.paneStatus (zoomContext g) stOpt orig =
                  Formats.paneStatus (zoomContext g) { stMid with options := opts1 } orig := by
                dsimp only [stOpt]
                cases name with
                | none => rfl
                | some _ =>
                  exact paneStatus_setWindowOption_other (zoomContext g) { stMid with options := opts1 }
                    orig nid (bytes "automatic-rename") (.number 0) hneCre
              rw [hname]
              have hrep := paneStatus_reparentPane (zoomContext g)
                { stMid with options := Options.addWindow stMid.options nid } orig p.id nid
              have hadd := paneStatus_addWindow_other (zoomContext g) stMid orig nid hneCre
              have hbase : Formats.paneStatus (zoomContext g) stMid orig =
                  Formats.paneStatus (zoomContext g) st orig := by
                apply paneStatus_windowTree_eq <;> rfl
              exact hrep.trans (hadd.trans hbase)
            exact ⟨origMem, flSt orig origMem,
              zoomOK_paneStatus_frame hps.symm (zmSt orig origMem), tiledSt orig origMem⟩

theorem breakMixed_invariants {g h : Given} {st : State} {inv : Invocation} {cmd : Command}
    {source : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (target : zoomTarget h st inv cmd 's' .pane = some (source, w))
    (srcPane : source.pane = some id)
    (data : w.floating = some l) (live : w ∈ st.windows)
    (wf : WellFormed st) (un : Ungrouped st)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    WellFormed (breakMixed h st inv cmd w l id).state ∧
      FloatingOKState (breakMixed h st inv cmd w l id).state ∧
      ZoomOKState g (breakMixed h st inv cmd w l id).state ∧
      AllTiled (breakMixed h st inv cmd w l id).state := by
  let P : State → Prop := fun s => WellFormed s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s
  have hclean : P st := ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  have hprinted (step : Step) (hs : P step.state) :
      P (withTarget h st inv cmd 't' .window { windowIndex := true } fun target =>
        match target.session.bind (sessionById step.state), paneById step.state id with
        | some session, some (owner, _) =>
          match session.links.find? (·.window == owner.id) with
          | some link => printResult h st inv cmd (linkTarget session link id) step
          | none => step
        | _, _ => step).state := by
    unfold withTarget
    cases hrt : resolveTarget h st inv (flag cmd 't') .window { windowIndex := true } with
    | failed err rep _ =>
      simp only [failedTarget]
      cases rep <;> exact hclean
    | fatal => simp only [outside]; exact hclean
    | found t' =>
      dsimp only
      cases hss : t'.session.bind (sessionById step.state) with
      | none => exact hs
      | some sess =>
        cases hpb : paneById step.state id with
        | none => exact hs
        | some pair =>
          dsimp only
          cases hln : sess.links.find? (·.window == pair.1.id) with
          | none => exact hs
          | some lnk => exact printResult_property hclean hs
  let cmd' := withoutFlags cmd [Parse.Args.ascii 'P']
  have hnoP : has cmd' 'P' = false := by
    cases cmd with
    | mk index line group flags args =>
      unfold cmd' has flagUse withoutFlags
      dsimp only
      have hnone : (flags.filter (fun p => ![Parse.Args.ascii 'P'].contains p.1)).find?
          (fun p => p.1 == Parse.Args.ascii 'P') = none := by
        apply List.find?_eq_none.mpr
        intro x hx
        have hmem := (List.mem_filter.mp hx).2
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true'] at hmem
        intro heq
        have h1 : x.1 = Parse.Args.ascii 'P' := beq_iff_eq.mp heq
        rw [h1] at hmem
        simp at hmem
      rw [hnone]
      rfl
  have hflagS : flag cmd' 's' = flag cmd 's' :=
    flag_withoutFlags_ne cmd [Parse.Args.ascii 'P'] 's' (by decide)
  have hwfBreak : WellFormed (breakPane h st inv cmd').state :=
    breakPane_wellFormed h inv cmd' wf un
  have htiledBreak : AllTiled (breakPane h st inv cmd').state :=
    breakPane_allTiled h inv cmd' wf beforeTiled
  have hnoGroup : st.sessions.any (·.group.isSome) = false :=
    List.any_eq_false.mpr fun s hs => by simp [un s hs]
  have hbreakEq :
      breakPaneForGroups none h st inv (withoutFlags cmd [Parse.Args.ascii 'P']) =
        breakPane h st inv (withoutFlags cmd [Parse.Args.ascii 'P']) := by
    simp [breakPaneForGroups, hnoGroup]
  unfold breakMixed
  simp only [Id.run, Pure.pure, hbreakEq]
  by_cases hmod : (l.modal == some id) = true
  · simp [hmod, message]; exact hclean
  · simp only [hmod, Bool.false_eq_true, ite_false]
    unfold zoomTarget targetWindow at target
    cases hres : resolveTarget h st inv (flag cmd 's') .pane {} with
    | failed _ _ _ => simp [hres] at target
    | fatal => simp [hres] at target
    | found s =>
      simp only [hres, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
        Prod.mk.injEq] at target
      obtain ⟨w', hw', hsEq, hwEq⟩ := target
      subst hsEq
      subst hwEq
      have hbreakUnfold : breakPane h st inv cmd' =
          withTarget h st inv cmd' 't' .window { windowIndex := true } fun target => Id.run do
            if has cmd' 'W' then return outside st "break-pane -W floating"
            let some p := paneIn w' id | return silentError st
            let some src := s.session >>= sessionById st | return silentError st
            let some dst := target.session >>= sessionById st | return silentError st
            let givenName := flag cmd' 'n'
            let name := givenName >>= cleanTitle
            if givenName.isSome && name.isNone then
              return message st (bytes "invalid window name: " ++ givenName.getD [])
            let some (st1, dst1, old, requested) := breakIndex st dst s target cmd'
              | return silentError st
            let start := (number h st1 (.session dst1.id) "base-index").toNat
            let index := if requested < 0 then firstFree dst1.links start else requested.toNat
            if w'.panes.length == 1 then return breakExisting h st st1 inv cmd' src dst1 old index w' p name
            return breakNew h st st1 inv cmd' dst1 index w' p name := by
        unfold breakPane withTarget
        simp only [hflagS, hres]
        congr 1
        funext tgt
        simp only [Id.run, Pure.pure]
        split
        · rfl
        · rw [show targetWindow st s = some w' from Option.bind_eq_some_iff.mpr hw']
          simp only [srcPane, Bind.bind, Option.bind_some]
          rfl
      have hbreakCase :
          ((breakPane h st inv cmd').status ≠ .ok → P (breakPane h st inv cmd').state) ∧
          (w'.panes.length = 1 → P (breakPane h st inv cmd').state) ∧
          ((breakPane h st inv cmd').status = .ok → w'.panes.length ≠ 1 →
            ∃ remaining created,
              windowById (breakPane h st inv cmd').state w'.id = some remaining ∧
              windowById (breakPane h st inv cmd').state st.nextWindow = some created ∧
              remaining ∈ (breakPane h st inv cmd').state.windows ∧
              created ∈ (breakPane h st inv cmd').state.windows ∧
              remaining.id = w'.id ∧ created.id = st.nextWindow ∧
              remaining.panes.map Pane.id = (w'.panes.map Pane.id).filter (· != id) ∧
              (∃ p, p ∈ w'.panes ∧ p.id = id ∧ created.panes = [p]) ∧
              created.floating = none ∧ created.zoom = none ∧
              (∀ u ∈ (breakPane h st inv cmd').state.windows, u ≠ remaining → u ≠ created →
                u ∈ st.windows ∧ FloatingOK u ∧ ZoomOK g (breakPane h st inv cmd').state u ∧ WF u.layout.root) ∧
              WF remaining.layout.root) := by
        rw [hbreakUnfold] at hwfBreak htiledBreak ⊢
        unfold withTarget at hwfBreak htiledBreak ⊢
        cases hresT : resolveTarget h st inv (flag cmd' 't') .window { windowIndex := true } with
        | failed err rep _ =>
          simp only [failedTarget]
          cases rep <;> exact ⟨fun _ => hclean, fun _ => hclean, fun h _ => by cases h⟩
        | fatal =>
          simp only [outside]
          exact ⟨fun _ => hclean, fun _ => hclean, fun h _ => by cases h⟩
        | found tgt =>
          simp only [Id.run, Pure.pure] at hwfBreak htiledBreak ⊢
          by_cases hW : has cmd' 'W' = true
          · simp only [hW, ite_true, outside] at hwfBreak htiledBreak ⊢
            exact ⟨fun _ => hclean, fun _ => hclean, fun h _ => by cases h⟩
          · simp only [hW, Bool.false_eq_true, ite_false] at hwfBreak htiledBreak ⊢
            cases hpi : paneIn w' id with
            | none =>
              simp only [silentError]
              exact ⟨fun _ => hclean, fun _ => hclean, fun h _ => by cases h⟩
            | some p =>
              have hpMem : p ∈ w'.panes := paneIn_mem hpi
              have hpId : p.id = id := paneIn_id hpi
              simp only [hpi] at hwfBreak htiledBreak ⊢
              cases hsrc : s.session >>= sessionById st with
              | none =>
                simp only [silentError]
                exact ⟨fun _ => hclean, fun _ => hclean, fun h _ => by cases h⟩
              | some src =>
                simp only [hsrc] at hwfBreak htiledBreak ⊢
                cases hdst : tgt.session >>= sessionById st with
                | none =>
                  simp only [silentError]
                  exact ⟨fun _ => hclean, fun _ => hclean, fun h _ => by cases h⟩
                | some dst =>
                  simp only [hdst] at hwfBreak htiledBreak ⊢
                  by_cases hbadName : ((flag cmd' 'n').isSome && ((flag cmd' 'n') >>= cleanTitle).isNone) = true
                  · simp only [hbadName, ite_true, message] at hwfBreak htiledBreak ⊢
                    exact ⟨fun _ => hclean, fun _ => hclean, fun h _ => by cases h⟩
                  · simp only [hbadName, Bool.false_eq_true, ite_false] at hwfBreak htiledBreak ⊢
                    cases hbi : breakIndex st dst s tgt cmd' with
                    | none =>
                      simp only [silentError]
                      exact ⟨fun _ => hclean, fun _ => hclean, fun h _ => by cases h⟩
                    | some quad =>
                      obtain ⟨st1, dst1, old, requested⟩ := quad
                      simp only [hbi] at hwfBreak htiledBreak ⊢
                      have hdstMem : dst ∈ st.sessions := by
                        cases hsid : tgt.session with
                        | none => simp [hsid] at hdst
                        | some sid =>
                          simp [hsid, sessionById] at hdst
                          exact List.mem_of_find?_eq_some hdst
                      have hwf1 : WellFormed st1 := breakIndex_wellFormed wf hdstMem hbi
                      have ⟨hwin1, hopt1, hnw1⟩ := breakIndex_windows_options hbi
                      have hfl1 : FloatingOKState st1 := fun u hu => beforeFl u (hwin1 ▸ hu)
                      have hzm1 : ZoomOKState g st1 := fun u hu =>
                        zoomOK_options_frame rfl hopt1.symm (beforeZoom u (hwin1 ▸ hu))
                      have htiled1 : AllTiled st1 := fun u hu => beforeTiled u (hwin1 ▸ hu)
                      have hlive1 : w' ∈ st1.windows := hwin1.symm ▸ live
                      by_cases hsolo : w'.panes.length = 1
                      · simp only [hresT, hpi, hsrc, hdst, hbi, hsolo, beq_self_eq_true, ite_true] at hwfBreak htiledBreak ⊢
                        have hex := breakExisting_invariants g h st st1 inv cmd' src dst1 old
                          (if requested < 0 then firstFree dst1.links (number h st1 (.session dst1.id) "base-index").toNat else requested.toNat)
                          w' p ((flag cmd' 'n') >>= cleanTitle) hnoP hfl1 hzm1 htiled1 hsolo hlive1
                        exact ⟨fun _ => ⟨hwfBreak, hex.1, hex.2.1, hex.2.2⟩,
                          fun _ => ⟨hwfBreak, hex.1, hex.2.1, hex.2.2⟩,
                          fun _ hne => absurd rfl hne⟩
                      · have hbfSolo : (w'.panes.length == 1) = false := beq_eq_false_iff_ne.mpr hsolo
                        simp only [hbfSolo, Bool.false_eq_true, ite_false] at hwfBreak htiledBreak ⊢
                        have hbn := breakNew_spec g h st st1 inv cmd' dst1
                          (if requested < 0 then firstFree dst1.links (number h st1 (.session dst1.id) "base-index").toNat else requested.toNat)
                          w' p ((flag cmd' 'n') >>= cleanTitle) hnoP hwf1 hfl1 hzm1 htiled1 hlive1 hpMem hsolo
                        refine ⟨?_, fun h => absurd h hsolo, ?_⟩
                        · intro hne
                          rcases hbn.1 hne with hstEq | hstEq
                          · rw [hstEq]; exact ⟨hwf1, hfl1, hzm1, htiled1⟩
                          · rw [hstEq]; exact hclean
                        · intro hok _
                          obtain ⟨rem, cre, hfr, hfc, hmr, hmc, hidr, hidc, hidsr, hpcre, hflc, hzmc, hoth, hwfr⟩ := hbn.2 hok
                          rw [hnw1] at hfc hidc
                          rw [hpId] at hidsr
                          rw [hwin1] at hoth
                          exact ⟨rem, cre, hfr, hfc, hmr, hmc, hidr, hidc, hidsr,
                            ⟨p, hpMem, hpId, hpcre⟩, hflc, hzmc, hoth, hwfr⟩
      clear hbreakUnfold
      by_cases hstOk : (breakPane h st inv (withoutFlags cmd [Parse.Args.ascii 'P'])).status = .ok
      · have hneOk : ((breakPane h st inv (withoutFlags cmd [Parse.Args.ascii 'P'])).status != .ok) = false := by
          rw [hstOk]; rfl
        simp only [hneOk, Bool.false_eq_true, ite_false]
        by_cases hsolo : w'.panes.length = 1
        · simp only [hsolo, beq_self_eq_true, ite_true]
          exact hprinted _ (hbreakCase.2.1 hsolo)
        · have hbfSolo : (w'.panes.length == 1) = false := beq_eq_false_iff_ne.mpr hsolo
          simp only [hbfSolo, Bool.false_eq_true, ite_false]
          obtain ⟨rem, cre, hfr, hfc, hmr, hmc, hidr, hidc, hidsr, ⟨p, hpm, hpid, hpcre⟩,
            hflc, hzmc, hoth, hwfr⟩ := hbreakCase.2.2 hstOk hsolo
          have hfr' : windowById (breakPane h st inv (withoutFlags cmd [Parse.Args.ascii 'P'])).state w'.id = some rem := hfr
          have hfc' : windowById (breakPane h st inv (withoutFlags cmd [Parse.Args.ascii 'P'])).state st.nextWindow = some cre := hfc
          rw [hfr', hfc']
          dsimp only
          let base := (mixedUnzoom w' l).floating.getD l
          cases hrm : removeFloatMetadata base id with
          | none => exact hclean
          | some l' =>
            dsimp only
            let stStatus := Formats.paneStatus (zoomContext h) st w'
            let resStep : Step :=
              { breakPane h st inv (withoutFlags cmd [Parse.Args.ascii 'P']) with
                state := replaceWindow
                  (updateFloatingWindow (breakPane h st inv (withoutFlags cmd [Parse.Args.ascii 'P'])).state
                    (unzoom rem) (l'.fixStatus stStatus))
                  { cre with layout := { cre.layout with root := .pane id l.width l.height } }
                events := leaveZoomEvents h st w' ++
                  (breakPane h st inv (withoutFlags cmd [Parse.Args.ascii 'P'])).events }
            suffices hresInv : P resStep.state from hprinted resStep hresInv
            dsimp only [resStep]
            have hflW := beforeFl w' live
            have hbaseProps := mixedUnzoom_floating_props data hflW
            have hownW : base.root.owned.Perm (w'.panes.map Pane.id) := by
              rw [Floating.Tree.owned_eq_classes, hbaseProps.2.1]; exact hflW.members l data
            have hndRoot : base.root.owned.Nodup := by
              rw [Floating.Tree.owned_eq_classes, hbaseProps.2.1]; exact hflW.unique l data
            have hl'Spec := removeFloatMetadata_spec hrm hownW hndRoot
              (hbaseProps.2.2.2.2.2.2.1.trans (hflW.stack l data))
              hbaseProps.2.2.2.2.1 (fun c hc => hflW.tiled l data c (hbaseProps.2.2.1 ▸ hc))
              hbaseProps.2.2.2.1
              (by rw [hbaseProps.2.2.2.2.2.2.2.1, hbaseProps.2.2.2.2.2.2.2.2]; exact hflW.dimensions l data)
            let rem' : Window := { unzoom rem with floating := some (l'.fixStatus stStatus) }
            let cre' : Window := { cre with layout := { cre.layout with root := .pane id l.width l.height } }
            have hstep1Pres : Preserves (breakPane h st inv cmd').state
                (replaceWindow (breakPane h st inv cmd').state rem') :=
              replace_metadata_of_mem hwfBreak hmr rfl { hwfBreak.windowsValid rem hmr with } rfl rfl
            have hwf1 := hstep1Pres.wf hwfBreak
            have hneRC : cre.id ≠ rem.id := by
              rw [hidc, hidr]; exact (Nat.ne_of_lt (wf.windowBound w' live)).symm
            have hcreIn1 : cre ∈ (replaceWindow (breakPane h st inv cmd').state rem').windows :=
              List.mem_map.mpr ⟨cre, hmc, by simp [rem', unzoom, beq_eq_false_iff_ne.mpr hneRC]⟩
            have hcre'Valid : cre'.Valid := by
              have hv := hwf1.windowsValid cre hcreIn1
              have hidsCre : cre.panes.map Pane.id = [id] := by simp [hpcre, hpid]
              have hrootIds : (Cell.pane id l.width l.height).paneIds = [id] := rfl
              have hpoCre : cre'.layout.paneIds = [id] := by
                have := hv.paneOrder
                rw [hidsCre] at this
                unfold Layout.paneIds at this ⊢
                cases hpo : cre.layout.paneOrder with
                | none =>
                  simp only [cre', hpo, Option.getD_none]
                  exact hrootIds
                | some ord =>
                  simp only [cre', hpo, Option.getD_some] at this ⊢
                  exact this.symm
              refine { hv with
                layoutHasPane := by simp [cre', hrootIds]
                paneCells := by simp [cre', hrootIds, hpoCre]
                paneOrder := by simp [cre', hidsCre, hpoCre] }
            have hcre'Wf : WF cre'.layout.root :=
              wf_pane_iff.mpr (hflW.dimensions l data)
            have hwf2 : WellFormed (replaceWindow (replaceWindow (breakPane h st inv cmd').state rem') cre') :=
              replaceWindow_samePanes_wellFormed hwf1 hcre'Valid fun old ho hi => by
                have eq := same_of_mem_nodup_map hwf1.windowIds ho hcreIn1 hi
                subst old
                exact .refl _
            have hrem'Fl : FloatingOK rem' := by
              constructor <;> intro stored hst <;>
                simp only [rem', Option.some.injEq] at hst <;> subst stored
              · rw [← Floating.Tree.owned_eq_classes,
                  show rem'.panes.map Pane.id = (w'.panes.map Pane.id).filter (· != id) from hidsr]
                exact hl'Spec.1
              · rw [← Floating.Tree.owned_eq_classes]; exact hl'Spec.2.1
              · rw [show rem'.panes.map Pane.id = (w'.panes.map Pane.id).filter (· != id) from hidsr]
                exact hl'Spec.2.2.1
              · exact hl'Spec.2.2.2.1
              · intro tree hlv; simp [Floating.Layout.fixStatus, hl'Spec.2.2.2.2.2.2.1] at hlv
              · exact hl'Spec.2.2.2.2.1
              · exact hl'Spec.2.2.2.2.2.1
              · exact hl'Spec.2.2.2.2.2.2.2
            have hcre'Fl : FloatingOK cre' := by
              constructor <;> intro stored hst <;> simp [cre', hflc] at hst
            have hfinMem (u : Window) (hu : u ∈ (replaceWindow (replaceWindow (breakPane h st inv cmd').state rem') cre').windows) :
                u = cre' ∨ u = rem' ∨ (u ∈ (breakPane h st inv cmd').state.windows ∧ u ≠ rem ∧ u ≠ cre) := by
              obtain ⟨a, ha, eq2⟩ := List.mem_map.mp hu
              change (if a.id == cre'.id then cre' else a) = u at eq2
              split at eq2
              · exact Or.inl eq2.symm
              · subst eq2
                rename_i hneC2
                obtain ⟨b, hb, eq1⟩ := List.mem_map.mp ha
                change (if b.id == rem'.id then rem' else b) = a at eq1
                split at eq1
                · exact Or.inr (Or.inl eq1.symm)
                · subst eq1
                  rename_i hneR1
                  refine Or.inr (Or.inr ⟨hb, ?_, ?_⟩)
                  · intro heq; subst heq; exact hneR1 (by simp [rem', unzoom])
                  · intro heq; subst heq; exact hneC2 (by simp [cre'])
            refine ⟨hwf2, ?_, ?_, ?_⟩
            · intro u hu
              rcases hfinMem u hu with rfl | rfl | ⟨hm, hnr, hnc⟩
              · exact hcre'Fl
              · exact hrem'Fl
              · exact (hoth u hm hnr hnc).2.1
            · intro u hu
              rcases hfinMem u hu with rfl | rfl | ⟨hm, hnr, hnc⟩
              · intro cache hit; simp [cre', hzmc] at hit
              · intro cache hit; simp [rem', unzoom] at hit
              · exact zoomOK_options_frame rfl rfl (hoth u hm hnr hnc).2.2.1
            · intro u hu
              rcases hfinMem u hu with rfl | rfl | ⟨hm, hnr, hnc⟩
              · exact hcre'Wf
              · exact hwfr
              · exact (hoth u hm hnr hnc).2.2.2
      · have hneOk : ((breakPane h st inv (withoutFlags cmd [Parse.Args.ascii 'P'])).status != .ok) = true := by
          cases hs : (breakPane h st inv (withoutFlags cmd [Parse.Args.ascii 'P'])).status with
          | ok => exact absurd hs hstOk
          | error => rfl
          | outside => rfl
        simp only [hneOk, ite_true]
        have ready := hbreakCase.1 hstOk
        refine unzoomMixedBreakError_property _ _ _ _ _ _ _ P ready ?_
        exact unzoomMixedAt_invariants h _ ready.1 ready.2.1 ready.2.2.1 ready.2.2.2

theorem runFloating_break_invariants {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {source : Find.FindState} {w : Window} {l : Floating.Layout}
    {id : Nat} {step : Step}
    (name : textOf (entryName cmd) = "break-pane") (noW : has cmd 'W' = false)
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 's' .pane = some (source, w))
    (srcPane : source.pane = some id)
    (data : w.floating = some l) (live : w ∈ st.windows)
    (wf : WellFormed st) (un : Ungrouped st)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let given := floatingTargetGiven g st cmd
  have hne : ("break-pane" == "new-pane") = false := rfl
  have dispatch : floatTransition g st inv cmd = some (breakMixed given st inv cmd w l id) := by
    unfold floatTransition
    dsimp only
    rw [name, hne]
    simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, noW, target, srcPane,
      data, Bind.bind, Option.bind_some, Pure.pure]
    rfl
  unfold runFloatingUnchecked at ran
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property
    (P := fun s => WellFormed s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s)
    ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  exact breakMixed_invariants target srcPane data live wf un beforeFl beforeZoom beforeTiled

end Tmuxspec.Server.Panes
