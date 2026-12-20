import Tmuxspec.Server.PanesWfUngrouped

namespace Tmuxspec.Server.Panes

theorem dropLinksOnce_view {s next : Session} {keep : Winlink → Bool}
    (eq : dropLinksOnce s keep = some next) :
    next.id = s.id ∧ next.name = s.name ∧ next.links = s.links.filter keep := by
  unfold dropLinksOnce at eq
  cases head : (s.links.filter keep).head? with
  | none => simp [head] at eq
  | some l =>
    simp only [head, Option.bind_some, Pure.pure] at eq
    cases eq
    exact ⟨rfl, rfl, rfl⟩

theorem dropLinksOnce_of_mem {s : Session} {keep : Winlink → Bool} {l : Winlink}
    (h : l ∈ s.links.filter keep) : ∃ next, dropLinksOnce s keep = some next := by
  unfold dropLinksOnce
  cases e : (s.links.filter keep).head? with
  | none => simp [List.head?_eq_none_iff.mp e] at h
  | some first => simp only [e, Pure.pure]; exact ⟨_, rfl⟩

theorem linkIndex_present {ls : List Winlink} {i : Nat} :
    ls.any (·.index == i) = true ↔ ∃ l ∈ ls, l.index = i := by
  simp [List.any_eq_true]

theorem dropLinksOnce_valid {s next : Session} {keep : Winlink → Bool}
    (valid : s.Valid) (eq : dropLinksOnce s keep = some next) : next.Valid := by
  let links := s.links.filter keep
  let present := fun i => links.any (·.index == i)
  let history := s.lastWindows.filter present
  unfold dropLinksOnce at eq
  cases h : links.head? with
  | none => simp [links, show (s.links.filter keep).head? = none from h] at eq
  | some first =>
    have firstMem := List.mem_of_head? h
    simp only [show (s.links.filter keep).head? = some first from h, Option.bind_some, Pure.pure] at eq
    cases eq
    let fallback := ((links.filter (·.index < s.current)).getLast?.getD (links.getLast?.getD first)).index
    let current := if present s.current then s.current else history.head?.getD fallback
    have fallbackMem : ∃ l ∈ links, l.index = fallback := by
      unfold fallback
      cases e : (links.filter (·.index < s.current)).getLast? with
      | none =>
        cases last : links.getLast? with
        | none => exact ⟨first, firstMem, rfl⟩
        | some l => exact ⟨l, List.mem_of_getLast? last, rfl⟩
      | some last => exact ⟨last, (List.mem_filter.mp (List.mem_of_getLast? e)).1, rfl⟩
    refine ⟨valid.linkOrder.filter _, ?_, ⟨(valid.lastWindows.1.filter _).erase _, ?_⟩⟩
    · change ∃ l ∈ links, l.index = current
      unfold current
      split
      · exact linkIndex_present.mp (by assumption)
      · cases eh : history.head? with
        | none => exact fallbackMem
        | some a => exact linkIndex_present.mp (List.mem_filter.mp (List.mem_of_head? eh)).2
    · intro i hi
      have m : i ∈ history := List.mem_of_mem_erase hi
      exact linkIndex_present.mp (List.mem_filter.mp m).2

theorem dropListedLinks_view {removed : List Winlink} {s next : Session}
    (eq : dropListedLinks removed s = some next) :
    next.id = s.id ∧ next.name = s.name ∧
      next.links = s.links.filter (fun l => !removed.contains l) := by
  induction removed generalizing s with
  | nil =>
    cases eq
    refine ⟨rfl, rfl, ?_⟩
    exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons l rest ih =>
    cases step : dropLinksOnce s (· != l) with
    | none => simp [dropListedLinks, step] at eq
    | some mid =>
      obtain ⟨sid, name, links⟩ := dropLinksOnce_view step
      obtain ⟨nid, nn, nl⟩ := ih (by simpa [dropListedLinks, step] using eq)
      refine ⟨nid.trans sid, nn.trans name, ?_⟩
      rw [nl, links, List.filter_filter]
      apply List.filter_congr
      intro a _
      by_cases same : a = l <;> simp [same, List.contains_eq_mem, Bool.and_comm]

theorem dropListedLinks_of_mem {removed : List Winlink} {s : Session} {l : Winlink}
    (live : l ∈ s.links) (kept : l ∉ removed) : ∃ next, dropListedLinks removed s = some next := by
  induction removed generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons gone rest ih =>
    have ne : l ≠ gone := by
      intro same
      exact kept (List.mem_cons.mpr (Or.inl same))
    have member : l ∈ s.links.filter (· != gone) :=
      List.mem_filter.mpr ⟨live, by simp [ne]⟩
    obtain ⟨mid, step⟩ := dropLinksOnce_of_mem member
    have hmid : l ∈ mid.links := (dropLinksOnce_view step).2.2.symm ▸ member
    obtain ⟨next, result⟩ := ih hmid fun h => kept (List.mem_cons_of_mem gone h)
    exact ⟨next, by simp [dropListedLinks, step, result]⟩

theorem dropListedLinks_valid {removed : List Winlink} {s next : Session}
    (valid : s.Valid) (eq : dropListedLinks removed s = some next) : next.Valid := by
  induction removed generalizing s with
  | nil => cases eq; exact valid
  | cons l rest ih =>
    cases step : dropLinksOnce s (· != l) with
    | none => simp [dropListedLinks, step] at eq
    | some mid => exact ih (dropLinksOnce_valid valid step) (by simpa [dropListedLinks, step] using eq)

theorem dropLinks_view {s next : Session} {keep : Winlink → Bool}
    (eq : dropLinks s keep = some next) :
    next.id = s.id ∧ next.name = s.name ∧ next.links = s.links.filter keep := by
  obtain ⟨sid, name, links⟩ := dropListedLinks_view eq
  refine ⟨sid, name, links.trans ?_⟩
  apply List.filter_congr
  intro l mem
  simp [List.contains_eq_mem, mem]

theorem dropLinks_of_mem {s : Session} {keep : Winlink → Bool} {l : Winlink}
    (h : l ∈ s.links.filter keep) : ∃ next, dropLinks s keep = some next := by
  obtain ⟨live, kept⟩ := List.mem_filter.mp h
  exact dropListedLinks_of_mem live (by simp [kept])

theorem dropLinks_valid {s next : Session} {keep : Winlink → Bool}
    (valid : s.Valid) (eq : dropLinks s keep = some next) : next.Valid :=
  dropListedLinks_valid valid eq

theorem linkIndices_ordered {s : Session} (valid : s.Valid) :
    (s.links.map Winlink.index).Pairwise (· < ·) :=
  List.pairwise_map.mpr valid.linkOrder

theorem idxOf_mono {xs : List Nat} (ordered : xs.Pairwise (· < ·))
    {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs) (lt : a < b) : xs.idxOf a < xs.idxOf b := by
  induction xs with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨front, rest⟩ := List.pairwise_cons.mp ordered
    have bHead : b ≠ head := by
      intro eq
      subst b
      rcases List.mem_cons.mp ha with same | later
      · omega
      · have := front a later
        omega
    cases List.mem_cons.mp ha with
    | inl same =>
      subst a
      simp [List.idxOf_cons, bHead, Ne.symm bHead]
    | inr left =>
      have aHead := Nat.ne_of_gt (front a left)
      have right := (List.mem_cons.mp hb).resolve_left bHead
      have advance := ih rest left right
      simp only [List.idxOf_cons, beq_eq_false_iff_ne.mpr aHead, beq_eq_false_iff_ne.mpr bHead,
        beq_eq_false_iff_ne.mpr (Ne.symm aHead), beq_eq_false_iff_ne.mpr (Ne.symm bHead),
        Bool.false_eq_true, ite_false]
      omega

theorem selectSessionLink_valid {s : Session} {idx : Nat} (valid : s.Valid)
    (live : ∃ l ∈ s.links, l.index = idx) : (selectSessionLink s idx).Valid := by
  unfold selectSessionLink
  split
  · exact valid
  · refine ⟨valid.linkOrder, live, ⟨?_, ?_⟩⟩
    · exact List.nodup_cons.mpr ⟨(valid.lastWindows.1.erase idx).not_mem_erase,
        (valid.lastWindows.1.erase idx).erase _⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | tail
      · exact valid.currentLink
      · exact valid.lastWindows.2 i (List.mem_of_mem_erase (List.mem_of_mem_erase tail))

theorem remapLinks_valid {s : Session} {f : Nat → Nat} (valid : s.Valid)
    (mono : ∀ a b, a ∈ s.links.map Winlink.index → b ∈ s.links.map Winlink.index → a < b → f a < f b) :
    (remapLinks s f).Valid := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem ?_ valid.linkOrder
    intro a b ha hb lt
    exact mono _ _ (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) lt
  · obtain ⟨link, hm, eq⟩ := valid.currentLink
    exact ⟨{ link with index := f link.index }, List.mem_map_of_mem hm, congrArg f eq⟩
  · have live (i : Nat) (hi : i ∈ s.lastWindows) : i ∈ s.links.map Winlink.index := by
      obtain ⟨l, hm, eq⟩ := valid.lastWindows.2 i hi
      exact List.mem_map.mpr ⟨l, hm, eq⟩
    constructor
    · rw [show (remapLinks s f).lastWindows = s.lastWindows.map f from rfl,
        List.nodup_iff_pairwise_ne, List.pairwise_map]
      apply List.Pairwise.imp_of_mem ?_ valid.lastWindows.1
      intro a b ha hb ne e
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · exact (Nat.ne_of_lt (mono _ _ (live a ha) (live b hb) lt)) e
      · exact (Nat.ne_of_lt (mono _ _ (live b hb) (live a ha) gt)) e.symm
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      obtain ⟨l, hm, eq⟩ := valid.lastWindows.2 j hj
      exact ⟨{ l with index := f l.index }, List.mem_map_of_mem hm, congrArg f eq⟩

theorem renumberLinks_view (g : Given) (st : State) (s : Session) (valid : s.Valid) :
    let (new, index) := renumberLinks g st s
    new.id = s.id ∧ new.name = s.name ∧ new.Valid ∧
      new.links = s.links.map (fun l => { l with index := index l.index }) := by
  dsimp only [renumberLinks]
  split
  · refine ⟨rfl, rfl, valid, ?_⟩
    apply (List.map_id _).symm.trans
    apply List.map_congr_left
    intro l _
    cases l
    rfl
  · let f := fun i => (number g st (.session s.id) "base-index").toNat + (s.links.map Winlink.index).idxOf i
    obtain ⟨order, current, history⟩ := remapLinks_valid (f := f) valid (by
      intro a b ha hb less
      have h := idxOf_mono (linkIndices_ordered valid) ha hb less
      exact Nat.add_lt_add_left h _)
    exact ⟨rfl, rfl, ⟨order, current, history⟩, rfl⟩

def removeWindowSession (g : Given) (st : State) (wid : Nat) (s : Session) :
    Option (Session × (Nat → Nat)) :=
  if s.links.any (·.window == wid) then (dropLinks s (·.window != wid)).map (renumberLinks g st)
  else some (s, id)

theorem removeWindowSession_view {g : Given} {st : State} {wid : Nat}
    {old : Session} {p : Session × (Nat → Nat)} (valid : old.Valid)
    (chosen : removeWindowSession g st wid old = some p) :
    p.1.id = old.id ∧ p.1.name = old.name ∧ p.1.Valid ∧
      p.1.links = (old.links.filter (·.window != wid)).map (fun l => { l with index := p.2 l.index }) := by
  unfold removeWindowSession at chosen
  split at chosen
  · cases e : dropLinks old (·.window != wid) with
    | none => simp [e] at chosen
    | some kept =>
      simp only [e, Option.map_some, Option.some.injEq] at chosen
      subst p
      obtain ⟨sid, name, links⟩ := dropLinks_view e
      have r := renumberLinks_view g st kept (dropLinks_valid valid e)
      rw [sid, name, links] at r
      exact r
  · rename_i untouched
    cases chosen
    refine ⟨rfl, rfl, valid, ?_⟩
    have all : old.links.filter (·.window != wid) = old.links := by
      apply List.filter_eq_self.mpr
      intro l hl
      have ne : l.window ≠ wid := by
        intro same
        exact untouched (List.any_eq_true.mpr ⟨l, hl, by simp [same]⟩)
      simp [ne]
    rw [all]
    apply (List.map_id _).symm.trans
    apply List.map_congr_left
    intro l _
    cases l
    rfl

theorem removeWindowSession_live {g : Given} {st : State} {wid : Nat} {s : Session} {l : Winlink}
    (found : l ∈ s.links) (ne : l.window ≠ wid) :
    ∃ pair, removeWindowSession g st wid s = some pair := by
  unfold removeWindowSession
  split
  · have kept : l ∈ s.links.filter (·.window != wid) := List.mem_filter.mpr ⟨found, by simp [ne]⟩
    obtain ⟨next, h⟩ := dropLinks_of_mem kept
    exact ⟨_, by rw [h]; rfl⟩
  · exact ⟨_, rfl⟩

theorem filterMap_project {f : α → Option β} {old : α → γ} {new : β → γ}
    (xs : List α) (keys : ∀ a ∈ xs, ∀ b, f a = some b → new b = old a) :
    (xs.filterMap f).map new = (xs.filter fun a => (f a).isSome).map old := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have tail := ih (fun x hx => keys x (List.mem_cons_of_mem _ hx))
    cases h : f a with
    | none => simp [h, tail]
    | some b =>
      have key := keys a (by simp) b h
      simp [h, tail, key]

theorem reconcileLinks_clients (st : State) (ss : List Session) :
    ∀ c ∈ (reconcileLinks st ss).clients, ∀ id, c.session = some id → ∃ s ∈ ss, s.id = id := by
  let f := fun (best : Option Session) (s : Session) =>
    match best with
    | none => some s
    | some old => if old.activity < s.activity then some s else best
  have fallback (ls : List Session) (init : Option Session)
      (present : ∀ s, init = some s → s ∈ ss) (sub : ∀ s ∈ ls, s ∈ ss) :
      ∀ s, ls.foldl f init = some s → s ∈ ss := by
    induction ls generalizing init with
    | nil => exact present
    | cons a as ih =>
      apply ih (f init a) ?_ (fun s sm => sub s (List.mem_cons_of_mem _ sm))
      intro s hs
      cases init with
      | none => cases hs; exact sub _ (by simp)
      | some prev =>
        dsimp only [f] at hs
        split at hs
        · cases hs; exact sub _ (by simp)
        · exact present _ hs
  intro c hc id hcId
  obtain ⟨old, ho, he⟩ := List.mem_map.mp hc
  subst c
  split at hcId
  · obtain ⟨s, hs, sid⟩ := Option.map_eq_some_iff.mp hcId
    exact ⟨s, fallback ss none (by simp) (fun _ h => h) _ hs, sid⟩
  · rename_i no
    simp only [hcId, Option.any, Bool.not_eq_true'] at no
    have hit : ss.any (·.id == id) = true := by
      cases eq : ss.any (·.id == id)
      · exact False.elim (no eq)
      · rfl
    simpa only [List.any_eq_true, beq_iff_eq] using hit

theorem owner_filter_window (ws : List Window) (wid : Nat) :
    paneOwners (ws.filter (·.id != wid)) = (paneOwners ws).filter (·.2 != wid) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [paneOwners, List.flatMap_cons, List.filter_append] at ih ⊢
    by_cases h : w.id = wid
    · simp [h, ih, List.filter_map, Function.comp_def]
    · have all : (w.panes.map (fun p => (p.id, w.id))).filter (·.2 != wid) =
          w.panes.map (fun p => (p.id, w.id)) := by
        apply List.filter_eq_self.mpr
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        simp [h]
      simp [h, ih, all]

theorem owner_of_pane {st : State} {w : Window} {id : Nat}
    (wMem : w ∈ st.windows) (idMem : id ∈ w.panes.map Pane.id) :
    (id, w.id) ∈ paneOwners st.windows := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp idMem
  exact List.mem_flatMap.mpr ⟨w, wMem, List.mem_map_of_mem hp⟩

theorem destroy_singleton_options {g : Given} {st : State} {w : Window} {pane : Pane}
    (wf : WellFormed st) (mem : w ∈ st.windows) (single : w.panes = [pane])
    (sessionKeys : ((destroyWindow g st w).options.sessions.map Prod.fst).Perm
      ((destroyWindow g st w).sessions.map Session.id)) :
    OptionsMatch (destroyWindow g st w) := by
  refine ⟨sessionKeys, ?_, ?_⟩
  · change (((w.panes.map Pane.id).foldl (fun o p => Options.options_free o (.pane p))
        (Options.options_free st.options (.window w.id))).windows.map Prod.fst).Perm
      ((st.windows.filter (·.id != w.id)).map Window.id)
    simp only [single, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Options.options_free]
    have a := List.filter_map (f := Prod.fst) (p := (· != w.id)) (l := st.options.windows)
    have b := List.filter_map (f := Window.id) (p := (· != w.id)) (l := st.windows)
    rw [show (st.options.windows.filter (·.1 != w.id)).map Prod.fst = _ from a.symm,
      show (st.windows.filter (·.id != w.id)).map Window.id = _ from b.symm]
    exact wf.optionsMatch.windows.filter _
  · change (((w.panes.map Pane.id).foldl (fun o p => Options.options_free o (.pane p))
      (Options.options_free st.options (.window w.id))).panes.map (fun p => (p.id, p.window))).Perm
      (paneOwners (st.windows.filter (·.id != w.id)))
    rw [owner_filter_window]
    simp only [single, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Options.options_free]
    have a := List.filter_map (f := fun p : Options.PaneTree => (p.id, p.window))
      (p := fun p => p.1 != pane.id) (l := st.options.panes)
    rw [show (st.options.panes.filter (·.id != pane.id)).map (fun p => (p.id, p.window)) = _ from a.symm]
    refine (wf.optionsMatch.panes.filter _).trans (List.Perm.of_eq (List.filter_congr ?_))
    intro q hq
    have hit := owner_of_pane (id := pane.id) mem (by simp [single])
    have equal : q.1 = pane.id ↔ q.2 = w.id := by
      constructor
      · intro eq
        exact congrArg Prod.snd (same_of_mem_nodup_map wf.paneIds hq hit eq)
      · intro eq
        obtain ⟨old, hm, present⟩ := List.mem_flatMap.mp hq
        obtain ⟨member, hp, rfl⟩ := List.mem_map.mp present
        have same := same_of_mem_nodup_map wf.windowIds hm mem eq
        subst old
        have eq : member = pane := by simpa [single] using hp
        exact congrArg Pane.id eq
    by_cases h : q.1 = pane.id
    · simp [h, equal.mp h]
    · have ne : q.2 ≠ w.id := fun eq => h (equal.mpr eq)
      exact (bne_iff_ne.mpr h).trans (bne_iff_ne.mpr ne).symm

theorem find_member_key {α : Type} {xs : List α} {f : α → Nat} {x : α}
    (unique : (xs.map f).Nodup) (hx : x ∈ xs) : xs.find? (fun a => f a == f x) = some x := by
  cases h : xs.find? (fun a => f a == f x) with
  | none =>
    have bad := List.find?_eq_none.mp h x hx
    simp at bad
  | some y =>
    have hb : (f y == f x) = true := List.find?_some (p := fun a => f a == f x) h
    have same := beq_iff_eq.mp hb
    have eq := same_of_mem_nodup_map (f := f) unique (List.mem_of_find?_eq_some h) hx same
    rw [eq]

theorem destroySingleton_wellFormed {g : Given} {st : State} {w : Window} {pane : Pane}
    (wf : WellFormed st) (mem : w ∈ st.windows) (single : w.panes = [pane]) :
    WellFormed (destroyWindow g st w) := by
  let transform := removeWindowSession g st w.id
  let changes := st.sessions.filterMap transform
  let next := changes.map Prod.fst
  let out := destroyWindow g st w
  have guarantee (pair : Session × (Nat → Nat)) (hm : pair ∈ changes) :
      ∃ old ∈ st.sessions, transform old = some pair ∧ pair.1.id = old.id ∧ pair.1.name = old.name ∧
        pair.1.Valid ∧ pair.1.links =
          (old.links.filter (·.window != w.id)).map (fun l => { l with index := pair.2 l.index }) := by
    obtain ⟨old, ho, eq⟩ := List.mem_filterMap.mp hm
    have facts := removeWindowSession_view (wf.sessionsValid old ho) eq
    exact ⟨old, ho, eq, facts⟩
  have included {s : Session} {l : Winlink} (hs : s ∈ st.sessions) (hl : l ∈ s.links)
      (ne : l.window ≠ w.id) :
      ∃ p ∈ changes, p.1.id = s.id ∧ { l with index := p.2 l.index } ∈ p.1.links := by
    obtain ⟨p, eq⟩ := removeWindowSession_live (g := g) (st := st) hl ne
    obtain ⟨sid, _, _, ls⟩ := removeWindowSession_view (wf.sessionsValid s hs) eq
    refine ⟨p, List.mem_filterMap.mpr ⟨s, hs, eq⟩, sid, ?_⟩
    rw [ls]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, by simp [ne]⟩)
  have keepWindows (u : Window) : u ∈ out.windows ↔ u ∈ st.windows ∧ u.id ≠ w.id := by
    change u ∈ st.windows.filter (·.id != w.id) ↔ _
    simp
  have outSessions : out.sessions = next := rfl
  let didKeep := fun a => (transform a).isSome
  have project {α : Type} (view : Session → α) (stable : ∀ p ∈ changes, ∀ s ∈ st.sessions,
      transform s = some p → view p.1 = view s) :
      next.map view = (st.sessions.filter didKeep).map view := by
    simp only [next, List.map_map]
    apply filterMap_project
    intro a ha b h
    exact stable b (List.mem_filterMap.mpr ⟨a, ha, h⟩) a ha h
  have ids : next.map Session.id = (st.sessions.filter didKeep).map Session.id :=
    project _ (fun p _ s hs h => (removeWindowSession_view (wf.sessionsValid s hs) h).1)
  have names : next.map Session.name = (st.sessions.filter didKeep).map Session.name :=
    project _ (fun p _ s hs h => (removeWindowSession_view (wf.sessionsValid s hs) h).2.1)
  let live := fun id => next.any (·.id == id)
  have liveEq : ∀ s ∈ st.sessions, didKeep s = live s.id := by
    intro s hs
    cases h : transform s with
    | none =>
      cases l : live s.id with
      | false => simp [didKeep, h]
      | true =>
        obtain ⟨p, hp, eq⟩ := List.any_eq_true.mp l
        obtain ⟨pair, hm, rfl⟩ := List.mem_map.mp hp
        obtain ⟨old, ho, hit, sid, _⟩ := guarantee pair hm
        have same := same_of_mem_nodup_map wf.sessionIds ho hs (sid.symm.trans (beq_iff_eq.mp eq))
        subst old
        simp [h] at hit
    | some pair =>
      have matchId := (removeWindowSession_view (wf.sessionsValid s hs) h).1
      have present : pair.1 ∈ next := List.mem_map_of_mem (List.mem_filterMap.mpr ⟨s, hs, h⟩)
      have result : live s.id = true := List.any_eq_true.mpr ⟨pair.1, present, by simp [matchId]⟩
      simpa only [didKeep, h, Option.isSome] using result.symm
  have optionKeys : (out.options.sessions.map Prod.fst).Perm (out.sessions.map Session.id) := by
    change ((((w.panes.map Pane.id).foldl (fun o p => Options.options_free o (.pane p))
      (Options.options_free st.options (.window w.id))).sessions.filter (live ∘ Prod.fst)).map Prod.fst).Perm
        (next.map Session.id)
    simp only [single, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Options.options_free]
    rw [ids, List.filter_congr liveEq]
    rw [← List.filter_map (f := Prod.fst) (p := live)]
    have filtered := List.filter_map (f := Session.id) (p := live) (l := st.sessions)
    rw [show (st.sessions.filter (fun x => live x.id)).map Session.id = _ from filtered.symm]
    exact wf.optionsMatch.sessions.filter live
  have base := removeWindow_registry wf.toRegistryWF w.id
  have registry : RegistryWF out := by
    refine { base with sessionIds := ?_, sessionOrder := ?_, sessionBound := ?_, sessionsValid := ?_ }
    · change (next.map Session.id).Nodup
      rw [ids]
      exact (List.Sublist.map _ List.filter_sublist).nodup wf.sessionIds
    · change next.Pairwise (fun a b => List.Lex (· < ·) a.name b.name)
      rw [← List.pairwise_map (f := Session.name), names, List.pairwise_map]
      exact wf.sessionOrder.filter _
    · intro s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      obtain ⟨old, ho, _, sid, _⟩ := guarantee p hp
      change p.1.id < st.nextSession
      rw [sid]
      exact wf.sessionBound old ho
    · intro s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact (guarantee p hp).choose_spec.2.2.2.2.1
  refine ⟨registry, ⟨?_, ?_, reconcileLinks_clients _ next, ?_⟩,
    destroy_singleton_options wf mem single optionKeys⟩
  · intro s hs l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    obtain ⟨old, ho, _, _, _, _, spec⟩ := guarantee p hp
    rw [spec] at hl
    obtain ⟨past, passed, rfl⟩ := List.mem_map.mp hl
    obtain ⟨pastMem, stayed⟩ := List.mem_filter.mp passed
    obtain ⟨u, hu, wid⟩ := wf.linkWindows old ho past pastMem
    exact ⟨u, (keepWindows u).mpr ⟨hu, fun bad => by simp [wid.symm.trans bad] at stayed⟩, wid⟩
  · intro u hu
    obtain ⟨old, ho, l, hl, wid⟩ := wf.windowLinks u ((keepWindows u).mp hu).1
    obtain ⟨p, hp, _, lMem⟩ := included ho hl (fun h => ((keepWindows u).mp hu).2 (wid.symm.trans h))
    exact ⟨p.1, List.mem_map_of_mem hp, { l with index := p.2 l.index }, lMem, wid⟩
  · intro m hm
    let moved := st.marked.bind fun old => do
      let s ← sessionById st old.session
      let l ← linkAt s old.index
      if l.window == w.id then none else
        let (_, mapping) ← changes.find? (·.1.id == old.session)
        some { old with index := mapping old.index }
    have markEq : moved = some m := Option.eq_some_of_filter_eq_some hm
    obtain ⟨old, was, eq⟩ := Option.bind_eq_some_iff.mp markEq
    obtain ⟨s, hs, l, hl, u, hu, sId, lId, wId, pm⟩ := wf.markedPane old was
    have findS : sessionById st old.session = some s := by
      rw [← sId]
      exact find_member_key wf.sessionIds hs
    have linkUnique : (s.links.map Winlink.index).Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      exact (linkIndices_ordered (wf.sessionsValid s hs)).imp Nat.ne_of_lt
    have findL : linkAt s old.index = some l := by
      rw [← lId]
      exact find_member_key linkUnique hl
    simp only [findS, Bind.bind, Option.bind_some, findL] at eq
    split at eq
    · contradiction
    · rename_i diff
      cases picked : changes.find? (fun p => p.1.id == old.session) with
      | none => simp [picked] at eq
      | some p =>
        have hp := List.mem_of_find?_eq_some picked
        have beq : (p.1.id == old.session) = true :=
          List.find?_some (p := fun q : Session × (Nat → Nat) => q.1.id == old.session) picked
        have sid : p.1.id = old.session := beq_iff_eq.mp beq
        obtain ⟨earlier, he, _, tag, _, _, spec⟩ := guarantee p hp
        have same := same_of_mem_nodup_map wf.sessionIds he hs (tag.symm.trans (sid.trans sId.symm))
        subst earlier
        simp only [picked, Bind.bind, Option.bind_some, Option.some.injEq] at eq
        subst m
        refine ⟨p.1, List.mem_map_of_mem hp, { l with index := p.2 l.index }, ?_, u,
          (keepWindows u).mpr ⟨hu, fun bad => diff (by simp [← wId, bad])⟩, sid, congrArg p.2 lId, wId, pm⟩
        rw [spec]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, by simpa using diff⟩)

theorem firstFree_fold (links : List Winlink) (start : Nat) (xs : List Nat) :
    let finish := xs.foldl (fun i _ => if links.any (·.index == i) then i + 1 else i) start
    start ≤ finish ∧ finish ≤ start + xs.length ∧
      (∀ i, start ≤ i → i < finish → i ∈ links.map Winlink.index) ∧
      (finish = start + xs.length ∨ finish ∉ links.map Winlink.index) := by
  induction xs generalizing start with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim, .inl trivial⟩
  | cons a as ih =>
    by_cases present : links.any (·.index == start) = true
    · simp only [List.foldl_cons, present, ite_true, List.length_cons]
      obtain ⟨lo, hi, seen, last⟩ := ih (start + 1)
      refine ⟨by omega, by omega, ?_, last.imp_left (fun e => by omega)⟩
      intro i hStart hEnd
      by_cases eq : i = start
      · subst i
        obtain ⟨l, hm, eq⟩ := linkIndex_present.mp present
        exact List.mem_map.mpr ⟨l, hm, eq⟩
      · exact seen i (by omega) hEnd
    · have none : start ∉ links.map Winlink.index := by
        intro hm
        obtain ⟨l, hl, eq⟩ := List.mem_map.mp hm
        exact present (linkIndex_present.mpr ⟨l, hl, eq⟩)
      simp only [List.foldl_cons, present, Bool.false_eq_true, ite_false, List.length_cons]
      obtain ⟨lo, hi, seen, _⟩ := ih start
      have equal : as.foldl (fun i _ => if links.any (·.index == i) then i + 1 else i) start = start := by
        by_cases eq : as.foldl (fun i _ => if links.any (·.index == i) then i + 1 else i) start = start
        · exact eq
        · exact False.elim (none (seen start (by omega) (by omega)))
      rw [equal]
      refine ⟨Nat.le_refl _, by omega, ?_, .inr none⟩
      intro i lo hi
      omega

theorem firstFree_available (links : List Winlink) (start : Nat) :
    start ≤ firstFree links start ∧ firstFree links start ∉ links.map Winlink.index := by
  obtain ⟨lo, hi, prior, last⟩ := firstFree_fold links start (List.range (links.length + 1))
  change start ≤ firstFree links start at lo
  change (∀ i, start ≤ i → i < firstFree links start → i ∈ links.map Winlink.index) at prior
  change (firstFree links start = start + (List.range (links.length + 1)).length ∨
    firstFree links start ∉ links.map Winlink.index) at last
  refine ⟨lo, ?_⟩
  intro hit
  have exactEnd := last.resolve_right (fun miss => miss hit)
  rw [List.length_range] at exactEnd
  let range := List.range' start (links.length + 2)
  have sub : range ⊆ links.map Winlink.index := by
    intro i hi
    obtain ⟨k, hk, eq⟩ := List.mem_range'.mp hi
    simp only [Nat.one_mul] at eq
    by_cases atEnd : i = firstFree links start
    · exact atEnd.symm ▸ hit
    · exact prior i (by omega) (by omega)
  have nd : range.Nodup := List.nodup_range'
  have length := nd.length_le_of_subset sub
  simp [range] at length
  omega

theorem shiftedIndex_mono {links : List Winlink} (start : Nat) :
    let free := firstFree links start
    let shift := fun i => if start ≤ i && i < free then i + 1 else i
    ∀ a b, a ∈ links.map Winlink.index → b ∈ links.map Winlink.index → a < b → shift a < shift b := by
  let free := firstFree links start
  change ∀ a b : Nat, a ∈ links.map Winlink.index → b ∈ links.map Winlink.index → a < b →
    (if start ≤ a && a < free then a + 1 else a) < (if start ≤ b && b < free then b + 1 else b)
  have missing : free ∉ links.map Winlink.index := (firstFree_available links start).2
  intro a b ha hb lt
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases x : start ≤ a ∧ a < free <;> by_cases y : start ≤ b ∧ b < free
  · simpa [x, y] using Nat.add_lt_add_right lt 1
  · have nh : b ≠ free := fun eq => missing (eq ▸ hb)
    have bigger : a + 1 < b := by omega
    simpa [x, y] using bigger
  · have bigger : a < b + 1 := by omega
    simpa [x, y] using bigger
  · simpa [x, y] using lt

theorem remapSession_wellFormed {st : State} {s : Session} {f : Nat → Nat}
    (wf : WellFormed st) (live : s ∈ st.sessions)
    (mono : ∀ a b, a ∈ s.links.map Winlink.index → b ∈ s.links.map Winlink.index → a < b → f a < f b) :
    let shifted := remapLinks s f
    let marked := st.marked.map fun m =>
      if m.session == shifted.id then { m with index := f m.index } else m
    WellFormed (replaceSession { st with marked } shifted) := by
  let shifted := remapLinks s f
  let moveMark := fun m : Mark => if m.session == shifted.id then { m with index := f m.index } else m
  let replace := fun old : Session => if old.id == shifted.id then shifted else old
  let out := replaceSession { st with marked := st.marked.map moveMark } shifted
  have names : ∀ old ∈ st.sessions, old.id = shifted.id → old.name = shifted.name := by
    intro old hm eq
    rw [same_of_mem_nodup_map wf.sessionIds hm live eq]
    rfl
  have valid := remapLinks_valid (wf.sessionsValid s live) mono
  have initial : RegistryWF { st with marked := st.marked.map moveMark } :=
    ⟨wf.sessionIds, wf.windowIds, wf.paneIds, wf.sessionOrder, wf.windowOrder, wf.sessionBound,
      wf.windowBound, wf.paneBound, wf.sessionsValid, wf.windowsValid⟩
  have registry : RegistryWF out := replaceSession_registry initial names valid
  have idOf (a : Session) : (replace a).id = a.id := by
    dsimp only [replace]
    split
    · symm; exact beq_iff_eq.mp (by assumption)
    · rfl
  have origin (a : Session) (hm : a ∈ st.sessions) : (replace a).links.map Winlink.window = a.links.map Winlink.window := by
    dsimp only [replace]
    split
    · rename_i eq
      have same := same_of_mem_nodup_map wf.sessionIds hm live (beq_iff_eq.mp eq)
      subst a
      simp only [shifted, remapLinks, List.map_map, Function.comp_def]
    · rfl
  have inOut (a : Session) (hm : a ∈ st.sessions) : replace a ∈ out.sessions := List.mem_map_of_mem hm
  have ids : out.sessions.map Session.id = st.sessions.map Session.id :=
    map_replace_key Session.id Session.id shifted st.sessions (fun _ _ h => h)
  refine ⟨registry, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro next hm l hl
    obtain ⟨old, hs, rfl⟩ := List.mem_map.mp hm
    have same := List.mem_map_of_mem (f := Winlink.window) hl
    rw [origin old hs] at same
    obtain ⟨prev, hp, eq⟩ := List.mem_map.mp same
    obtain ⟨w, hw, view⟩ := wf.linkWindows old hs prev hp
    exact ⟨w, hw, view.trans eq⟩
  · intro w hw
    obtain ⟨old, hs, l, hl, eq⟩ := wf.windowLinks w hw
    have same := List.mem_map_of_mem (f := Winlink.window) hl
    rw [← origin old hs] at same
    obtain ⟨next, hn, h⟩ := List.mem_map.mp same
    exact ⟨replace old, inOut old hs, next, hn, h.trans eq⟩
  · intro c hc id hold
    obtain ⟨old, ho, h⟩ := wf.clientSessions c hc id hold
    exact ⟨replace old, inOut old ho, (idOf old).trans h⟩
  · intro m hm
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨ss, hs, link, hl, w, hw, sid, idx, wid, pid⟩ := wf.markedPane old was
    by_cases key : ss.id = s.id
    · have same := same_of_mem_nodup_map wf.sessionIds hs live key
      subst ss
      refine ⟨replace s, inOut s hs, { link with index := f link.index }, ?_, w, hw, ?_, ?_, wid, ?_⟩
      · change { link with index := f link.index } ∈ (replace s).links
        simp [replace, shifted, remapLinks]
        exact ⟨link, hl, rfl, rfl⟩
      · simpa [moveMark, replace, shifted, remapLinks, sid] using sid
      · simp [moveMark, shifted, remapLinks, sid, idx]
      · simpa [moveMark, shifted, remapLinks, sid] using pid
    · have e : old.session ≠ s.id := fun eq => key (sid.trans eq)
      refine ⟨replace ss, inOut ss hs, link, ?_, w, hw, (idOf ss).trans ?_, ?_, wid, ?_⟩
      · simpa [replace, shifted, remapLinks, key] using hl
      · simpa [moveMark, shifted, remapLinks, e] using sid
      · simpa [moveMark, shifted, remapLinks, e] using idx
      · simpa [moveMark, shifted, remapLinks, e] using pid
  · refine ⟨?_, wf.optionsMatch.windows, wf.optionsMatch.panes⟩
    rw [ids]
    exact wf.optionsMatch.sessions

theorem breakIndex_wellFormed {st : State} {s : Session} {src dst : Find.FindState}
    {cmd : Command} {mid : State} {next : Session} {last : Nat} {index : Int}
    (wf : WellFormed st) (member : s ∈ st.sessions)
    (h : breakIndex st s src dst cmd = some (mid, next, last, index)) : WellFormed mid := by
  dsimp only [breakIndex, Pure.pure] at h
  by_cases shift : (has cmd 'a' || has cmd 'b') = true
  · rw [ite_eq_left shift] at h
    let anchor := (dst.link.map Find.LinkRef.index).getD s.current
    let i := if has cmd 'b' then anchor else anchor + 1
    let free := firstFree s.links i
    by_cases big : (decide (Int.ofNat anchor >= intMax) || decide (Int.ofNat free >= intMax)) = true
    · rw [ite_eq_left big] at h
      contradiction
    · rw [ite_eq_right big] at h
      cases h
      exact remapSession_wellFormed wf member (shiftedIndex_mono i)
  · rw [ite_eq_right shift] at h
    cases h
    exact wf

end Tmuxspec.Server.Panes
