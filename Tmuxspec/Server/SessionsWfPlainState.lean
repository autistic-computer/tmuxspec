import Tmuxspec.Server.SessionsWfPublish

namespace Tmuxspec.Server.Sessions

def DistinctSessionWindows (st : State) : Prop :=
  ∀ s ∈ st.sessions, (s.links.map Winlink.window).Nodup

def AutomaticRenumberOff (g : Given) (st : State) : Prop :=
  ∀ id ∈ st.options.sessions.map Prod.fst, optionNumber g st (.session id) "renumber-windows" = 0

instance (st : State) : Decidable (DistinctSessionWindows st) :=
  inferInstanceAs (Decidable (∀ s ∈ st.sessions, (s.links.map Winlink.window).Nodup))

instance (g : Given) (st : State) : Decidable (AutomaticRenumberOff g st) :=
  inferInstanceAs (Decidable
    (∀ id ∈ st.options.sessions.map Prod.fst, optionNumber g st (.session id) "renumber-windows" = 0))

theorem windowHistory_nodup {s : Session} (history : s.lastWindows.Nodup) (h : (s.links.map Winlink.window).Nodup) :
    (WindowHistory s).Nodup := by
  apply nodup_filterMap_inj
  · exact history
  · intro a b w ha hb
    obtain ⟨x, hx, xw⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨y, hy, yw⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨xm, xa⟩ := link_lookup hx
    obtain ⟨ym, yb⟩ := link_lookup hy
    have eq := registryId_inj Winlink.window h xm ym (xw.trans yw.symm)
    exact xa.symm.trans (eq ▸ yb)

theorem distinct_replace {st : State} {s : Session} (h : DistinctSessionWindows st)
    (new : (s.links.map Winlink.window).Nodup) : DistinctSessionWindows (replaceSession st s) := by
  intro a ha
  rcases replaceSession_member_cases ha with rfl | ⟨old, _⟩
  · exact new
  · exact h a old

theorem detach_distinct {st : State} {s : Session} {l : Winlink} {pin : Option Nat}
    (h : DistinctSessionWindows st) (member : s ∈ st.sessions) :
    DistinctSessionWindows (detach st s l pin).1 := by
  have effect := detach_sessions_effect st s l pin
  split at effect
  · intro a ha
    exact h a (List.mem_filter.mp (effect ▸ ha)).1
  · obtain ⟨t, _, links, effect⟩ := effect
    intro a ha
    apply distinct_replace h _ a (effect ▸ ha)
    rw [links]
    exact (List.filter_sublist.map _).nodup (h s member)

theorem renumber_distinct {g : Given} {st : State} {s : Session} (h : DistinctSessionWindows st)
    (member : s ∈ st.sessions) : DistinctSessionWindows (renumber g st s) := by
  unfold renumber
  dsimp only
  split
  · exact h
  · apply distinct_replace h
    change ((newLinkIndices s.links _).map Winlink.window).Nodup
    have eq (base : Nat) : (newLinkIndices s.links base).map Winlink.window =
        s.links.map Winlink.window := by
      calc
        (newLinkIndices s.links base).map Winlink.window =
            ((s.links.zipIdx base).map Prod.fst).map Winlink.window := by
          simp only [newLinkIndices, List.map_map]
          rfl
        _ = s.links.map Winlink.window := by rw [List.zipIdx_map_fst]
    rw [eq]
    exact h s member

theorem renumberIf_distinct {g : Given} {st : State} {id : Nat} (h : DistinctSessionWindows st) :
    DistinctSessionWindows (renumberIf g st id) := by
  unfold renumberIf
  split
  · rename_i s got
    split
    · exact renumber_distinct h (session_lookup got).1
    · exact h
  · exact h

structure SessionTreesRetained (before after : Options.World) : Prop where
  global : after.globalSession = before.globalSession
  localTree : ∀ id, Options.nodeTree after (.session id) = Options.nodeTree before (.session id) ∨
    Options.nodeTree after (.session id) = none

theorem SessionTreesRetained.same {a b : Options.World}
    (global : b.globalSession = a.globalSession) (trees : b.sessions = a.sessions) :
    SessionTreesRetained a b := by
  exact ⟨global, fun id => Or.inl (by simp only [Options.nodeTree, trees])⟩

theorem SessionTreesRetained.refl (options : Options.World) : SessionTreesRetained options options :=
  .same rfl rfl

theorem SessionTreesRetained.trans {a b c : Options.World} (ab : SessionTreesRetained a b)
    (bc : SessionTreesRetained b c) : SessionTreesRetained a c :=
  ⟨bc.global.trans ab.global, fun id => (bc.localTree id).elim
    (fun h => (ab.localTree id).imp h.trans h.trans) Or.inr⟩

theorem optionNumber_session {g : Given} {a b : State} {id : Nat} {name : String}
    (global : b.options.globalSession = a.options.globalSession)
    (tree : Options.nodeTree b.options (.session id) = Options.nodeTree a.options (.session id)) :
    optionNumber g b (.session id) name = optionNumber g a (.session id) name := by
  have eq : Options.get g.catalog b.options (.session id) (Parse.bytes name) =
      Options.get g.catalog a.options (.session id) (Parse.bytes name) := by
    have localView : Options.options_get_only g.catalog b.options (.session id) (Parse.bytes name) =
        Options.options_get_only g.catalog a.options (.session id) (Parse.bytes name) := by
      simp only [Options.options_get_only, Options.options_entries, tree]
    have shared : Options.options_get_only g.catalog b.options .globalSession (Parse.bytes name) =
        Options.options_get_only g.catalog a.options .globalSession (Parse.bytes name) := by
      simp only [Options.options_get_only, Options.options_entries, Options.nodeTree, global]
    unfold Options.get
    change ([_ , Options.Node.globalSession].findSome? _) = ([_ , Options.Node.globalSession].findSome? _)
    simp only [List.findSome?_cons, List.findSome?_nil, localView, shared]
  unfold optionNumber Options.options_get_number
  rw [eq]

theorem sessionTree_present (options : Options.World) (id : Nat) :
    Options.nodeTree options (.session id) ≠ none ↔ id ∈ options.sessions.map Prod.fst := by
  change (options.sessions.find? (·.1 == id)).map Prod.snd ≠ none ↔
    id ∈ options.sessions.map Prod.fst
  cases found : options.sessions.find? (·.1 == id) with
  | none =>
    have absent : id ∉ options.sessions.map Prod.fst := by
      intro mem
      obtain ⟨pair, hm, eq⟩ := List.mem_map.mp mem
      exact find_none_key found pair hm eq
    exact ⟨fun impossible => (impossible rfl).elim, fun mem => (absent mem).elim⟩
  | some pair =>
    obtain ⟨hm, eq⟩ := find_some_key found
    exact ⟨fun _ => List.mem_map.mpr ⟨pair, hm, eq⟩, fun _ => by simp⟩

theorem AutomaticRenumberOff.retained {g : Given} {a b : State} (h : AutomaticRenumberOff g a)
    (keep : SessionTreesRetained a.options b.options) : AutomaticRenumberOff g b := by
  intro id mem
  have live := (sessionTree_present b.options id).mpr mem
  rcases keep.localTree id with same | missing
  · have source := (sessionTree_present a.options id).mp (same ▸ live)
    exact (optionNumber_session keep.global same).trans (h id source)
  · exact (live missing).elim

theorem freeSession_retains (options : Options.World) (id : Nat) :
    SessionTreesRetained options (Options.options_free options (.session id)) := by
  refine ⟨rfl, fun other => ?_⟩
  change ((options.sessions.filter (·.1 != id)).find? (·.1 == other)).map Prod.snd =
    (options.sessions.find? (·.1 == other)).map Prod.snd ∨
    ((options.sessions.filter (·.1 != id)).find? (·.1 == other)).map Prod.snd = none
  rw [List.find?_filter]
  by_cases same : other = id
  · subst other
    have eq : (fun p : Nat × Options.Tree => decide ((p.1 != id) = true ∧ (p.1 == id) = true)) = fun _ => false := by
      funext p
      simp
    rw [eq]
    exact Or.inr (by simp)
  · have eq : (fun p : Nat × Options.Tree => decide ((p.1 != id) = true ∧ (p.1 == other) = true)) =
        fun p => p.1 == other := by
      funext p
      by_cases hit : p.1 = other <;> simp [hit, same]
    rw [eq]
    exact Or.inl rfl

theorem dropWindow_retains (st : State) (wid : Nat) :
    SessionTreesRetained st.options (dropWindow st wid).options := by
  have keep (panes : List Pane) (w : Options.World) :
      SessionTreesRetained w (panes.foldl (fun opts p => Options.options_free opts (.pane p.id)) w) := by
    induction panes generalizing w with
    | nil => exact .refl _
    | cons p ps ih =>
      rw [List.foldl_cons]
      let next := Options.options_free w (.pane p.id)
      have same : SessionTreesRetained w next := .same rfl rfl
      exact same.trans (ih next)
  unfold dropWindow
  let trimmed := Options.options_free st.options (.window wid)
  have first : SessionTreesRetained st.options trimmed := .same rfl rfl
  cases windowById st wid with
  | none => exact first
  | some w => exact first.trans (keep w.panes trimmed)

theorem releaseWindow_retains (st : State) (wid : Nat) (pin : Option Nat) :
    SessionTreesRetained st.options (releaseWindow st wid pin).1.options := by
  unfold releaseWindow
  split
  · exact .refl _
  · exact dropWindow_retains _ _

theorem destroySession_retains (st : State) (s : Session) (pin : Option Nat) :
    SessionTreesRetained st.options (destroySession st s pin).1.options := by
  unfold destroySession
  let all := sessionLinkOrder s
  have keep (ls : List Winlink) (acc : State × List String) :
      SessionTreesRetained acc.1.options (ls.foldl (fun (state, events) link =>
        let linkedLater := (all.dropWhile (·.index != link.index)).drop 1
        let linkPin := if linkedLater.any (·.window == link.window) then some link.window else pin
        let (state, close) := releaseWindow state link.window linkPin
        (state, events ++ ["window-unlinked"] ++ close)) acc).1.options := by
    induction ls generalizing acc with
    | nil => exact .refl _
    | cons l ls ih =>
      rw [List.foldl_cons]
      rcases acc with ⟨state, events⟩
      let later := (all.dropWhile (·.index != l.index)).drop 1
      let p := if later.any (·.window == l.window) then some l.window else pin
      have h := releaseWindow_retains state l.window p
      cases released : releaseWindow state l.window p with
      | mk after close =>
        rw [released] at h
        dsimp only
        rw [show releaseWindow state l.window _ = (after, close) from released]
        exact h.trans (ih (after, events ++ ["window-unlinked"] ++ close))
  let gone := removeSession st s.id
  let gone := { gone with
    options := Options.options_free gone.options (.session s.id)
    marked := gone.marked.filter (·.session != s.id) }
  exact (freeSession_retains st.options s.id).trans (keep all (gone, ["session-closed"]))

theorem dropLink_retains (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    SessionTreesRetained st.options (dropLink st s l pin).1.options :=
  releaseWindow_retains (clearLinkMark (replaceSession st (eraseLink s l.index)) s.id l.index) l.window pin

theorem select_options (st : State) (s : Session) (i : Nat) : (select st s i).1.options = st.options := by
  unfold select
  split <;> rfl

theorem detach_retains (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    SessionTreesRetained st.options (detach st s l pin).1.options := by
  unfold detach
  split
  · exact destroySession_retains _ _ _
  · split
    · dsimp only
      split
      · rename_i i _
        exact (select_options st s i) ▸ dropLink_retains (select st s i).1 (select st s i).2.1 l pin
      · exact dropLink_retains _ _ _ _
    · exact dropLink_retains _ _ _ _

theorem renumberIf_retains (g : Given) (st : State) (id : Nat) :
    SessionTreesRetained st.options (renumberIf g st id).options := by
  unfold renumberIf
  split
  · split
    · unfold renumber
      dsimp only
      split <;> exact .refl _
    · exact .refl _
  · exact .refl _

theorem renumberIfCollision_inactive {g : Given} {st : State} {id : Nat}
    (h : AutomaticRenumberOff g st) (opts : OptionsMatch st) :
    renumberIfCollision g st id = false := by
  unfold renumberIfCollision
  cases got : sessionById st id with
  | none => rfl
  | some s =>
    obtain ⟨member, sid⟩ := session_lookup got
    have key := opts.sessions.mem_iff.mpr (List.mem_map.mpr ⟨s, member, sid⟩)
    simp [h id key]

end Tmuxspec.Server.Sessions
