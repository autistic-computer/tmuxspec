import Tmuxspec.Server.SessionsWfRemoval

namespace Tmuxspec.Server.Sessions

theorem reindex_open {st : State} {s t : Session} {orphans : List Nat} {key : Nat → Nat}
    (wf : OpenWF st orphans) (member : s ∈ st.sessions)
    (sid : t.id = s.id) (name : t.name = s.name) (valid : t.Valid)
    (forth : ∀ l ∈ s.links, ∃ q ∈ t.links, q.index = key l.index ∧ q.window = l.window)
    (back : ∀ q ∈ t.links, ∃ l ∈ s.links, q.window = l.window) :
    OpenWF (rekeyMark (replaceSession st t) s.id key) orphans := by
  have tm := replaceSession_member member sid
  have transfer (a : Session) (ha : a ∈ st.sessions) (l : Winlink) (hl : l ∈ a.links) :
      ∃ b ∈ (replaceSession st t).sessions, ∃ q ∈ b.links, b.id = a.id ∧ q.window = l.window ∧
        q.index = (if a.id == s.id then key l.index else l.index) := by
    by_cases eq : a.id = s.id
    · have same := registryId_inj Session.id wf.registry.sessionIds ha member eq
      subst a
      obtain ⟨q, hq, ix, win⟩ := forth l hl
      exact ⟨t, tm, q, hq, sid, win, by simpa using ix⟩
    · exact ⟨a, replaceSession_member_other ha (fun h => eq (h.trans sid)), l, hl, rfl, rfl,
        by simp [eq]⟩
  refine ⟨{ replaceSession_open_registry wf member sid name valid with },
    { replaceSession_options wf.options with }, ?_, ?_, ?_, ?_⟩
  · intro a ha q hq
    rcases replaceSession_member_cases ha with rfl | ⟨old, _⟩
    · obtain ⟨l, hl, eq⟩ := back q hq
      obtain ⟨w, hw, wid⟩ := wf.linked s member l hl
      exact ⟨w, hw, wid.trans eq.symm⟩
    · exact wf.linked a old q hq
  · intro w hw
    rcases wf.hosted w hw with ⟨a, ha, l, hl, eq⟩ | orphan
    · obtain ⟨b, hb, q, hq, _, win, _⟩ := transfer a ha l hl
      exact Or.inl ⟨b, hb, q, hq, win.trans eq⟩
    · exact Or.inr orphan
  · intro c hc id eq
    obtain ⟨a, ha, hid⟩ := wf.clients c hc id eq
    by_cases same : a.id = s.id
    · exact ⟨t, tm, sid.trans (same.symm.trans hid)⟩
    · exact ⟨a, replaceSession_member_other ha (fun h => same (h.trans sid)), hid⟩
  · intro m hm
    obtain ⟨old, ho, rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨a, ha, l, hl, w, hw, id, idx, win, pane⟩ := wf.mark old ho
    obtain ⟨b, hb, q, hq, bid, qwin, qidx⟩ := transfer a ha l hl
    by_cases eq : old.session = s.id
    · exact ⟨b, hb, q, hq, w, hw, by simp [eq, bid, id], by simpa [id, eq, idx] using qidx,
       win.trans qwin.symm, by simpa [eq] using pane⟩
    · exact ⟨b, hb, q, hq, w, hw, by simp [eq, bid, id], by simpa [id, eq, idx] using qidx,
       win.trans qwin.symm, by simpa [eq] using pane⟩

theorem nodup_filterMap_inj {as : List α} {f : α → Option β} (h : as.Nodup)
    (inj : ∀ a b x, f a = some x → f b = some x → a = b) : (as.filterMap f).Nodup := by
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp h
    cases hit : f a with
    | none => simpa [hit] using ih distinct
    | some v =>
      simp only [List.filterMap_cons_some hit, List.nodup_cons]
      refine ⟨?_, ih distinct⟩
      intro mem
      obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp mem
      exact absent (inj a b v hit eq ▸ hb)

def newLinkIndices (links : List Winlink) (base : Nat) : List Winlink :=
  (links.zipIdx base).map fun (l, i) => { l with index := i }

theorem zip_newLinkIndices (links : List Winlink) (base : Nat) :
    links.zip (newLinkIndices links base) =
      (links.zipIdx base).map fun (l, i) => (l, { l with index := i }) := by
  induction links generalizing base with
  | nil => rfl
  | cons l ls ih =>
    simp only [newLinkIndices, List.zipIdx_cons, List.map_cons, List.zip_cons_cons]
    congr 1
    exact ih (base + 1)

theorem newLinkIndices_pairwise (links : List Winlink) (base : Nat) :
    (newLinkIndices links base).Pairwise (fun a b => a.index < b.index) := by
  have ids : (newLinkIndices links base).map Winlink.index = List.range' base links.length := by
    simp [newLinkIndices, List.map_map, Function.comp_def]
  rw [← List.pairwise_map (f := Winlink.index), ids]
  exact List.pairwise_lt_range'

theorem windowLookupIndex_inj {links : List Winlink}
    (order : links.Pairwise (fun a b => a.index < b.index)) :
    ∀ a b i, ((links.find? (·.window == a)).map Winlink.index = some i) →
      ((links.find? (·.window == b)).map Winlink.index = some i) → a = b := by
  intro a b i ha hb
  obtain ⟨x, hx, ix⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨y, hy, iy⟩ := Option.map_eq_some_iff.mp hb
  have mid := registryId_inj Winlink.index (by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact order.imp Nat.ne_of_lt)
    (find_some_key hx).1 (find_some_key hy).1 (ix.trans iy.symm)
  exact (find_some_key hx).2.symm.trans ((congrArg Winlink.window mid).trans (find_some_key hy).2)

theorem renumber_open {g : Given} {st : State} {s : Session} {orphans : List Nat}
    (wf : OpenWF st orphans) (member : s ∈ st.sessions)
    (safe : (WindowHistory s).Nodup) : OpenWF (renumber g st s) orphans := by
  unfold renumber
  dsimp only
  split
  · exact wf
  · let base := baseIndex g st s
    let ls := newLinkIndices s.links base
    let pairs := s.links.zip ls
    let key := fun idx =>
      ((pairs.find? fun (old, _) => old.index == idx).map (·.2.index)).getD idx
    let windowKey := fun wid => (ls.find? (·.window == wid)).map Winlink.index
    let history := (WindowHistory s).filterMap windowKey
    have historyEq : (s.lastWindows.filterMap fun idx => do
        let old ← linkAt s idx
        let link ← ls.find? (·.window == old.window)
        return link.index) = history := by
      have same : (fun idx => do
          let old ← linkAt s idx
          let link ← ls.find? (·.window == old.window)
          pure link.index) = fun idx => ((linkAt s idx).map Winlink.window).bind windowKey := by
        funext a
        cases old : linkAt s a with
        | none => rfl
        | some l =>
          cases hit : ls.find? (·.window == l.window) <;>
            simp [windowKey, bind, Option.bind, Option.map, hit, pure]
      rw [same]
      exact (List.filterMap_filterMap (l := s.lastWindows)).symm
    have order := newLinkIndices_pairwise s.links base
    have old := wf.registry.sessionsValid s member
    have nd : (s.links.map Winlink.index).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact old.linkOrder.imp Nat.ne_of_lt
    have paired : ∀ a ∈ pairs, a.1 ∈ s.links ∧ a.2 ∈ ls ∧ a.2.window = a.1.window := by
      intro a ha
      have eq : pairs = (s.links.zipIdx base).map
          (fun (l, i) => (l, { l with index := i })) := zip_newLinkIndices _
          _
      rw [eq] at ha
      obtain ⟨⟨l, i⟩, hm, rfl⟩ := List.mem_map.mp ha
      refine ⟨?_, List.mem_map_of_mem hm, rfl⟩
      simpa [List.zipIdx_map_fst] using (List.mem_map_of_mem (f := Prod.fst) hm)
    have existsPair : ∀ l ∈ s.links, ∃ q ∈ pairs, q.1 = l := by
      intro l hl
      have eq : pairs.map Prod.fst = s.links := by
        change (s.links.zip (newLinkIndices s.links base)).map Prod.fst = _
        rw [zip_newLinkIndices, List.map_map]
        exact List.zipIdx_map_fst _ _
      exact List.mem_map.mp (show l ∈ pairs.map Prod.fst by rw [eq]; exact hl)
    have forth : ∀ l ∈ s.links, ∃ q ∈ ls, q.index = key l.index ∧ q.window = l.window := by
      intro l hl
      obtain ⟨p, hp, eq⟩ := existsPair l hl
      obtain ⟨q, found⟩ := find_key_exists (key := fun r : Winlink × Winlink => r.1.index)
        ⟨p, hp, congrArg Winlink.index eq⟩
      obtain ⟨hm, ix⟩ := find_some_key found
      obtain ⟨first, second, win⟩ := paired q hm
      have same := registryId_inj Winlink.index nd first hl ix
      exact ⟨q.2, second, by simp [key, found], win.trans (congrArg Winlink.window same)⟩
    have back : ∀ q ∈ ls, ∃ l ∈ s.links, q.window = l.window := by
      intro q hq
      obtain ⟨⟨l, i⟩, hm, rfl⟩ := List.mem_map.mp hq
      refine ⟨l, ?_, rfl⟩
      simpa [List.zipIdx_map_fst] using (List.mem_map_of_mem (f := Prod.fst) hm)
    let t := rebuildIndex s ls (key s.current) history
    have tValid : t.Valid := by
      refine ⟨order, ?_, ⟨nodup_filterMap_inj safe (windowLookupIndex_inj order), ?_⟩⟩
      · obtain ⟨l, hl, eq⟩ := old.currentLink
        obtain ⟨q, hq, iq, _⟩ := forth l hl
        exact ⟨q, hq, iq.trans (congrArg key eq)⟩
      · intro i hi
        obtain ⟨wid, _, hit⟩ := List.mem_filterMap.mp hi
        obtain ⟨q, hm, ij⟩ := Option.map_eq_some_iff.mp hit
        exact ⟨q, List.mem_of_find?_eq_some hm, ij⟩
    let displaced := st.displacedMark.map fun mark =>
      match displacedLink s mark with
      | none => mark
      | some link =>
        { mark with generation := t.linkGeneration, link := linkBirth t (key link.index) }
    let base := { st with displacedMark := displaced }
    have baseWf : OpenWF base orphans :=
      ⟨{ wf.registry with }, { wf.options with }, wf.linked, wf.hosted, wf.clients, wf.mark⟩
    change OpenWF (rekeyMark (replaceSession base (rebuildIndex s ls (key s.current)
      (s.lastWindows.filterMap fun idx => do
        let old ← linkAt s idx
        let link ← ls.find? (·.window == old.window)
        return link.index))) s.id key) orphans
    rw [historyEq]
    exact reindex_open baseWf member (t := t) rfl rfl tValid forth back

end Tmuxspec.Server.Sessions
