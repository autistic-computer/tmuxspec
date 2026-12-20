import Tmuxspec.Server.PanesWfRelocation

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

theorem replaceSession_member {st : State} {s t : Session}
    (member : s ∈ st.sessions) (id : t.id = s.id) :
    t ∈ (replaceSession st t).sessions :=
  List.mem_map.mpr ⟨s, member, by simp [id]⟩

theorem replaceSession_other_member {st : State} {s t : Session}
    (member : s ∈ st.sessions) (id : s.id ≠ t.id) :
    s ∈ (replaceSession st t).sessions :=
  List.mem_map.mpr ⟨s, member, by simp [id]⟩

theorem attachExistingLink_wellFormed {st : State} {s : Session} {l : Winlink} {w : Window}
    {d : Bool} (wf : WellFormed st) (sm : s ∈ st.sessions) (wm : w ∈ st.windows)
    (wid : w.id = l.window) (available : linkAt s l.index = none) :
    WellFormed (replaceSession st (attachLink s l d)) := by
  let t := attachLink s l d
  obtain ⟨tid, name, links⟩ := attachLink_view s l d
  have member : t ∈ (replaceSession st t).sessions := replaceSession_member sm tid
  have keep (old : Session) (hm : old ∈ st.sessions) :
      ∃ new ∈ (replaceSession st t).sessions, new.id = old.id ∧ ∀ q ∈ old.links, q ∈ new.links := by
    by_cases h : old.id = s.id
    · have eq := same_of_mem_nodup_map wf.sessionIds hm sm h
      subst old
      exact ⟨t, member, tid, fun q hq => (links q).mpr (.inr hq)⟩
    · exact ⟨old, replaceSession_other_member hm (fun e => h (e.trans tid)), rfl, fun _ h => h⟩
  refine replaceSession_wellFormed wf ?_ (attachLink_valid d (wf.sessionsValid s sm) available) ?_
  · intro old ho eq
    have same := same_of_mem_nodup_map wf.sessionIds ho sm (eq.trans tid)
    exact (congrArg Session.name same).trans name.symm
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro new hn q hq
      rcases mem_replace (key := Session.id) hn with rfl | existing
      · rcases (links q).mp hq with rfl | old
        · exact ⟨w, wm, wid⟩
        · exact wf.linkWindows s sm q old
      · exact wf.linkWindows new existing q hq
    · intro old ho
      obtain ⟨a, ha, q, hq, eq⟩ := wf.windowLinks old ho
      obtain ⟨b, hb, _, kept⟩ := keep a ha
      exact ⟨b, hb, q, kept q hq, eq⟩
    · intro c hc i hi
      obtain ⟨a, ha, eq⟩ := wf.clientSessions c hc i hi
      obtain ⟨b, hb, bid, _⟩ := keep a ha
      exact ⟨b, hb, bid.trans eq⟩
    · intro m hm
      obtain ⟨a, ha, q, hq, old, ho, aid, idx, win, pane⟩ := wf.markedPane m hm
      obtain ⟨b, hb, bid, kept⟩ := keep a ha
      exact ⟨b, hb, q, kept q hq, old, ho, bid.trans aid, idx, win, pane⟩

theorem linkAt_mem_key {s : Session} {idx : Nat} {l : Winlink} (eq : linkAt s idx = some l) :
    l ∈ s.links ∧ l.index = idx :=
  ⟨List.mem_of_find?_eq_some eq, beq_iff_eq.mp (List.find?_some (p := fun q : Winlink => q.index == idx) eq)⟩

theorem linkAt_of_member {s : Session} {l : Winlink} (wf : s.Valid) (member : l ∈ s.links) :
    linkAt s l.index = some l := by
  have distinct : (s.links.map Winlink.index).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact (linkIndices_ordered wf).imp Nat.ne_of_lt
  exact find_member_key distinct member

theorem detachReferences {st out : State} {s : Session} {idx : Nat} (wf : WellFormed st)
    (windows : out.windows = st.windows) (sm : s ∈ st.sessions)
    (back : ∀ a ∈ out.sessions, ∀ l ∈ a.links, ∃ old ∈ st.sessions, l ∈ old.links)
    (keep : ∀ a ∈ st.sessions, ∀ l ∈ a.links, (a.id ≠ s.id ∨ l.index ≠ idx) →
      ∃ b ∈ out.sessions, b.id = a.id ∧ l ∈ b.links)
    (other : ∀ l ∈ s.links, l.index = idx → ∃ a ∈ st.sessions, ∃ q ∈ a.links,
      q.window = l.window ∧ (a.id ≠ s.id ∨ q.index ≠ idx))
    (clients : ∀ c ∈ out.clients, ∀ i, c.session = some i → ∃ b ∈ out.sessions, b.id = i)
    (mark : ∀ m, out.marked = some m →
      st.marked = some m ∧ (m.session ≠ s.id ∨ m.index ≠ idx)) :
    ReferencesMatch out := by
  refine ⟨?_, ?_, clients, ?_⟩
  · intro a ha l hl
    obtain ⟨old, ho, oq⟩ := back a ha l hl
    obtain ⟨w, hw, eq⟩ := wf.linkWindows old ho l oq
    exact ⟨w, windows.symm ▸ hw, eq⟩
  · intro w hw
    obtain ⟨a, ha, l, hl, wid⟩ := wf.windowLinks w (windows ▸ hw)
    by_cases sid : a.id = s.id
    · by_cases i : l.index = idx
      · have same := same_of_mem_nodup_map wf.sessionIds ha sm sid
        subst a
        obtain ⟨old, ho, q, hq, eq, safe⟩ := other l hl i
        obtain ⟨b, hb, _, qmem⟩ := keep old ho q hq safe
        exact ⟨b, hb, q, qmem, eq.trans wid⟩
      · obtain ⟨b, hb, _, kept⟩ := keep a ha l hl (.inr i)
        exact ⟨b, hb, l, kept, wid⟩
    · obtain ⟨b, hb, _, kept⟩ := keep a ha l hl (.inl sid)
      exact ⟨b, hb, l, kept, wid⟩
  · intro m hm
    obtain ⟨was, safe⟩ := mark m hm
    obtain ⟨a, ha, l, hl, w, hw, sid, i, wid, pane⟩ := wf.markedPane m was
    obtain ⟨b, hb, bid, kept⟩ := keep a ha l hl (by simpa only [sid, i] using safe)
    exact ⟨b, hb, l, kept, w, windows.symm ▸ hw, bid.trans sid, i, wid, pane⟩

theorem detachRelinked_wellFormed {st : State} {s : Session} {idx : Nat}
    (wf : WellFormed st) (sm : s ∈ st.sessions) (un : s.group = none)
    (other : ∀ l ∈ s.links, l.index = idx → ∃ a ∈ st.sessions, ∃ q ∈ a.links,
      q.window = l.window ∧ (a.id ≠ s.id ∨ q.index ≠ idx))
    (mark : ∀ m, st.marked = some m → m.session ≠ s.id ∨ m.index ≠ idx) :
    WellFormed (detachLink st s idx) := by
  unfold detachLink
  cases dropped : dropLinks s (·.index != idx) with
  | some t =>
    have group := (dropLinks_group dropped).trans un
    simp only [synchronizeGroup, group]
    obtain ⟨tid, name, links⟩ := dropLinks_view dropped
    refine replaceSession_wellFormed wf ?_ (dropLinks_valid (wf.sessionsValid s sm) dropped) ?_
    · intro old ho eq
      have same := same_of_mem_nodup_map wf.sessionIds ho sm (eq.trans tid)
      exact (congrArg Session.name same).trans name.symm
    · have tm : t ∈ (replaceSession st t).sessions := replaceSession_member sm tid
      apply detachReferences (out := replaceSession st t) wf rfl sm _ _ other _ (fun m hm => ⟨hm, mark m hm⟩)
      · intro a ha l hl
        rcases mem_replace (key := Session.id) ha with rfl | ha
        · rw [links] at hl
          exact ⟨s, sm, (List.mem_filter.mp hl).1⟩
        · exact ⟨a, ha, hl⟩
      · intro old ho l hl safe
        by_cases h : old.id = s.id
        · have same := same_of_mem_nodup_map wf.sessionIds ho sm h
          subst old
          refine ⟨t, tm, tid, ?_⟩
          rw [links]
          exact List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr (safe.resolve_left (by simp))⟩
        · exact ⟨old, replaceSession_other_member ho (fun e => h (e.trans tid)), rfl, hl⟩
      · intro c hc i hi
        obtain ⟨old, ho, eq⟩ := wf.clientSessions c hc i hi
        by_cases h : old.id = s.id
        · exact ⟨t, tm, tid.trans (h.symm.trans eq)⟩
        · exact ⟨old, replaceSession_other_member ho (fun e => h (e.trans tid)), eq⟩
  | none =>
    simp only [un, Option.isSome, Bool.false_and, Bool.not_false, Bool.and_true]
    let ss := (removeSession st s.id).sessions
    let out := reconcileLinks st ss
    change WellFormed out
    have kept (a : Session) : a ∈ ss ↔ a ∈ st.sessions ∧ a.id ≠ s.id := by
      simp [ss, removeSession]
    have live (i : Nat) : ss.any (·.id == i) = true ↔ (st.sessions.any (·.id == i) = true ∧ i ≠ s.id) := by
      simp only [List.any_eq_true, beq_iff_eq, kept]
      constructor
      · rintro ⟨a, ⟨ha, ne⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, ne⟩
      · rintro ⟨⟨a, ha, rfl⟩, ne⟩
        exact ⟨a, ⟨ha, ne⟩, rfl⟩
    refine ⟨{ removeSession_registry wf.toRegistryWF s.id with }, ?_, ⟨?_, wf.optionsMatch.windows,
      wf.optionsMatch.panes⟩⟩
    · refine detachReferences (out := out) wf rfl sm ?_ ?_ other (reconcileLinks_clients st ss) ?_
      · intro a ha l hl
        exact ⟨a, ((kept a).mp ha).1, hl⟩
      · intro a ha l hl safe
        have ne : a.id ≠ s.id := by
          intro h
          have same := same_of_mem_nodup_map wf.sessionIds ha sm h
          subst a
          have remains : l ∈ s.links.filter (·.index != idx) :=
            List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr (safe.resolve_left (by simp))⟩
          obtain ⟨t, eq⟩ := dropLinks_of_mem remains
          rw [dropped] at eq
          contradiction
        exact ⟨a, (kept a).mpr ⟨ha, ne⟩, rfl, hl⟩
      · intro m hm
        have old := Option.eq_some_of_filter_eq_some hm
        exact ⟨old, mark m old⟩
    · let present := fun i => ss.any (·.id == i)
      change ((st.options.sessions.filter (present ∘ Prod.fst)).map Prod.fst).Perm _
      rw [← List.filter_map (f := Prod.fst) (p := present)]
      refine (wf.optionsMatch.sessions.filter present).trans (List.Perm.of_eq ?_)
      change (List.map Session.id st.sessions).filter present = ss.map Session.id
      rw [List.filter_map (f := Session.id) (p := present)]
      congr 1
      apply List.filter_congr
      intro a ha
      by_cases ne : a.id = s.id
      · have absent : ss.any (·.id == a.id) = false := by
          cases e : ss.any (·.id == a.id) with
          | false => rfl
          | true => exact ((live a.id).mp e).2 ne |>.elim
        simpa [present, Function.comp_def, ne] using absent
      · have hit := (live a.id).mpr ⟨List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true _⟩, ne⟩
        simp [present, Function.comp_def, hit, ne]

theorem breakExisting_wellFormed (g : Given) (original st : State) (inv : Invocation)
    (cmd : Command) (src dst : Session) (old idx : Nat) (w : Window) (p : Pane)
    (name : Option Bytes) (start : WellFormed original) (wf : WellFormed st)
    (un : Ungrouped st) (dm : dst ∈ st.sessions) (wm : w ∈ st.windows) :
    WellFormed (breakExisting g original st inv cmd src dst old idx w p name).state := by
  let add : Winlink := ⟨idx, w.id⟩
  let t := attachLink dst add (has cmd 'd')
  let opened := replaceSession st t
  let marked := relinkMark opened.marked src.id t.id old idx
  let retargeted := relinkPaneMark opened src.id t.id old idx
  let draft := match name with
    | none => retargeted
    | some nm => setNumber (replaceWindow retargeted { w with name := nm }) (.window w.id) "automatic-rename" 0
  have draftSessions : draft.sessions = opened.sessions := by cases name <;> rfl
  have draftMark : draft.marked = marked := by cases name <;> rfl
  have finish (s : Session) (taken : Winlink)
      (foundSession : sessionById st src.id = some s) (look : linkAt s old = some taken)
      (key : taken.window = w.id) (free : linkAt dst idx = none) :
      WellFormed (detachLink draft ((sessionById draft src.id).getD src) old) := by
    have sm : s ∈ st.sessions := List.mem_of_find?_eq_some foundSession
    have sid : s.id = src.id := beq_iff_eq.mp (List.find?_some (p := fun a : Session => a.id == src.id) foundSession)
    have ⟨tm, ti⟩ := linkAt_mem_key look
    obtain ⟨tid, _, added⟩ := attachLink_view dst add (has cmd 'd')
    have tMem : t ∈ opened.sessions := replaceSession_member dm tid
    have addMem : add ∈ t.links := (added add).mpr (.inl rfl)
    have openedWf : WellFormed opened := attachExistingLink_wellFormed wf dm wm rfl free
    let source := if s.id = t.id then t else s
    have sourceMem : source ∈ opened.sessions := by
      by_cases h : s.id = t.id
      · simpa [source, h] using tMem
      · simp only [source, h, ite_false]
        exact replaceSession_other_member sm h
    have sourceId : source.id = src.id := by
      by_cases h : s.id = t.id
      · simpa [source, h] using h.symm.trans sid
      · simpa [source, h] using sid
    have takenMem : taken ∈ source.links := by
      by_cases h : s.id = t.id
      · have eq : s = dst := same_of_mem_nodup_map wf.sessionIds sm dm (h.trans tid)
        simpa only [source, h, ite_true] using (added taken).mpr (.inr (eq ▸ tm))
      · simpa [source, h] using tm
    have indexApart (same : t.id = src.id) : idx ≠ old := by
      intro eq
      have sd : s = dst := same_of_mem_nodup_map wf.sessionIds sm dm
        (sid.trans (same.symm.trans tid))
      have clash : linkAt dst idx = some taken := by simpa [sd, eq] using look
      rw [free] at clash
      contradiction
    have apart : t.id ≠ source.id ∨ add.index ≠ old := by
      by_cases h : t.id = source.id
      · exact .inr (indexApart (h.trans sourceId))
      · exact .inl h
    have uniq (q : Winlink) (qm : q ∈ source.links) (qi : q.index = old) : q = taken := by
      have valid := openedWf.sessionsValid source sourceMem
      have h := linkAt_of_member valid qm
      rw [qi, ← ti, linkAt_of_member valid takenMem] at h
      exact (Option.some.inj h).symm
    have markFacts (m : Mark) (hm : marked = some m) :
        MarkValid opened.sessions opened.windows m ∧ (m.session ≠ src.id ∨ m.index ≠ old) := by
      unfold marked relinkMark at hm
      obtain ⟨prev, hp, trace⟩ := Option.bind_eq_some_iff.mp hm
      by_cases moved : (prev.session == src.id && prev.index == old) = true
      · rw [ite_eq_left moved] at trace
        by_cases same : src.id = t.id
        · have dest := beq_iff_eq.mpr same
          rw [ite_eq_left dest] at trace
          have eq := Option.some.inj trace
          subst m
          have hit : prev.session = src.id ∧ prev.index = old := by simpa using moved
          obtain ⟨a, ha, q, hq, owner, ho, aid, qi, wid, pm⟩ := openedWf.markedPane prev hp
          have aSource := same_of_mem_nodup_map openedWf.sessionIds ha sourceMem
            (aid.trans (hit.1.trans sourceId.symm))
          subst a
          have matchLink := uniq q hq (qi.trans hit.2)
          subst q
          exact ⟨⟨t, tMem, add, addMem, owner, ho, same.symm.trans hit.1.symm, rfl,
            wid.trans key, pm⟩, .inr (indexApart same.symm)⟩
        · rw [ite_eq_right (fun h => same (beq_iff_eq.mp h))] at trace
          contradiction
      · rw [ite_eq_right moved] at trace
        have eq := Option.some.inj trace
        subst m
        refine ⟨openedWf.markedPane prev hp, ?_⟩
        by_cases hm : prev.session = src.id
        · exact .inr (fun hi => moved (by simp [hm, hi]))
        · exact .inl hm
    have retargetedWf : WellFormed retargeted :=
      (updateMarkFields_preserves opened marked retargeted.displacedMark (fun m h => (markFacts m h).1)).wf openedWf
    have draftWf : WellFormed draft := by
      cases name with
      | none => exact retargetedWf
      | some nm =>
        have live : w ∈ retargeted.windows := wm
        have valid : ({ w with name := nm } : Window).Valid :=
          { retargetedWf.windowsValid w live with }
        have renamed := (replace_metadata_of_mem retargetedWf live
          (w := { w with name := nm }) rfl valid rfl rfl).wf retargetedWf
        exact (setOption_preserves _ _ _ _).wf renamed
    have sourceDraft : source ∈ draft.sessions := draftSessions.symm ▸ sourceMem
    have lookup : sessionById draft src.id = some source := by
      rw [← sourceId]
      exact find_member_key draftWf.sessionIds sourceDraft
    rw [lookup]
    apply detachRelinked_wellFormed draftWf sourceDraft
    · have group : source.group = none := by
        by_cases h : s.id = t.id
        · simpa only [source, h, ite_true] using (attachLink_group dst add (has cmd 'd')).trans (un dst dm)
        · simpa only [source, h, ite_false] using un s sm
      exact group
    · intro q hq qi
      rw [uniq q hq qi, key]
      exact ⟨t, draftSessions.symm ▸ tMem, add, addMem, rfl, apart⟩
    · intro m hm
      rw [draftMark] at hm
      rw [sourceId]
      exact (markFacts m hm).2
  unfold breakExisting
  simp only [Id.run, Pure.pure]
  split
  · exact wf
  · split
    · exact wf
    · rename_i vacant
      split
      · rename_i l found
        split
        · exact wf
        · rename_i correct
          have free : linkAt dst idx = none := by
            cases h : linkAt dst idx with
            | none => rfl
            | some l => exact (vacant l h).elim
          have key : l.window = w.id := by
            exact Classical.byContradiction (fun bad => correct (bne_iff_ne.mpr bad))
          cases source : sessionById st src.id with
          | none => simp [source] at found
          | some s =>
            have target : linkAt s old = some l := by simpa [source] using found
            have done := finish s l source target key free
            have gr : t.group = none := (attachLink_group dst add (has cmd 'd')).trans (un dst dm)
            simp only [synchronizeGroup, show (attachLink dst ⟨idx, w.id⟩ (has cmd 'd')).group = none from gr]
            repeat' first | exact done | (apply printResult_property start; exact done) | split
      · exact wf

end Tmuxspec.Server.Panes
