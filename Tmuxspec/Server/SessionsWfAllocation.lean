import Tmuxspec.Server.SessionsWfKill

namespace Tmuxspec.Server.Sessions

theorem numbered_inj {a b : Nat} (h : numbered a = numbered b) : a = b := by
  unfold numbered Parse.bytes at h
  have bytes : a.repr.toByteArray.data.toList = b.repr.toByteArray.data.toList := h
  have text : a.repr = b.repr := String.toByteArray_inj.mp (by
    apply ByteArray.ext
    exact Array.toList_inj.mp bytes)
  have digits : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    simpa using congrArg String.toList text
  simpa only [Nat.ofDigitChars_ten_toDigits] using congrArg (fun ds => Nat.ofDigitChars 10 ds 0) digits

theorem nodup_map_injective {xs : List α} (h : xs.Nodup) (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact h.imp fun ne eq => ne (inj _ _ eq)

theorem freshName_spec (st : State) :
    st.nextSession ≤ (freshName st).1 ∧ sessionByName st (freshName st).2 = none := by
  let offsets := List.range (st.sessions.length + 1)
  let candidate := fun offset => (sessionByName st (numbered (st.nextSession + offset))).isNone
  have choice : ∃ i, offsets.find? candidate = some i := by
    cases found : offsets.find? candidate with
    | some i => exact ⟨i, rfl⟩
    | none =>
      exfalso
      let pool := offsets.map fun offset => numbered (st.nextSession + offset)
      have distinct : pool.Nodup := nodup_map_injective (List.nodup_range) _ fun a b eq => by
        have h := numbered_inj eq
        omega
      have contained : pool ⊆ st.sessions.map Session.name := by
        intro name mem
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
        have h := List.find?_eq_none.mp found i hi
        cases eq : sessionByName st (numbered (st.nextSession + i)) with
        | none => simp [candidate, eq] at h
        | some s =>
          obtain ⟨hs, key⟩ := find_some_key (key := Session.name) eq
          exact List.mem_map.mpr ⟨s, hs, key⟩
      have len := distinct.length_le_of_subset contained
      simp [pool, offsets] at len
      omega
  obtain ⟨i, found⟩ := choice
  have absent := List.find?_some (a := i) (p := candidate) found
  have clear : sessionByName st (numbered (st.nextSession + i)) = none := by
    simpa [candidate] using absent
  have id : (freshName st).1 = st.nextSession + i := by
    change st.nextSession + (offsets.find? candidate).getD st.sessions.length = _
    rw [found]
    rfl
  refine ⟨by rw [id]; omega, ?_⟩
  change sessionByName st (numbered (freshName st).1) = none
  rwa [id]

theorem vacancy_sound {s : Session} {start idx : Nat} {wrap : Bool}
    (found : vacancy s start wrap = some idx) :
    linkAt s idx = none ∧ (wrap = false → start ≤ idx) := by
  obtain ⟨offset, _, hit⟩ := List.exists_of_findSome?_eq_some found
  let k := if wrap then (start + offset) % (maxIndex + 1) else start + offset
  change (if k > maxIndex || (linkAt s k).isSome then none else some k) = some idx at hit
  by_cases bad : (decide (k > maxIndex) || (linkAt s k).isSome) = true
  · rw [ite_eq_left bad] at hit
    contradiction
  · rw [ite_eq_right bad] at hit
    have eq := Option.some.inj hit
    refine ⟨?_, ?_⟩
    · rw [← eq]
      cases looked : linkAt s k with
      | none => rfl
      | some l => simp [looked] at bad
    · intro noWrap
      simp [k, noWrap] at eq
      omega

def shiftIndex (start free idx : Nat) : Nat :=
  if start ≤ idx && idx < free then idx + 1 else idx

def shuffleRange (s : Session) (anchor : Option Winlink) (before : Bool) :
    Option (Nat × Nat) := do
  let link ← anchor
  if link.index >= maxIndex then none else
  let start := link.index + if before then 0 else 1
  let free ← vacancy s start false
  if free >= maxIndex then none else
  return (start, free)

theorem shuffle_eq_range (st : State) (s : Session) (anchor : Option Winlink) (before : Bool) :
    shuffle st s anchor before = (shuffleRange s anchor before).map fun (start, free) =>
      let key := shiftIndex start free
      let shifted := shiftedSession s key
      (rekeyMark (replaceSession st shifted) s.id key, shifted, start, key) := by
  cases anchor with
  | none => rfl
  | some link =>
    let start := link.index + if before then 0 else 1
    by_cases bound : link.index ≥ maxIndex
    · simp [shuffle, shuffleRange, bind, Option.bind, bound]
    · cases hit : vacancy s start false with
      | none => simp [shuffle, shuffleRange, bind, Option.bind, bound, show
          link.index + (if before then 0 else 1) = start from rfl, hit]
      | some free =>
        have key : (fun idx => if start ≤ idx ∧ idx < free then idx + 1 else idx) =
            shiftIndex start free := by
          funext idx
          simp only [shiftIndex, Bool.and_eq_true, decide_eq_true_eq]
        by_cases last : free ≥ maxIndex <;>
          simp [shuffle, shuffleRange, bind, Option.bind, bound, show
            link.index + (if before then 0 else 1) = start from rfl, hit, last, pure, key]

theorem shuffleRange_gap {s : Session} {anchor : Option Winlink} {before : Bool}
    {start free : Nat} (found : shuffleRange s anchor before = some (start, free)) :
    start ≤ free ∧ linkAt s free = none := by
  cases anchor with
  | none => contradiction
  | some link =>
    let i := link.index + if before then 0 else 1
    by_cases bound : link.index ≥ maxIndex
    · simp [shuffleRange, bind, Option.bind, bound] at found
    · cases hit : vacancy s i false with
      | none => simp [shuffleRange, bind, Option.bind, bound, show
          link.index + (if before then 0 else 1) = i from rfl, hit] at found
      | some j =>
        by_cases last : j ≥ maxIndex
        · simp [shuffleRange, bind, Option.bind, bound, show
            link.index + (if before then 0 else 1) = i from rfl, hit, last] at found
        · have pair : (i, j) = (start, free) := by
            simpa [shuffleRange, bind, Option.bind, bound, show
              link.index + (if before then 0 else 1) = i from rfl, hit, last, pure] using found
          obtain ⟨left, right⟩ := Prod.mk.inj pair
          rw [← left, ← right]
          exact ⟨(vacancy_sound hit).2 rfl, (vacancy_sound hit).1⟩

theorem shuffleRange_vacant {s : Session} {anchor : Option Winlink} {before : Bool}
    {start free : Nat} (found : shuffleRange s anchor before = some (start, free)) :
    linkAt (shiftedSession s (shiftIndex start free)) start = none := by
  have gap := shuffleRange_gap found
  apply List.find?_eq_none.mpr
  intro l member
  obtain ⟨old, mem, rfl⟩ := List.mem_map.mp member
  change ¬ (shiftIndex start free old.index == start) = true
  rw [beq_iff_eq]
  intro eq
  unfold shiftIndex at eq
  split at eq
  · rename_i shifted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at shifted
    omega
  · have ends : old.index = free := by
      rename_i unchanged
      have missing : ¬ (start ≤ old.index ∧ old.index < free) := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using unchanged
      omega
    have absent := List.find?_eq_none.mp gap.2 old mem
    simp [ends] at absent

theorem shiftIndex_strict {start free a b : Nat} (lt : a < b) (none : b ≠ free) :
    shiftIndex start free a < shiftIndex start free b := by
  unfold shiftIndex
  split <;> split <;> simp_all <;> omega

theorem shiftIndex_inj {start free a b : Nat} (ha : a ≠ free) (hb : b ≠ free)
    (eq : shiftIndex start free a = shiftIndex start free b) : a = b := by
  rcases Nat.lt_trichotomy a b with lt | rfl | gt
  · exact ((Nat.ne_of_lt (shiftIndex_strict lt hb)) eq).elim
  · rfl
  · exact ((Nat.ne_of_lt (shiftIndex_strict gt ha)) eq.symm).elim

theorem shiftIndex_not_start {start free idx : Nat} (le : start ≤ free) (ne : idx ≠ free) :
    shiftIndex start free idx ≠ start := by
  unfold shiftIndex
  split <;> simp_all <;> omega

structure Shuffled (st : State) (s : Session) (out : State) (t : Session)
    (idx : Nat) (key : Nat → Nat) : Prop where
  state : out = rekeyMark (replaceSession st t) s.id key
  session : t = shiftedSession s key
  member : t ∈ out.sessions
  free : linkAt t idx = none
  wellFormed : WellFormed out

theorem shift_session_valid {s : Session} {start free : Nat} (valid : s.Valid)
    (absent : linkAt s free = none) :
    let key := shiftIndex start free
    ({ s with links := s.links.map fun l => { l with index := key l.index }
              current := key s.current
              lastWindows := s.lastWindows.map key } : Session).Valid := by
  let key := shiftIndex start free
  have none : ∀ l ∈ s.links, l.index ≠ free := find_none_key (key := Winlink.index) absent
  refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
  · rw [List.pairwise_map]
    exact valid.linkOrder.imp_of_mem fun {_ b} _ hb lt => shiftIndex_strict lt (none b hb)
  · obtain ⟨l, hl, eq⟩ := valid.currentLink
    exact ⟨_, List.mem_map_of_mem hl, congrArg key eq⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply valid.lastWindows.1.imp_of_mem
    intro a b ha hb diff eq
    obtain ⟨l, hl, la⟩ := valid.lastWindows.2 a ha
    obtain ⟨r, hr, rb⟩ := valid.lastWindows.2 b hb
    exact diff (shiftIndex_inj (la ▸ none l hl) (rb ▸ none r hr) eq)
  · intro i hi
    obtain ⟨old, ho, eq⟩ := List.mem_map.mp hi
    obtain ⟨l, hl, ix⟩ := valid.lastWindows.2 old ho
    exact ⟨_, List.mem_map_of_mem hl, (congrArg key ix).trans eq⟩

theorem shuffle_spec {st : State} {s : Session} {anchor : Option Winlink} {before : Bool}
    {out : State} {t : Session} {idx : Nat} {key : Nat → Nat}
    (wf : WellFormed st) (member : s ∈ st.sessions)
    (hit : shuffle st s anchor before = some (out, t, idx, key)) :
    Shuffled st s out t idx key := by
  cases anchor with
  | none => simp [shuffle] at hit
  | some l =>
    let start := l.index + if before then 0 else 1
    by_cases first : l.index ≥ maxIndex
    · simp [shuffle, first, bind, Option.bind] at hit
    · cases free : vacancy s start false with
      | none =>
        have f : vacancy s (l.index + if before then 0 else 1) false = none := free
        simp [shuffle, first, f, bind, Option.bind] at hit
      | some stop =>
        have facts := vacancy_sound free
        have f : vacancy s (l.index + if before then 0 else 1) false = some stop := free
        by_cases full : stop ≥ maxIndex
        · simp [shuffle, first, f, full, bind, Option.bind] at hit
        · let shifted := shiftedSession s (shiftIndex start stop)
          have norm : shuffle st s (some l) before =
              some (rekeyMark (replaceSession st shifted) s.id (shiftIndex start stop),
                shifted, start, shiftIndex start stop) := by
            simp only [shuffle, bind, Option.bind, first, ite_false, f, full, pure]
            <;> rfl
          rw [norm] at hit
          have eq := Option.some.inj hit
          simp only [Prod.mk.injEq] at eq
          obtain ⟨a, b, c, d⟩ := eq
          subst out
          subst t
          subst idx
          subst key
          have valid := shift_session_valid (start := start) (wf.sessionsValid s member) facts.1
          refine ⟨rfl, rfl, replaceSession_member member rfl, ?_, ?_⟩
          · apply List.find?_eq_none.mpr
            intro a ha
            obtain ⟨old, ho, rfl⟩ := List.mem_map.mp ha
            have none := find_none_key (key := Winlink.index) facts.1 old ho
            simp [shiftIndex_not_start (facts.2 rfl) none]
          · apply OpenWF.close
            apply reindex_open (t := shifted) (OpenWF.of_wellFormed wf []) member rfl rfl
              ⟨valid.linkOrder, valid.currentLink, valid.lastWindows⟩
            · intro a ha
              exact ⟨_, List.mem_map_of_mem ha, rfl, rfl⟩
            · intro a ha
              obtain ⟨old, ho, rfl⟩ := List.mem_map.mp ha
              exact ⟨old, ho, rfl⟩

end Tmuxspec.Server.Sessions
