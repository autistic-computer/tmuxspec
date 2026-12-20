import Tmuxspec.Find.CurrentThm

namespace Tmuxspec.Find

open Resolution

namespace Strong

def unattachedRank (flags : Flags) (s : Session) : Nat :=
  if flags.preferUnattached && s.attached == 0 then 1 else 0

def hostPriorityLT (flags : Flags) (a b : Session) : Prop :=
  unattachedRank flags a < unattachedRank flags b ∨
    (unattachedRank flags a = unattachedRank flags b ∧
      (a.activity.sec < b.activity.sec ∨
        (a.activity.sec = b.activity.sec ∧ a.activity.usec < b.activity.usec)))

def hostPriorityEq (flags : Flags) (a b : Session) : Prop :=
  unattachedRank flags a = unattachedRank flags b ∧
    a.activity.sec = b.activity.sec ∧ a.activity.usec = b.activity.usec

def HostPreferred (flags : Flags) (a b : Session) : Prop :=
  a = b ∨ hostPriorityLT flags b a ∨
    (hostPriorityEq flags a b ∧ List.Lex (· < ·) a.name b.name)

theorem sessionBetter_iff :
    sessionBetter flags a b = true ↔ hostPriorityLT flags b a := by
  cases f : flags.preferUnattached <;> cases ha : (a.attached == 0) <;>
    cases hb : (b.attached == 0) <;>
    simp [sessionBetter, newer, unattachedRank, hostPriorityLT, f, ha, hb] <;> omega

theorem hostPreference_trans (hab : HostPreferred flags a b) (hbc : HostPreferred flags b c) :
    HostPreferred flags a c := by
  rcases hab with rfl | hab | ⟨hab, nab⟩
  · exact hbc
  rcases hbc with rfl | hbc | ⟨hbc, nbc⟩
  · exact Or.inr (Or.inl hab)
  · right; left
    unfold hostPriorityLT at *
    rcases hab with hab | ⟨_, hab | ⟨_, hab⟩⟩ <;>
      rcases hbc with hbc | ⟨_, hbc | ⟨_, hbc⟩⟩ <;> omega
  · right; left
    unfold hostPriorityEq at hbc
    simpa only [hostPriorityLT, hbc.1, hbc.2.1, hbc.2.2] using hab
  · rcases hbc with rfl | hbc | ⟨hbc, nbc⟩
    · exact Or.inr (Or.inr ⟨hab, nab⟩)
    · right; left
      unfold hostPriorityEq at hab
      simpa only [hostPriorityLT, hab.1, hab.2.1, hab.2.2] using hbc
    · exact Or.inr (Or.inr ⟨⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1,
        hab.2.2.trans hbc.2.2⟩, List.lex_trans UInt8.lt_trans nab nbc⟩)

theorem hostPreference_keep (earlier : List.Lex (· < ·) b.name a.name)
    (keep : sessionBetter flags a b = false) :
    HostPreferred flags b a := by
  have h : ¬ hostPriorityLT flags b a := by
    rw [← sessionBetter_iff, keep]
    decide
  unfold hostPriorityLT at h
  by_cases lt : hostPriorityLT flags a b
  · exact Or.inr (Or.inl lt)
  · exact Or.inr (Or.inr ⟨by
      unfold hostPriorityLT at lt
      unfold hostPriorityEq
      omega, earlier⟩)

theorem bestSession_prefers (test : Session → Bool) (xs : List Session)
    (sorted : xs.Pairwise (fun a b => List.Lex (· < ·) a.name b.name))
    (initial : Option Session)
    (before : ∀ b, initial = some b → ∀ a ∈ xs, List.Lex (· < ·) b.name a.name)
    (hit : xs.foldl (fun best a =>
        if test a && best.all (sessionBetter flags a) then some a else best) initial = some s) :
    (∀ a ∈ xs, test a = true → HostPreferred flags s a) ∧
      (∀ b, initial = some b → HostPreferred flags s b) := by
  induction xs generalizing initial with
  | nil =>
    simp only [List.foldl_nil] at hit
    subst initial
    refine ⟨by simp, ?_⟩
    intro b hb
    cases hb
    exact Or.inl rfl
  | cons a tail ih =>
    obtain ⟨atHead, sortedTail⟩ := List.pairwise_cons.mp sorted
    rw [List.foldl_cons] at hit
    cases choose : (test a && initial.all (sessionBetter flags a)) with
    | true =>
      simp only [choose, ite_true] at hit
      obtain ⟨others, first⟩ := ih sortedTail (some a)
        (fun b he t hm => by cases he; exact atHead t hm) hit
      refine ⟨?_, ?_⟩
      · intro t hm ht
        rcases List.mem_cons.mp hm with rfl | hm
        · exact first _ rfl
        · exact others t hm ht
      · intro b hb
        have better : sessionBetter flags a b = true := by
          simpa [hb] using (Bool.and_eq_true_iff.mp choose).2
        exact hostPreference_trans (first a rfl) (Or.inr (Or.inl (sessionBetter_iff.mp better)))
    | false =>
      simp only [choose, Bool.false_eq_true, ite_false] at hit
      obtain ⟨others, prev⟩ := ih sortedTail initial
        (fun b he t hm => before b he t (List.mem_cons_of_mem _ hm)) hit
      refine ⟨?_, prev⟩
      intro t hm ht
      rcases List.mem_cons.mp hm with rfl | hm
      · cases hb : initial with
        | none => simp [ht, hb] at choose
        | some b =>
          exact hostPreference_trans (prev b hb)
            (hostPreference_keep (before b hb t List.mem_cons_self) (by simpa [ht, hb] using choose))
      · exact others t hm ht

theorem firstLink_min (ordered : s.links.Pairwise fun a b => a.index < b.index)
    (first : firstLinkTo s w = some l) :
    l ∈ s.links ∧ l.window = w ∧ ∀ other ∈ s.links, other.window = w → l.index ≤ other.index := by
  have lm := List.mem_of_find?_eq_some first
  have lw : l.window = w := by simpa using List.find?_some first
  refine ⟨lm, lw, ?_⟩
  unfold firstLinkTo at first
  clear lm lw
  generalize s.links = xs at ordered first ⊢
  induction xs with
  | nil => simp at first
  | cons a tail ih =>
    intro other hm hw
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered
    by_cases hit : a.window = w
    · have eq : a = l := by simpa [List.find?_cons, hit] using first
      subst a
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (before _ hm)
    · have found : tail.find? (·.window == w) = some l := by
        simpa [List.find?_cons, hit] using first
      rcases List.mem_cons.mp hm with rfl | hm
      · exact False.elim (hit hw)
      · exact ih rest found other hm hw

theorem sessionHas_iff :
    sessionHas s w = true ↔ ∃ l ∈ s.links, l.window = w := by
  simp [sessionHas, firstLinkTo, List.isSome_find?, List.any_eq_true]

theorem bestLink_spec (ordered : s.links.Pairwise fun a b => a.index < b.index)
    (hit : bestLinkTo s w = some l) :
    l ∈ s.links ∧ l.window = w ∧
      (if (currentLink s).any (·.window == w) then currentLink s = some l
        else ∀ other ∈ s.links, other.window = w → l.index ≤ other.index) := by
  cases cur : currentLink s with
  | none => simpa [bestLinkTo, cur, Option.any] using
      firstLink_min ordered (by simpa [bestLinkTo, cur] using hit)
  | some link =>
    by_cases h : link.window = w
    · have eq : link = l := by simpa [bestLinkTo, cur, h] using hit
      subst link
      have lm : l ∈ s.links := by
        obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp cur
        exact List.mem_of_find?_eq_some found
      simp [h, lm, Option.any]
    · simpa [cur, h, Option.any] using
        firstLink_min ordered (by simpa [bestLinkTo, cur, h] using hit)

theorem rankedHost_spec (wf : WellFormed srv)
    (hit : rankedHost srv flags w = some (s, l)) :
    s ∈ srv.sessions ∧ l ∈ s.links ∧ l.window = w ∧
      (∀ other ∈ srv.sessions, (∃ link ∈ other.links, link.window = w) →
        Strong.HostPreferred flags s other) ∧
      (if (currentLink s).any (·.window == w) then currentLink s = some l
        else ∀ other ∈ s.links, other.window = w → l.index ≤ other.index) := by
  unfold rankedHost at hit
  obtain ⟨host, hhost, hlink⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨link, hl, eq⟩ := Option.bind_eq_some_iff.mp hlink
  change some (host, link) = some (s, l) at eq
  cases eq
  have hm := bestSession_mem hhost
  obtain ⟨lm, lw, lp⟩ := bestLink_spec (wf.linkOrder s hm) hl
  refine ⟨hm, lm, lw, ?_, lp⟩
  intro other om links
  have h := bestSession_prefers (flags := flags)
    (fun a => sessionHas a w && sessionValid srv a) srv.sessions
    wf.sessionOrder none (by simp) hhost
  exact h.1 other om (by simp [sessionHas_iff.mpr links, session_valid_of_mem wf om])

end Strong
end Tmuxspec.Find
