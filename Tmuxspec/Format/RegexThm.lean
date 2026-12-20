import Tmuxspec.Format.Regex

namespace Tmuxspec.Format.Regex

theorem longest_none (candidates : List Cursor) : longest candidates = none ↔ candidates = [] := by
  cases candidates with
  | nil => simp [longest]
  | cons first rest => cases next : longest rest <;> simp [longest, next]

theorem longest_spec (candidates : List Cursor) (best : Cursor)
    (selected : longest candidates = some best) :
    best ∈ candidates ∧ ∀ other ∈ candidates, other.position ≤ best.position := by
  induction candidates generalizing best with
  | nil => simp [longest] at selected
  | cons first rest ih =>
    cases next : longest rest with
    | none =>
      have empty := (longest_none _).mp next
      subst rest
      simp [longest] at selected
      subst best
      simp
    | some tailBest =>
      obtain ⟨mem, upper⟩ := ih tailBest next
      by_cases firstWins : tailBest.position ≤ first.position
      · simp [longest, next, firstWins] at selected
        subst best
        exact ⟨by simp, fun other h => (List.mem_cons.mp h).elim
          (fun eq => by simp [eq]) (fun h => Nat.le_trans (upper other h) firstWins)⟩
      · simp [longest, next, firstWins] at selected
        subst best
        exact ⟨by simp [mem], fun other h => (List.mem_cons.mp h).elim
          (fun eq => by subst other; omega) (upper other)⟩

theorem firstMatch_spec (candidates : Nat → Except Reason (List Cursor))
    (fuel position : Nat) (hit : Hit)
    (found : firstMatch candidates fuel position = .ok (some hit)) :
    position ≤ hit.start ∧ hit.start < position + fuel ∧
      (∀ earlier, position ≤ earlier → earlier < hit.start → candidates earlier = .ok []) ∧
      ∃ ends, candidates hit.start = .ok ends ∧ hit.cursor ∈ ends ∧
        ∀ other ∈ ends, other.position ≤ hit.cursor.position := by
  induction fuel generalizing position with
  | zero => simp [firstMatch, Pure.pure, Except.pure] at found
  | succ fuel ih =>
    cases run : candidates position with
    | error reason => simp [firstMatch, run, Bind.bind, Except.bind] at found
    | ok ends =>
      cases next : longest ends with
      | some cursor =>
        have equ : (⟨position, cursor⟩ : Hit) = hit := by
          simpa [firstMatch, run, next, Bind.bind, Except.bind, Pure.pure, Except.pure] using found
        subst hit
        change position ≤ position ∧ position < position + (fuel + 1) ∧ _
        obtain ⟨member, maximum⟩ := longest_spec ends cursor next
        exact ⟨Nat.le_refl _, by omega, fun pos _ before => by change pos < position at before; omega, ends, run, member, maximum⟩
      | none =>
        have following : firstMatch candidates fuel (position + 1) = .ok (some hit) := by
          simpa [firstMatch, run, next, Bind.bind, Except.bind] using found
        obtain ⟨lo, hi, earlier, selected⟩ := ih (position + 1) following
        refine ⟨by omega, by omega, ?_, selected⟩
        intro other lower upper
        by_cases same : other = position
        · subst other
          simpa [(longest_none _).mp next] using run
        · exact earlier other (by omega) upper

theorem regex_leftmost_longest (table : Tmuxspec.Find.CharacterTable) (fold : Bool)
    (expr : Expr) (text : Bytes) (hit : Hit) (found : search table fold expr text = .ok (some hit)) :
    hit.start ≤ text.length ∧
      (∀ earlier < hit.start, languageAt table fold expr text earlier = .ok []) ∧
      ∃ ends, languageAt table fold expr text hit.start = .ok ends ∧ hit.cursor ∈ ends ∧
        ∀ other ∈ ends, other.position ≤ hit.cursor.position := by
  obtain ⟨_, upper, earlier, selected⟩ := firstMatch_spec _ _ _ _ found
  exact ⟨by omega, fun pos h => earlier pos (Nat.zero_le _) h, selected⟩

theorem regsub_no_match (find : Matcher) (anchored : Bool) (replacement text : Bytes)
    (unmatched : find text = .ok none) :
    substituteFrom find anchored replacement text 0 false = .ok (text, 1) := by
  rw [substituteFrom.eq_def]
  simp [unmatched, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem regsub_terminates (find : Matcher) (anchored : Bool) (withText input : Bytes)
    (start : Nat) (empty : Bool) (output : Bytes) (calls : Nat)
    (done : substituteFrom find anchored withText input start empty = .ok (output, calls)) :
    calls ≤ substitutionCredit input start empty := by
  rw [substituteFrom.eq_def] at done
  by_cases over : start > input.length
  · simp [over, Pure.pure, Except.pure] at done
    simp [← done.2]
  · simp only [over, ↓reduceDIte, Bind.bind, Except.bind] at done
    cases run : find (input.drop start) with
    | error => simp [run] at done
    | ok hit =>
      cases hit with
      | none =>
        simp [run, Pure.pure, Except.pure] at done
        simp [← done.2, substitutionCredit]
        omega
      | some hit =>
        simp only [run] at done
        by_cases bogus : hit.cursor.position < hit.start
        · simp [bogus, throw] at done
        · simp only [bogus, ↓reduceDIte] at done
          by_cases first : anchored = true
          · simp [first, Pure.pure, Except.pure] at done
            simp [← done.2, substitutionCredit]
            omega
          · have notFirst : anchored = false := by simpa using first
            subst anchored
            simp only [Bool.false_eq_true, ↓reduceIte] at done
            by_cases stays : hit.cursor.position = 0
            · simp only [stays, ↓reduceDIte] at done
              cases empty with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at done
                cases another : substituteFrom find false withText input (start + 1) true with
                | error => simp [another] at done
                | ok pair =>
                  obtain ⟨rest, count⟩ := pair
                  simp [another, Pure.pure, Except.pure] at done
                  obtain ⟨_, rfl⟩ := done
                  have ih := regsub_terminates find false withText input (start + 1) true rest count another
                  simp [substitutionCredit] at ih ⊢
                  omega
              | true =>
                simp only [↓reduceIte] at done
                cases another : substituteFrom find false withText input start false with
                | error => simp [another] at done
                | ok pair =>
                  obtain ⟨rest, count⟩ := pair
                  simp [another, Pure.pure, Except.pure] at done
                  obtain ⟨_, rfl⟩ := done
                  have ih := regsub_terminates find false withText input start false rest count another
                  simp [substitutionCredit] at ih ⊢
                  omega
            · simp only [stays, ↓reduceDIte] at done
              cases another : substituteFrom find false withText input (start + hit.cursor.position) false with
              | error => simp [another] at done
              | ok pair =>
                obtain ⟨rest, count⟩ := pair
                simp [another, Pure.pure, Except.pure] at done
                obtain ⟨_, rfl⟩ := done
                have ih := regsub_terminates find false withText input (start + hit.cursor.position)
                  false rest count another
                simp [substitutionCredit] at ih ⊢
                split <;> omega
termination_by substitutionCredit input start empty
decreasing_by
  all_goals simp_all [substitutionCredit] <;> first | omega | (split <;> omega)

theorem regsub_initial_bound (find : Matcher) (anchored : Bool) (withText input output : Bytes)
    (calls : Nat) (done : substituteFrom find anchored withText input 0 false = .ok (output, calls)) :
    calls ≤ 2 * input.length + 2 := by
  have bound := regsub_terminates find anchored withText input 0 false output calls done
  simpa [substitutionCredit, Nat.mul_add] using bound

end Tmuxspec.Format.Regex
