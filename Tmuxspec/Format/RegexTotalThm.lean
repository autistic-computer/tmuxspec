import Tmuxspec.Format.RegexThm

namespace Tmuxspec.Format.Regex

open Tmuxspec.Find (CharacterTable)
open Tmuxspec.Find.FnmatchImpl (Symbol)

def CompleteCharacters (table : CharacterTable) : Prop :=
  ∀ cp, cp ≤ 0x10ffff → (table cp).isSome = true

theorem hasCharacterInfo_complete {table : CharacterTable} (ht : CompleteCharacters table)
    (input : Bytes) : hasCharacterInfo table input = true := by
  unfold hasCharacterInfo
  rw [List.all_eq_true]
  intro sym _
  cases sym with
  | byte _ => rfl
  | multibyte n _ =>
    by_cases h : n ≤ 0x10ffff
    · simp [ht n h]
    · have hgt : n > 0x10ffff := by omega
      simp [hgt]

theorem checkCharacterInfo_complete {table : CharacterTable} (ht : CompleteCharacters table)
    (fold : Bool) (expr : Expr) (pattern input : Bytes) :
    checkCharacterInfo table fold expr pattern input = .ok () := by
  simp [checkCharacterInfo, hasCharacterInfo_complete ht, Pure.pure, Except.pure]

theorem flatMapM_loop_monotone {α β : Type} (f : α → Search (List β)) (p : β → Prop)
    (hf : ∀ a b res b', f a b = .ok (res, b') → ∀ c ∈ res, p c) :
    ∀ (xs : List α) (acc : List (List β)) (b : Nat) (res : List β) (b' : Nat),
      (∀ c ∈ acc.reverse.flatten, p c) →
      (List.flatMapM.loop f xs acc) b = .ok (res, b') →
      ∀ c ∈ res, p c
  | [], acc, b, res, b', hacc, h, c, hc => by
    simp [List.flatMapM.loop, Pure.pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hacc c hc
  | x :: xs, acc, b, res, b', hacc, h, c, hc => by
    unfold List.flatMapM.loop at h
    cases hfx : f x b with
    | error e => simp [hfx, Bind.bind, StateT.bind, Except.bind] at h
    | ok pair1 =>
      obtain ⟨r1, b1⟩ := pair1
      simp only [hfx, Bind.bind, StateT.bind, Except.bind] at h
      have hacc' : ∀ c' ∈ (r1 :: acc).reverse.flatten, p c' := by
        intro c' hc'
        simp only [List.reverse_cons, List.flatten_append, List.flatten_singleton, List.mem_append] at hc'
        rcases hc' with h1 | h2
        · exact hacc c' h1
        · exact hf x b r1 b1 hfx c' h2
      exact flatMapM_loop_monotone f p hf xs (r1 :: acc) b1 res b' hacc' h c hc

theorem flatMapM_loop_monotone_mem {α β : Type} (f : α → Search (List β)) (p : β → Prop) :
    ∀ (xs : List α) (acc : List (List β)) (b : Nat) (res : List β) (b' : Nat),
      (∀ a ∈ xs, ∀ bx rx bx', f a bx = .ok (rx, bx') → ∀ c ∈ rx, p c) →
      (∀ c ∈ acc.reverse.flatten, p c) →
      (List.flatMapM.loop f xs acc) b = .ok (res, b') →
      ∀ c ∈ res, p c
  | [], acc, b, res, b', _, hacc, h, c, hc => by
    simp [List.flatMapM.loop, Pure.pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hacc c hc
  | x :: xs, acc, b, res, b', hf, hacc, h, c, hc => by
    unfold List.flatMapM.loop at h
    cases hfx : f x b with
    | error e => simp [hfx, Bind.bind, StateT.bind, Except.bind] at h
    | ok pair1 =>
      obtain ⟨r1, b1⟩ := pair1
      simp only [hfx, Bind.bind, StateT.bind, Except.bind] at h
      have hacc' : ∀ c' ∈ (r1 :: acc).reverse.flatten, p c' := by
        intro c' hc'
        simp only [List.reverse_cons, List.flatten_append, List.flatten_singleton, List.mem_append] at hc'
        rcases hc' with h1 | h2
        · exact hacc c' h1
        · exact hf x (List.mem_cons_self ..) b r1 b1 hfx c' h2
      exact flatMapM_loop_monotone_mem f p xs (r1 :: acc) b1 res b'
        (fun a ha => hf a (List.mem_cons_of_mem x ha)) hacc' h c hc

theorem flatMapM_search_monotone_mem {α β : Type} (f : α → Search (List β)) (p : β → Prop)
    (xs : List α) (b : Nat) (res : List β) (b' : Nat)
    (hf : ∀ a ∈ xs, ∀ bx rx bx', f a bx = .ok (rx, bx') → ∀ c ∈ rx, p c)
    (h : (xs.flatMapM f) b = .ok (res, b')) :
    ∀ c ∈ res, p c :=
  flatMapM_loop_monotone_mem f p xs [] b res b' hf (fun _ hc => nomatch hc) h

theorem rollbackOpt_position (mc : Cursor) (lp : Option Cursor) (sc : Cursor)
    (hlp : ∀ p, lp = some p → p.position = mc.position) :
    (rollbackOpt mc lp sc).position = sc.position := by
  cases lp with
  | none => rfl
  | some p =>
    unfold rollbackOpt
    by_cases heq : (sc.position == mc.position) = true
    · simp only [heq, ↓reduceIte]
      exact (hlp p rfl).trans (beq_iff_eq.mp heq).symm
    · have hne : (sc.position == mc.position) = false := by
        cases h : (sc.position == mc.position) <;> simp_all
      simp only [hne, Bool.false_eq_true, ↓reduceIte]

theorem stateT_bind_ok {m : Search α} {f : α → Search β} {b b1 : Nat} {a : α}
    (hm : m b = .ok (a, b1)) :
    (m >>= f) b = f a b1 := by
  simp [Bind.bind, StateT.bind, Except.bind, hm]

theorem stateT_bind_error {m : Search α} {f : α → Search β} {b : Nat} {e : Reason}
    (hm : m b = .error e) :
    (m >>= f) b = .error e := by
  simp [Bind.bind, StateT.bind, Except.bind, hm]

theorem stateT_pure_val {a : α} {b : Nat} :
    (pure a : Search α) b = .ok (a, b) := rfl

theorem repeatMandatory_monotone (step : Nat → Cursor → Search (List Cursor))
    (hstep : ∀ idx cur b res b', step idx cur b = .ok (res, b') → ∀ c ∈ res, cur.position ≤ c.position) :
    ∀ remaining idx front start b res b',
      (∀ p ∈ front, start ≤ p.1.position ∧ ∀ q, p.2 = some q → q.position = p.1.position) →
      repeatMandatory step remaining idx front b = .ok (res, b') →
      ∀ p ∈ res, start ≤ p.1.position ∧ ∀ q, p.2 = some q → q.position = p.1.position
  | 0, _, front, start, b, res, b', hfront, h, p, hp => by
    simp [repeatMandatory, Pure.pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hfront p hp
  | remaining + 1, _, [], _, b, res, b', _, h, p, hp => by
    simp [repeatMandatory, Pure.pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hp
  | remaining + 1, idx, x :: xs, start, b, res, b', hfront, h, p, hp => by
    unfold repeatMandatory at h
    cases hsp : spend b with
    | error e => rw [stateT_bind_error hsp] at h; cases h
    | ok p0 =>
      obtain ⟨_, b0⟩ := p0
      rw [stateT_bind_ok hsp] at h
      cases hfm : ((x :: xs).flatMapM fun (item : Cursor × Option Cursor) => do
          let steps ← step idx item.1
          return steps.map fun (found : Cursor) =>
            (found, if found.position > item.1.position then some found else item.2)) b0 with
      | error e =>
        rw [stateT_bind_error hfm] at h
        cases h
      | ok p1 =>
        obtain ⟨next, b1⟩ := p1
        rw [stateT_bind_ok hfm] at h
        have hnext : ∀ q ∈ next, start ≤ q.1.position ∧ ∀ r, q.2 = some r → r.position = q.1.position := by
          refine flatMapM_search_monotone_mem _ _ (x :: xs) b0 next b1 ?_ hfm
          intro item hmem bx rx bx' hitem
          obtain ⟨c0, lp0⟩ := item
          obtain ⟨hc0, hlp0⟩ := hfront (c0, lp0) hmem
          cases hst : step idx c0 bx with
          | error e => rw [stateT_bind_error hst] at hitem; cases hitem
          | ok p2 =>
            obtain ⟨steps, b2⟩ := p2
            rw [stateT_bind_ok hst, stateT_pure_val] at hitem
            injection hitem with hpair
            injection hpair with hrx hbx'
            subst hrx hbx'
            intro q hq
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
            have hle := hstep idx c0 bx steps b2 hst f hf
            refine ⟨Nat.le_trans hc0 hle, ?_⟩
            intro r hr
            by_cases hgt : f.position > c0.position
            · simp [hgt] at hr
              subst hr; rfl
            · simp [hgt] at hr
              have heq : f.position = c0.position := by omega
              exact (hlp0 r hr).trans heq.symm
        exact repeatMandatory_monotone step hstep remaining (idx + 1) next start b1 res b' hnext h p hp

theorem repeatOptional_monotone (step : Nat → Cursor → Search (List Cursor))
    (hstep : ∀ idx cur b res b', step idx cur b = .ok (res, b') → ∀ c ∈ res, cur.position ≤ c.position) :
    ∀ remaining idx front acc start b res b',
      (∀ c ∈ front, start ≤ c.position) →
      (∀ c ∈ acc, start ≤ c.position) →
      repeatOptional step remaining idx front acc b = .ok (res, b') →
      ∀ c ∈ res, start ≤ c.position
  | 0, _, _, acc, start, b, res, b', _, hacc, h, c, hc => by
    simp [repeatOptional, Pure.pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hacc c hc
  | remaining + 1, _, [], acc, start, b, res, b', _, hacc, h, c, hc => by
    simp [repeatOptional, Pure.pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hacc c hc
  | remaining + 1, idx, x :: xs, acc, start, b, res, b', hfront, hacc, h, c, hc => by
    unfold repeatOptional at h
    cases hsp : spend b with
    | error e => simp [hsp, Bind.bind, StateT.bind, Except.bind] at h
    | ok p0 =>
      obtain ⟨_, b0⟩ := p0
      cases hfm : ((x :: xs).flatMapM (step idx)) b0 with
      | error e =>
        simp only [hsp, hfm, Bind.bind, StateT.bind, Except.bind] at h
        cases h
      | ok p1 =>
        obtain ⟨next, b1⟩ := p1
        simp only [hsp, hfm, Bind.bind, StateT.bind, Except.bind] at h
        have hnext : ∀ c' ∈ next, start ≤ c'.position :=
          flatMapM_search_monotone_mem (step idx) (fun c' => start ≤ c'.position) (x :: xs) b0 next b1
            (fun cur hmem bx rx bx' hst c' hc' =>
              Nat.le_trans (hfront cur hmem) (hstep idx cur bx rx bx' hst c' hc')) hfm
        have hacc' : ∀ c' ∈ next ++ acc, start ≤ c'.position := by
          intro c' hc'
          rcases List.mem_append.mp hc' with h1 | h2
          · exact hnext c' h1
          · exact hacc c' h2
        exact repeatOptional_monotone step hstep remaining (idx + 1) next (next ++ acc) start b1 res b' hnext hacc' h c hc

theorem repeatStar_monotone (step : Cursor → Search (List Cursor)) (rollback : Bool)
    (hstep : ∀ cur b res b', step cur b = .ok (res, b') → ∀ c ∈ res, cur.position ≤ c.position) :
    ∀ remaining progressed afterEmpty cursor b res b',
      repeatStar step rollback remaining progressed afterEmpty cursor b = .ok (res, b') →
      ∀ c ∈ res, cursor.position ≤ c.position
  | 0, _, _, cursor, b, res, b', h, c, hc => by
    simp [repeatStar, Pure.pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hc; subst hc; exact Nat.le_refl _
  | remaining + 1, progressed, afterEmpty, cursor, b, res, b', h, c, hc => by
    unfold repeatStar at h
    cases hsp : spend b with
    | error e => rw [stateT_bind_error hsp] at h; cases h
    | ok p0 =>
      obtain ⟨_, b0⟩ := p0
      rw [stateT_bind_ok hsp] at h
      cases hst : step cursor b0 with
      | error e => rw [stateT_bind_error hst] at h; cases h
      | ok p1 =>
        obtain ⟨steps, b1⟩ := p1
        rw [stateT_bind_ok hst] at h
        cases hfm : (steps.flatMapM fun found =>
          if found.position == cursor.position then
            if visitedBranches found.visited > visitedBranches cursor.visited || (!progressed && !afterEmpty) then
              let emptyCur := if rollback && progressed then { cursor with visited := found.visited } else found
              repeatStar step rollback remaining progressed true emptyCur
            else pure []
          else repeatStar step rollback remaining true false found) b1 with
        | error e =>
          rw [stateT_bind_error hfm] at h
          cases h
        | ok p2 =>
          obtain ⟨next, b2⟩ := p2
          rw [stateT_bind_ok hfm, stateT_pure_val] at h
          injection h with hpair
          injection hpair with hres hb'
          subst hres hb'
          have hnext_mono : ∀ c' ∈ next, cursor.position ≤ c'.position := by
            have hfound := hstep cursor b0 steps b1 hst
            refine flatMapM_search_monotone_mem _ (fun c' => cursor.position ≤ c'.position)
              steps b1 next b2 ?_ hfm
            intro found hmem bx rx bx' hr c' hc'
            split at hr
            · rename_i heq
              split at hr
              · have hle := repeatStar_monotone step rollback hstep remaining progressed true
                  (if rollback && progressed then { cursor with visited := found.visited } else found) bx rx bx' hr c' hc'
                by_cases hrb : (rollback && progressed) = true
                · simp only [hrb, ↓reduceIte] at hle
                  exact hle
                · have hrbf : (rollback && progressed) = false := by cases h' : (rollback && progressed) <;> simp_all
                  simp only [hrbf, Bool.false_eq_true, ↓reduceIte] at hle
                  exact Nat.le_trans (hfound found hmem) hle
              · simp [Pure.pure, StateT.pure, Except.pure] at hr
                obtain ⟨rfl, rfl⟩ := hr
                cases hc'
            · exact Nat.le_trans (hfound found hmem)
                (repeatStar_monotone step rollback hstep remaining true false found bx rx bx' hr c' hc')
          cases afterEmpty with
          | true =>
            simp only [↓reduceIte] at hc
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact Nat.le_refl _
            · exact hnext_mono c hmem
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hc
            rcases List.mem_append.mp hc with hmem | hcur
            · exact hnext_mono c hmem
            · simp at hcur; subst hcur; exact Nat.le_refl _

theorem restoreCapture_position (body : Expr) (minimum : Nat) (unbounded duplicated : Bool)
    (start : Nat) (c : Cursor) :
    (restoreCapture body minimum unbounded duplicated start c).position = c.position := by
  unfold restoreCapture
  cases body <;> simp
  split <;> rfl

theorem markVisited_position (tag : List Nat) (cursor : Cursor) :
    (markVisited tag cursor).position = cursor.position := by
  unfold markVisited
  split <;> rfl

theorem advanceCursor_position (cursor : Cursor) (count : Nat) :
    (advanceCursor cursor count).position = cursor.position + count := rfl

theorem mbAdvance_position (table : CharacterTable) (fold : Bool) (mbMode : MbMode)
    (exitTag : List Nat) (cursor : Cursor) (n size : Nat) :
    ∀ c ∈ mbAdvance table fold mbMode exitTag cursor n size, cursor.position ≤ c.position := by
  intro c hc
  unfold mbAdvance at hc
  cases mbMode with
  | strict =>
    simp at hc; subst hc; rw [advanceCursor_position]; omega
  | record =>
    simp at hc; subst hc
    split
    · rw [markVisited_position, advanceCursor_position]; omega
    · rw [advanceCursor_position]; omega
  | sift allowed =>
    dsimp only at hc
    split at hc
    · split at hc
      · simp at hc; subst hc; rw [advanceCursor_position]; omega
      · cases hc
    · simp at hc; subst hc; rw [advanceCursor_position]; omega

theorem mbAdvance_length (table : CharacterTable) (fold : Bool) (mbMode : MbMode)
    (exitTag : List Nat) (cursor : Cursor) (n size : Nat) :
    (mbAdvance table fold mbMode exitTag cursor n size).length ≤ 1 := by
  unfold mbAdvance
  cases mbMode with
  | strict => simp
  | record => simp
  | sift allowed =>
    dsimp only
    split
    · split <;> simp
    · simp

theorem evalAt_monotone (table : CharacterTable) (fold : Bool) (s : Subject) (start : Nat) (mbMode : MbMode) :
    ∀ expr path nodeTag exitTag duplicated dropInner dropExit cursor b res b',
      evalAt table fold s start mbMode expr path nodeTag exitTag duplicated dropInner dropExit cursor b = .ok (res, b') →
      ∀ c ∈ res, cursor.position ≤ c.position
  | expr, path, nodeTag, exitTag, duplicated, dropInner, dropExit, cursor, b, res, b', h, c, hc => by
    rw [evalAt.eq_def] at h
    dsimp only at h
    cases hsp : spend b with
    | error e => rw [stateT_bind_error hsp] at h; cases h
    | ok p0 =>
      obtain ⟨_, b0⟩ := p0
      rw [stateT_bind_ok hsp] at h
      cases expr with
      | never =>
        simp [Pure.pure, StateT.pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hc
      | empty =>
        simp [Pure.pure, StateT.pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        simp at hc; subst hc; exact Nat.le_refl _
      | literal sym =>
        cases sym with
        | byte n =>
          by_cases hmb : cursor.visited.contains [4] = true
          · simp only [hmb, ↓reduceIte, stateT_pure_val] at h
            injection h with hp; injection hp with hres _; subst hres; cases hc
          · have hmb_f : cursor.visited.contains [4] = false := by
              cases hc' : cursor.visited.contains [4] <;> simp_all
            simp only [hmb_f, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h128 : n ≥ 128
            · simp only [h128, ↓reduceIte, stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              split at hc
              · simp at hc; subst hc; rw [advanceCursor_position]; omega
              · cases hc
            · simp only [h128, ↓reduceIte, stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              cases hu : s.unit cursor.position with
              | none => simp [hu] at hc
              | some pair =>
                obtain ⟨p, sz⟩ := pair
                simp only [hu] at hc
                split at hc
                · simp at hc; subst hc; rw [advanceCursor_position]; omega
                · cases hc
        | multibyte n raw =>
          simp only [Pure.pure, StateT.pure, Except.pure] at h
          split at h
          · simp at h; obtain ⟨rfl, rfl⟩ := h; cases hc
          · cases hu : s.unit cursor.position with
            | none => simp [hu] at h; obtain ⟨rfl, rfl⟩ := h; cases hc
            | some pair =>
              obtain ⟨p, sz⟩ := pair
              simp [hu] at h; obtain ⟨rfl, rfl⟩ := h
              split at hc
              · simp at hc; subst hc; rw [advanceCursor_position]; omega
              · cases hc
      | dot =>
        simp only [Pure.pure, StateT.pure, Except.pure] at h
        cases hu : s.unit cursor.position with
        | none => simp [hu] at h; obtain ⟨rfl, rfl⟩ := h; cases hc
        | some pair =>
          obtain ⟨p, sz⟩ := pair
          simp [hu] at h; obtain ⟨rfl, rfl⟩ := h
          split at hc
          · exact mbAdvance_position table fold mbMode exitTag cursor p sz c hc
          · cases hc
      | bracket neg atoms =>
        simp only [Pure.pure, StateT.pure, Except.pure] at h
        cases hu : s.unit cursor.position with
        | none => simp [hu] at h; obtain ⟨rfl, rfl⟩ := h; cases hc
        | some pair =>
          obtain ⟨p, sz⟩ := pair
          simp [hu] at h; obtain ⟨rfl, rfl⟩ := h
          split at hc
          · exact mbAdvance_position table fold mbMode exitTag cursor p sz c hc
          · cases hc
      | word neg =>
        simp only [Pure.pure, StateT.pure, Except.pure] at h
        cases hu : s.unit cursor.position with
        | none => simp [hu] at h; obtain ⟨rfl, rfl⟩ := h; cases hc
        | some pair =>
          obtain ⟨p, sz⟩ := pair
          simp [hu] at h; obtain ⟨rfl, rfl⟩ := h
          split at hc
          · exact mbAdvance_position table fold mbMode exitTag cursor p sz c hc
          · cases hc
      | space neg =>
        simp only [Pure.pure, StateT.pure, Except.pure] at h
        cases hu : s.unit cursor.position with
        | none => simp [hu] at h; obtain ⟨rfl, rfl⟩ := h; cases hc
        | some pair =>
          obtain ⟨p, sz⟩ := pair
          simp [hu] at h; obtain ⟨rfl, rfl⟩ := h
          split at hc
          · exact mbAdvance_position table fold mbMode exitTag cursor p sz c hc
          · cases hc
      | assertion test =>
        have hmb : ∀ ok, ∀ x ∈ (if mbMode.isSift && ok then [markVisited [4] cursor] else []),
            cursor.position ≤ x.position := by
          intro ok x hx
          split at hx
          · simp at hx; subst hx; rw [markVisited_position]; exact Nat.le_refl _
          · cases hx
        cases test with
        | first | bufFirst =>
          dsimp only at h
          rw [stateT_pure_val] at h
          injection h with hp; injection hp with hres _; subst hres
          cases dropExit
          · simp only [Bool.false_eq_true, ↓reduceIte] at hc
            split at hc
            · simp at hc; subst hc; rw [markVisited_position]; exact Nat.le_refl _
            · cases hc
          · simp only [↓reduceIte] at hc
            split at hc
            · simp at hc; subst hc; exact Nat.le_refl _
            · simp at hc; subst hc; rw [markVisited_position]; exact Nat.le_refl _
        | wordStart =>
          dsimp only at h
          split at h
          · rw [stateT_pure_val] at h
            injection h with hp; injection hp with hres _; subst hres
            split at hc
            · simp at hc; subst hc; exact Nat.le_refl _
            · simp at hc; subst hc; rw [markVisited_position]; exact Nat.le_refl _
          · split at h
            · rw [stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              simp at hc; subst hc; rw [markVisited_position]; exact Nat.le_refl _
            · rw [stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              exact hmb _ c hc
        | wordEnd =>
          dsimp only at h
          split at h
          · rw [stateT_pure_val] at h
            injection h with hp; injection hp with hres _; subst hres
            simp at hc; subst hc; exact Nat.le_refl _
          · split at h
            · rw [stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              simp at hc; subst hc; rw [markVisited_position]; exact Nat.le_refl _
            · rw [stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              exact hmb _ c hc
        | last =>
          dsimp only at h
          split at h
          · rw [stateT_pure_val] at h
            injection h with hp; injection hp with hres _; subst hres
            simp at hc; subst hc; exact Nat.le_refl _
          · split at h
            · rw [stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              simp at hc; subst hc; rw [markVisited_position]; exact Nat.le_refl _
            · split at h
              · rw [stateT_pure_val] at h
                injection h with hp; injection hp with hres _; subst hres
                simp at hc; subst hc; rw [markVisited_position, markVisited_position]; exact Nat.le_refl _
              · rw [stateT_pure_val] at h
                injection h with hp; injection hp with hres _; subst hres
                exact hmb _ c hc
        | bufLast =>
          dsimp only at h
          split at h
          · rw [stateT_pure_val] at h
            injection h with hp; injection hp with hres _; subst hres
            simp at hc; subst hc; exact Nat.le_refl _
          · split at h
            · rw [stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              simp at hc; subst hc; rw [markVisited_position]; exact Nat.le_refl _
            · rw [stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              exact hmb _ c hc
        | _ =>
          dsimp only at h
          split at h
          · rw [stateT_pure_val] at h
            injection h with hp; injection hp with hres _; subst hres
            simp at hc; subst hc; exact Nat.le_refl _
          · split at h
            · rw [stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              simp at hc; subst hc; rw [markVisited_position]; exact Nat.le_refl _
            · rw [stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              exact hmb _ c hc
      | reference id =>
        by_cases hmb : cursor.visited.contains [4] = true
        · simp only [hmb, ↓reduceIte, stateT_pure_val] at h
          injection h with hp; injection hp with hres _; subst hres; cases hc
        · have hmb_f : cursor.visited.contains [4] = false := by
            cases hc' : cursor.visited.contains [4] <;> simp_all
          simp only [hmb_f, Bool.false_eq_true, ↓reduceIte] at h
          cases hlu : cursor.captures.lookup id with
          | none =>
            simp only [hlu, stateT_pure_val] at h
            injection h with hp; injection hp with hres _; subst hres; cases hc
          | some span =>
            cases hrl : referenceLength table fold s cursor.position (captureText s.bytes span) with
            | none =>
              simp only [hlu, hrl, stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres; cases hc
            | some sz =>
              simp only [hlu, hrl, stateT_pure_val] at h
              injection h with hp; injection hp with hres _; subst hres
              simp at hc; subst hc; rw [advanceCursor_position]; omega
      | capture id body =>
        cases hb : evalAt table fold s start mbMode body (0 :: path) (0 :: nodeTag) (0 :: nodeTag) duplicated dropInner false cursor b0 with
        | error e =>
          simp only [hb, Bind.bind, StateT.bind, Except.bind] at h
          cases h
        | ok p1 =>
          obtain ⟨r1, b1⟩ := p1
          simp only [hb, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure] at h
          injection h with hpair
          injection hpair with hres hb'
          subst hres hb'
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
          exact evalAt_monotone table fold s start mbMode body (0 :: path) (0 :: nodeTag) (0 :: nodeTag) duplicated dropInner false cursor b0 r1 b1 hb c0 hc0
      | sequence first rest =>
        cases h1 : evalAt table fold s start mbMode first (0 :: path) (0 :: nodeTag) (1 :: nodeTag) duplicated dropInner (dropInner && !rest.startsCapture) cursor b0 with
        | error e =>
          simp only [h1, Bind.bind, StateT.bind, Except.bind] at h
          cases h
        | ok p1 =>
          obtain ⟨r1, b1⟩ := p1
          simp only [h1, Bind.bind, StateT.bind, Except.bind] at h
          have hf1 := evalAt_monotone table fold s start mbMode first (0 :: path) (0 :: nodeTag) (1 :: nodeTag) duplicated dropInner
            (dropInner && !rest.startsCapture) cursor b0 r1 b1 h1
          exact flatMapM_search_monotone_mem (evalAt table fold s start mbMode rest (1 :: path) (1 :: nodeTag) exitTag duplicated dropInner dropExit)
            (fun c' => cursor.position ≤ c'.position) r1 b1 res b'
            (fun y hy bx rx bx' hr c' hc' =>
              Nat.le_trans (hf1 y hy) (evalAt_monotone table fold s start mbMode rest (1 :: path) (1 :: nodeTag) exitTag duplicated dropInner dropExit y bx rx bx' hr c' hc'))
            h c hc
      | alternate first second =>
        dsimp only at h
        have hright : ∀ (r1 : List Cursor) (b1 : Nat),
            (∀ c' ∈ r1, cursor.position ≤ c'.position) →
            (if cursor.visited.contains (3 :: path) then
              (pure [] : Search (List Cursor)) >>= fun right => pure (r1 ++ right)
            else
              evalAt table fold s start mbMode second (3 :: path) (3 :: nodeTag) exitTag duplicated dropInner dropExit
                { cursor with visited := (3 :: path) :: cursor.visited } >>= fun right => pure (r1 ++ right)) b1 = .ok (res, b') →
            cursor.position ≤ c.position := by
          intro r1 b1 hr1 h2
          by_cases h2c : cursor.visited.contains (3 :: path) = true
          · simp only [h2c, ↓reduceIte, stateT_bind_ok stateT_pure_val, stateT_pure_val] at h2
            injection h2 with hpair
            injection hpair with hres hb'
            subst hres hb'
            simp only [List.append_nil] at hc
            exact hr1 c hc
          · simp only [h2c, Bool.false_eq_true, ↓reduceIte] at h2
            cases he2 : evalAt table fold s start mbMode second (3 :: path) (3 :: nodeTag) exitTag duplicated dropInner dropExit
                { cursor with visited := (3 :: path) :: cursor.visited } b1 with
            | error e => rw [stateT_bind_error he2] at h2; cases h2
            | ok p2 =>
              obtain ⟨r2, b2⟩ := p2
              rw [stateT_bind_ok he2, stateT_pure_val] at h2
              injection h2 with hpair
              injection hpair with hres hb'
              subst hres hb'
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact hr1 c hc1
              · exact evalAt_monotone table fold s start mbMode second (3 :: path) (3 :: nodeTag) exitTag duplicated dropInner dropExit
                  { cursor with visited := (3 :: path) :: cursor.visited } b1 r2 b2 he2 c hc2
        by_cases h1c : cursor.visited.contains (2 :: path) = true
        · simp only [h1c, ↓reduceIte, stateT_bind_ok stateT_pure_val] at h
          exact hright [] b0 (fun _ hc' => nomatch hc') h
        · simp only [h1c, Bool.false_eq_true, ↓reduceIte] at h
          cases he1 : evalAt table fold s start mbMode first (2 :: path) (2 :: nodeTag) exitTag duplicated dropInner dropExit
              { cursor with visited := (2 :: path) :: cursor.visited } b0 with
          | error e => rw [stateT_bind_error he1] at h; cases h
          | ok p1 =>
            obtain ⟨r1, b1⟩ := p1
            rw [stateT_bind_ok he1] at h
            exact hright r1 b1
              (evalAt_monotone table fold s start mbMode first (2 :: path) (2 :: nodeTag) exitTag duplicated dropInner dropExit
                { cursor with visited := (2 :: path) :: cursor.visited } b0 r1 b1 he1) h
      | «repeat» body minimum maximum interval =>
        dsimp only at h
        have hbody : ∀ p' nt' et' dup di de cur bx rx bx',
            evalAt table fold s start mbMode body p' nt' et' dup di de cur bx = .ok (rx, bx') → ∀ c' ∈ rx, cur.position ≤ c'.position :=
          fun p' nt' et' dup di de cur bx rx bx' hr => evalAt_monotone table fold s start mbMode body p' nt' et' dup di de cur bx rx bx' hr
        have hpost : ∀ (choices : List Cursor) (b1 : Nat),
            (∀ c' ∈ choices, cursor.position ≤ c'.position) →
            (pure (choices.map (restoreCapture body minimum maximum.isNone duplicated cursor.position)) :
              Search (List Cursor)) b1 = .ok (res, b') →
            cursor.position ≤ c.position := by
          intro choices b1 hch hp
          rw [stateT_pure_val] at hp
          injection hp with hpair
          injection hpair with hres hb'
          subst hres hb'
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
          rw [restoreCapture_position]
          exact hch c0 hc0
        cases maximum with
        | none =>
          dsimp only at h
          by_cases hmin0 : (minimum == 0) = true
          · simp only [hmin0, ↓reduceIte] at h
            cases hst : repeatStar (evalAt table fold s start mbMode body (0 :: path) (0 :: nodeTag) (2 :: nodeTag) duplicated dropInner dropInner)
                (!duplicated && body.isCapture)
                (2 * (s.bytes.length - cursor.position) + 1) false false cursor b0 with
            | error e => rw [stateT_bind_error hst] at h; cases h
            | ok p1 =>
              obtain ⟨choices, b1⟩ := p1
              rw [stateT_bind_ok hst] at h
              exact hpost choices b1
                (repeatStar_monotone _ _ (hbody (0 :: path) (0 :: nodeTag) (2 :: nodeTag) duplicated dropInner dropInner) _ _ _ cursor b0 choices b1 hst)
                (by simpa only [hmin0] using h)
          · have hmin0_f : (minimum == 0) = false := by cases hc : (minimum == 0) <;> simp_all
            simp only [hmin0_f, Bool.false_eq_true, ↓reduceIte] at h
            cases hmand : repeatMandatory
                (fun idx cur => evalAt table fold s start mbMode body ((idx + 1) :: path)
                  ((idx + 1) :: nodeTag)
                  (if idx + 1 == minimum then 2 :: nodeTag else (idx + 3) :: nodeTag)
                  (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) cur)
                minimum 0 [(cursor, none)] b0 with
            | error e => rw [stateT_bind_error hmand] at h; cases h
            | ok pm =>
              obtain ⟨mand, bm⟩ := pm
              rw [stateT_bind_ok hmand] at h
              have hmand_mono := repeatMandatory_monotone _
                (fun idx => hbody ((idx + 1) :: path) ((idx + 1) :: nodeTag)
                  (if idx + 1 == minimum then 2 :: nodeTag else (idx + 3) :: nodeTag)
                  (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit))
                minimum 0 [(cursor, none)] cursor.position b0 mand bm
                (fun q hq => by simp at hq; subst hq; exact ⟨Nat.le_refl _, fun _ hn => nomatch hn⟩) hmand
              cases hfm : (mand.flatMapM fun (item : Cursor × Option Cursor) => do
                  let count := 2 * (s.bytes.length - item.1.position) + 1
                  let st ← repeatStar (evalAt table fold s start mbMode body (0 :: path) (0 :: nodeTag) (2 :: nodeTag) true true false)
                    (!duplicated && body.isCapture) count
                    (item.1.position > cursor.position) (item.1.position == cursor.position) item.1
                  if !duplicated && body.isCapture then
                    return st.map (rollbackOpt item.1 item.2)
                  else return st) bm with
              | error e => rw [stateT_bind_error hfm] at h; cases h
              | ok p1 =>
                obtain ⟨choices, b1⟩ := p1
                rw [stateT_bind_ok hfm] at h
                refine hpost choices b1 ?_ (by simpa only [hmin0_f] using h)
                refine flatMapM_search_monotone_mem _ (fun c' => cursor.position ≤ c'.position) mand bm choices b1 ?_ hfm
                intro item hmem bx rx bx' hitem c' hc'
                obtain ⟨mc, lp⟩ := item
                obtain ⟨hmc, hlp⟩ := hmand_mono (mc, lp) hmem
                cases hst : repeatStar (evalAt table fold s start mbMode body (0 :: path) (0 :: nodeTag) (2 :: nodeTag) true true false)
                    (!duplicated && body.isCapture)
                    (2 * (s.bytes.length - mc.position) + 1)
                    (mc.position > cursor.position) (mc.position == cursor.position) mc bx with
                | error e => rw [stateT_bind_error hst] at hitem; cases hitem
                | ok ps =>
                  obtain ⟨st, bs⟩ := ps
                  have hst_mono := repeatStar_monotone _ _ (hbody (0 :: path) (0 :: nodeTag) (2 :: nodeTag) true true false) _ _ _ mc bx st bs hst
                  rw [stateT_bind_ok hst] at hitem
                  split at hitem
                  · rw [stateT_pure_val] at hitem
                    injection hitem with hpair
                    injection hpair with hrx hbx'
                    subst hrx hbx'
                    obtain ⟨sc, hsc, rfl⟩ := List.mem_map.mp hc'
                    rw [rollbackOpt_position mc lp sc hlp]
                    exact Nat.le_trans hmc (hst_mono sc hsc)
                  · rw [stateT_pure_val] at hitem
                    injection hitem with hpair
                    injection hpair with hrx hbx'
                    subst hrx hbx'
                    exact Nat.le_trans hmc (hst_mono c' hc')
        | some hi =>
          dsimp only at h
          by_cases hlt : hi < minimum
          · simp only [hlt, ↓reduceIte, stateT_bind_ok stateT_pure_val] at h
            exact hpost [] b0 (fun _ hc' => nomatch hc') h
          · simp only [hlt, ↓reduceIte] at h
            cases he : hi - minimum with
            | zero =>
              simp only [he] at h
              cases hmand : repeatMandatory
                  (fun idx cur => evalAt table fold s start mbMode body ((2 * idx) :: path)
                    ((2 * idx) :: nodeTag)
                    (if idx + 1 == minimum && (0 == 0) then exitTag else (2 * idx + 3) :: nodeTag)
                    (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) cur)
                  minimum 0 [(cursor, none)] b0 with
              | error e => rw [stateT_bind_error hmand] at h; cases h
              | ok pm =>
                obtain ⟨mand, bm⟩ := pm
                rw [stateT_bind_ok hmand] at h
                have hmand_mono := repeatMandatory_monotone _
                  (fun idx => hbody ((2 * idx) :: path) ((2 * idx) :: nodeTag)
                    (if idx + 1 == minimum && (0 == 0) then exitTag else (2 * idx + 3) :: nodeTag)
                    (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit))
                  minimum 0 [(cursor, none)] cursor.position b0 mand bm
                  (fun q hq => by simp at hq; subst hq; exact ⟨Nat.le_refl _, fun _ hn => nomatch hn⟩) hmand
                cases hfm : (mand.flatMapM fun (item : Cursor × Option Cursor) => (pure [item.1] : Search (List Cursor))) bm with
                | error e => rw [stateT_bind_error hfm] at h; cases h
                | ok p1 =>
                  obtain ⟨choices, b1⟩ := p1
                  rw [stateT_bind_ok hfm] at h
                  refine hpost choices b1 ?_ h
                  refine flatMapM_search_monotone_mem _ (fun c' => cursor.position ≤ c'.position) mand bm choices b1 ?_ hfm
                  intro item hmem bx rx bx' hitem c' hc'
                  obtain ⟨mc, lp⟩ := item
                  obtain ⟨hmc, _⟩ := hmand_mono (mc, lp) hmem
                  rw [stateT_pure_val] at hitem
                  injection hitem with hpair
                  injection hpair with hrx hbx'
                  subst hrx hbx'
                  simp at hc'; subst hc'; exact hmc
            | succ rem =>
              simp only [he] at h
              cases hmand : repeatMandatory
                  (fun idx cur => evalAt table fold s start mbMode body ((2 * idx) :: path)
                    ((2 * idx) :: nodeTag)
                    (if idx + 1 == minimum && (rem + 1 == 0) then exitTag else (2 * idx + 3) :: nodeTag)
                    (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) cur)
                  minimum 0 [(cursor, none)] b0 with
              | error e => rw [stateT_bind_error hmand] at h; cases h
              | ok pm =>
                obtain ⟨mand, bm⟩ := pm
                rw [stateT_bind_ok hmand] at h
                have hmand_mono := repeatMandatory_monotone _
                  (fun idx => hbody ((2 * idx) :: path) ((2 * idx) :: nodeTag)
                    (if idx + 1 == minimum && (rem + 1 == 0) then exitTag else (2 * idx + 3) :: nodeTag)
                    (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit))
                  minimum 0 [(cursor, none)] cursor.position b0 mand bm
                  (fun q hq => by simp at hq; subst hq; exact ⟨Nat.le_refl _, fun _ hn => nomatch hn⟩) hmand
                cases hfm : (mand.flatMapM fun (item : Cursor × Option Cursor) =>
                    if minimum ≥ 1 && !duplicated && body.isCapture then do
                      let first ← evalAt table fold s start mbMode body (1 :: path) (1 :: nodeTag) (1 :: nodeTag)
                        true true false item.1
                      repeatOptional
                        (fun idx cur => evalAt table fold s start mbMode body ((2 * idx + 1) :: path)
                          (1 :: nodeTag) (1 :: nodeTag) true true false cur)
                        rem 1 (first.map (rollbackOpt item.1 item.2)) (first.map (rollbackOpt item.1 item.2) ++ [item.1])
                    else
                      repeatOptional
                        (fun idx cur => evalAt table fold s start mbMode body ((2 * idx + 1) :: path)
                          (1 :: nodeTag) (1 :: nodeTag)
                          (duplicated || minimum > 0 || rem > 0)
                          (dropInner || minimum > 0 || idx > 0)
                          (if minimum > 0 || idx > 0 then false else dropExit) cur)
                        (rem + 1) 0 [item.1] [item.1]) bm with
                | error e => rw [stateT_bind_error hfm] at h; cases h
                | ok p1 =>
                  obtain ⟨choices, b1⟩ := p1
                  rw [stateT_bind_ok hfm] at h
                  refine hpost choices b1 ?_ h
                  refine flatMapM_search_monotone_mem _ (fun c' => cursor.position ≤ c'.position) mand bm choices b1 ?_ hfm
                  intro item hmem bx rx bx' hitem c' hc'
                  obtain ⟨mc, lp⟩ := item
                  obtain ⟨hmc, hlp⟩ := hmand_mono (mc, lp) hmem
                  dsimp only at hitem
                  split at hitem
                  · cases hst : evalAt table fold s start mbMode body (1 :: path) (1 :: nodeTag) (1 :: nodeTag) true true false mc bx with
                    | error e => rw [stateT_bind_error hst] at hitem; cases hitem
                    | ok ps =>
                      obtain ⟨first, bs⟩ := ps
                      rw [stateT_bind_ok hst] at hitem
                      have hnext_mono : ∀ q ∈ first.map (rollbackOpt mc lp), mc.position ≤ q.position := by
                        intro q hq
                        obtain ⟨sc, hsc, rfl⟩ := List.mem_map.mp hq
                        rw [rollbackOpt_position mc lp sc hlp]
                        exact hbody (1 :: path) (1 :: nodeTag) (1 :: nodeTag) true true false mc bx first bs hst sc hsc
                      have hacc_mono : ∀ q ∈ first.map (rollbackOpt mc lp) ++ [mc], mc.position ≤ q.position := by
                        intro q hq
                        rcases List.mem_append.mp hq with h1 | h2
                        · exact hnext_mono q h1
                        · simp at h2; subst h2; exact Nat.le_refl _
                      exact Nat.le_trans hmc (repeatOptional_monotone _
                        (fun idx => hbody ((2 * idx + 1) :: path) (1 :: nodeTag) (1 :: nodeTag) true true false)
                        rem 1 (first.map (rollbackOpt mc lp)) (first.map (rollbackOpt mc lp) ++ [mc]) mc.position bs rx bx'
                        hnext_mono hacc_mono hitem c' hc')
                  · exact Nat.le_trans hmc (repeatOptional_monotone _
                      (fun idx => hbody ((2 * idx + 1) :: path) (1 :: nodeTag) (1 :: nodeTag)
                        (duplicated || minimum > 0 || rem > 0)
                        (dropInner || minimum > 0 || idx > 0)
                        (if minimum > 0 || idx > 0 then false else dropExit))
                      (rem + 1) 0 [mc] [mc] mc.position bx rx bx'
                      (fun q hq => by simp at hq; subst hq; exact Nat.le_refl _)
                      (fun q hq => by simp at hq; subst hq; exact Nat.le_refl _)
                      hitem c' hc')
termination_by expr _ _ _ _ _ _ _ _ _ _ _ _ _ => sizeOf expr

theorem evalWith_monotone (table : CharacterTable) (fold : Bool) (s : Subject) (mbMode : MbMode)
    (expr : Expr) (cursor : Cursor) (b : Nat) (res : List Cursor) (b' : Nat)
    (h : evalWith table fold s mbMode expr cursor b = .ok (res, b')) :
    ∀ c ∈ res, cursor.position ≤ c.position := by
  unfold evalWith at h
  cases he : evalAt table fold s cursor.position mbMode expr [] [] [] false false false cursor b with
  | error e => rw [stateT_bind_error he] at h; cases h
  | ok p =>
    obtain ⟨choices, b1⟩ := p
    rw [stateT_bind_ok he, stateT_pure_val] at h
    injection h with hpair
    injection hpair with hres hb'
    subst hres hb'
    intro c hc
    have hval : c ∈ choices.filter fun c => !c.visited.contains [] && !c.visited.contains [4] := by
      rcases List.mem_append.mp hc with h1 | h2
      · exact (List.mem_filter.mp h1).1
      · exact (List.mem_filter.mp h2).1
    exact evalAt_monotone table fold s cursor.position mbMode expr [] [] [] false false false cursor b choices b1 he c (List.mem_filter.mp hval).1

theorem eval_monotone (table : CharacterTable) (fold : Bool) (s : Subject)
    (expr : Expr) (cursor : Cursor) (b : Nat) (res : List Cursor) (b' : Nat)
    (h : eval table fold s expr cursor b = .ok (res, b')) :
    ∀ c ∈ res, cursor.position ≤ c.position :=
  evalWith_monotone table fold s .strict expr cursor b res b' h

theorem search_start_le_pos (table : CharacterTable) (fold : Bool) (expr : Expr)
    (input : Bytes) (hit : Hit) (h : search table fold expr input = .ok (some hit)) :
    hit.start ≤ hit.cursor.position := by
  obtain ⟨_, _, ends, hlang, hmem, _⟩ := regex_leftmost_longest table fold expr input hit h
  unfold languageAt languageOn at hlang
  split at hlang
  · simp at hlang; subst hlang; cases hmem
  · simp only [StateT.run', Functor.map, Except.map] at hlang
    cases he : eval table fold (subject input (fold || expr.needsMultibyte)) expr ⟨hit.start, [], []⟩ matchBudget with
    | error e => simp [he] at hlang
    | ok pair =>
      obtain ⟨res, rem⟩ := pair
      simp [he] at hlang
      subst hlang
      exact eval_monotone table fold _ expr ⟨hit.start, [], []⟩ matchBudget res rem he hit.cursor hmem

theorem captureSearch_start_le_pos (table : CharacterTable) (fold : Bool) (expr : Expr)
    (input : Bytes) (hit : Hit) (h : captureSearch table fold expr input = .ok (some hit)) :
    hit.start ≤ hit.cursor.position := by
  unfold captureSearch at h
  cases h1 : search table fold expr input with
  | error e => simp [h1, Bind.bind, Except.bind] at h
  | ok a =>
    simp only [h1, Bind.bind, Except.bind] at h
    cases a with
    | none => simp [Pure.pure, Except.pure] at h
    | some x =>
      have hx := search_start_le_pos table fold expr input x h1
      dsimp only at h
      split at h
      · simp [Pure.pure, Except.pure] at h
      · split at h
        · simp [Pure.pure, Except.pure] at h; subst h; exact hx
        · cases hrec : (evalWith table fold (subject input (fold || expr.needsMultibyte)) .record expr ⟨x.start, [], []⟩).run' matchBudget with
          | error e => simp only [hrec] at h; cases h
          | ok recorded =>
            simp only [hrec] at h
            split at h
            · simp [Pure.pure, Except.pure] at h; subst h; exact hx
            · cases hsift : (evalWith table fold (subject input (fold || expr.needsMultibyte))
                  (.sift (mbAllowed recorded x.cursor.position).eraseDups) expr ⟨x.start, [], []⟩).run' matchBudget with
              | error e => simp only [hsift] at h; cases h
              | ok sifted =>
                simp only [hsift] at h
                cases hbest : (sifted.filter fun c => c.position == x.cursor.position).head? with
                | none =>
                  simp [hbest, Pure.pure, Except.pure] at h; subst h; exact hx
                | some best =>
                  simp only [hbest, Pure.pure, Except.pure] at h
                  have hmem := List.mem_of_head? hbest
                  have heq : best.position = x.cursor.position := beq_iff_eq.mp (List.mem_filter.mp hmem).2
                  split at h
                  · cases h
                  · injection h with hopt; injection hopt with hhit; subst hhit
                    simpa [heq] using hx

def repeatMaxOutputs (k : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => k * repeatMaxOutputs k n + 1

def repeatMaxSteps (k sb : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + sb + k * repeatMaxSteps k sb n

def maxOutputs (L : Nat) : Expr → Nat
  | .never => 0
  | .empty | .literal _ | .dot | .bracket _ _ | .word _ | .space _ | .assertion _ | .reference _ => 1
  | .capture _ body => maxOutputs L body
  | .sequence a b => maxOutputs L a * maxOutputs L b
  | .alternate a b => maxOutputs L a + maxOutputs L b
  | .repeat body lo hi _ =>
    repeatMaxOutputs (maxOutputs L body) (hi.getD (2 * L + lo + 1))

def maxSteps (L : Nat) : Expr → Nat
  | .never | .empty | .literal _ | .dot | .bracket _ _ | .word _ | .space _ | .assertion _ | .reference _ => 1
  | .capture _ body => 1 + maxSteps L body
  | .sequence a b => 1 + maxSteps L a + maxOutputs L a * maxSteps L b
  | .alternate a b => 1 + maxSteps L a + maxSteps L b
  | .repeat body lo hi _ =>
    let count := hi.getD (2 * L + lo + 1)
    1 + repeatMaxSteps (maxOutputs L body) (maxSteps L body) count

theorem repeatMaxOutputs_mono_n (k : Nat) : ∀ {a b}, a ≤ b → repeatMaxOutputs k a ≤ repeatMaxOutputs k b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    refine Nat.le_trans ih ?_
    cases k with
    | zero =>
      cases m <;> simp [repeatMaxOutputs]
    | succ k' =>
      change repeatMaxOutputs (k' + 1) m ≤ (k' + 1) * repeatMaxOutputs (k' + 1) m + 1
      have h1 : 1 * repeatMaxOutputs (k' + 1) m ≤ (k' + 1) * repeatMaxOutputs (k' + 1) m :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
      omega

theorem repeatMaxSteps_step (k sb : Nat) : ∀ m, repeatMaxSteps k sb m ≤ repeatMaxSteps k sb (m + 1)
  | 0 => by simp [repeatMaxSteps]
  | m + 1 => by
    have hmul := Nat.mul_le_mul_left k (repeatMaxSteps_step k sb m)
    change 1 + sb + k * repeatMaxSteps k sb m ≤ 1 + sb + k * repeatMaxSteps k sb (m + 1)
    omega

theorem repeatMaxSteps_mono_n (k sb : Nat) : ∀ {a b}, a ≤ b → repeatMaxSteps k sb a ≤ repeatMaxSteps k sb b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (repeatMaxSteps_step k sb m)

theorem spend_within {b : Nat} (h : 1 ≤ b) : spend b = .ok ((), b - 1) := by
  have hne : (b == 0) = false := beq_false_of_ne (by omega)
  unfold spend
  simp only [get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    Bind.bind, StateT.bind, Except.bind, Pure.pure, Except.pure, hne,
    Bool.false_eq_true, ↓reduceIte]

theorem flatMapM_loop_within (f : α → Search (List β)) (maxOut maxSt : Nat)
    (hf : ∀ a b, maxSt ≤ b → ∃ res b', f a b = .ok (res, b') ∧ res.length ≤ maxOut ∧ b - maxSt ≤ b') :
    ∀ (xs : List α) (acc : List (List β)) (b : Nat), xs.length * maxSt ≤ b →
      ∃ res b', (List.flatMapM.loop f xs acc) b = .ok (res, b') ∧
        res.length ≤ acc.reverse.flatten.length + xs.length * maxOut ∧
        b - xs.length * maxSt ≤ b'
  | [], acc, b, _ => by
    exact ⟨acc.reverse.flatten, b, by simp [List.flatMapM.loop, Pure.pure, StateT.pure, Except.pure],
      by simp, by simp⟩
  | x :: xs, acc, b, hb => by
    unfold List.flatMapM.loop
    have h1_le : maxSt ≤ b := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hb
      omega
    obtain ⟨r1, b1, hf1, hlen1, hb1⟩ := hf x b h1_le
    have h2_le : xs.length * maxSt ≤ b1 := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hb
      omega
    obtain ⟨res, b2, hloop, hlen2, hb2⟩ :=
      flatMapM_loop_within f maxOut maxSt hf xs (r1 :: acc) b1 h2_le
    refine ⟨res, b2, ?_, ?_, ?_⟩
    · simp [hf1, hloop, Bind.bind, StateT.bind, Except.bind]
    · simp only [List.reverse_cons, List.flatten_append, List.flatten_singleton,
        List.length_append] at hlen2
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem flatMapM_search_within (f : α → Search (List β)) (maxOut maxSt : Nat)
    (hf : ∀ a b, maxSt ≤ b → ∃ res b', f a b = .ok (res, b') ∧ res.length ≤ maxOut ∧ b - maxSt ≤ b')
    (xs : List α) (b : Nat) (hb : xs.length * maxSt ≤ b) :
    ∃ res b', (xs.flatMapM f) b = .ok (res, b') ∧
      res.length ≤ xs.length * maxOut ∧ b - xs.length * maxSt ≤ b' := by
  simpa [List.flatMapM] using flatMapM_loop_within f maxOut maxSt hf xs [] b hb

theorem repeatMaxOutputs_pos (k : Nat) : ∀ n, 1 ≤ repeatMaxOutputs k n
  | 0 => Nat.le_refl 1
  | n + 1 => by simp [repeatMaxOutputs]

theorem repeatMaxSteps_add (k sb : Nat) : ∀ lo d,
    repeatMaxSteps k sb lo + k ^ lo * repeatMaxSteps k sb d = repeatMaxSteps k sb (lo + d)
  | 0, d => by simp [repeatMaxSteps]
  | lo + 1, d => by
    have ih := repeatMaxSteps_add k sb lo d
    have hpow : k ^ (lo + 1) = k * k ^ lo := by rw [Nat.pow_succ, Nat.mul_comm]
    have hadd : lo + 1 + d = (lo + d) + 1 := by omega
    rw [hadd]
    simp only [repeatMaxSteps, hpow]
    rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ih]

theorem repeatMaxOutputs_add (k : Nat) : ∀ lo d,
    k ^ lo * repeatMaxOutputs k d ≤ repeatMaxOutputs k (lo + d)
  | 0, d => by simp
  | lo + 1, d => by
    have ih := repeatMaxOutputs_add k lo d
    have hpow : k ^ (lo + 1) = k * k ^ lo := by rw [Nat.pow_succ, Nat.mul_comm]
    have hadd : lo + 1 + d = (lo + d) + 1 := by omega
    rw [hadd, hpow, Nat.mul_assoc]
    simp only [repeatMaxOutputs]
    have hm := Nat.mul_le_mul_left k ih
    omega

theorem repeatMandatory_within (step : Nat → Cursor → Search (List Cursor))
    (k sb : Nat)
    (hstep : ∀ idx cur b, sb ≤ b → ∃ res b', step idx cur b = .ok (res, b') ∧ res.length ≤ k ∧ b - sb ≤ b') :
    ∀ remaining idx front b,
      front.length * repeatMaxSteps k sb remaining ≤ b →
      ∃ res b',
        repeatMandatory step remaining idx front b = .ok (res, b') ∧
        res.length ≤ front.length * k ^ remaining ∧
        b - front.length * repeatMaxSteps k sb remaining ≤ b'
  | 0, _, front, b, _ => by
    exact ⟨front, b, by simp [repeatMandatory, Pure.pure, StateT.pure, Except.pure], by simp, by simp [repeatMaxSteps]⟩
  | remaining + 1, idx, [], b, _ => by
    exact ⟨[], b, by simp [repeatMandatory, Pure.pure, StateT.pure, Except.pure], by simp, by simp⟩
  | remaining + 1, idx, x :: xs, b, hb => by
    unfold repeatMandatory
    simp only [repeatMaxSteps, List.length_cons] at hb ⊢
    have hflen : 1 ≤ xs.length + 1 := by omega
    have hb1 : 1 ≤ b := by
      have hm := Nat.mul_le_mul_right (1 + sb + k * repeatMaxSteps k sb remaining) hflen
      simp only [Nat.one_mul] at hm
      omega
    have hsp := spend_within hb1
    have hfn : ∀ (p : Cursor × Option Cursor) b', sb ≤ b' →
        ∃ res b'',
          ((do
            let steps ← step idx p.1
            return steps.map fun found =>
              (found, if found.position > p.1.position then some found else p.2)) : Search (List (Cursor × Option Cursor))) b' = .ok (res, b'') ∧
          res.length ≤ k ∧ b' - sb ≤ b'' := by
      intro p b' hb'
      obtain ⟨steps, b'', hst, hlen, hb''⟩ := hstep idx p.1 b' hb'
      refine ⟨steps.map fun found => (found, if found.position > p.1.position then some found else p.2), b'', ?_, ?_, hb''⟩
      · simp [hst, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure]
      · simpa using hlen
    have hfm_le : (x :: xs).length * sb ≤ b - 1 := by
      simp only [List.length_cons]
      have h1 : (xs.length + 1) * (1 + sb + k * repeatMaxSteps k sb remaining) =
          (xs.length + 1) + (xs.length + 1) * sb + (xs.length + 1) * (k * repeatMaxSteps k sb remaining) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    obtain ⟨next, b1, hfm, hlen_next, hb1'⟩ :=
      flatMapM_search_within _ k sb hfn (x :: xs) (b - 1) hfm_le
    simp only [List.length_cons] at hlen_next hb1'
    have hrec_le : next.length * repeatMaxSteps k sb remaining ≤ b1 := by
      have hm := Nat.mul_le_mul_right (repeatMaxSteps k sb remaining) hlen_next
      have h1 : (xs.length + 1) * (1 + sb + k * repeatMaxSteps k sb remaining) =
          (xs.length + 1) + (xs.length + 1) * sb + (xs.length + 1) * k * repeatMaxSteps k sb remaining := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      omega
    obtain ⟨res, b2, hrec, hlen_res, hb2⟩ :=
      repeatMandatory_within step k sb hstep remaining (idx + 1) next b1 hrec_le
    refine ⟨res, b2, ?_, ?_, ?_⟩
    · rw [stateT_bind_ok hsp, stateT_bind_ok hfm, hrec]
    · have hm := Nat.mul_le_mul_right (k ^ remaining) hlen_next
      have hpow : (xs.length + 1) * k * k ^ remaining = (xs.length + 1) * k ^ (remaining + 1) := by
        rw [Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (k ^ remaining) k]
      omega
    · have hm := Nat.mul_le_mul_right (repeatMaxSteps k sb remaining) hlen_next
      have h1 : (xs.length + 1) * (1 + sb + k * repeatMaxSteps k sb remaining) =
          (xs.length + 1) + (xs.length + 1) * sb + (xs.length + 1) * k * repeatMaxSteps k sb remaining := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      omega

theorem repeatOptional_within (step : Nat → Cursor → Search (List Cursor))
    (k sb : Nat)
    (hstep : ∀ idx cur b, sb ≤ b → ∃ res b', step idx cur b = .ok (res, b') ∧ res.length ≤ k ∧ b - sb ≤ b') :
    ∀ remaining idx front acc b,
      front.length * repeatMaxSteps k sb remaining ≤ b →
      ∃ res b',
        repeatOptional step remaining idx front acc b = .ok (res, b') ∧
        res.length ≤ acc.length + front.length * (repeatMaxOutputs k remaining - 1) ∧
        b - front.length * repeatMaxSteps k sb remaining ≤ b'
  | 0, _, front, acc, b, _ => by
    exact ⟨acc, b, by simp [repeatOptional, Pure.pure, StateT.pure, Except.pure],
      by simp [repeatMaxOutputs], by simp [repeatMaxSteps]⟩
  | remaining + 1, idx, [], acc, b, _ => by
    exact ⟨acc, b, by simp [repeatOptional, Pure.pure, StateT.pure, Except.pure], by simp, by simp⟩
  | remaining + 1, idx, x :: xs, acc, b, hb => by
    unfold repeatOptional
    simp only [repeatMaxSteps, List.length_cons] at hb ⊢
    have hflen : 1 ≤ xs.length + 1 := by omega
    have hb1 : 1 ≤ b := by
      have hm := Nat.mul_le_mul_right (1 + sb + k * repeatMaxSteps k sb remaining) hflen
      simp only [Nat.one_mul] at hm
      omega
    have hsp := spend_within hb1
    have hfm_le : (x :: xs).length * sb ≤ b - 1 := by
      simp only [List.length_cons]
      have h1 : (xs.length + 1) * (1 + sb + k * repeatMaxSteps k sb remaining) =
          (xs.length + 1) + (xs.length + 1) * sb + (xs.length + 1) * (k * repeatMaxSteps k sb remaining) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    obtain ⟨next, b1, hfm, hlen_next, hb1'⟩ :=
      flatMapM_search_within (step idx) k sb (hstep idx) (x :: xs) (b - 1) hfm_le
    simp only [List.length_cons] at hlen_next hb1'
    have hrec_le : next.length * repeatMaxSteps k sb remaining ≤ b1 := by
      have hm := Nat.mul_le_mul_right (repeatMaxSteps k sb remaining) hlen_next
      have h1 : (xs.length + 1) * (1 + sb + k * repeatMaxSteps k sb remaining) =
          (xs.length + 1) + (xs.length + 1) * sb + (xs.length + 1) * k * repeatMaxSteps k sb remaining := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      omega
    obtain ⟨res, b2, hrec, hlen_res, hb2⟩ :=
      repeatOptional_within step k sb hstep remaining (idx + 1) next (next ++ acc) b1 hrec_le
    refine ⟨res, b2, ?_, ?_, ?_⟩
    · simp only [hsp, hfm, hrec, Bind.bind, StateT.bind, Except.bind]
    · simp only [List.length_append, repeatMaxOutputs, Nat.add_sub_cancel] at hlen_res ⊢
      have hpos := repeatMaxOutputs_pos k remaining
      have hmul_sub : next.length + next.length * (repeatMaxOutputs k remaining - 1) =
          next.length * repeatMaxOutputs k remaining := by
        have h1 : 1 + (repeatMaxOutputs k remaining - 1) = repeatMaxOutputs k remaining := by omega
        calc
          next.length + next.length * (repeatMaxOutputs k remaining - 1)
              = next.length * 1 + next.length * (repeatMaxOutputs k remaining - 1) := by rw [Nat.mul_one]
          _ = next.length * (1 + (repeatMaxOutputs k remaining - 1)) := by rw [Nat.mul_add]
          _ = next.length * repeatMaxOutputs k remaining := by rw [h1]
      have hm := Nat.mul_le_mul_right (repeatMaxOutputs k remaining) hlen_next
      rw [Nat.mul_assoc] at hm
      omega
    · have hm := Nat.mul_le_mul_right (repeatMaxSteps k sb remaining) hlen_next
      have h1 : (xs.length + 1) * (1 + sb + k * repeatMaxSteps k sb remaining) =
          (xs.length + 1) + (xs.length + 1) * sb + (xs.length + 1) * k * repeatMaxSteps k sb remaining := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      omega

theorem repeatStar_within (step : Cursor → Search (List Cursor)) (rollback : Bool)
    (k sb : Nat)
    (hstep : ∀ cur b, sb ≤ b → ∃ res b', step cur b = .ok (res, b') ∧ res.length ≤ k ∧ b - sb ≤ b') :
    ∀ remaining progressed afterEmpty cursor b,
      repeatMaxSteps k sb remaining ≤ b →
      ∃ res b',
        repeatStar step rollback remaining progressed afterEmpty cursor b = .ok (res, b') ∧
        res.length ≤ repeatMaxOutputs k remaining ∧
        b - repeatMaxSteps k sb remaining ≤ b'
  | 0, _, _, cursor, b, _ => by
    exact ⟨[cursor], b, by simp [repeatStar, Pure.pure, StateT.pure, Except.pure],
      by simp [repeatMaxOutputs], by simp [repeatMaxSteps]⟩
  | remaining + 1, progressed, afterEmpty, cursor, b, hb => by
    unfold repeatStar
    simp only [repeatMaxSteps] at hb ⊢
    have hb1 : 1 ≤ b := by omega
    have hsp := spend_within hb1
    have hsb : sb ≤ b - 1 := by omega
    obtain ⟨steps, b1, hst, hlen_st, hb1'⟩ := hstep cursor (b - 1) hsb
    have hsub : ∀ found b', repeatMaxSteps k sb remaining ≤ b' →
        ∃ res b'',
          (if found.position == cursor.position then
            if visitedBranches found.visited > visitedBranches cursor.visited || (!progressed && !afterEmpty) then
              let emptyCur := if rollback && progressed then { cursor with visited := found.visited } else found
              repeatStar step rollback remaining progressed true emptyCur
            else (pure [] : Search (List Cursor))
          else repeatStar step rollback remaining true false found) b' = .ok (res, b'') ∧
          res.length ≤ repeatMaxOutputs k remaining ∧
          b' - repeatMaxSteps k sb remaining ≤ b'' := by
      intro found b' hrem
      split
      · split
        · exact repeatStar_within step rollback k sb hstep remaining progressed true
            (if rollback && progressed then { cursor with visited := found.visited } else found) b' hrem
        · exact ⟨[], b', by simp [Pure.pure, StateT.pure, Except.pure], Nat.zero_le _, Nat.sub_le _ _⟩
      · exact repeatStar_within step rollback k sb hstep remaining true false found b' hrem
    have hfm_le : steps.length * repeatMaxSteps k sb remaining ≤ b1 := by
      have hm := Nat.mul_le_mul_right (repeatMaxSteps k sb remaining) hlen_st
      omega
    obtain ⟨next, b2, hfm, hlen_next, hb2⟩ :=
      flatMapM_search_within _ (repeatMaxOutputs k remaining) (repeatMaxSteps k sb remaining) hsub steps b1 hfm_le
    refine ⟨if afterEmpty then cursor :: next else next ++ [cursor], b2, ?_, ?_, ?_⟩
    · rw [stateT_bind_ok hsp, stateT_bind_ok hst, stateT_bind_ok hfm, stateT_pure_val]
    · simp only [repeatMaxOutputs]
      have hm := Nat.mul_le_mul_right (repeatMaxOutputs k remaining) hlen_st
      cases afterEmpty <;> simp <;> omega
    · have hm := Nat.mul_le_mul_right (repeatMaxSteps k sb remaining) hlen_st
      omega

theorem evalAt_within_budget (table : CharacterTable) (fold : Bool) (s : Subject) (start L : Nat) (mbMode : MbMode)
    (hlen : s.bytes.length ≤ L) :
    ∀ expr path nodeTag exitTag duplicated dropInner dropExit cursor b, maxSteps L expr ≤ b →
      ∃ res b', evalAt table fold s start mbMode expr path nodeTag exitTag duplicated dropInner dropExit cursor b = .ok (res, b') ∧
        res.length ≤ maxOutputs L expr ∧ b - maxSteps L expr ≤ b'
  | expr, path, nodeTag, exitTag, duplicated, dropInner, dropExit, cursor, b, hb => by
    rw [evalAt.eq_def]
    cases expr with
    | never =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within hb
      exact ⟨[], b - 1, by simp [hsp, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure],
        Nat.le_refl _, Nat.le_refl _⟩
    | empty =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within hb
      exact ⟨[cursor], b - 1, by simp [hsp, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure],
        Nat.le_refl _, Nat.le_refl _⟩
    | literal sym =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within hb
      cases sym with
      | byte n =>
        by_cases hmb : cursor.visited.contains [4] = true
        · refine ⟨[], b - 1, ?_, Nat.zero_le _, Nat.le_refl _⟩
          rw [stateT_bind_ok hsp]
          simp only [hmb, ↓reduceIte, stateT_pure_val]
        · have hmb_f : cursor.visited.contains [4] = false := by cases h : cursor.visited.contains [4] <;> simp_all
          by_cases h128 : n ≥ 128
          · refine ⟨if rawAt table fold s cursor.position == some n.toUInt8 then [advanceCursor cursor 1] else [], b - 1, ?_, ?_, Nat.le_refl _⟩
            · rw [stateT_bind_ok hsp]
              simp only [hmb_f, Bool.false_eq_true, ↓reduceIte, h128, stateT_pure_val]
            · split <;> simp
          · cases hu : s.unit cursor.position with
            | none =>
              refine ⟨[], b - 1, ?_, Nat.zero_le _, Nat.le_refl _⟩
              rw [stateT_bind_ok hsp]
              simp only [hmb_f, Bool.false_eq_true, ↓reduceIte, h128, stateT_pure_val]
            | some pair =>
              obtain ⟨p, sz⟩ := pair
              refine ⟨if point table fold n == point table fold p then [advanceCursor cursor sz] else [], b - 1, ?_, ?_, Nat.le_refl _⟩
              · rw [stateT_bind_ok hsp]
                simp only [hmb_f, Bool.false_eq_true, ↓reduceIte, h128, stateT_pure_val]
              · split <;> simp
      | multibyte n raw =>
        refine ⟨_, b - 1, by simp only [hsp, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure]; rfl, ?_, Nat.le_refl _⟩
        split
        · simp
        · cases s.unit cursor.position with
          | none => simp
          | some p => by_cases h : (point table fold n == point table fold p.1) = true <;> simp [h]
    | dot =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within hb
      refine ⟨_, b - 1, by simp only [hsp, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure]; rfl, ?_, Nat.le_refl _⟩
      cases s.unit cursor.position with
      | none => simp
      | some p =>
        obtain ⟨n, sz⟩ := p
        by_cases h : (n != 0 && (!s.multibyte || !surrogate n)) = true <;> simp [h, mbAdvance_length]
    | bracket neg atoms =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within hb
      refine ⟨_, b - 1, by simp only [hsp, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure]; rfl, ?_, Nat.le_refl _⟩
      cases s.unit cursor.position with
      | none => simp
      | some p =>
        obtain ⟨n, sz⟩ := p
        by_cases h : (!surrogate n && atoms.any (matchBracket table fold n) != neg) = true <;> simp [h, mbAdvance_length]
    | word neg =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within hb
      refine ⟨_, b - 1, by simp only [hsp, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure]; rfl, ?_, Nat.le_refl _⟩
      cases s.unit cursor.position with
      | none => simp
      | some p =>
        obtain ⟨n, sz⟩ := p
        by_cases h : (!surrogate n && wordPoint table n != neg) = true <;> simp [h, mbAdvance_length]
    | space neg =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within hb
      refine ⟨_, b - 1, by simp only [hsp, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure]; rfl, ?_, Nat.le_refl _⟩
      cases s.unit cursor.position with
      | none => simp
      | some p =>
        obtain ⟨n, sz⟩ := p
        by_cases h : (!surrogate n && Tmuxspec.Find.charClass table "space" n != neg) = true <;> simp [h, mbAdvance_length]
    | assertion test =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within hb
      have hmb_len : ∀ ok, (if mbMode.isSift && ok then [markVisited [4] cursor] else []).length ≤ 1 := by
        intro ok; split <;> simp
      cases test with
      | first | bufFirst =>
        refine ⟨_, b - 1, by simp only [hsp, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure]; rfl, ?_, Nat.le_refl _⟩
        cases dropExit
        · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        · simp only [↓reduceIte]; split <;> simp
      | wordStart =>
        by_cases hde : dropExit = true
        · refine ⟨if (!(s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table) &&
              wordAt table s cursor.position) then [cursor] else [markVisited [1] cursor], b - 1, ?_, ?_, Nat.le_refl _⟩
          · rw [stateT_bind_ok hsp]
            simp only [hde, ↓reduceIte, stateT_pure_val]
          · split <;> simp
        · have hde_f : dropExit = false := by cases dropExit <;> simp_all
          by_cases hok : (!(s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table) &&
              wordAt table s cursor.position) = true
          · refine ⟨[markVisited [0] cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, Bool.false_eq_true, ↓reduceIte, hok, stateT_pure_val]
          · have hok_f : (!(s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table) &&
                wordAt table s cursor.position) = false := by
              cases h : (!(s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table) &&
                wordAt table s cursor.position) <;> simp_all
            refine ⟨if mbMode.isSift && !(s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table) then [markVisited [4] cursor] else [], b - 1, ?_, hmb_len _, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, hok_f, Bool.false_eq_true, ↓reduceIte, stateT_pure_val]
      | wordEnd =>
        by_cases hde : dropExit = true
        · refine ⟨[cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
          rw [stateT_bind_ok hsp]
          simp only [hde, ↓reduceIte, stateT_pure_val]
        · have hde_f : dropExit = false := by cases dropExit <;> simp_all
          by_cases hok : ((s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table) &&
              !wordAt table s cursor.position) = true
          · refine ⟨[markVisited [0] cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, Bool.false_eq_true, ↓reduceIte, hok, stateT_pure_val]
          · have hok_f : ((s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table) &&
                !wordAt table s cursor.position) = false := by
              cases h : ((s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table) &&
                !wordAt table s cursor.position) <;> simp_all
            refine ⟨if mbMode.isSift && (s.previous[cursor.position]?.getD none).any (wordBoundaryPoint table) then [markVisited [4] cursor] else [], b - 1, ?_, hmb_len _, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, hok_f, Bool.false_eq_true, ↓reduceIte, stateT_pure_val]
      | last =>
        by_cases hde : dropExit = true
        · refine ⟨[cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
          rw [stateT_bind_ok hsp]
          simp only [hde, ↓reduceIte, stateT_pure_val]
        · have hde_f : dropExit = false := by cases dropExit <;> simp_all
          by_cases heof : (cursor.position == s.bytes.length) = true
          · refine ⟨[markVisited [0] cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, Bool.false_eq_true, ↓reduceIte, heof, stateT_pure_val]
          · have heof_f : (cursor.position == s.bytes.length) = false := by cases h : (cursor.position == s.bytes.length) <;> simp_all
            by_cases hnl : (s.bytes[cursor.position]? == some 10) = true
            · refine ⟨[markVisited [] (markVisited [0] cursor)], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
              rw [stateT_bind_ok hsp]
              simp only [hde_f, heof_f, Bool.false_eq_true, ↓reduceIte, hnl, stateT_pure_val]
            · have hnl_f : (s.bytes[cursor.position]? == some 10) = false := by cases h : (s.bytes[cursor.position]? == some 10) <;> simp_all
              refine ⟨if mbMode.isSift && true then [markVisited [4] cursor] else [], b - 1, ?_, hmb_len true, Nat.le_refl _⟩
              rw [stateT_bind_ok hsp]
              simp only [hde_f, heof_f, hnl_f, Bool.false_eq_true, ↓reduceIte, stateT_pure_val]
      | bufLast =>
        by_cases hde : dropExit = true
        · refine ⟨[cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
          rw [stateT_bind_ok hsp]
          simp only [hde, ↓reduceIte, stateT_pure_val]
        · have hde_f : dropExit = false := by cases dropExit <;> simp_all
          by_cases heof : (cursor.position == s.bytes.length) = true
          · refine ⟨[markVisited [0] cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, Bool.false_eq_true, ↓reduceIte, heof, stateT_pure_val]
          · have heof_f : (cursor.position == s.bytes.length) = false := by cases h : (cursor.position == s.bytes.length) <;> simp_all
            refine ⟨if mbMode.isSift && true then [markVisited [4] cursor] else [], b - 1, ?_, hmb_len true, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, heof_f, Bool.false_eq_true, ↓reduceIte, stateT_pure_val]
      | boundary =>
        by_cases hde : dropExit = true
        · refine ⟨[cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
          rw [stateT_bind_ok hsp]
          simp only [hde, ↓reduceIte, stateT_pure_val]
        · have hde_f : dropExit = false := by cases dropExit <;> simp_all
          by_cases hok : assertion table s cursor.position .boundary = true
          · refine ⟨[markVisited [0] cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, Bool.false_eq_true, ↓reduceIte, hok, stateT_pure_val]
          · have hok_f : assertion table s cursor.position .boundary = false := by
              cases h : assertion table s cursor.position .boundary <;> simp_all
            refine ⟨if mbMode.isSift && true then [markVisited [4] cursor] else [], b - 1, ?_, hmb_len true, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, hok_f, Bool.false_eq_true, ↓reduceIte, stateT_pure_val]
      | interior =>
        by_cases hde : dropExit = true
        · refine ⟨[cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
          rw [stateT_bind_ok hsp]
          simp only [hde, ↓reduceIte, stateT_pure_val]
        · have hde_f : dropExit = false := by cases dropExit <;> simp_all
          by_cases hok : assertion table s cursor.position .interior = true
          · refine ⟨[markVisited [0] cursor], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, Bool.false_eq_true, ↓reduceIte, hok, stateT_pure_val]
          · have hok_f : assertion table s cursor.position .interior = false := by
              cases h : assertion table s cursor.position .interior <;> simp_all
            refine ⟨if mbMode.isSift && true then [markVisited [4] cursor] else [], b - 1, ?_, hmb_len true, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hde_f, hok_f, Bool.false_eq_true, ↓reduceIte, stateT_pure_val]
    | reference id =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within hb
      by_cases hmb : cursor.visited.contains [4] = true
      · refine ⟨[], b - 1, ?_, Nat.zero_le _, Nat.le_refl _⟩
        rw [stateT_bind_ok hsp]
        simp only [hmb, ↓reduceIte, stateT_pure_val]
      · have hmb_f : cursor.visited.contains [4] = false := by cases h : cursor.visited.contains [4] <;> simp_all
        cases hlu : cursor.captures.lookup id with
        | none =>
          refine ⟨[], b - 1, ?_, Nat.zero_le _, Nat.le_refl _⟩
          rw [stateT_bind_ok hsp]
          simp only [hmb_f, Bool.false_eq_true, ↓reduceIte, stateT_pure_val]
        | some span =>
          cases hrl : referenceLength table fold s cursor.position (captureText s.bytes span) with
          | none =>
            refine ⟨[], b - 1, ?_, Nat.zero_le _, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hmb_f, Bool.false_eq_true, ↓reduceIte, hrl, stateT_pure_val]
          | some sz =>
            refine ⟨[advanceCursor cursor sz], b - 1, ?_, Nat.le_refl _, Nat.le_refl _⟩
            rw [stateT_bind_ok hsp]
            simp only [hmb_f, Bool.false_eq_true, ↓reduceIte, hrl, stateT_pure_val]
    | capture id body =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within (show 1 ≤ b by omega)
      obtain ⟨res, b1, he, hlen1, hb1⟩ :=
        evalAt_within_budget table fold s start L mbMode hlen body (0 :: path) (0 :: nodeTag) (0 :: nodeTag) duplicated dropInner false cursor (b - 1) (by omega)
      refine ⟨res.map (fun next => { next with captures := (id, cursor.position, next.position) :: next.captures }), b1, ?_, ?_, ?_⟩
      · simp [hsp, he, Bind.bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure]
      · simpa using hlen1
      · omega
    | sequence first rest =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within (show 1 ≤ b by omega)
      obtain ⟨r1, b1, he1, hlen1, hb1⟩ :=
        evalAt_within_budget table fold s start L mbMode hlen first (0 :: path) (0 :: nodeTag) (1 :: nodeTag) duplicated dropInner
          (dropInner && !rest.startsCapture) cursor (b - 1) (by omega)
      have hfm_le : r1.length * maxSteps L rest ≤ b1 := by
        have hm := Nat.mul_le_mul_right (maxSteps L rest) hlen1
        omega
      obtain ⟨r2, b2, hfm, hlen2, hb2⟩ :=
        flatMapM_search_within (evalAt table fold s start mbMode rest (1 :: path) (1 :: nodeTag) exitTag duplicated dropInner dropExit) (maxOutputs L rest) (maxSteps L rest)
          (fun cur bx hbx => evalAt_within_budget table fold s start L mbMode hlen rest (1 :: path) (1 :: nodeTag) exitTag duplicated dropInner dropExit cur bx hbx) r1 b1 hfm_le
      refine ⟨r2, b2, ?_, ?_, ?_⟩
      · simp [hsp, he1, hfm, Bind.bind, StateT.bind, Except.bind]
      · exact Nat.le_trans hlen2 (Nat.mul_le_mul_right (maxOutputs L rest) hlen1)
      · have hm := Nat.mul_le_mul_right (maxSteps L rest) hlen1
        omega
    | alternate first second =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within (show 1 ≤ b by omega)
      have hright : ∀ (r1 : List Cursor) (b1 : Nat),
          r1.length ≤ maxOutputs L first → b - 1 - maxSteps L first ≤ b1 →
          ∃ res b',
            (if cursor.visited.contains (3 :: path) then
              (pure [] : Search (List Cursor)) >>= fun right => pure (r1 ++ right)
            else
              evalAt table fold s start mbMode second (3 :: path) (3 :: nodeTag) exitTag duplicated dropInner dropExit
                { cursor with visited := (3 :: path) :: cursor.visited } >>= fun right => pure (r1 ++ right)) b1 = .ok (res, b') ∧
            res.length ≤ maxOutputs L first + maxOutputs L second ∧
            b - (1 + maxSteps L first + maxSteps L second) ≤ b' := by
        intro r1 b1 hlen1 hb1
        by_cases h2c : cursor.visited.contains (3 :: path) = true
        · refine ⟨r1 ++ [], b1, ?_, by simp; omega, by omega⟩
          simp only [h2c, ↓reduceIte, stateT_bind_ok stateT_pure_val, stateT_pure_val]
        · obtain ⟨r2, b2, he2, hlen2, hb2⟩ :=
            evalAt_within_budget table fold s start L mbMode hlen second (3 :: path) (3 :: nodeTag) exitTag duplicated dropInner dropExit
              { cursor with visited := (3 :: path) :: cursor.visited } b1 (by omega)
          refine ⟨r1 ++ r2, b2, ?_, by simp; omega, by omega⟩
          simp only [h2c, Bool.false_eq_true, ↓reduceIte, stateT_bind_ok he2, stateT_pure_val]
      by_cases h1c : cursor.visited.contains (2 :: path) = true
      · obtain ⟨res, b', hres, hlen', hb'⟩ := hright [] (b - 1) (Nat.zero_le _) (Nat.sub_le _ _)
        refine ⟨res, b', ?_, hlen', hb'⟩
        rw [stateT_bind_ok hsp]
        simp only [h1c, ↓reduceIte, stateT_bind_ok stateT_pure_val]
        exact hres
      · obtain ⟨r1, b1, he1, hlen1, hb1⟩ :=
          evalAt_within_budget table fold s start L mbMode hlen first (2 :: path) (2 :: nodeTag) exitTag duplicated dropInner dropExit
            { cursor with visited := (2 :: path) :: cursor.visited } (b - 1) (by omega)
        obtain ⟨res, b', hres, hlen', hb'⟩ := hright r1 b1 hlen1 hb1
        refine ⟨res, b', ?_, hlen', hb'⟩
        rw [stateT_bind_ok hsp]
        simp only [h1c, Bool.false_eq_true, ↓reduceIte, stateT_bind_ok he1]
        exact hres
    | «repeat» body minimum maximum interval =>
      simp only [maxSteps, maxOutputs] at hb ⊢
      have hsp := spend_within (show 1 ≤ b by omega)
      have hpost : ∀ (choices : List Cursor) (b1 : Nat),
          choices.length ≤ repeatMaxOutputs (maxOutputs L body) (maximum.getD (2 * L + minimum + 1)) →
          b - 1 - repeatMaxSteps (maxOutputs L body) (maxSteps L body) (maximum.getD (2 * L + minimum + 1)) ≤ b1 →
          ∃ res b',
            (pure (choices.map (restoreCapture body minimum maximum.isNone duplicated cursor.position)) :
              Search (List Cursor)) b1 = .ok (res, b') ∧
            res.length ≤ repeatMaxOutputs (maxOutputs L body) (maximum.getD (2 * L + minimum + 1)) ∧
            b - (1 + repeatMaxSteps (maxOutputs L body) (maxSteps L body) (maximum.getD (2 * L + minimum + 1))) ≤ b' := by
        intro choices b1 hlen_ch hb1
        refine ⟨choices.map (restoreCapture body minimum maximum.isNone duplicated cursor.position), b1,
          stateT_pure_val, by simpa using hlen_ch, by omega⟩
      cases maximum with
      | none =>
        simp only [Option.getD] at hb hpost ⊢
        by_cases hmin0 : (minimum == 0) = true
        · have hcnt : 2 * (s.bytes.length - cursor.position) + 1 ≤ 2 * L + minimum + 1 := by omega
          have hmono_st := repeatMaxSteps_mono_n (maxOutputs L body) (maxSteps L body) hcnt
          have hmono_out := repeatMaxOutputs_mono_n (maxOutputs L body) hcnt
          obtain ⟨choices, b1, hrep, hlen_ch, hb1⟩ :=
            repeatStar_within (evalAt table fold s start mbMode body (0 :: path) (0 :: nodeTag) (2 :: nodeTag) duplicated dropInner dropInner)
              (!duplicated && body.isCapture)
              (maxOutputs L body) (maxSteps L body)
              (fun cur bx hbx => evalAt_within_budget table fold s start L mbMode hlen body (0 :: path) (0 :: nodeTag) (2 :: nodeTag) duplicated dropInner dropInner cur bx hbx)
              (2 * (s.bytes.length - cursor.position) + 1) false false cursor (b - 1) (by omega)
          obtain ⟨res, b', hres, hlen', hb'⟩ := hpost choices b1 (by omega) (by omega)
          refine ⟨res, b', ?_, hlen', hb'⟩
          rw [stateT_bind_ok hsp]
          simp only [hmin0, ↓reduceIte, stateT_bind_ok hrep]
          simpa only [hmin0] using hres
        · have hmin0_f : (minimum == 0) = false := by cases h : (minimum == 0) <;> simp_all
          have hsplit_st : repeatMaxSteps (maxOutputs L body) (maxSteps L body) minimum +
              (maxOutputs L body) ^ minimum * repeatMaxSteps (maxOutputs L body) (maxSteps L body) (2 * L + 1) =
              repeatMaxSteps (maxOutputs L body) (maxSteps L body) (2 * L + minimum + 1) := by
            have h := repeatMaxSteps_add (maxOutputs L body) (maxSteps L body) minimum (2 * L + 1)
            have heq : minimum + (2 * L + 1) = 2 * L + minimum + 1 := by omega
            rw [heq] at h
            exact h
          have hsplit_out : (maxOutputs L body) ^ minimum * repeatMaxOutputs (maxOutputs L body) (2 * L + 1) ≤
              repeatMaxOutputs (maxOutputs L body) (2 * L + minimum + 1) := by
            have h := repeatMaxOutputs_add (maxOutputs L body) minimum (2 * L + 1)
            have heq : minimum + (2 * L + 1) = 2 * L + minimum + 1 := by omega
            rw [heq] at h
            exact h
          have hmand_le : ([(cursor, (none : Option Cursor))]).length *
              repeatMaxSteps (maxOutputs L body) (maxSteps L body) minimum ≤ b - 1 := by
            simp only [List.length_singleton, Nat.one_mul]
            omega
          obtain ⟨mand, b1, hmand, hlen_mand, hb1⟩ :=
            repeatMandatory_within
              (fun idx c => evalAt table fold s start mbMode body ((idx + 1) :: path)
                ((idx + 1) :: nodeTag)
                (if idx + 1 == minimum then 2 :: nodeTag else (idx + 3) :: nodeTag)
                (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) c)
              (maxOutputs L body) (maxSteps L body)
              (fun idx cur bx hbx => evalAt_within_budget table fold s start L mbMode hlen body ((idx + 1) :: path)
                ((idx + 1) :: nodeTag)
                (if idx + 1 == minimum then 2 :: nodeTag else (idx + 3) :: nodeTag)
                (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) cur bx hbx)
              minimum 0 [(cursor, none)] (b - 1) hmand_le
          simp only [List.length_singleton, Nat.one_mul] at hlen_mand hb1
          have hfn : ∀ (p : Cursor × Option Cursor) bx,
              repeatMaxSteps (maxOutputs L body) (maxSteps L body) (2 * L + 1) ≤ bx →
              ∃ res b'',
                ((do
                  let count := 2 * (s.bytes.length - p.1.position) + 1
                  let st ← repeatStar (evalAt table fold s start mbMode body (0 :: path) (0 :: nodeTag) (2 :: nodeTag) true true false)
                    (!duplicated && body.isCapture) count
                    (p.1.position > cursor.position) (p.1.position == cursor.position) p.1
                  if !duplicated && body.isCapture then
                    return st.map (rollbackOpt p.1 p.2)
                  else return st) : Search (List Cursor)) bx = .ok (res, b'') ∧
                res.length ≤ repeatMaxOutputs (maxOutputs L body) (2 * L + 1) ∧
                bx - repeatMaxSteps (maxOutputs L body) (maxSteps L body) (2 * L + 1) ≤ b'' := by
            intro p bx hbx
            have hcnt : 2 * (s.bytes.length - p.1.position) + 1 ≤ 2 * L + 1 := by omega
            have hmono_st := repeatMaxSteps_mono_n (maxOutputs L body) (maxSteps L body) hcnt
            have hmono_out := repeatMaxOutputs_mono_n (maxOutputs L body) hcnt
            obtain ⟨st, b'', hst, hlen_st, hb''⟩ :=
              repeatStar_within (evalAt table fold s start mbMode body (0 :: path) (0 :: nodeTag) (2 :: nodeTag) true true false)
                (!duplicated && body.isCapture)
                (maxOutputs L body) (maxSteps L body)
                (fun cur by_ hby => evalAt_within_budget table fold s start L mbMode hlen body (0 :: path) (0 :: nodeTag) (2 :: nodeTag) true true false cur by_ hby)
                (2 * (s.bytes.length - p.1.position) + 1)
                (p.1.position > cursor.position) (p.1.position == cursor.position) p.1 bx (by omega)
            by_cases hrb : (!duplicated && body.isCapture) = true
            · refine ⟨st.map (rollbackOpt p.1 p.2), b'', ?_, ?_, by omega⟩
              · rw [stateT_bind_ok hst]; simp only [hrb, ↓reduceIte, stateT_pure_val]
              · simp only [List.length_map]; omega
            · have hrb_f : (!duplicated && body.isCapture) = false := by
                cases h : (!duplicated && body.isCapture) <;> simp_all
              refine ⟨st, b'', ?_, by omega, by omega⟩
              rw [stateT_bind_ok hst]; simp only [hrb_f, Bool.false_eq_true, ↓reduceIte, stateT_pure_val]
          have hfm_le : mand.length * repeatMaxSteps (maxOutputs L body) (maxSteps L body) (2 * L + 1) ≤ b1 := by
            have hm := Nat.mul_le_mul_right (repeatMaxSteps (maxOutputs L body) (maxSteps L body) (2 * L + 1)) hlen_mand
            omega
          obtain ⟨choices, b2, hfm, hlen_ch, hb2⟩ :=
            flatMapM_search_within _ (repeatMaxOutputs (maxOutputs L body) (2 * L + 1))
              (repeatMaxSteps (maxOutputs L body) (maxSteps L body) (2 * L + 1))
              hfn mand b1 hfm_le
          have hch_len : choices.length ≤ repeatMaxOutputs (maxOutputs L body) (2 * L + minimum + 1) := by
            have hm := Nat.mul_le_mul_right (repeatMaxOutputs (maxOutputs L body) (2 * L + 1)) hlen_mand
            omega
          have hb2_ge : b - 1 - repeatMaxSteps (maxOutputs L body) (maxSteps L body) (2 * L + minimum + 1) ≤ b2 := by
            have hm := Nat.mul_le_mul_right (repeatMaxSteps (maxOutputs L body) (maxSteps L body) (2 * L + 1)) hlen_mand
            omega
          obtain ⟨res, b', hres, hlen', hb'⟩ := hpost choices b2 hch_len hb2_ge
          refine ⟨res, b', ?_, hlen', hb'⟩
          rw [stateT_bind_ok hsp]
          simp only [hmin0_f, Bool.false_eq_true, ↓reduceIte, stateT_bind_ok hmand, stateT_bind_ok hfm]
          simpa only [hmin0_f] using hres
      | some hi =>
        simp only [Option.getD] at hb hpost ⊢
        by_cases hlt : hi < minimum
        · obtain ⟨res, b', hres, hlen', hb'⟩ := hpost [] (b - 1) (Nat.zero_le _) (Nat.sub_le _ _)
          refine ⟨res, b', ?_, hlen', hb'⟩
          rw [stateT_bind_ok hsp]
          simp only [hlt, ↓reduceIte, stateT_bind_ok stateT_pure_val]
          exact hres
        · have hsplit_st : repeatMaxSteps (maxOutputs L body) (maxSteps L body) minimum +
              (maxOutputs L body) ^ minimum * repeatMaxSteps (maxOutputs L body) (maxSteps L body) (hi - minimum) =
              repeatMaxSteps (maxOutputs L body) (maxSteps L body) hi := by
            have h := repeatMaxSteps_add (maxOutputs L body) (maxSteps L body) minimum (hi - minimum)
            have heq : minimum + (hi - minimum) = hi := by omega
            rw [heq] at h
            exact h
          have hsplit_out : (maxOutputs L body) ^ minimum * repeatMaxOutputs (maxOutputs L body) (hi - minimum) ≤
              repeatMaxOutputs (maxOutputs L body) hi := by
            have h := repeatMaxOutputs_add (maxOutputs L body) minimum (hi - minimum)
            have heq : minimum + (hi - minimum) = hi := by omega
            rw [heq] at h
            exact h
          have hmand_le : ([(cursor, (none : Option Cursor))]).length *
              repeatMaxSteps (maxOutputs L body) (maxSteps L body) minimum ≤ b - 1 := by
            simp only [List.length_singleton, Nat.one_mul]
            omega
          cases he : hi - minimum with
          | zero =>
            rw [he] at hsplit_st hsplit_out
            obtain ⟨mand, b1, hmand, hlen_mand, hb1⟩ :=
              repeatMandatory_within
                (fun idx c => evalAt table fold s start mbMode body ((2 * idx) :: path)
                  ((2 * idx) :: nodeTag)
                  (if idx + 1 == minimum && (0 == 0) then exitTag else (2 * idx + 3) :: nodeTag)
                  (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) c)
                (maxOutputs L body) (maxSteps L body)
                (fun idx cur bx hbx => evalAt_within_budget table fold s start L mbMode hlen body ((2 * idx) :: path)
                  ((2 * idx) :: nodeTag)
                  (if idx + 1 == minimum && (0 == 0) then exitTag else (2 * idx + 3) :: nodeTag)
                  (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) cur bx hbx)
                minimum 0 [(cursor, none)] (b - 1) hmand_le
            simp only [List.length_singleton, Nat.one_mul] at hlen_mand hb1
            have hfn : ∀ (p : Cursor × Option Cursor) bx,
                repeatMaxSteps (maxOutputs L body) (maxSteps L body) 0 ≤ bx →
                ∃ res b'',
                  ((pure [p.1] : Search (List Cursor)) bx = .ok (res, b'')) ∧
                  res.length ≤ repeatMaxOutputs (maxOutputs L body) 0 ∧
                  bx - repeatMaxSteps (maxOutputs L body) (maxSteps L body) 0 ≤ b'' := by
              intro p bx _
              exact ⟨[p.1], bx, stateT_pure_val, by simp [repeatMaxOutputs], by simp [repeatMaxSteps]⟩
            have hfm_le : mand.length *
                repeatMaxSteps (maxOutputs L body) (maxSteps L body) 0 ≤ b1 := by
              simp [repeatMaxSteps]
            obtain ⟨choices, b2, hfm, hlen_ch, hb2⟩ :=
              flatMapM_search_within _ (repeatMaxOutputs (maxOutputs L body) 0)
                (repeatMaxSteps (maxOutputs L body) (maxSteps L body) 0)
                hfn mand b1 hfm_le
            have hch_len : choices.length ≤ repeatMaxOutputs (maxOutputs L body) hi := by
              have hm := Nat.mul_le_mul_right (repeatMaxOutputs (maxOutputs L body) 0) hlen_mand
              omega
            have hb2_ge : b - 1 - repeatMaxSteps (maxOutputs L body) (maxSteps L body) hi ≤ b2 := by
              have hm := Nat.mul_le_mul_right (repeatMaxSteps (maxOutputs L body) (maxSteps L body) 0) hlen_mand
              omega
            obtain ⟨res, b', hres, hlen', hb'⟩ := hpost choices b2 hch_len hb2_ge
            refine ⟨res, b', ?_, hlen', hb'⟩
            rw [stateT_bind_ok hsp]
            simp only [hlt, ↓reduceIte, stateT_bind_ok hmand, stateT_bind_ok hfm]
            exact hres
          | succ rem =>
            rw [he] at hsplit_st hsplit_out
            obtain ⟨mand, b1, hmand, hlen_mand, hb1⟩ :=
              repeatMandatory_within
                (fun idx c => evalAt table fold s start mbMode body ((2 * idx) :: path)
                  ((2 * idx) :: nodeTag)
                  (if idx + 1 == minimum && (rem + 1 == 0) then exitTag else (2 * idx + 3) :: nodeTag)
                  (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) c)
                (maxOutputs L body) (maxSteps L body)
                (fun idx cur bx hbx => evalAt_within_budget table fold s start L mbMode hlen body ((2 * idx) :: path)
                  ((2 * idx) :: nodeTag)
                  (if idx + 1 == minimum && (rem + 1 == 0) then exitTag else (2 * idx + 3) :: nodeTag)
                  (duplicated || idx > 0) (dropInner || idx > 0) (if idx > 0 then false else dropExit) cur bx hbx)
                minimum 0 [(cursor, none)] (b - 1) hmand_le
            simp only [List.length_singleton, Nat.one_mul] at hlen_mand hb1
            have hfn : ∀ (p : Cursor × Option Cursor) bx,
                repeatMaxSteps (maxOutputs L body) (maxSteps L body) (rem + 1) ≤ bx →
                ∃ res b'',
                  (if minimum ≥ 1 && !duplicated && body.isCapture then do
                    let first ← evalAt table fold s start mbMode body (1 :: path) (1 :: nodeTag) (1 :: nodeTag)
                      true true false p.1
                    repeatOptional
                      (fun idx c => evalAt table fold s start mbMode body ((2 * idx + 1) :: path)
                        (1 :: nodeTag) (1 :: nodeTag) true true false c)
                      rem 1 (first.map (rollbackOpt p.1 p.2)) (first.map (rollbackOpt p.1 p.2) ++ [p.1])
                  else
                    repeatOptional
                      (fun idx c => evalAt table fold s start mbMode body ((2 * idx + 1) :: path)
                        (1 :: nodeTag) (1 :: nodeTag)
                        (duplicated || minimum > 0 || rem > 0)
                        (dropInner || minimum > 0 || idx > 0)
                        (if minimum > 0 || idx > 0 then false else dropExit) c)
                      (rem + 1) 0 [p.1] [p.1]) bx = .ok (res, b'') ∧
                  res.length ≤ repeatMaxOutputs (maxOutputs L body) (rem + 1) ∧
                  bx - repeatMaxSteps (maxOutputs L body) (maxSteps L body) (rem + 1) ≤ b'' := by
              intro p bx hbx
              by_cases hsp1 : (minimum ≥ 1 && !duplicated && body.isCapture) = true
              · simp only [hsp1, ↓reduceIte]
                simp only [repeatMaxSteps, repeatMaxOutputs] at hbx ⊢
                obtain ⟨first, b_f, hst, hlen_f, hb_f⟩ :=
                  evalAt_within_budget table fold s start L mbMode hlen body (1 :: path) (1 :: nodeTag) (1 :: nodeTag)
                    true true false p.1 bx (by omega)
                let next := first.map (rollbackOpt p.1 p.2)
                have hnext_len : next.length ≤ maxOutputs L body := by simpa [next] using hlen_f
                have hopt_le : next.length * repeatMaxSteps (maxOutputs L body) (maxSteps L body) rem ≤ b_f := by
                  have hm := Nat.mul_le_mul_right (repeatMaxSteps (maxOutputs L body) (maxSteps L body) rem) hnext_len
                  omega
                obtain ⟨res, b'', hopt, hlen_opt, hb''⟩ :=
                  repeatOptional_within
                    (fun idx c => evalAt table fold s start mbMode body ((2 * idx + 1) :: path)
                      (1 :: nodeTag) (1 :: nodeTag) true true false c)
                    (maxOutputs L body) (maxSteps L body)
                    (fun idx cur by_ hby => evalAt_within_budget table fold s start L mbMode hlen body ((2 * idx + 1) :: path)
                      (1 :: nodeTag) (1 :: nodeTag) true true false cur by_ hby)
                    rem 1 next (next ++ [p.1]) b_f hopt_le
                refine ⟨res, b'', ?_, ?_, ?_⟩
                · rw [stateT_bind_ok hst]
                  exact hopt
                · simp only [List.length_append, List.length_singleton] at hlen_opt
                  have hpos := repeatMaxOutputs_pos (maxOutputs L body) rem
                  have hmul_sub : next.length + next.length * (repeatMaxOutputs (maxOutputs L body) rem - 1) =
                      next.length * repeatMaxOutputs (maxOutputs L body) rem := by
                    have h1 : 1 + (repeatMaxOutputs (maxOutputs L body) rem - 1) = repeatMaxOutputs (maxOutputs L body) rem := by omega
                    calc
                      next.length + next.length * (repeatMaxOutputs (maxOutputs L body) rem - 1)
                          = next.length * 1 + next.length * (repeatMaxOutputs (maxOutputs L body) rem - 1) := by rw [Nat.mul_one]
                      _ = next.length * (1 + (repeatMaxOutputs (maxOutputs L body) rem - 1)) := by rw [Nat.mul_add]
                      _ = next.length * repeatMaxOutputs (maxOutputs L body) rem := by rw [h1]
                  have hm := Nat.mul_le_mul_right (repeatMaxOutputs (maxOutputs L body) rem) hnext_len
                  omega
                · have hm := Nat.mul_le_mul_right (repeatMaxSteps (maxOutputs L body) (maxSteps L body) rem) hnext_len
                  omega
              · have hsp1_f : (minimum ≥ 1 && !duplicated && body.isCapture) = false := by
                  cases h : (minimum ≥ 1 && !duplicated && body.isCapture) <;> simp_all
                simp only [hsp1_f, Bool.false_eq_true, ↓reduceIte]
                have hopt_le : ([p.1]).length *
                    repeatMaxSteps (maxOutputs L body) (maxSteps L body) (rem + 1) ≤ bx := by
                  simpa using hbx
                obtain ⟨res, b'', hopt, hlen_opt, hb''⟩ :=
                  repeatOptional_within
                    (fun idx c => evalAt table fold s start mbMode body ((2 * idx + 1) :: path)
                      (1 :: nodeTag) (1 :: nodeTag)
                      (duplicated || minimum > 0 || rem > 0)
                      (dropInner || minimum > 0 || idx > 0)
                      (if minimum > 0 || idx > 0 then false else dropExit) c)
                    (maxOutputs L body) (maxSteps L body)
                    (fun idx cur by_ hby => evalAt_within_budget table fold s start L mbMode hlen body ((2 * idx + 1) :: path)
                      (1 :: nodeTag) (1 :: nodeTag)
                      (duplicated || minimum > 0 || rem > 0)
                      (dropInner || minimum > 0 || idx > 0)
                      (if minimum > 0 || idx > 0 then false else dropExit) cur by_ hby)
                    (rem + 1) 0 [p.1] [p.1] bx hopt_le
                have hpos := repeatMaxOutputs_pos (maxOutputs L body) (rem + 1)
                simp only [List.length_singleton, Nat.one_mul] at hlen_opt hb''
                exact ⟨res, b'', hopt, by omega, hb''⟩
            have hfm_le : mand.length *
                repeatMaxSteps (maxOutputs L body) (maxSteps L body) (rem + 1) ≤ b1 := by
              have hm := Nat.mul_le_mul_right (repeatMaxSteps (maxOutputs L body) (maxSteps L body) (rem + 1)) hlen_mand
              omega
            obtain ⟨choices, b2, hfm, hlen_ch, hb2⟩ :=
              flatMapM_search_within _ (repeatMaxOutputs (maxOutputs L body) (rem + 1))
                (repeatMaxSteps (maxOutputs L body) (maxSteps L body) (rem + 1))
                hfn mand b1 hfm_le
            have hch_len : choices.length ≤ repeatMaxOutputs (maxOutputs L body) hi := by
              have hm := Nat.mul_le_mul_right (repeatMaxOutputs (maxOutputs L body) (rem + 1)) hlen_mand
              omega
            have hb2_ge : b - 1 - repeatMaxSteps (maxOutputs L body) (maxSteps L body) hi ≤ b2 := by
              have hm := Nat.mul_le_mul_right (repeatMaxSteps (maxOutputs L body) (maxSteps L body) (rem + 1)) hlen_mand
              omega
            obtain ⟨res, b', hres, hlen', hb'⟩ := hpost choices b2 hch_len hb2_ge
            refine ⟨res, b', ?_, hlen', hb'⟩
            rw [stateT_bind_ok hsp]
            simp only [hlt, ↓reduceIte, stateT_bind_ok hmand, stateT_bind_ok hfm]
            exact hres
termination_by expr _ _ _ _ _ _ _ _ _ => sizeOf expr

theorem length_filter_partition {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter (fun x => !p x)).length + (xs.filter p).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_partition p xs
    cases hp : p x <;> simp [List.filter, hp] <;> omega

theorem evalWith_within_budget (table : CharacterTable) (fold : Bool) (s : Subject) (L : Nat) (mbMode : MbMode)
    (hlen : s.bytes.length ≤ L) (expr : Expr) (cursor : Cursor) (b : Nat) (hb : maxSteps L expr ≤ b) :
    ∃ res b', evalWith table fold s mbMode expr cursor b = .ok (res, b') ∧
      res.length ≤ maxOutputs L expr ∧ b - maxSteps L expr ≤ b' := by
  obtain ⟨choices, b', he, hlen_ch, hb'⟩ :=
    evalAt_within_budget table fold s cursor.position L mbMode hlen expr [] [] [] false false false cursor b hb
  let valid := choices.filter fun c => !c.visited.contains [] && !c.visited.contains [4]
  refine ⟨valid.filter (fun c => !c.visited.contains [0]) ++ valid.filter (fun c => c.visited.contains [0]), b', ?_, ?_, hb'⟩
  · unfold evalWith
    rw [stateT_bind_ok he, stateT_pure_val]
  · rw [List.length_append, length_filter_partition (fun c : Cursor => c.visited.contains [0]) valid]
    exact Nat.le_trans (List.length_filter_le _ _) hlen_ch

theorem eval_within_budget (table : CharacterTable) (fold : Bool) (s : Subject) (L : Nat)
    (hlen : s.bytes.length ≤ L) (expr : Expr) (cursor : Cursor) (b : Nat) (hb : maxSteps L expr ≤ b) :
    ∃ res b', eval table fold s expr cursor b = .ok (res, b') ∧
      res.length ≤ maxOutputs L expr ∧ b - maxSteps L expr ≤ b' :=
  evalWith_within_budget table fold s L .strict hlen expr cursor b hb

theorem firstMatch_total (candidates : Nat → Except Reason (List Cursor))
    (hc : ∀ pos, ∃ cs, candidates pos = .ok cs) :
    ∀ fuel position, ∃ hit, firstMatch candidates fuel position = .ok hit
  | 0, _ => ⟨none, rfl⟩
  | fuel + 1, position => by
    unfold firstMatch
    obtain ⟨cs, hcs⟩ := hc position
    simp only [hcs, Bind.bind, Except.bind]
    cases longest cs with
    | some cur => exact ⟨some ⟨position, cur⟩, rfl⟩
    | none => exact firstMatch_total candidates hc fuel (position + 1)

theorem search_within_budget (table : CharacterTable) (fold : Bool) (expr : Expr)
    (input : Bytes) (L : Nat) (hlen : input.length ≤ L) (hbud : maxSteps L expr ≤ matchBudget) :
    ∃ hit, search table fold expr input = .ok hit := by
  unfold search
  apply firstMatch_total
  intro pos
  unfold languageOn
  split
  · exact ⟨[], rfl⟩
  · have hsub_len : (subject input (fold || expr.needsMultibyte)).bytes.length ≤ L := by
      simpa [subject] using hlen
    obtain ⟨res, rem, he, _, _⟩ :=
      eval_within_budget table fold (subject input (fold || expr.needsMultibyte)) L hsub_len
        expr ⟨pos, [], []⟩ matchBudget hbud
    exact ⟨res, by simp [StateT.run', Functor.map, Except.map, he]⟩

theorem captureSearch_within_budget (table : CharacterTable) (fold : Bool) (expr : Expr)
    (input : Bytes) (L : Nat) (hlen : input.length ≤ L)
    (h1 : maxSteps L expr ≤ matchBudget) :
    ∃ hit, captureSearch table fold expr input = .ok hit := by
  unfold captureSearch
  obtain ⟨a, ha⟩ := search_within_budget table fold expr input L hlen h1
  simp only [ha, Bind.bind, Except.bind]
  cases a with
  | none => exact ⟨none, rfl⟩
  | some x =>
    dsimp only
    split
    · exact ⟨none, rfl⟩
    · split
      · exact ⟨some x, rfl⟩
      · have hsub_len : (subject input (fold || expr.needsMultibyte)).bytes.length ≤ L := by
          simpa [subject] using hlen
        obtain ⟨rec, recRem, hrec, _, _⟩ :=
          evalWith_within_budget table fold (subject input (fold || expr.needsMultibyte)) L .record hsub_len
            expr ⟨x.start, [], []⟩ matchBudget h1
        have hrec' : (evalWith table fold (subject input (fold || expr.needsMultibyte)) .record expr ⟨x.start, [], []⟩).run' matchBudget = .ok rec := by
          simp [StateT.run', Functor.map, Except.map, hrec]
        simp only [hrec']
        split
        · exact ⟨some x, rfl⟩
        · obtain ⟨sift, siftRem, hsift, _, _⟩ :=
            evalWith_within_budget table fold (subject input (fold || expr.needsMultibyte)) L
              (.sift (mbAllowed rec x.cursor.position).eraseDups) hsub_len
              expr ⟨x.start, [], []⟩ matchBudget h1
          have hsift' : (evalWith table fold (subject input (fold || expr.needsMultibyte))
              (.sift (mbAllowed rec x.cursor.position).eraseDups) expr ⟨x.start, [], []⟩).run' matchBudget = .ok sift := by
            simp [StateT.run', Functor.map, Except.map, hsift]
          simp only [hsift']
          cases (sift.filter fun c => c.position == x.cursor.position).head? with
          | none => exact ⟨some x, rfl⟩
          | some best => exact ⟨_, rfl⟩

def parseBracketSkeleton : Nat → Bool → List Symbol → Option (List Symbol)
  | 0, _, _ => none
  | fuel + 1, first, input =>
    if !first && input.head? == some (.byte 45) && input.tail.head? != some (.byte 93) then none
    else match input with
    | .byte 93 :: tail => if first then
        match tail with
        | .byte 45 :: (bound@(_ :: _)) =>
          if bound.head? == some (.byte 93) then parseBracketSkeleton fuel false tail
          else do
            let (.byte _, rest) ← rangeSymbol bound | none
            parseBracketSkeleton fuel false rest
        | _ => parseBracketSkeleton fuel false tail
      else some tail
    | .byte 91 :: .byte 58 :: rest => do
      let (name, tail) ← Tmuxspec.Find.takeBracketWord 58 rest
      let cls := Tmuxspec.Find.symbolsText name
      if cls == "combining" || !Tmuxspec.Find.characterClasses.contains cls then none
      else parseBracketSkeleton fuel false tail
    | _ => do
      let (symbol, rest) ← bracketSymbol input
      match rest with
      | .byte 45 :: (bound@(_ :: _)) =>
        if bound.head? == some (.byte 93) then parseBracketSkeleton fuel false rest
        else do
          let _ ← rangeSymbol input
          let .byte _ := symbol | none
          let (.byte _, tail) ← rangeSymbol bound | none
          parseBracketSkeleton fuel false tail
      | _ => parseBracketSkeleton fuel false rest

def parseSkeleton : Nat → Bool → Nat → List Nat → List Nat → Option Expr → List Nat → List Expr → List Symbol →
    Option (Expr × Nat × List Nat × List Symbol)
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, grouped, fresh, inherited, branchClosed, prior, closed, reversed, input =>
    match input with
    | [] => if grouped then none
        else some (joinBranch prior (sequence reversed.reverse), fresh, branchClosed ++ closed, [])
    | .byte 124 :: tail =>
      parseSkeleton fuel grouped fresh inherited (branchClosed ++ closed)
        (some (joinBranch prior (sequence reversed.reverse))) inherited [] tail
    | .byte 41 :: tail =>
      if grouped then some (joinBranch prior (sequence reversed.reverse), fresh, branchClosed ++ closed, tail)
      else do
        let (body, after) ← quantifiers (tail.length + 1) (.literal (.byte 41)) tail
        parseSkeleton fuel grouped fresh inherited branchClosed prior closed (body :: reversed) after
    | c :: rest => do
      let (a, fresh, closed, rest) ← match c with
        | .byte 40 => do
          let (body, after, inner, tail) ← parseSkeleton fuel true (fresh + 1) closed [] none closed [] rest
          some (.capture fresh body, after, fresh :: inner, tail)
        | .byte 91 => do
          let neg := rest.head? == some (.byte 94)
          let tail ← parseBracketSkeleton (rest.length + 1) true (if neg then rest.tail else rest)
          some (.bracket neg [], fresh, closed, tail)
        | .byte 92 => do
          let escaped ← rest.head?
          let a ← escape closed escaped
          some (a, fresh, closed, rest.tail)
        | .byte 46 => some (.dot, fresh, closed, rest)
        | .byte 94 => some (.assertion .first, fresh, closed, rest)
        | .byte 36 => some (.assertion .last, fresh, closed, rest)
        | .byte 42 | .byte 43 | .byte 63 | .byte 123 => none
        | _ => some (.literal c, fresh, closed, rest)
      let (a, rest) ← quantifiers (rest.length + 1) a rest
      parseSkeleton fuel grouped fresh inherited branchClosed prior closed (a :: reversed) rest

def compileSkeleton (pattern : Bytes) : Option Expr :=
  (parseSkeleton (pattern.length + 1) false 1 [] [] none [] [] (tokens pattern)).map (·.1)

inductive SameSkeleton : Expr → Expr → Prop where
  | never : SameSkeleton .never .never
  | empty : SameSkeleton .empty .empty
  | literal (sym : Symbol) : SameSkeleton (.literal sym) (.literal sym)
  | dot : SameSkeleton .dot .dot
  | bracket (neg : Bool) (a1 a2 : List BracketAtom) : SameSkeleton (.bracket neg a1) (.bracket neg a2)
  | space (neg : Bool) : SameSkeleton (.space neg) (.space neg)
  | word (neg : Bool) : SameSkeleton (.word neg) (.word neg)
  | assertion (test : Assertion) : SameSkeleton (.assertion test) (.assertion test)
  | reference (id : Nat) : SameSkeleton (.reference id) (.reference id)
  | capture (id : Nat) {b1 b2 : Expr} : SameSkeleton b1 b2 → SameSkeleton (.capture id b1) (.capture id b2)
  | sequence {a1 a2 b1 b2 : Expr} : SameSkeleton a1 a2 → SameSkeleton b1 b2 →
      SameSkeleton (.sequence a1 b1) (.sequence a2 b2)
  | alternate {a1 a2 b1 b2 : Expr} : SameSkeleton a1 a2 → SameSkeleton b1 b2 →
      SameSkeleton (.alternate a1 b1) (.alternate a2 b2)
  | rep {b1 b2 : Expr} (lo : Nat) (hi : Option Nat) (iv : Bool) :
      SameSkeleton b1 b2 → SameSkeleton (.repeat b1 lo hi iv) (.repeat b2 lo hi iv)

inductive SameSkeletonList : List Expr → List Expr → Prop where
  | nil : SameSkeletonList [] []
  | cons {x y : Expr} {xs ys : List Expr} : SameSkeleton x y → SameSkeletonList xs ys →
      SameSkeletonList (x :: xs) (y :: ys)

theorem sameSkeletonList_append {a1 a2 b1 b2 : List Expr}
    (ha : SameSkeletonList a1 a2) (hb : SameSkeletonList b1 b2) :
    SameSkeletonList (a1 ++ b1) (a2 ++ b2) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

theorem sameSkeletonList_reverse {xs ys : List Expr} (h : SameSkeletonList xs ys) :
    SameSkeletonList xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    simpa only [List.reverse_cons] using sameSkeletonList_append ih (.cons h .nil)

theorem sameSkeleton_refl : ∀ e, SameSkeleton e e
  | .never => .never
  | .empty => .empty
  | .literal s => .literal s
  | .dot => .dot
  | .bracket n a => .bracket n a a
  | .space n => .space n
  | .word n => .word n
  | .assertion t => .assertion t
  | .reference i => .reference i
  | .capture i b => .capture i (sameSkeleton_refl b)
  | .sequence a b => .sequence (sameSkeleton_refl a) (sameSkeleton_refl b)
  | .alternate a b => .alternate (sameSkeleton_refl a) (sameSkeleton_refl b)
  | .repeat b lo hi iv => .rep lo hi iv (sameSkeleton_refl b)

theorem option_map_cons_some {a : BracketAtom} {x : Option (List BracketAtom × List Symbol)}
    {atoms : List BracketAtom} {tail : List Symbol}
    (h : x.map (fun p => (a :: p.1, p.2)) = some (atoms, tail)) :
    ∃ atoms', x = some (atoms', tail) := by
  cases x with
  | none => simp at h
  | some p =>
    cases p with
    | mk p1 p2 =>
      simp at h
      exact ⟨p1, by rw [h.2]⟩

theorem parseBracket_rest_skeleton (table : CharacterTable) (fold : Bool) (fuel : Nat)
    (input : List Symbol) (atoms : List BracketAtom) (tail : List Symbol)
    (ih : ∀ input' atoms' tail', parseBracket table fold fuel false input' = some (atoms', tail') →
      parseBracketSkeleton fuel false input' = some tail')
    (h : (do
      let (symbol, rest) ← bracketSymbol input
      let lo := point table fold symbol.value
      let single := match symbol with
        | .byte n => if n ≥ 128 then BracketAtom.undecodable else .literal lo
        | .multibyte .. => .literal lo
      match rest with
      | .byte 45 :: (bound@(_ :: _)) =>
        if bound.head? == some (.byte 93) then
          (parseBracket table fold fuel false rest).map (fun p => (single :: p.1, p.2))
        else do
          let _ ← rangeSymbol input
          let .byte _ := symbol | none
          let (.byte hi, tl) ← rangeSymbol bound | none
          let hi := point table fold hi
          if lo > hi then none else (parseBracket table fold fuel false tl).map (fun p => (.range lo hi :: p.1, p.2))
      | _ => (parseBracket table fold fuel false rest).map (fun p => (single :: p.1, p.2))) = some (atoms, tail)) :
    (do
      let (symbol, rest) ← bracketSymbol input
      match rest with
      | .byte 45 :: (bound@(_ :: _)) =>
        if bound.head? == some (.byte 93) then parseBracketSkeleton fuel false rest
        else do
          let _ ← rangeSymbol input
          let .byte _ := symbol | none
          let (.byte _, tl) ← rangeSymbol bound | none
          parseBracketSkeleton fuel false tl
      | _ => parseBracketSkeleton fuel false rest) = some tail := by
  cases hbs : bracketSymbol input with
  | none => simp [hbs, Bind.bind, Option.bind] at h
  | some pair =>
    obtain ⟨sym, rest⟩ := pair
    simp only [hbs, Bind.bind, Option.bind] at h ⊢
    cases rest with
    | nil =>
      obtain ⟨_, hp⟩ := option_map_cons_some h
      exact ih [] _ tail hp
    | cons r1 rs =>
      cases r1 with
      | multibyte _ _ =>
        obtain ⟨_, hp⟩ := option_map_cons_some h
        exact ih _ _ tail hp
      | byte rb =>
        by_cases h45 : rb = 45
        · subst h45
          cases rs with
          | nil =>
            obtain ⟨_, hp⟩ := option_map_cons_some h
            exact ih _ _ tail hp
          | cons b1 bs =>
            by_cases h93 : ((b1 :: bs).head? == some (.byte 93)) = true
            · simp only [h93, ↓reduceIte] at h ⊢
              obtain ⟨_, hp⟩ := option_map_cons_some h
              exact ih _ _ tail hp
            · have h93f : ((b1 :: bs).head? == some (.byte 93)) = false := by
                cases hc : ((b1 :: bs).head? == some (.byte 93)) <;> simp_all
              simp only [h93f, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hri : rangeSymbol input with
              | none => simp [hri] at h
              | some _ =>
                simp only [hri] at h ⊢
                cases sym with
                | multibyte _ _ => simp at h
                | byte _ =>
                  cases hrb : rangeSymbol (b1 :: bs) with
                  | none => simp [hrb] at h
                  | some pair2 =>
                    obtain ⟨sym2, tl⟩ := pair2
                    simp only [hrb] at h ⊢
                    cases sym2 with
                    | multibyte _ _ => simp at h
                    | byte _ =>
                      dsimp only at h
                      split at h
                      · simp at h
                      · obtain ⟨_, hp⟩ := option_map_cons_some h
                        exact ih _ _ tail hp
        · simp [h45] at h ⊢
          obtain ⟨_, hp, _⟩ := h
          exact ih _ _ tail hp

theorem parseBracket_skeleton (table : CharacterTable) (fold : Bool) :
    ∀ fuel first input atoms tail,
      parseBracket table fold fuel first input = some (atoms, tail) →
      parseBracketSkeleton fuel first input = some tail
  | 0, _, _, _, _, h => by simp [parseBracket] at h
  | fuel + 1, first, input, atoms, tail, h => by
    unfold parseBracket at h
    unfold parseBracketSkeleton
    by_cases hdash : (!first && input.head? == some (.byte 45) && input.tail.head? != some (.byte 93)) = true
    · simp only [hdash, ↓reduceIte] at h
      cases h
    · have hdash_f : (!first && input.head? == some (.byte 45) && input.tail.head? != some (.byte 93)) = false := by
        cases hc : (!first && input.head? == some (.byte 45) && input.tail.head? != some (.byte 93)) <;> simp_all
      simp only [hdash_f, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have ih := fun i a t => parseBracket_skeleton table fold fuel false i a t
      cases input with
      | nil => exact parseBracket_rest_skeleton table fold fuel [] atoms tail ih h
      | cons s1 rest =>
        cases s1 with
        | multibyte n raw => exact parseBracket_rest_skeleton table fold fuel (.multibyte n raw :: rest) atoms tail ih h
        | byte b1 =>
          by_cases hb93 : b1 = 93
          · subst hb93
            cases first with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              simp at h
              exact congrArg some h.2
            | true =>
              simp only [↓reduceIte] at h ⊢
              cases rest with
              | nil =>
                obtain ⟨_, hp⟩ := option_map_cons_some h
                exact ih [] _ tail hp
              | cons r1 rs =>
                cases r1 with
                | multibyte _ _ =>
                  obtain ⟨_, hp⟩ := option_map_cons_some h
                  exact ih _ _ tail hp
                | byte rb =>
                  by_cases h45 : rb = 45
                  · subst h45
                    cases rs with
                    | nil =>
                      obtain ⟨_, hp⟩ := option_map_cons_some h
                      exact ih _ _ tail hp
                    | cons c1 cs =>
                      by_cases h93 : ((c1 :: cs).head? == some (.byte 93)) = true
                      · simp only [h93, ↓reduceIte] at h ⊢
                        obtain ⟨_, hp⟩ := option_map_cons_some h
                        exact ih _ _ tail hp
                      · have h93f : ((c1 :: cs).head? == some (.byte 93)) = false := by
                          cases hc : ((c1 :: cs).head? == some (.byte 93)) <;> simp_all
                        simp only [h93f, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        cases hrb : rangeSymbol (c1 :: cs) with
                        | none => simp [hrb, Bind.bind, Option.bind] at h
                        | some pair2 =>
                          obtain ⟨sym2, tl⟩ := pair2
                          simp only [hrb, Bind.bind, Option.bind] at h ⊢
                          cases sym2 with
                          | multibyte _ _ => simp at h
                          | byte _ =>
                            dsimp only at h
                            split at h
                            · simp at h
                            · obtain ⟨_, hp⟩ := option_map_cons_some h
                              exact ih _ _ tail hp
                  · have hStep : (parseBracket table fold fuel false (.byte rb :: rs)).map
                        (fun p => (BracketAtom.literal 93 :: p.1, p.2)) = some (atoms, tail) := by
                      split at h
                      · rename_i hEq; exact (h45 (Symbol.byte.inj (List.cons.inj hEq).1)).elim
                      · exact h
                    obtain ⟨_, hp⟩ := option_map_cons_some hStep
                    split
                    · rename_i hEq; exact (h45 (Symbol.byte.inj (List.cons.inj hEq).1)).elim
                    · exact ih _ _ tail hp
          · by_cases hb91 : b1 = 91
            · subst hb91
              cases rest with
              | nil => exact parseBracket_rest_skeleton table fold fuel [.byte 91] atoms tail ih h
              | cons s2 rest2 =>
                cases s2 with
                | multibyte n raw =>
                  exact parseBracket_rest_skeleton table fold fuel (.byte 91 :: .multibyte n raw :: rest2) atoms tail ih h
                | byte b2 =>
                  by_cases hb58 : b2 = 58
                  · subst hb58
                    cases htw : Tmuxspec.Find.takeBracketWord 58 rest2 with
                    | none => simp [htw, Bind.bind, Option.bind] at h
                    | some pair =>
                      obtain ⟨name, tl⟩ := pair
                      simp only [htw, Bind.bind, Option.bind] at h ⊢
                      split at h
                      · simp at h
                      · rename_i hcond
                        simp only [hcond]
                        obtain ⟨_, hp⟩ := option_map_cons_some h
                        exact ih _ _ tail hp
                  · have hstep : _ = some (atoms, tail) := h
                    split at hstep
                    · rename_i hEq; exact absurd (Symbol.byte.inj (List.cons.inj hEq).1) (by decide)
                    · rename_i hEq; exact (hb58 (Symbol.byte.inj (List.cons.inj (List.cons.inj hEq).2).1)).elim
                    · split
                      · rename_i hEq; exact absurd (Symbol.byte.inj (List.cons.inj hEq).1) (by decide)
                      · rename_i hEq; exact (hb58 (Symbol.byte.inj (List.cons.inj (List.cons.inj hEq).2).1)).elim
                      · exact parseBracket_rest_skeleton table fold fuel _ atoms tail ih hstep
            · have hstep : _ = some (atoms, tail) := h
              split at hstep
              · rename_i hEq; exact (hb93 (Symbol.byte.inj (List.cons.inj hEq).1)).elim
              · rename_i hEq; exact (hb91 (Symbol.byte.inj (List.cons.inj hEq).1)).elim
              · split
                · rename_i hEq; exact (hb93 (Symbol.byte.inj (List.cons.inj hEq).1)).elim
                · rename_i hEq; exact (hb91 (Symbol.byte.inj (List.cons.inj hEq).1)).elim
                · exact parseBracket_rest_skeleton table fold fuel _ atoms tail ih hstep

theorem sameSkeleton_quantifiable {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    e1.quantifiable = e2.quantifiable := by
  cases h <;> rfl

theorem sameSkeleton_quantifiers :
    ∀ fuel e1 e2 input e1' rest,
      SameSkeleton e1 e2 →
      quantifiers fuel e1 input = some (e1', rest) →
      ∃ e2', quantifiers fuel e2 input = some (e2', rest) ∧ SameSkeleton e1' e2'
  | 0, _, _, _, _, _, _, h => by simp [quantifiers] at h
  | fuel + 1, e1, e2, input, e1', rest, hs, h => by
    unfold quantifiers at h ⊢
    cases input with
    | nil => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨e2, rfl, hs⟩
    | cons sym tl =>
      have hq := sameSkeleton_quantifiable hs
      cases sym with
      | multibyte _ _ => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨e2, rfl, hs⟩
      | byte b =>
        by_cases h42 : b = 42
        · subst h42
          simp only [hq] at h ⊢
          by_cases hq' : e2.quantifiable = true
          · simp only [hq', ↓reduceIte] at h ⊢
            exact sameSkeleton_quantifiers fuel _ _ tl e1' rest (.rep 0 none false hs) h
          · simp only [hq'] at h; cases h
        · by_cases h43 : b = 43
          · subst h43
            simp only [hq] at h ⊢
            by_cases hq' : e2.quantifiable = true
            · simp only [hq', ↓reduceIte] at h ⊢
              exact sameSkeleton_quantifiers fuel _ _ tl e1' rest (.rep 1 none false hs) h
            · simp only [hq'] at h; cases h
          · by_cases h63 : b = 63
            · subst h63
              simp only [hq] at h ⊢
              by_cases hq' : e2.quantifiable = true
              · simp only [hq', ↓reduceIte] at h ⊢
                exact sameSkeleton_quantifiers fuel _ _ tl e1' rest (.rep 0 (some 1) false hs) h
              · simp only [hq'] at h; cases h
            · by_cases h123 : b = 123
              · subst h123
                cases hiv : intervalBounds tl with
                | none => simp [hiv, Bind.bind, Option.bind] at h
                | some triple =>
                  obtain ⟨a, mb, rem⟩ := triple
                  simp only [hiv, hq, Bind.bind, Option.bind] at h ⊢
                  by_cases hq' : e2.quantifiable = true
                  · simp only [hq', ↓reduceIte] at h ⊢
                    by_cases h0 : (mb == some 0) = true
                    · simp only [h0, ↓reduceIte] at h ⊢
                      exact sameSkeleton_quantifiers fuel .empty .empty rem e1' rest .empty h
                    · have h0f : (mb == some 0) = false := by cases hc : (mb == some 0) <;> simp_all
                      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      exact sameSkeleton_quantifiers fuel _ _ rem e1' rest (.rep a mb true hs) h
                  · simp only [hq'] at h; cases h
              · simp [h42, h43, h63, h123] at h ⊢
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨e2, ⟨rfl, rfl⟩, hs⟩

theorem sameSkeleton_sequence {xs ys : List Expr} (h : SameSkeletonList xs ys) :
    SameSkeleton (sequence xs) (sequence ys) := by
  induction h with
  | nil => exact .empty
  | @cons x y xs ys hxy hrest ih =>
    cases hrest with
    | nil => exact hxy
    | cons _ _ => exact .sequence hxy ih

theorem sameSkeleton_alternate {a1 a2 b1 b2 : Expr}
    (ha : SameSkeleton a1 a2) (hb : SameSkeleton b1 b2) :
    SameSkeleton (alternate a1 b1) (alternate a2 b2) := by
  cases ha with
  | empty => exact .alternate hb .empty
  | never => exact .alternate .never hb
  | literal s => exact .alternate (.literal s) hb
  | dot => exact .alternate .dot hb
  | bracket n x y => exact .alternate (.bracket n x y) hb
  | space n => exact .alternate (.space n) hb
  | word n => exact .alternate (.word n) hb
  | assertion t => exact .alternate (.assertion t) hb
  | reference i => exact .alternate (.reference i) hb
  | capture i h => exact .alternate (.capture i h) hb
  | sequence h1 h2 => exact .alternate (.sequence h1 h2) hb
  | alternate h1 h2 => exact .alternate (.alternate h1 h2) hb
  | rep lo hi iv h => exact .alternate (.rep lo hi iv h) hb

inductive SameSkeletonOption : Option Expr → Option Expr → Prop where
  | none : SameSkeletonOption none none
  | some {e1 e2 : Expr} : SameSkeleton e1 e2 → SameSkeletonOption (some e1) (some e2)

theorem sameSkeleton_joinBranch {o1 o2 : Option Expr} {e1 e2 : Expr}
    (ho : SameSkeletonOption o1 o2) (he : SameSkeleton e1 e2) :
    SameSkeleton (joinBranch o1 e1) (joinBranch o2 e2) := by
  cases ho with
  | none => exact he
  | some hl => exact sameSkeleton_alternate hl he

theorem parse_skeleton (table : CharacterTable) (fold : Bool) :
    ∀ fuel grouped fresh inherited branchClosed prior1 prior2 closed rev1 rev2 input e1 f' c' tail,
      SameSkeletonOption prior1 prior2 →
      SameSkeletonList rev1 rev2 →
      parse table fold fuel grouped fresh inherited branchClosed prior1 closed rev1 input = some (e1, f', c', tail) →
      ∃ e2, parseSkeleton fuel grouped fresh inherited branchClosed prior2 closed rev2 input = some (e2, f', c', tail) ∧
        SameSkeleton e1 e2
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [parse] at h
  | fuel + 1, grouped, fresh, inherited, branchClosed, prior1, prior2, closed, rev1, rev2, input, e1, f', c', tail, hprior, hrev, h => by
    unfold parse at h
    unfold parseSkeleton
    cases input with
    | nil =>
      cases grouped with
      | true => simp at h
      | false =>
        simp at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨joinBranch prior2 (sequence rev2.reverse), rfl,
          sameSkeleton_joinBranch hprior (sameSkeleton_sequence (sameSkeletonList_reverse hrev))⟩
    | cons sym rest =>
      cases sym with
      | byte b =>
        by_cases hspecial : (b == 124 || b == 41 || b == 40 || b == 91 || b == 92 || b == 46 ||
            b == 94 || b == 36 || b == 42 || b == 43 || b == 63 || b == 123) = false
        · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hspecial
          simp [hspecial] at h ⊢
          cases hq : quantifiers (rest.length + 1) (.literal (.byte b)) rest with
          | none => simp [hq] at h
          | some pair =>
            obtain ⟨a1, rem⟩ := pair
            simp only [hq] at h ⊢
            exact parse_skeleton table fold fuel grouped fresh inherited branchClosed prior1 prior2 closed
              (a1 :: rev1) (a1 :: rev2) rem e1 f' c' tail hprior (.cons (sameSkeleton_refl a1) hrev) h
        · have hsp : (b == 124 || b == 41 || b == 40 || b == 91 || b == 92 || b == 46 ||
              b == 94 || b == 36 || b == 42 || b == 43 || b == 63 || b == 123) = true := by
            cases hc : (b == 124 || b == 41 || b == 40 || b == 91 || b == 92 || b == 46 ||
              b == 94 || b == 36 || b == 42 || b == 43 || b == 63 || b == 123) <;> simp_all
          simp only [Bool.or_eq_true, beq_iff_eq] at hsp
          rcases hsp with (((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
          · exact parse_skeleton table fold fuel grouped fresh inherited (branchClosed ++ closed)
              (some (joinBranch prior1 (sequence rev1.reverse)))
              (some (joinBranch prior2 (sequence rev2.reverse)))
              inherited [] [] rest e1 f' c' tail
              (.some (sameSkeleton_joinBranch hprior (sameSkeleton_sequence (sameSkeletonList_reverse hrev))))
              .nil h
          · cases grouped with
            | true =>
              simp at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              exact ⟨joinBranch prior2 (sequence rev2.reverse), rfl,
                sameSkeleton_joinBranch hprior (sameSkeleton_sequence (sameSkeletonList_reverse hrev))⟩
            | false =>
              dsimp only at h
              cases hq : quantifiers (rest.length + 1) (.literal (.byte 41)) rest with
              | none => simp [hq, Bind.bind, Option.bind] at h
              | some pair =>
                obtain ⟨body1, after⟩ := pair
                simp only [hq, Bind.bind, Option.bind] at h ⊢
                exact parse_skeleton table fold fuel false fresh inherited branchClosed prior1 prior2 closed
                  (body1 :: rev1) (body1 :: rev2) after e1 f' c' tail hprior (.cons (sameSkeleton_refl body1) hrev) h
          · cases hin : parse table fold fuel true (fresh + 1) closed [] none closed [] rest with
            | none => simp [hin, Bind.bind, Option.bind] at h
            | some q =>
              obtain ⟨body1, after, inner, tl⟩ := q
              obtain ⟨body2, hsk, hsb⟩ :=
                parse_skeleton table fold fuel true (fresh + 1) closed [] none none closed [] [] rest body1 after inner tl
                  .none .nil hin
              simp only [hin, Bind.bind, Option.bind] at h
              simp only [hsk, Bind.bind, Option.bind]
              cases hq : quantifiers (tl.length + 1) (.capture fresh body1) tl with
              | none => simp [hq] at h
              | some pair =>
                obtain ⟨a1, rem⟩ := pair
                obtain ⟨a2, hq2, hsa⟩ :=
                  sameSkeleton_quantifiers (tl.length + 1) (.capture fresh body1) (.capture fresh body2) tl a1 rem
                    (.capture fresh hsb) hq
                simp only [hq] at h
                simp only [hq2]
                exact parse_skeleton table fold fuel grouped after inherited branchClosed prior1 prior2 (fresh :: inner)
                  (a1 :: rev1) (a2 :: rev2) rem e1 f' c' tail hprior (.cons hsa hrev) h
          · cases hbr : parseBracket table fold (rest.length + 1) true
                (if rest.head? == some (.byte 94) then rest.tail else rest) with
            | none =>
              simp only [hbr, Bind.bind, Option.bind] at h
              cases h
            | some pair =>
              obtain ⟨atoms, tl⟩ := pair
              have hsk := parseBracket_skeleton table fold (rest.length + 1) true _ atoms tl hbr
              simp only [hbr, Bind.bind, Option.bind] at h
              simp only [hsk, Bind.bind, Option.bind]
              cases hq : quantifiers (tl.length + 1) (.bracket (rest.head? == some (.byte 94)) atoms) tl with
              | none =>
                simp only [hq] at h
                cases h
              | some pair2 =>
                obtain ⟨a1, rem⟩ := pair2
                obtain ⟨a2, hq2, hsa⟩ :=
                  sameSkeleton_quantifiers (tl.length + 1)
                    (.bracket (rest.head? == some (.byte 94)) atoms)
                    (.bracket (rest.head? == some (.byte 94)) []) tl a1 rem (.bracket _ atoms []) hq
                simp only [hq] at h
                simp only [hq2]
                exact parse_skeleton table fold fuel grouped fresh inherited branchClosed prior1 prior2 closed
                  (a1 :: rev1) (a2 :: rev2) rem e1 f' c' tail hprior (.cons hsa hrev) h
          · cases hhd : rest.head? with
            | none =>
              simp only [hhd, Bind.bind, Option.bind] at h
              cases h
            | some esc =>
              cases hesc : escape closed esc with
              | none =>
                simp only [hhd, hesc, Bind.bind, Option.bind] at h
                cases h
              | some a0 =>
                simp only [hhd, hesc, Bind.bind, Option.bind] at h ⊢
                cases hq : quantifiers (rest.tail.length + 1) a0 rest.tail with
                | none =>
                  simp only [hq] at h
                  cases h
                | some pair =>
                  obtain ⟨a1, rem⟩ := pair
                  simp only [hq] at h ⊢
                  exact parse_skeleton table fold fuel grouped fresh inherited branchClosed prior1 prior2 closed
                    (a1 :: rev1) (a1 :: rev2) rem e1 f' c' tail hprior (.cons (sameSkeleton_refl a1) hrev) h
          · simp only [Bind.bind, Option.bind] at h ⊢
            cases hq : quantifiers (rest.length + 1) .dot rest with
            | none =>
              simp only [hq] at h
              cases h
            | some pair =>
              obtain ⟨a1, rem⟩ := pair
              simp only [hq] at h ⊢
              exact parse_skeleton table fold fuel grouped fresh inherited branchClosed prior1 prior2 closed
                (a1 :: rev1) (a1 :: rev2) rem e1 f' c' tail hprior (.cons (sameSkeleton_refl a1) hrev) h
          · simp only [Bind.bind, Option.bind] at h ⊢
            cases hq : quantifiers (rest.length + 1) (.assertion .first) rest with
            | none =>
              simp only [hq] at h
              cases h
            | some pair =>
              obtain ⟨a1, rem⟩ := pair
              simp only [hq] at h ⊢
              exact parse_skeleton table fold fuel grouped fresh inherited branchClosed prior1 prior2 closed
                (a1 :: rev1) (a1 :: rev2) rem e1 f' c' tail hprior (.cons (sameSkeleton_refl a1) hrev) h
          · simp only [Bind.bind, Option.bind] at h ⊢
            cases hq : quantifiers (rest.length + 1) (.assertion .last) rest with
            | none =>
              simp only [hq] at h
              cases h
            | some pair =>
              obtain ⟨a1, rem⟩ := pair
              simp only [hq] at h ⊢
              exact parse_skeleton table fold fuel grouped fresh inherited branchClosed prior1 prior2 closed
                (a1 :: rev1) (a1 :: rev2) rem e1 f' c' tail hprior (.cons (sameSkeleton_refl a1) hrev) h
          · simp only [Bind.bind, Option.bind] at h; cases h
          · simp only [Bind.bind, Option.bind] at h; cases h
          · simp only [Bind.bind, Option.bind] at h; cases h
          · simp only [Bind.bind, Option.bind] at h; cases h
      | multibyte n raw =>
        simp only [Bind.bind, Option.bind] at h ⊢
        cases hq : quantifiers (rest.length + 1) (.literal (.multibyte n raw)) rest with
        | none => simp [hq] at h
        | some pair =>
          obtain ⟨a1, rem⟩ := pair
          simp only [hq] at h ⊢
          exact parse_skeleton table fold fuel grouped fresh inherited branchClosed prior1 prior2 closed
            (a1 :: rev1) (a1 :: rev2) rem e1 f' c' tail hprior (.cons (sameSkeleton_refl a1) hrev) h

theorem compile_skeleton (table : CharacterTable) (fold : Bool) (pattern : Bytes) (expr : Expr)
    (h : compile table fold pattern = some expr) :
    ∃ skel, compileSkeleton pattern = some skel ∧ SameSkeleton expr skel := by
  unfold compile at h
  unfold compileSkeleton
  cases hp : parse table fold (pattern.length + 1) false 1 [] [] none [] [] (tokens pattern) with
  | none => simp [hp] at h
  | some q =>
    obtain ⟨e1, fr, cl, tl⟩ := q
    simp [hp] at h
    subst h
    obtain ⟨e2, hsk, hs⟩ :=
      parse_skeleton table fold (pattern.length + 1) false 1 [] [] none none [] [] [] (tokens pattern) e1 fr cl tl
        .none .nil hp
    exact ⟨e2, by simp [hsk], hs⟩

theorem sameSkeleton_references {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    e1.references = e2.references := by
  induction h with
  | capture _ _ ih | rep _ _ _ _ ih => exact ih
  | sequence _ _ ih1 ih2 | alternate _ _ ih1 ih2 => simp [Expr.references, ih1, ih2]
  | _ => rfl

theorem sameSkeleton_fixedUnits {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    e1.fixedUnits = e2.fixedUnits := by
  induction h with
  | capture _ _ ih => exact ih
  | sequence _ _ ih1 ih2 => simp [Expr.fixedUnits, ih1, ih2]
  | alternate _ _ ih1 ih2 => simp [Expr.fixedUnits, ih1, ih2]
  | rep _ _ _ _ ih => simp [Expr.fixedUnits, ih]
  | _ => rfl

theorem sameSkeleton_unequalAlternatives {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    e1.unequalAlternatives = e2.unequalAlternatives := by
  induction h with
  | capture _ _ ih | rep _ _ _ _ ih => exact ih
  | sequence _ _ ih1 ih2 => simp [Expr.unequalAlternatives, ih1, ih2]
  | alternate h1 h2 ih1 ih2 =>
    have hf := sameSkeleton_fixedUnits (.alternate h1 h2)
    simp [Expr.unequalAlternatives, hf, ih1, ih2]
  | _ => rfl

theorem sameSkeleton_ambiguousInterval (refs : List Nat) {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    ambiguousInterval refs e1 = ambiguousInterval refs e2 := by
  induction h with
  | capture _ _ ih => exact ih
  | sequence _ _ ih1 ih2 | alternate _ _ ih1 ih2 => simp [ambiguousInterval, ih1, ih2]
  | rep lo hi iv hb ih =>
    unfold ambiguousInterval
    rw [ih]
    cases hb with
    | capture id hinner => simp [sameSkeleton_unequalAlternatives hinner]
    | _ => rfl
  | _ => rfl

theorem sameSkeleton_acceptsEmpty {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    e1.acceptsEmpty = e2.acceptsEmpty := by
  induction h with
  | capture _ _ ih => exact ih
  | sequence _ _ ih1 ih2 | alternate _ _ ih1 ih2 => simp [Expr.acceptsEmpty, ih1, ih2]
  | _ => rfl

theorem sameSkeleton_hasAssertion {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    e1.hasAssertion = e2.hasAssertion := by
  induction h with
  | capture _ _ ih | rep _ _ _ _ ih => exact ih
  | sequence _ _ ih1 ih2 | alternate _ _ ih1 ih2 => simp [Expr.hasAssertion, ih1, ih2]
  | _ => rfl

theorem sameSkeleton_relaxAssertions {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    ∀ dropInner dropExit,
      SameSkeleton (e1.relaxAssertions dropInner dropExit)
        (e2.relaxAssertions dropInner dropExit) := by
  induction h with
  | assertion t =>
    intro di de
    unfold Expr.relaxAssertions
    split
    · exact .empty
    · exact .assertion t
  | capture id _ ih =>
    intro di de
    exact .capture id (ih di de)
  | rep lo hi iv _ ih =>
    intro di de
    cases hi with
    | none =>
      unfold Expr.relaxAssertions
      dsimp only
      split
      · exact .rep 0 none iv (ih di di)
      · exact .rep lo none iv (ih di de)
    | some n =>
      exact .rep lo (some n) iv (ih di de)
  | alternate _ _ ih1 ih2 =>
    intro di de
    exact .alternate (ih1 di de) (ih2 di de)
  | sequence _ _ ih1 ih2 =>
    intro di de
    exact .sequence (ih1 di di) (ih2 di de)
  | bracket neg a1 a2 =>
    intro _ _
    exact .bracket neg a1 a2
  | _ =>
    intro _ _
    exact sameSkeleton_refl _

theorem sameSkeleton_combineOpt {m1 m2 o1 o2 : Option Expr} :
    SameSkeletonOption m1 m2 → SameSkeletonOption o1 o2 →
    SameSkeleton
      (match m1, o1 with | some m, some o => .sequence m o | some m, none => m | none, some o => o | none, none => .empty)
      (match m2, o2 with | some m, some o => .sequence m o | some m, none => m | none, some o => o | none, none => .empty)
  | .none, .none => .empty
  | .none, .some h => h
  | .some h, .none => h
  | .some h1, .some h2 => .sequence h1 h2

theorem sameSkeleton_forward {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    SameSkeleton e1.forward e2.forward := by
  induction h with
  | capture id _ ih => exact .capture id ih
  | sequence _ _ ih1 ih2 => exact .sequence ih1 ih2
  | alternate _ _ ih1 ih2 => exact .alternate ih1 ih2
  | @rep b1 b2 lo hi iv hb ih =>
    unfold Expr.forward
    rw [sameSkeleton_hasAssertion hb]
    let i1 := b1.forward
    let i2 := b2.forward
    let i1L := i1.relaxAssertions true false
    let i2L := i2.relaxAssertions true false
    let i1T := i1.relaxAssertions false true
    let i2T := i2.relaxAssertions false true
    let i1LT := i1.relaxAssertions true true
    let i2LT := i2.relaxAssertions true true
    have ihL : SameSkeleton i1L i2L := sameSkeleton_relaxAssertions ih true false
    have ihT : SameSkeleton i1T i2T := sameSkeleton_relaxAssertions ih false true
    have ihLT : SameSkeleton i1LT i2LT := sameSkeleton_relaxAssertions ih true true
    cases hi with
    | none =>
      dsimp only
      by_cases h0 : (lo == 0) = true
      · simp only [h0, ↓reduceIte]; exact .rep 0 none iv ih
      · simp only [h0]
        by_cases hhas : (!b2.hasAssertion) = true
        · simp only [hhas, ↓reduceIte]; exact .rep lo none iv ih
        · simp only [hhas]
          by_cases h1 : (lo == 1) = true
          · simp only [h1, ↓reduceIte]; exact .sequence ih (.rep 0 none iv ihL)
          · simp only [h1]
            by_cases h2 : (lo == 2) = true
            · simp only [h2, ↓reduceIte]; exact .sequence (.sequence ihT ihL) (.rep 0 none iv ihL)
            · simp only [h2]
              exact .sequence (.sequence ihT (.sequence (.rep (lo - 2) (some (lo - 2)) iv ihLT) ihL)) (.rep 0 none iv ihL)
    | some n =>
      dsimp only
      by_cases hskip : (decide (n < lo) || decide (n ≤ 1) || !b2.hasAssertion) = true
      · simp only [hskip, ↓reduceIte]; exact .rep lo (some n) iv ih
      · simp only [hskip]
        have hmand : SameSkeletonOption
            (if lo == 0 then none
             else if lo == 1 then some i1
             else if lo == 2 then some (.sequence i1T i1L)
             else some (.sequence i1T (.sequence (.repeat i1LT (lo - 2) (some (lo - 2)) iv) i1L)))
            (if lo == 0 then none
             else if lo == 1 then some i2
             else if lo == 2 then some (.sequence i2T i2L)
             else some (.sequence i2T (.sequence (.repeat i2LT (lo - 2) (some (lo - 2)) iv) i2L))) := by
          split
          · exact .none
          · split
            · exact .some ih
            · split
              · exact .some (.sequence ihT ihL)
              · exact .some (.sequence ihT (.sequence (.rep (lo - 2) (some (lo - 2)) iv ihLT) ihL))
        have hopt : SameSkeletonOption
            (if n - lo == 0 then none
             else if n - lo == 1 then some (.repeat (if lo == 0 then i1 else i1L) 0 (some 1) iv)
             else if lo == 0 then
               let pfx := if n - lo == 2 then .alternate i1T .empty
                 else .sequence (.alternate i1T .empty) (.repeat i1LT 0 (some (n - lo - 2)) iv)
               some (.alternate (.sequence pfx i1L) .empty)
             else
               some (.alternate (.sequence (.repeat i1LT 0 (some (n - lo - 1)) iv) i1L) .empty))
            (if n - lo == 0 then none
             else if n - lo == 1 then some (.repeat (if lo == 0 then i2 else i2L) 0 (some 1) iv)
             else if lo == 0 then
               let pfx := if n - lo == 2 then .alternate i2T .empty
                 else .sequence (.alternate i2T .empty) (.repeat i2LT 0 (some (n - lo - 2)) iv)
               some (.alternate (.sequence pfx i2L) .empty)
             else
               some (.alternate (.sequence (.repeat i2LT 0 (some (n - lo - 1)) iv) i2L) .empty)) := by
          split
          · exact .none
          · split
            · split
              · exact .some (.rep 0 (some 1) iv ih)
              · exact .some (.rep 0 (some 1) iv ihL)
            · split
              · split
                · exact .some (.alternate (.sequence (.alternate ihT .empty) ihL) .empty)
                · exact .some (.alternate (.sequence (.sequence (.alternate ihT .empty) (.rep 0 (some (n - lo - 2)) iv ihLT)) ihL) .empty)
              · exact .some (.alternate (.sequence (.rep 0 (some (n - lo - 1)) iv ihLT) ihL) .empty)
        exact sameSkeleton_combineOpt hmand hopt
  | bracket neg a1 a2 => exact .bracket neg a1 a2
  | _ => exact sameSkeleton_refl _

theorem sameSkeleton_deadIntervalRefs (cap : Bool) (refs : List Nat) {e1 e2 : Expr}
    (h : SameSkeleton e1 e2) :
    deadIntervalRefs cap refs e1 = deadIntervalRefs cap refs e2 := by
  induction h with
  | capture _ _ ih => exact ih
  | sequence _ _ ih1 ih2 | alternate _ _ ih1 ih2 => simp [deadIntervalRefs, ih1, ih2]
  | rep lo hi iv hb ih =>
    cases iv with
    | false => exact ih
    | true =>
      unfold deadIntervalRefs
      rw [ih]
      cases hi with
      | none =>
        cases hb with
        | capture _ hinner =>
          cases hinner with
          | rep _ hi' _ _ => cases hi' <;> rfl
          | _ => rfl
        | _ => rfl
      | some m =>
        cases hb with
        | capture id hinner =>
          cases hinner with
          | rep lo' hi' iv' _ =>
            cases hi' <;> rfl
          | _ => rfl
        | _ => rfl
  | _ => rfl

theorem sameSkeleton_killReferences (dead : List Nat) {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    SameSkeleton (killReferences dead e1) (killReferences dead e2) := by
  induction h with
  | reference id =>
    unfold killReferences
    split
    · exact .never
    · exact .reference id
  | capture id _ ih => exact .capture id ih
  | rep lo hi iv _ ih => exact .rep lo hi iv ih
  | sequence _ _ ih1 ih2 => exact .sequence ih1 ih2
  | alternate _ _ ih1 ih2 => exact .alternate ih1 ih2
  | bracket neg a1 a2 => exact .bracket neg a1 a2
  | _ => exact sameSkeleton_refl _

theorem sameSkeleton_intervalReferencesCore (refs : List Nat) {e1 e2 : Expr}
    (h : SameSkeleton e1 e2) :
    SameSkeleton (intervalReferencesCore refs e1) (intervalReferencesCore refs e2) := by
  induction h with
  | capture id _ ih => exact .capture id ih
  | sequence _ _ ih1 ih2 => exact .sequence ih1 ih2
  | alternate _ _ ih1 ih2 => exact .alternate ih1 ih2
  | rep lo hi iv hb ih =>
    cases iv with
    | false => exact .rep lo hi false ih
    | true =>
      unfold intervalReferencesCore
      cases hi with
      | none =>
        cases hb <;> exact .rep lo none true ih
      | some m =>
        cases hb with
        | capture id hinner =>
          dsimp only
          by_cases hcond : (m > 1 && refs.contains id) = true
          · simp only [hcond, ↓reduceIte]
            cases hinner with
            | rep lo' hi' iv' _ =>
              cases hi' with
              | none => exact .rep lo (some m) true ih
              | some _ =>
                by_cases hmh : (lo == m) = true
                · simp only [hmh, ↓reduceIte]; exact .rep m (some m) true ih
                · simp only [hmh]; exact .alternate (.rep m (some m) true ih) (.rep lo (some lo) true ih)
            | _ =>
              by_cases hmh : (lo == m) = true
              · simp only [hmh, ↓reduceIte]; exact .rep m (some m) true ih
              · simp only [hmh]; exact .alternate (.rep m (some m) true ih) (.rep lo (some lo) true ih)
          · simp only [hcond]; exact .rep lo (some m) true ih
        | _ => exact .rep lo (some m) true ih
  | bracket neg a1 a2 => exact .bracket neg a1 a2
  | _ => exact sameSkeleton_refl _

theorem sameSkeleton_intervalReferences (cap : Bool) (refs : List Nat) {e1 e2 : Expr}
    (h : SameSkeleton e1 e2) :
    SameSkeleton (intervalReferences cap refs e1) (intervalReferences cap refs e2) := by
  unfold intervalReferences
  rw [sameSkeleton_deadIntervalRefs cap refs h]
  exact sameSkeleton_killReferences _ (sameSkeleton_intervalReferencesCore refs h)

theorem sameSkeleton_maxOutputs (L : Nat) {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    maxOutputs L e1 = maxOutputs L e2 := by
  induction h with
  | capture _ _ ih => exact ih
  | sequence _ _ ih1 ih2 => simp [maxOutputs, ih1, ih2]
  | alternate _ _ ih1 ih2 => simp [maxOutputs, ih1, ih2]
  | rep lo hi iv _ ih => simp [maxOutputs, ih]
  | _ => rfl

theorem sameSkeleton_maxSteps (L : Nat) {e1 e2 : Expr} (h : SameSkeleton e1 e2) :
    maxSteps L e1 = maxSteps L e2 := by
  induction h with
  | capture _ _ ih => simp [maxSteps, ih]
  | sequence h1 _ ih1 ih2 => simp [maxSteps, ih1, ih2, sameSkeleton_maxOutputs L h1]
  | alternate _ _ ih1 ih2 => simp [maxSteps, ih1, ih2]
  | rep lo hi iv hb ih => simp [maxSteps, ih, sameSkeleton_maxOutputs L hb]
  | _ => rfl

def regexPatternSafe (maxTextLen : Nat) (pattern : Bytes) : Bool :=
  pattern.length ≤ 512 && maxTextLen ≤ 4096 &&
  match compileSkeleton pattern with
  | none => true
  | some skel =>
    let refs := skel.references
    let testExpr := (intervalReferences false refs skel).forward
    let subExpr := intervalReferences true refs skel
    !ambiguousInterval refs skel &&
    maxSteps maxTextLen testExpr ≤ matchBudget &&
    maxSteps maxTextLen subExpr ≤ matchBudget

theorem regex_test_total (table : CharacterTable) (fold : Bool) (pattern input : Bytes) (L : Nat)
    (ht : CompleteCharacters table) (hlen : input.length ≤ L)
    (hsafe : regexPatternSafe L pattern = true) :
    ∃ matched, test table fold pattern input = .ok matched := by
  unfold regexPatternSafe at hsafe
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe
  obtain ⟨⟨hplen, hL⟩, hcomp⟩ := hsafe
  unfold test
  have hbound : (pattern.length > 512 || input.length > 4096) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [hbound, Bool.false_eq_true, ↓reduceIte]
  cases hc : compile table fold pattern with
  | none => exact ⟨false, rfl⟩
  | some expr =>
    obtain ⟨skel, hsk, hsame⟩ := compile_skeleton table fold pattern expr hc
    rw [hsk] at hcomp
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcomp
    obtain ⟨⟨hamb, htest_bud⟩, _⟩ := hcomp
    have hamb' : ambiguousInterval expr.references expr = false := by
      rw [sameSkeleton_references hsame, sameSkeleton_ambiguousInterval _ hsame]
      exact hamb
    have htest_same : SameSkeleton ((intervalReferences false expr.references expr).forward)
        ((intervalReferences false skel.references skel).forward) := by
      rw [sameSkeleton_references hsame]
      exact sameSkeleton_forward (sameSkeleton_intervalReferences false _ hsame)
    have htest_bud' : maxSteps L ((intervalReferences false expr.references expr).forward) ≤ matchBudget := by
      rw [sameSkeleton_maxSteps L htest_same]
      exact htest_bud
    simp only [checkCharacterInfo_complete ht, hamb', Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    split
    · exact ⟨true, rfl⟩
    · obtain ⟨hit, hhit⟩ := search_within_budget table fold _ input L hlen htest_bud'
      exact ⟨hit.isSome, by simp [hhit]⟩

def replacementBound (inputLen repLen : Nat) (hasBackslash : Bool) : Nat :=
  if hasBackslash then repLen * max 1 inputLen else repLen

def substituteBound (inputLen repLen : Nat) (hasBackslash : Bool) : Nat :=
  inputLen + (2 * inputLen + 2) * replacementBound inputLen repLen hasBackslash

theorem replacement_single (text : Bytes) (hit : Hit) (b : UInt8) :
    replacement text hit [b] = [b] := by
  rw [replacement.eq_def]
  simp [replacement]

theorem replacement_length_general (text : Bytes) (hit : Hit) :
    ∀ w : Bytes, (replacement text hit w).length ≤ w.length * max 1 text.length
  | [] => by simp [replacement]
  | [b] => by
    rw [replacement_single]
    simp only [List.length_cons, List.length_nil]
    have hpos : 1 ≤ max 1 text.length := Nat.le_max_left 1 text.length
    omega
  | b :: b2 :: tl => by
    by_cases h92 : b = 92
    · subst h92
      unfold replacement
      dsimp only
      have ih := replacement_length_general text hit tl
      simp only [List.length_append, List.length_cons]
      have hcap : (match (if b2 == 48 then some (hit.start, hit.cursor.position)
          else if 49 ≤ b2 && b2 ≤ 57 then hit.cursor.captures.lookup (b2.toNat - 48)
          else none) with
        | some span => if span.1 == span.2 then [b2] else captureText text span
        | none => [b2]).length ≤ max 1 text.length := by
        cases (if b2 == 48 then some (hit.start, hit.cursor.position)
            else if 49 ≤ b2 && b2 ≤ 57 then hit.cursor.captures.lookup (b2.toNat - 48)
            else none) with
        | none => simp only [List.length_cons, List.length_nil]; omega
        | some span =>
          by_cases hsp : (span.1 == span.2) = true
          · simp only [hsp, ↓reduceIte, List.length_cons, List.length_nil]; omega
          · have hsp_f : (span.1 == span.2) = false := by cases h : (span.1 == span.2) <;> simp_all
            simp only [hsp_f, Bool.false_eq_true, ↓reduceIte]
            unfold captureText
            have h1 : ((text.drop span.1).take (span.2 - span.1)).length ≤ text.length := by
              simp only [List.length_take, List.length_drop]; omega
            omega
      have hmul : (tl.length + 1 + 1) * max 1 text.length =
          tl.length * max 1 text.length + max 1 text.length + max 1 text.length := by
        simp [Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add hcap ih) (by omega)
    · have hstep : replacement text hit (b :: b2 :: tl) = b :: replacement text hit (b2 :: tl) := by
        rw [replacement.eq_def]
        simp [h92]
      rw [hstep]
      have ih := replacement_length_general text hit (b2 :: tl)
      simp only [List.length_cons] at ih ⊢
      have hmul : (tl.length + 1 + 1) * max 1 text.length =
          (tl.length + 1) * max 1 text.length + max 1 text.length := by
        simp [Nat.add_mul, Nat.one_mul]
      have hpos : 1 ≤ max 1 text.length := Nat.le_max_left 1 text.length
      omega

theorem replacement_no_backslash (text : Bytes) (hit : Hit) :
    ∀ w : Bytes, w.contains 92 = false → replacement text hit w = w
  | [], _ => rfl
  | [b], _ => replacement_single text hit b
  | b :: b2 :: tl, hw => by
    have hb : b ≠ 92 ∧ (b2 :: tl).contains 92 = false := by
      have h1 : ¬((92 : UInt8) = b) ∧ (b2 :: tl).contains 92 = false := by
        simpa [List.contains_cons] using hw
      exact ⟨Ne.symm h1.1, h1.2⟩
    have hstep : replacement text hit (b :: b2 :: tl) = b :: replacement text hit (b2 :: tl) := by
      rw [replacement.eq_def]
      simp [hb.1]
    rw [hstep, replacement_no_backslash text hit (b2 :: tl) hb.2]

theorem replacement_length_le (text : Bytes) (hit : Hit) (withText : Bytes) :
    (replacement text hit withText).length ≤
      replacementBound text.length withText.length (withText.contains 92) := by
  by_cases hbs : withText.contains 92 = true
  · simp only [replacementBound, hbs, ↓reduceIte]
    exact replacement_length_general text hit withText
  · have hbs_f : withText.contains 92 = false := by cases h : withText.contains 92 <;> simp_all
    simp only [replacementBound, hbs_f, Bool.false_eq_true, ↓reduceIte]
    rw [replacement_no_backslash text hit withText hbs_f]
    exact Nat.le_refl _

theorem replacementBound_mono {a b r : Nat} {hb : Bool} (hle : a ≤ b) :
    replacementBound a r hb ≤ replacementBound b r hb := by
  unfold replacementBound
  split
  · exact Nat.mul_le_mul_left r (by omega)
  · exact Nat.le_refl r

theorem substituteFrom_total_bound (find : Matcher) (anchored : Bool) (withText input : Bytes)
    (hfind : ∀ suffix, suffix.length ≤ input.length →
      ∃ hit, find suffix = .ok hit ∧ ∀ h, hit = some h → h.start ≤ h.cursor.position) :
    ∀ start empty,
      ∃ out calls,
        substituteFrom find anchored withText input start empty = .ok (out, calls) ∧
        out.length ≤ (if empty then input.length - (start - 1) else input.length - start) +
          substitutionCredit input start empty *
            replacementBound input.length withText.length (withText.contains 92)
  | start, empty => by
    rw [substituteFrom.eq_def]
    by_cases hover : start > input.length
    · refine ⟨[], 0, by simp [hover, Pure.pure, Except.pure], Nat.zero_le _⟩
    · simp only [hover, ↓reduceDIte]
      have hsuf_len : (input.drop start).length ≤ input.length := by simp
      obtain ⟨hit, hhit, hmono⟩ := hfind (input.drop start) hsuf_len
      simp only [hhit, Bind.bind, Except.bind]
      cases hit with
      | none =>
        refine ⟨input.drop start, 1, by simp [Pure.pure, Except.pure], ?_⟩
        simp only [List.length_drop]
        split <;> omega
      | some h =>
        have hle := hmono h rfl
        have hnot_bogus : ¬(h.cursor.position < h.start) := by omega
        simp only [hnot_bogus, ↓reduceDIte]
        have hrep_len : (replacement (input.drop start) h withText).length ≤
            replacementBound input.length withText.length (withText.contains 92) :=
          Nat.le_trans (replacement_length_le (input.drop start) h withText)
            (replacementBound_mono hsuf_len)
        let last := if empty then start - 1 else start
        have hbefore_len : ((input.drop last).take (start + h.start - last)).length ≤
            start + h.start - last := by
          simp only [List.length_take]
          exact Nat.min_le_left _ _
        have hlast_le : last ≤ start := by dsimp only [last]; split <;> omega
        by_cases hanch : anchored = true
        · refine ⟨_, 1, by simp only [hanch, ↓reduceIte, Pure.pure, Except.pure]; rfl, ?_⟩
          simp only [List.length_append, List.length_drop]
          have hcred : 1 ≤ substitutionCredit input start empty := by
            unfold substitutionCredit; omega
          have hmul : 1 * replacementBound input.length withText.length (withText.contains 92) ≤
              substitutionCredit input start empty *
                replacementBound input.length withText.length (withText.contains 92) :=
            Nat.mul_le_mul_right _ hcred
          have hslice : ((input.drop last).take (start + h.start - last)).length +
              (input.length - (start + h.cursor.position)) ≤ input.length - last := by
            by_cases hstop : start + h.cursor.position ≤ input.length
            · omega
            · have htake : ((input.drop last).take (start + h.start - last)).length ≤
                  (input.drop last).length := by
                simp only [List.length_take]; exact Nat.min_le_right _ _
              simp only [List.length_drop] at htake
              omega
          dsimp only [last] at hslice
          cases empty <;> simp only [↓reduceIte, Bool.false_eq_true] at hslice ⊢ <;> omega
        · have hanch_f : anchored = false := by cases anchored <;> simp_all
          simp only [hanch_f, Bool.false_eq_true, ↓reduceIte]
          by_cases hstays : h.cursor.position = 0
          · simp only [hstays, ↓reduceDIte]
            have hhstart : h.start = 0 := by omega
            cases empty with
            | true =>
              simp only [↓reduceIte]
              obtain ⟨rest, count, hrec, hrest_len⟩ :=
                substituteFrom_total_bound find false withText input hfind start false
              refine ⟨_, count + 1, by simp only [hrec, Pure.pure, Except.pure]; rfl, ?_⟩
              simp only [List.length_append, Bool.false_eq_true, ↓reduceIte] at hrest_len ⊢
              have hcred : substitutionCredit input start false + 1 ≤
                  substitutionCredit input start true := by
                simp [substitutionCredit]
              have hmul := Nat.mul_le_mul_right
                (replacementBound input.length withText.length (withText.contains 92)) hcred
              rw [Nat.add_mul, Nat.one_mul] at hmul
              have hbef : ((input.drop (start - 1)).take (start + h.start - (start - 1))).length ≤
                  (input.length - (start - 1)) - (input.length - start) := by
                have h1 : ((input.drop (start - 1)).take (start + h.start - (start - 1))).length ≤
                    start + h.start - (start - 1) := by
                  simp only [List.length_take]; exact Nat.min_le_left _ _
                have h2 : ((input.drop (start - 1)).take (start + h.start - (start - 1))).length ≤
                    (input.drop (start - 1)).length := by
                  simp only [List.length_take]; exact Nat.min_le_right _ _
                simp only [List.length_drop] at h2
                omega
              omega
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨rest, count, hrec, hrest_len⟩ :=
                substituteFrom_total_bound find false withText input hfind (start + 1) true
              refine ⟨_, count + 1, by simp only [hrec, Pure.pure, Except.pure]; rfl, ?_⟩
              simp only [List.length_append, ↓reduceIte, Nat.add_sub_cancel] at hrest_len ⊢
              have hcred : substitutionCredit input (start + 1) true ≤
                  substitutionCredit input start false := by
                simp [substitutionCredit]; omega
              have hmul := Nat.mul_le_mul_right
                (replacementBound input.length withText.length (withText.contains 92)) hcred
              have hbef : ((input.drop start).take (start + h.start - start)).length = 0 := by
                simp [hhstart]
              omega
          · simp only [hstays, ↓reduceDIte]
            obtain ⟨rest, count, hrec, hrest_len⟩ :=
              substituteFrom_total_bound find false withText input hfind (start + h.cursor.position) false
            refine ⟨_, count + 1, by simp only [hrec, Pure.pure, Except.pure]; rfl, ?_⟩
            simp only [List.length_append, Bool.false_eq_true, ↓reduceIte] at hrest_len ⊢
            have hcred : substitutionCredit input (start + h.cursor.position) false + 1 ≤
                substitutionCredit input start empty := by
              unfold substitutionCredit
              split <;> omega
            have hmul := Nat.mul_le_mul_right
              (replacementBound input.length withText.length (withText.contains 92)) hcred
            rw [Nat.add_mul, Nat.one_mul] at hmul
            have hslice : ((input.drop last).take (start + h.start - last)).length +
                (input.length - (start + h.cursor.position)) ≤ input.length - last := by
              by_cases hstop : start + h.cursor.position ≤ input.length
              · omega
              · have htake : ((input.drop last).take (start + h.start - last)).length ≤
                    (input.drop last).length := by
                  simp only [List.length_take]; exact Nat.min_le_right _ _
                simp only [List.length_drop] at htake
                omega
            dsimp only [last] at hslice
            cases empty <;> simp only [↓reduceIte, Bool.false_eq_true] at hslice ⊢ <;> omega
termination_by start empty => substitutionCredit input start empty
decreasing_by
  all_goals simp_all [substitutionCredit] <;> first | omega | (split <;> omega)

theorem substituteBound_mono {a b r : Nat} {hb : Bool} (hle : a ≤ b) :
    substituteBound a r hb ≤ substituteBound b r hb := by
  unfold substituteBound
  have h1 := replacementBound_mono (r := r) (hb := hb) hle
  have h2 : 2 * a + 2 ≤ 2 * b + 2 := by omega
  have h3 := Nat.mul_le_mul h2 h1
  omega

theorem regex_substitute_total_bound (table : CharacterTable) (fold : Bool)
    (pattern withText input : Bytes) (L : Nat)
    (ht : CompleteCharacters table) (hlen : input.length ≤ L)
    (hsafe : pattern.isEmpty = true ∨ regexPatternSafe L pattern = true) :
    ∃ out, substitute table fold pattern withText input = .ok out ∧
      out.length ≤ if pattern.isEmpty then L
        else substituteBound L withText.length (withText.contains 92) := by
  unfold substitute
  by_cases hemp : (input.isEmpty || pattern.isEmpty) = true
  · refine ⟨input, by simp [hemp, Pure.pure, Except.pure], ?_⟩
    split
    · exact hlen
    · unfold substituteBound; omega
  · have hemp_f : (input.isEmpty || pattern.isEmpty) = false := by
      cases h : (input.isEmpty || pattern.isEmpty) <;> simp_all
    have hpat_ne : pattern.isEmpty = false := (Bool.or_eq_false_iff.mp hemp_f).2
    simp only [hemp_f, Bool.false_eq_true, ↓reduceIte]
    have hs : regexPatternSafe L pattern = true := by
      rcases hsafe with h | h
      · rw [hpat_ne] at h; exact Bool.noConfusion h
      · exact h
    unfold regexPatternSafe at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hplen, hL⟩, hcomp⟩ := hs
    have hbound : (pattern.length > 512 || input.length > 4096) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hbound, Bool.false_eq_true, ↓reduceIte]
    cases hc : compile table fold pattern with
    | none =>
      refine ⟨input, rfl, ?_⟩
      simp only [hpat_ne, Bool.false_eq_true, ↓reduceIte]
      unfold substituteBound; omega
    | some expr =>
      obtain ⟨skel, hsk, hsame⟩ := compile_skeleton table fold pattern expr hc
      rw [hsk] at hcomp
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcomp
      obtain ⟨⟨hamb, _⟩, hsub_bud⟩ := hcomp
      have hamb' : ambiguousInterval expr.references expr = false := by
        rw [sameSkeleton_references hsame, sameSkeleton_ambiguousInterval _ hsame]
        exact hamb
      have hsub_same : SameSkeleton (intervalReferences true expr.references expr)
          (intervalReferences true skel.references skel) := by
        rw [sameSkeleton_references hsame]
        exact sameSkeleton_intervalReferences true _ hsame
      have hsub_bud' : maxSteps L (intervalReferences true expr.references expr) ≤ matchBudget := by
        rw [sameSkeleton_maxSteps L hsub_same]
        exact hsub_bud
      simp only [checkCharacterInfo_complete ht, hamb', Bool.false_eq_true, ↓reduceIte,
        Bind.bind, Except.bind]
      have hfind : ∀ suffix, suffix.length ≤ input.length →
          ∃ hit, captureSearch table fold (intervalReferences true expr.references expr) suffix = .ok hit ∧
            ∀ h, hit = some h → h.start ≤ h.cursor.position := by
        intro suffix hsuf
        obtain ⟨hit, hhit⟩ := captureSearch_within_budget table fold
          (intervalReferences true expr.references expr) suffix L (Nat.le_trans hsuf hlen)
          hsub_bud'
        refine ⟨hit, hhit, fun h heq => ?_⟩
        subst heq
        exact captureSearch_start_le_pos table fold _ suffix h hhit
      obtain ⟨out, calls, hsub, hout_len⟩ :=
        substituteFrom_total_bound (captureSearch table fold (intervalReferences true expr.references expr))
          (pattern.head? == some 94) withText input hfind 0 false
      refine ⟨out, by simp [hsub, Except.map], ?_⟩
      simp only [hpat_ne, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, substitutionCredit, Nat.mul_add] at hout_len
      have h1 : out.length ≤ substituteBound input.length withText.length (withText.contains 92) := by
        unfold substituteBound
        omega
      exact Nat.le_trans h1 (substituteBound_mono hlen)

end Tmuxspec.Format.Regex
