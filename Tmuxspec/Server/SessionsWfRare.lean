import Tmuxspec.Server.SessionsWfKillCommand

namespace Tmuxspec.Server.Sessions

def RepeatedHistory (candidates : List Session) : Prop :=
  ∃ s ∈ candidates, ¬ (WindowHistory s).Nodup

theorem renumberCollision_repeated {g : Given} {st : State} {s : Session}
    (collision : renumberCollision g st s = true) : RepeatedHistory [s] := by
  exact ⟨s, by simp, by
    have duplicate := (Bool.and_eq_true_iff.mp collision).2
    simpa using duplicate⟩

theorem renumberIfCollision_repeated {g : Given} {st : State} {id : Nat}
    (collision : renumberIfCollision g st id = true) : RepeatedHistory (sessionById st id).toList := by
  cases lookup : sessionById st id with
  | none => simp [renumberIfCollision, lookup] at collision
  | some s =>
    have eq := (Bool.and_eq_true_iff.mp (by simpa only [renumberIfCollision, lookup,
      Option.any_some] using collision :
      (optionNumber g st (.session id) "renumber-windows" != 0 && renumberCollision g st s) = true)).2
    simpa only [lookup, Option.toList_some] using renumberCollision_repeated eq

def renumberFoldCandidates (g : Given) : List Session → State → List Session
  | [], _ => []
  | s :: ss, st =>
    (sessionById st s.id).toList ++ renumberFoldCandidates g ss (renumberIf g st s.id)

def killWindowFoldCandidates (g : Given) (wid : Nat) : List Session → State × List String → List Session
  | [], _ => []
  | s :: ss, acc =>
    let (st, events) := killFromSession s wid acc
    (sessionById st s.id).toList ++ killWindowFoldCandidates g wid ss (renumberIf g st s.id, events)

theorem repeatedHistory_append {a b : List Session} :
    RepeatedHistory (a ++ b) ↔ RepeatedHistory a ∨ RepeatedHistory b := by
  unfold RepeatedHistory
  constructor
  · rintro ⟨s, mem, duplicate⟩
    rcases List.mem_append.mp mem with h | h
    · exact Or.inl ⟨s, h, duplicate⟩
    · exact Or.inr ⟨s, h, duplicate⟩
  · rintro (⟨s, mem, duplicate⟩ | ⟨s, mem, duplicate⟩)
    · exact ⟨s, List.mem_append_left _ mem, duplicate⟩
    · exact ⟨s, List.mem_append_right _ mem, duplicate⟩

theorem renumberFoldCollision_repeated (g : Given) (ss : List Session) (st : State)
    (collision : renumberFoldCollision g ss st = true) :
    RepeatedHistory (renumberFoldCandidates g ss st) := by
  induction ss generalizing st with
  | nil => simp [renumberFoldCollision] at collision
  | cons s ss ih =>
    rw [renumberFoldCandidates, repeatedHistory_append]
    rcases Bool.or_eq_true_iff.mp collision with hit | rest
    · exact Or.inl (renumberIfCollision_repeated hit)
    · exact Or.inr (ih _ rest)

theorem killWindowFoldCollision_repeated (g : Given) (wid : Nat) (ss : List Session)
    (acc : State × List String) (collision : killWindowFoldCollision g wid true ss acc = true) :
    RepeatedHistory (killWindowFoldCandidates g wid ss acc) := by
  induction ss generalizing acc with
  | nil => simp [killWindowFoldCollision] at collision
  | cons s ss ih =>
    rw [killWindowFoldCollision] at collision
    rw [killWindowFoldCandidates]
    cases eq : killFromSession s wid acc with
    | mk state events =>
      simp only [eq, ite_true] at collision
      rw [repeatedHistory_append]
      rcases Bool.or_eq_true_iff.mp collision with hit | rest
      · exact Or.inl (renumberIfCollision_repeated hit)
      · exact Or.inr (ih _ rest)

def killRenumberCandidates (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    CommandM (List Session) := do
  let target ← resolve g st inv (flag cmd 't') .window
  if has cmd 'f' && !has cmd 'a' then return []
  if !has cmd 'a' then
    let wid ← require st target.window
    canKill st wid
    return killWindowFoldCandidates g wid (sessionsLinking st wid) (st, [])
  let s ← resolvedSession st target
  let l ← resolvedLink st s target
  if s.links.length == 1 then return []
  let (st, events) ← killOthers g inv cmd s.id l.window s.links.length st []
  let (st, _) ← removeProtectedLinks g inv cmd s.id l.window st events
  return renumberFoldCandidates g st.sessions st

theorem killCommandCollision_repeated (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (hit : killCommandCollision g st inv cmd = true) :
    RepeatedHistory ((killRenumberCandidates g st inv cmd).toOption.getD []) := by
  unfold killCommandCollision at hit
  unfold killRenumberCandidates
  cases found : resolve g st inv (flag cmd 't') .window with
  | error e => simp [found, bind, Except.bind, Except.toOption] at hit
  | ok target =>
    simp only [found, bind, Except.bind] at hit ⊢
    by_cases invalid : (has cmd 'f' && !has cmd 'a') = true
    · simp [invalid, pure, Except.pure, Except.toOption] at hit
    · simp only [invalid] at hit ⊢
      by_cases all : (!has cmd 'a') = true
      · simp only [all, ite_true] at hit ⊢
        cases found : require st target.window with
        | error e => simp [found, Except.toOption] at hit
        | ok wid =>
          simp only [found] at hit ⊢
          cases allowed : canKill st wid with
          | error e => simp [allowed, Except.toOption] at hit
          | ok _ =>
            simp only [allowed, pure, Except.pure, Except.toOption] at hit ⊢
            exact killWindowFoldCollision_repeated g wid _ _ hit
      · simp only [all] at hit ⊢
        cases found : resolvedSession st target with
        | error e => simp [found, Except.toOption] at hit
        | ok s =>
          simp only [found] at hit ⊢
          cases found : resolvedLink st s target with
          | error e => simp [found, Except.toOption] at hit
          | ok l =>
            simp only [found] at hit ⊢
            by_cases one : (s.links.length == 1) = true
            · simp [one, pure, Except.pure, Except.toOption] at hit
            · simp only [one] at hit ⊢
              cases killed : killOthers g inv cmd s.id l.window s.links.length st [] with
              | error e => simp [killed, Except.toOption] at hit
              | ok out =>
                rcases out with ⟨state, events⟩
                simp only [killed] at hit ⊢
                cases kept : removeProtectedLinks g inv cmd s.id l.window state events with
                | error e =>
                  simp [kept, Except.toOption] at hit
                | ok out =>
                  rcases out with ⟨state, events⟩
                  simp only [kept, pure, Except.pure,
                    Except.toOption] at hit ⊢
                  exact renumberFoldCollision_repeated g state.sessions state hit

end Tmuxspec.Server.Sessions
