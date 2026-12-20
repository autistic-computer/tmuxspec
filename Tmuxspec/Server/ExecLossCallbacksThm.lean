import Tmuxspec.Server.ExecQueueStateWf

namespace Tmuxspec.Server.Exec

theorem deadFired_before_waiting (waiting : Queue.Item) (post : List Queue.Item)
    (hWait : waiting.phase = .waiting) :
    ∀ (failed : List Nat) (pre : List Queue.Item),
      ∀ x ∈ deadFired failed (pre ++ waiting :: post), x ∈ pre
  | failed, [] => by simp [deadFired, hWait]
  | failed, a :: pre => by
    intro x hx
    simp only [List.cons_append, deadFired] at hx
    rw [List.mem_cons]
    split at hx
    · simp at hx
    · exact Or.inr (deadFired_before_waiting waiting post hWait failed pre x hx)
    · split at hx
      · exact Or.inr (deadFired_before_waiting waiting post hWait failed pre x hx)
      · split at hx <;> rcases List.mem_cons.mp hx with h | h
        · exact Or.inl h
        · exact Or.inr (deadFired_before_waiting waiting post hWait _ pre x h)
        · exact Or.inl h
        · exact Or.inr (deadFired_before_waiting waiting post hWait _ pre x h)

theorem deadFired_runs_callback (cb : Queue.Callback) (item : Queue.Item) (post : List Queue.Item)
    (hFresh : item.phase = .fresh) (hBody : item.body = .callback cb) :
    ∀ (failed : List Nat) (pre : List Queue.Item), (∀ x ∈ pre, x.phase ≠ .waiting) →
      item ∈ deadFired failed (pre ++ item :: post)
  | failed, [], _ => by
    have hGroup : item.group = 0 := by simp [Queue.Item.group, hBody]
    simp [deadFired, hFresh, hGroup, hBody]
  | failed, a :: pre, hPre => by
    have hRest : ∀ x ∈ pre, x.phase ≠ .waiting := fun x hx => hPre x (List.mem_cons.mpr (Or.inr hx))
    have hA : a.phase ≠ .waiting := hPre a (List.mem_cons.mpr (Or.inl rfl))
    simp only [List.cons_append, deadFired]
    split
    · next h => exact absurd h hA
    · exact deadFired_runs_callback cb item post hFresh hBody failed pre hRest
    · split
      · exact deadFired_runs_callback cb item post hFresh hBody failed pre hRest
      · split <;> exact List.mem_cons.mpr
          (Or.inr (deadFired_runs_callback cb item post hFresh hBody _ pre hRest))

theorem failDeadQueue_source_clears (dead : Nat) (q : Queue.QueueData) (pre post : List Queue.Item)
    (item : Queue.Item) (owner : Option Nat)
    (hItems : Queue.items q (some dead) = pre ++ item :: post)
    (hPre : ∀ x ∈ pre, x.phase ≠ .waiting) (hFresh : item.phase = .fresh)
    (hBody : item.body = .callback (.sourceComplete owner)) :
    (failDeadQueue dead q).causes = [] := by
  have hMem := deadFired_runs_callback _ item post hFresh hBody [] pre hPre
  have hAny : (deadFired [] (Queue.items q (some dead))).any completesSource = true := by
    rw [hItems]
    exact List.any_eq_true.mpr ⟨item, hMem, by simp [completesSource, hBody]⟩
  simp [failDeadQueue, hAny]

theorem drainDeadClient_silent (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (dead fuel : Nat) (q : QueueState) (omitProved : Bool) :
    (drainDeadClient params inputs p dead fuel q omitProved).HoldsState
      (fun _ d => d.replies = q.queue.replies ∧ d.notices = q.queue.notices) := by
  induction fuel generalizing q with
  | zero =>
    unfold drainDeadClient
    split
    · exact ⟨rfl, rfl⟩
    · split <;> first | exact ⟨rfl, rfl⟩ | trivial
  | succ fuel ih =>
    unfold drainDeadClient
    split
    · exact ⟨rfl, rfl⟩
    · next item _ =>
      split
      · exact ⟨rfl, rfl⟩
      · cases hRun : advanceQueueCore params inputs p q (.fire (some dead) item [some dead])
            ⟨[some dead], false⟩ true omitProved with
        | ok pair => exact ih (silenced q pair.1)
        | error res =>
          unfold advanceQueueCore at hRun
          cases hAdv : Queue.advance (liveQueueParams params inputs p q true omitProved) q.toQState
              (.fire (some dead) item [some dead]) ⟨[some dead], false⟩ with
          | ok pair => simp [hAdv] at hRun
          | error out =>
            simp only [hAdv, Except.error.injEq] at hRun
            subst hRun
            cases out with
            | done final | blocked final =>
              unfold Queue.advance at hAdv
              cases hF : Queue.fireItem (liveQueueParams params inputs p q true omitProved) q.state
                  q.queue (some dead) item with
              | error _ => simp [hF] at hAdv
              | ok _ => simp [hF] at hAdv
            | outside _ => simp only [advancingFailure]; split <;> trivial
            | exhausted => trivial

end Tmuxspec.Server.Exec
